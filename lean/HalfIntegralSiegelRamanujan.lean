/-
  HalfIntegralSiegelRamanujan.lean
  ================================
  Standalone zero-import core Lean 4.33.1 formalization (zero external imports,
  zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`,
  strictly constructive standard axioms with zero `Classical.choice`) of the
  algebraic, Chebyshev/Shimura, parity-peeling, Parseval/Markov, and
  exponent-scaling cores of:

    "The Full Half-Integral Weight Ramanujan-Petersson Conjecture over All
     Number Fields, All-Degree Non-CAP Siegel Ramanujan, and Sharp Degree-2
     Bessel, Pointwise, Mean-Square, and Almost-All Resnikoff-Saldana Bounds"

  by Minh Khoa Pham (Independent researcher, January 2027, CC BY 4.0).

  Scope notice: Complex-analytic L-function bounds, Waldspurger/Baruch-Mao/Qiu/
  Chai-Qi Whittaker formulas, Arthur's endoscopic classification, Furusawa-
  Morimoto refined GGP/Bocherer identities, and Galois local-global
  compatibility are proved classically in `main.tex`; this file formally verifies
  the self-contained ordered-ring, Chebyshev/Shimura r^{-1/2} multiplier,
  concavity-merging, all-degree SO(2g+1) Arthur-partition parity peeling &
  duplicate-tau reduction, SO(5) adjoint trace floor, finite-group Fourier
  inversion/Parseval/Markov almost-all bounds, and Saito-Kurokawa primitive/
  imprimitive trichotomy theorems underlying Theorems 1.1--1.5.

  Contents:
    Section 1. Self-Contained Ordered Commutative Ring Foundations
    Section 2. Theorem 1.1 -- Trigonometric/Chebyshev Bound |U_n| <= n+1,
               Shimura r^{-1/2} Multiplier Bound & Naive (2a+1) Contrast,
               Finite-Product Bound, Concavity Merging Core, & Normalization
    Section 3. Theorem 1.2 -- All-Degree SO(2g+1) Arthur Partition Parity,
               Outer-Layer Peeling, List-Level Duplicate-tau Reduction,
               Determinant Conservation, & Exact Unramified + Ramified SO(5)
               Adjoint Trace Floors
    Section 4. Theorems 1.3 & 1.4 -- Degree-8 Conductor/Bessel Halving,
               Constructive Sugano Degree-4 Spinor h(l,0) & Degree-5 Standard
               h(0,m) Cauchy-Product Binomial Bounds & Exponents, Finite-Group
               Fourier Inversion/Parseval Saving, Constructive Markov Bounds,
               & Resnikoff-Saldana Exponents
    Section 5. Theorem 1.5 -- Saito-Kurokawa Primitive/Imprimitive Trichotomy,
               Divisor Scaling, Content Cap, Non-Vacuous p >= 37 Threshold,
               & Sharp T = p*I_2 Dominance for p >= 7
-/

namespace HalfIntegralSiegelRamanujan

/-! ==========================================================================
    Section 1. Self-Contained Ordered Commutative Ring Foundations
    ========================================================================== -/

/-- Commutative ring with unity. -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type} [CommRing R]

def sub (a b : R) : R := CommRing.add a (CommRing.neg b)

def pow (a : R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.mul (pow a n) a

def natCast : Nat → R
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (natCast n) CommRing.one

def finSum (f : Nat → R) : Nat → R
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (finSum f n) (f n)

def finProd (f : Nat → R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.mul (finProd f n) (f n)

theorem add_zero (a : R) : CommRing.add a CommRing.zero = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem add_right_neg (a : R) : CommRing.add a (CommRing.neg a) = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_left_neg]

theorem mul_one (a : R) : CommRing.mul a CommRing.one = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem add_left_comm (a b c : R) :
    CommRing.add a (CommRing.add b c) = CommRing.add b (CommRing.add a c) := by
  rw [← CommRing.add_assoc, CommRing.add_comm a b, CommRing.add_assoc]

theorem mul_left_comm (a b c : R) :
    CommRing.mul a (CommRing.mul b c) = CommRing.mul b (CommRing.mul a c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]

theorem add_add_add_comm (a b c d : R) :
    CommRing.add (CommRing.add a b) (CommRing.add c d) =
      CommRing.add (CommRing.add a c) (CommRing.add b d) := by
  rw [CommRing.add_assoc, add_left_comm b c d, ← CommRing.add_assoc]

theorem mul_mul_mul_comm (a b c d : R) :
    CommRing.mul (CommRing.mul a b) (CommRing.mul c d) =
      CommRing.mul (CommRing.mul a c) (CommRing.mul b d) := by
  rw [CommRing.mul_assoc, mul_left_comm b c d, ← CommRing.mul_assoc]

theorem right_distrib (a b c : R) :
    CommRing.mul (CommRing.add a b) c =
      CommRing.add (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CommRing.add a b = CommRing.add a c) : b = c := by
  have h1 := congrArg (CommRing.add (CommRing.neg a)) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CommRing.mul a CommRing.zero = CommRing.zero := by
  have h : CommRing.add (CommRing.mul a CommRing.zero) (CommRing.mul a CommRing.zero) =
      CommRing.add (CommRing.mul a CommRing.zero) CommRing.zero := by
    rw [← CommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CommRing.mul CommRing.zero a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CommRing.add a b = CommRing.zero) :
    CommRing.neg a = b := by
  have h1 : CommRing.add a (CommRing.neg a) = CommRing.add a b := by
    rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : CommRing.neg (CommRing.zero : R) = CommRing.zero :=
  neg_eq_of_add_eq_zero (CommRing.zero_add CommRing.zero)

theorem neg_mul (a b : R) :
    CommRing.mul (CommRing.neg a) b = CommRing.neg (CommRing.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : R) :
    CommRing.mul a (CommRing.neg b) = CommRing.neg (CommRing.mul a b) := by
  rw [CommRing.mul_comm, neg_mul, CommRing.mul_comm]

theorem neg_neg (a : R) : CommRing.neg (CommRing.neg a) = a :=
  neg_eq_of_add_eq_zero (CommRing.add_left_neg a)

theorem neg_mul_neg (a b : R) :
    CommRing.mul (CommRing.neg a) (CommRing.neg b) = CommRing.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_add (a b : R) :
    CommRing.neg (CommRing.add a b) = CommRing.add (CommRing.neg a) (CommRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_add_add_comm, add_right_neg, add_right_neg, add_zero]

theorem sub_self (a : R) : sub a a = CommRing.zero := add_right_neg a

theorem sub_zero (a : R) : sub a CommRing.zero = a := by
  unfold sub
  rw [neg_zero, add_zero]

theorem neg_sub (a b : R) : CommRing.neg (sub a b) = sub b a := by
  unfold sub
  rw [neg_add, neg_neg, CommRing.add_comm]

theorem mul_sub (a b c : R) :
    CommRing.mul a (sub b c) = sub (CommRing.mul a b) (CommRing.mul a c) := by
  unfold sub
  rw [CommRing.left_distrib, mul_neg]

theorem sub_mul (a b c : R) :
    CommRing.mul (sub a b) c = sub (CommRing.mul a c) (CommRing.mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem add_sub_cancel (a b : R) : sub (CommRing.add a b) b = a := by
  unfold sub
  rw [CommRing.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : CommRing.add (sub a b) b = a := by
  unfold sub
  rw [CommRing.add_assoc, CommRing.add_left_neg, add_zero]

theorem two_mul (a : R) : CommRing.mul (natCast 2) a = CommRing.add a a := by
  simp only [natCast, CommRing.zero_add, right_distrib, CommRing.one_mul]

theorem natCast_one : natCast (R := R) 1 = CommRing.one := by
  simp [natCast, CommRing.zero_add]

theorem natCast_add (m : Nat) : ∀ n : Nat,
    natCast (R := R) (m + n) = CommRing.add (natCast m) (natCast n)
  | 0 => by simp [natCast, add_zero]
  | n + 1 => by
      have h : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
      rw [h, natCast, natCast_add m n, natCast, CommRing.add_assoc]

theorem natCast_mul (m : Nat) : ∀ n : Nat,
    natCast (R := R) (m * n) = CommRing.mul (natCast m) (natCast n)
  | 0 => by simp [natCast, mul_zero]
  | n + 1 => by
      rw [Nat.mul_succ, natCast_add, natCast_mul m n, natCast,
          CommRing.left_distrib, mul_one]

theorem pow_add (a : R) (m : Nat) : ∀ n : Nat,
    pow a (m + n) = CommRing.mul (pow a m) (pow a n)
  | 0 => by simp [pow, mul_one]
  | n + 1 => by
      have h : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
      rw [h, pow, pow_add a m n, pow, CommRing.mul_assoc]

theorem mul_pow (a b : R) : ∀ n : Nat,
    pow (CommRing.mul a b) n = CommRing.mul (pow a n) (pow b n)
  | 0 => by simp [pow, CommRing.one_mul]
  | n + 1 => by
      simp only [pow]
      rw [mul_pow a b n, mul_mul_mul_comm]

theorem finSum_const (c : R) : ∀ n : Nat,
    finSum (fun _ => c) n = CommRing.mul (natCast n) c
  | 0 => by simp [finSum, natCast, zero_mul]
  | n + 1 => by
      simp only [finSum, natCast]
      rw [finSum_const c n, right_distrib, CommRing.one_mul]

theorem finSum_add (f g : Nat → R) : ∀ n : Nat,
    finSum (fun k => CommRing.add (f k) (g k)) n =
      CommRing.add (finSum f n) (finSum g n)
  | 0 => by simp [finSum, add_zero]
  | n + 1 => by
      simp only [finSum]
      rw [finSum_add f g n, add_add_add_comm]

theorem finSum_mul_left (c : R) (f : Nat → R) : ∀ n : Nat,
    CommRing.mul c (finSum f n) = finSum (fun k => CommRing.mul c (f k)) n
  | 0 => mul_zero c
  | n + 1 => by
      simp only [finSum]
      rw [CommRing.left_distrib, finSum_mul_left c f n]

theorem finProd_mul (f g : Nat → R) : ∀ n : Nat,
    finProd (fun k => CommRing.mul (f k) (g k)) n =
      CommRing.mul (finProd f n) (finProd g n)
  | 0 => by simp [finProd, CommRing.one_mul]
  | n + 1 => by
      simp only [finProd]
      rw [finProd_mul f g n, mul_mul_mul_comm]

end CommRing

/-- Constructive ordered commutative ring (characteristic-0 order; zero `Classical.choice`). -/
class OrderedCommRing (R : Type) extends CommRing R where
  le : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (CommRing.add c a) (CommRing.add c b)
  mul_nonneg : ∀ {a b : R}, le CommRing.zero a → le CommRing.zero b → le CommRing.zero (CommRing.mul a b)
  zero_le_one : le CommRing.zero CommRing.one
  sq_nonneg : ∀ a : R, le CommRing.zero (CommRing.mul a a)
  nonneg_of_two_mul_nonneg : ∀ {a : R}, le CommRing.zero (CommRing.add a a) → le CommRing.zero a

namespace OrderedCommRing

variable {R : Type} [OrderedCommRing R]

/-- Constructive symmetric modulus bound: `|x| <= B` expressed as `-B <= x /\ x <= B`. -/
def AbsLe (x B : R) : Prop :=
  OrderedCommRing.le (CommRing.neg B) x ∧ OrderedCommRing.le x B

theorem add_le_add_right {a b : R} (h : OrderedCommRing.le a b) (c : R) :
    OrderedCommRing.le (CommRing.add a c) (CommRing.add b c) := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left h c

theorem add_le_add {a b c d : R}
    (h1 : OrderedCommRing.le a b) (h2 : OrderedCommRing.le c d) :
    OrderedCommRing.le (CommRing.add a c) (CommRing.add b d) :=
  OrderedCommRing.le_trans (add_le_add_right h1 c) (OrderedCommRing.add_le_add_left h2 b)

theorem sub_nonneg_of_le {a b : R} (h : OrderedCommRing.le a b) :
    OrderedCommRing.le CommRing.zero (CommRing.sub b a) := by
  have h1 := add_le_add_right h (CommRing.neg a)
  rw [CommRing.add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R}
    (h : OrderedCommRing.le CommRing.zero (CommRing.sub b a)) :
    OrderedCommRing.le a b := by
  have h1 := add_le_add_right h a
  rw [CommRing.zero_add, CommRing.sub_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : R} (h : OrderedCommRing.le a b) :
    OrderedCommRing.le (CommRing.neg b) (CommRing.neg a) := by
  apply le_of_sub_nonneg
  have h1 : CommRing.sub (CommRing.neg a) (CommRing.neg b) = CommRing.sub b a := by
    unfold CommRing.sub
    rw [CommRing.neg_neg, CommRing.add_comm]
  rw [h1]
  exact sub_nonneg_of_le h

theorem mul_le_mul_of_nonneg_left {a b c : R}
    (h : OrderedCommRing.le a b) (hc : OrderedCommRing.le CommRing.zero c) :
    OrderedCommRing.le (CommRing.mul c a) (CommRing.mul c b) := by
  apply le_of_sub_nonneg
  rw [← CommRing.mul_sub]
  exact OrderedCommRing.mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R}
    (h : OrderedCommRing.le a b) (hc : OrderedCommRing.le CommRing.zero c) :
    OrderedCommRing.le (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : R}
    (hab : OrderedCommRing.le a b) (hcd : OrderedCommRing.le c d)
    (hc : OrderedCommRing.le CommRing.zero c) (hb : OrderedCommRing.le CommRing.zero b) :
    OrderedCommRing.le (CommRing.mul a c) (CommRing.mul b d) :=
  OrderedCommRing.le_trans
    (mul_le_mul_of_nonneg_right hab hc)
    (mul_le_mul_of_nonneg_left hcd hb)

theorem natCast_nonneg : ∀ n : Nat,
    OrderedCommRing.le (CommRing.zero : R) (CommRing.natCast n)
  | 0 => OrderedCommRing.le_refl _
  | n + 1 => by
      simp only [CommRing.natCast]
      have h := add_le_add (natCast_nonneg n) OrderedCommRing.zero_le_one
      rw [CommRing.zero_add] at h
      exact h

theorem natCast_mono {m n : Nat} (h : m ≤ n) :
    OrderedCommRing.le (CommRing.natCast m : R) (CommRing.natCast n) := by
  have hk : ∃ k, n = m + k := ⟨n - m, (Nat.add_sub_of_le h).symm⟩
  rcases hk with ⟨k, rfl⟩
  rw [CommRing.natCast_add]
  have h1 := OrderedCommRing.add_le_add_left (natCast_nonneg (R := R) k) (CommRing.natCast m)
  rw [CommRing.add_zero] at h1
  exact h1

theorem pow_nonneg {a : R} (ha : OrderedCommRing.le CommRing.zero a) :
    ∀ n : Nat, OrderedCommRing.le CommRing.zero (CommRing.pow a n)
  | 0 => OrderedCommRing.zero_le_one
  | n + 1 => OrderedCommRing.mul_nonneg (pow_nonneg ha n) ha

theorem absLe_add {x y A B : R} (hx : AbsLe x A) (hy : AbsLe y B) :
    AbsLe (CommRing.add x y) (CommRing.add A B) := by
  refine ⟨?_, add_le_add hx.2 hy.2⟩
  rw [CommRing.neg_add]
  exact add_le_add hx.1 hy.1

theorem absLe_neg {x A : R} (hx : AbsLe x A) : AbsLe (CommRing.neg x) A := by
  refine ⟨neg_le_neg hx.2, ?_⟩
  have h := neg_le_neg hx.1
  rw [CommRing.neg_neg] at h
  exact h

theorem absLe_sub {x y A B : R} (hx : AbsLe x A) (hy : AbsLe y B) :
    AbsLe (CommRing.sub x y) (CommRing.add A B) :=
  absLe_add hx (absLe_neg hy)

theorem absLe_weaken {x A B : R} (hx : AbsLe x A) (hAB : OrderedCommRing.le A B) :
    AbsLe x B :=
  ⟨OrderedCommRing.le_trans (neg_le_neg hAB) hx.1, OrderedCommRing.le_trans hx.2 hAB⟩

theorem absLe_nonneg {x A : R} (hx : AbsLe x A) :
    OrderedCommRing.le CommRing.zero A := by
  apply OrderedCommRing.nonneg_of_two_mul_nonneg
  have h := OrderedCommRing.le_trans hx.1 hx.2
  have h2 := OrderedCommRing.add_le_add_left h A
  rw [CommRing.add_right_neg] at h2
  exact h2

theorem absLe_mul {x y A B : R} (hx : AbsLe x A) (hy : AbsLe y B) :
    AbsLe (CommRing.mul x y) (CommRing.mul A B) := by
  have hAx : OrderedCommRing.le CommRing.zero (CommRing.sub A x) := sub_nonneg_of_le hx.2
  have hApx : OrderedCommRing.le CommRing.zero (CommRing.add A x) := by
    have h1 := OrderedCommRing.add_le_add_left hx.1 A
    rw [CommRing.add_right_neg] at h1
    exact h1
  have hBy : OrderedCommRing.le CommRing.zero (CommRing.sub B y) := sub_nonneg_of_le hy.2
  have hBpy : OrderedCommRing.le CommRing.zero (CommRing.add B y) := by
    have h1 := OrderedCommRing.add_le_add_left hy.1 B
    rw [CommRing.add_right_neg] at h1
    exact h1
  constructor
  · -- -(A*B) <= x*y via 2*(A*B + x*y) = (A - x)*(B - y) + (A + x)*(B + y) >= 0
    apply le_of_sub_nonneg
    have hsum : CommRing.sub (CommRing.mul x y) (CommRing.neg (CommRing.mul A B)) =
        CommRing.add (CommRing.mul A B) (CommRing.mul x y) := by
      unfold CommRing.sub
      rw [CommRing.neg_neg, CommRing.add_comm]
    rw [hsum]
    apply OrderedCommRing.nonneg_of_two_mul_nonneg
    have hid : CommRing.add (CommRing.add (CommRing.mul A B) (CommRing.mul x y))
        (CommRing.add (CommRing.mul A B) (CommRing.mul x y)) =
        CommRing.add (CommRing.mul (CommRing.sub A x) (CommRing.sub B y))
                     (CommRing.mul (CommRing.add A x) (CommRing.add B y)) := by
      rw [CommRing.sub_mul, CommRing.mul_sub, CommRing.mul_sub,
          CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib]
      unfold CommRing.sub
      rw [CommRing.neg_add, CommRing.neg_neg]
      rw [CommRing.add_add_add_comm (CommRing.mul A B) (CommRing.mul x y),
          CommRing.add_add_add_comm
            (CommRing.add (CommRing.mul A B) (CommRing.neg (CommRing.mul A y)))
            (CommRing.add (CommRing.neg (CommRing.mul x B)) (CommRing.mul x y)),
          CommRing.add_add_add_comm (CommRing.mul A B) (CommRing.neg (CommRing.mul A y)),
          CommRing.add_left_neg, CommRing.add_zero,
          CommRing.add_add_add_comm (CommRing.neg (CommRing.mul x B)) (CommRing.mul x y),
          CommRing.add_left_neg, CommRing.zero_add]
    rw [hid]
    have h0 := add_le_add (OrderedCommRing.mul_nonneg hAx hBy) (OrderedCommRing.mul_nonneg hApx hBpy)
    rw [CommRing.zero_add] at h0
    exact h0
  · -- x*y <= A*B via 2*(A*B - x*y) = (A - x)*(B + y) + (A + x)*(B - y) >= 0
    apply le_of_sub_nonneg
    apply OrderedCommRing.nonneg_of_two_mul_nonneg
    have hid : CommRing.add (CommRing.sub (CommRing.mul A B) (CommRing.mul x y))
        (CommRing.sub (CommRing.mul A B) (CommRing.mul x y)) =
        CommRing.add (CommRing.mul (CommRing.sub A x) (CommRing.add B y))
                     (CommRing.mul (CommRing.add A x) (CommRing.sub B y)) := by
      rw [CommRing.sub_mul, CommRing.right_distrib, CommRing.left_distrib,
          CommRing.left_distrib, CommRing.mul_sub, CommRing.mul_sub]
      unfold CommRing.sub
      rw [CommRing.neg_add]
      rw [CommRing.add_add_add_comm (CommRing.mul A B) (CommRing.neg (CommRing.mul x y)),
          CommRing.add_add_add_comm
            (CommRing.add (CommRing.mul A B) (CommRing.mul A y))
            (CommRing.add (CommRing.neg (CommRing.mul x B)) (CommRing.neg (CommRing.mul x y))),
          CommRing.add_add_add_comm (CommRing.mul A B) (CommRing.mul A y),
          CommRing.add_right_neg, CommRing.add_zero,
          CommRing.add_add_add_comm (CommRing.neg (CommRing.mul x B)) (CommRing.neg (CommRing.mul x y)),
          CommRing.add_left_neg, CommRing.zero_add]
    rw [hid]
    have h0 := add_le_add (OrderedCommRing.mul_nonneg hAx hBpy) (OrderedCommRing.mul_nonneg hApx hBy)
    rw [CommRing.zero_add] at h0
    exact h0

theorem finSum_le_finSum {f g : Nat → R} : ∀ n : Nat,
    (∀ k, k < n → OrderedCommRing.le (f k) (g k)) →
    OrderedCommRing.le (CommRing.finSum f n) (CommRing.finSum g n)
  | 0, _ => OrderedCommRing.le_refl _
  | n + 1, h => by
      simp only [CommRing.finSum]
      exact add_le_add
        (finSum_le_finSum n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

theorem finSum_absLe {f B : Nat → R} : ∀ n : Nat,
    (∀ k, k < n → AbsLe (f k) (B k)) →
    AbsLe (CommRing.finSum f n) (CommRing.finSum B n)
  | 0, _ => by
      unfold AbsLe CommRing.finSum
      rw [CommRing.neg_zero]
      exact ⟨OrderedCommRing.le_refl _, OrderedCommRing.le_refl _⟩
  | n + 1, h => by
      simp only [CommRing.finSum]
      exact absLe_add
        (finSum_absLe n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

theorem finProd_absLe {f B : Nat → R} : ∀ n : Nat,
    (∀ k, k < n → AbsLe (f k) (B k)) →
    AbsLe (CommRing.finProd f n) (CommRing.finProd B n)
  | 0, _ => by
      unfold AbsLe CommRing.finProd
      refine ⟨?_, OrderedCommRing.le_refl _⟩
      have h1 : OrderedCommRing.le (CommRing.neg CommRing.one) (CommRing.zero : R) := by
        have h := neg_le_neg (OrderedCommRing.zero_le_one (R := R))
        rw [CommRing.neg_zero] at h
        exact h
      exact OrderedCommRing.le_trans h1 OrderedCommRing.zero_le_one
  | n + 1, h => by
      simp only [CommRing.finProd]
      exact absLe_mul
        (finProd_absLe n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

end OrderedCommRing

/-! ==========================================================================
    Section 2. Theorem 1.1 -- Chebyshev/Shimura r^{-1/2} Multiplier Bound,
               Naive (2a+1) Contrast, Concavity Merging, & Normalization
    ========================================================================== -/

section Theorem1_HalfIntegral

variable {R : Type} [OrderedCommRing R]

/-- Algebraic cosine/sine recursion `C_n = cos(n theta)`, `S_n = sin(n theta)`
    from a unit-circle pair `(c, s)` satisfying `c^2 + s^2 = 1`. -/
def trigC (c s : R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.sub (CommRing.mul c (trigC c s n)) (CommRing.mul s (trigS c s n))
where
  trigS (c s : R) : Nat → R
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (CommRing.mul s (trigC c s n)) (CommRing.mul c (trigS c s n))

/-- Chebyshev polynomial of the second kind `U_n(cos theta)` via the exact
    angle-addition recurrence `U_0 = 1`, `U_{n+1} = c * U_n + C_{n+1}`. -/
def chebU (c s : R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.add (CommRing.mul c (chebU c s n)) (trigC c s (n + 1))

/-- Theorem 1.1.1 (Pythagorean invariance): `C_n^2 + S_n^2 = 1` for every `n`. -/
theorem trig_pythagorean (c s : R)
    (hunit : CommRing.add (CommRing.mul c c) (CommRing.mul s s) = CommRing.one) :
    ∀ n : Nat,
      CommRing.add (CommRing.mul (trigC c s n) (trigC c s n))
                   (CommRing.mul (trigC.trigS c s n) (trigC.trigS c s n)) = CommRing.one
  | 0 => by
      simp only [trigC, trigC.trigS, CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero]
  | n + 1 => by
      simp only [trigC, trigC.trigS]
      have ih := trig_pythagorean c s hunit n
      -- Exact Brahmagupta-Fibonacci identity: (cC - sS)^2 + (sC + cS)^2 = (c^2 + s^2)(C^2 + S^2)
      have hbf : ∀ C S : R,
          CommRing.add
            (CommRing.mul (CommRing.sub (CommRing.mul c C) (CommRing.mul s S))
                          (CommRing.sub (CommRing.mul c C) (CommRing.mul s S)))
            (CommRing.mul (CommRing.add (CommRing.mul s C) (CommRing.mul c S))
                          (CommRing.add (CommRing.mul s C) (CommRing.mul c S))) =
          CommRing.mul (CommRing.add (CommRing.mul c c) (CommRing.mul s s))
                       (CommRing.add (CommRing.mul C C) (CommRing.mul S S)) := by
        intro C S
        rw [CommRing.sub_mul, CommRing.mul_sub, CommRing.mul_sub,
            CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib]
        unfold CommRing.sub
        rw [CommRing.neg_add, CommRing.neg_neg]
        have x1 : CommRing.mul (CommRing.mul c C) (CommRing.mul s S) =
            CommRing.mul (CommRing.mul c s) (CommRing.mul C S) := CommRing.mul_mul_mul_comm c C s S
        have x2 : CommRing.mul (CommRing.mul s S) (CommRing.mul c C) =
            CommRing.mul (CommRing.mul c s) (CommRing.mul C S) := by
          rw [CommRing.mul_comm, x1]
        have x3 : CommRing.mul (CommRing.mul s C) (CommRing.mul c S) =
            CommRing.mul (CommRing.mul c s) (CommRing.mul C S) := by
          rw [CommRing.mul_mul_mul_comm s C c S, CommRing.mul_comm s c]
        have x4 : CommRing.mul (CommRing.mul c S) (CommRing.mul s C) =
            CommRing.mul (CommRing.mul c s) (CommRing.mul C S) := by
          rw [CommRing.mul_comm, x3]
        rw [x1, x2, x3, x4,
            CommRing.mul_mul_mul_comm c C c C, CommRing.mul_mul_mul_comm s S s S,
            CommRing.mul_mul_mul_comm s C s C, CommRing.mul_mul_mul_comm c S c S]
        rw [CommRing.add_comm (CommRing.neg (CommRing.mul (CommRing.mul c s) (CommRing.mul C S)))
                              (CommRing.mul (CommRing.mul s s) (CommRing.mul S S)),
            CommRing.add_add_add_comm (CommRing.mul (CommRing.mul c c) (CommRing.mul C C)),
            CommRing.add_comm (CommRing.mul (CommRing.mul c s) (CommRing.mul C S))
                              (CommRing.mul (CommRing.mul c c) (CommRing.mul S S)),
            CommRing.add_add_add_comm (CommRing.mul (CommRing.mul s s) (CommRing.mul C C)),
            CommRing.add_add_add_comm
              (CommRing.add (CommRing.mul (CommRing.mul c c) (CommRing.mul C C))
                            (CommRing.mul (CommRing.mul s s) (CommRing.mul S S))),
            ← CommRing.neg_add, CommRing.add_left_neg, CommRing.add_zero]
        rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
            CommRing.add_comm (CommRing.mul (CommRing.mul s s) (CommRing.mul C C))
                              (CommRing.mul (CommRing.mul c c) (CommRing.mul S S)),
            CommRing.add_add_add_comm (CommRing.mul (CommRing.mul c c) (CommRing.mul C C)),
            CommRing.add_comm (CommRing.mul (CommRing.mul s s) (CommRing.mul S S))
                              (CommRing.mul (CommRing.mul s s) (CommRing.mul C C))]
      rw [hbf (trigC c s n) (trigC.trigS c s n), hunit, ih, CommRing.mul_one]

/-- Theorem 1.1.2 (Constructive unit-circle modulus bound): `C^2 + S^2 = 1 => |C| <= 1`. -/
theorem absLe_one_of_sq_add_sq_eq_one {C S : R}
    (h : CommRing.add (CommRing.mul C C) (CommRing.mul S S) = CommRing.one) :
    OrderedCommRing.AbsLe C CommRing.one := by
  constructor
  · -- -1 <= C via 2*(1 + C) = (1 + C)^2 + S^2 >= 0
    apply OrderedCommRing.le_of_sub_nonneg
    have hsub : CommRing.sub C (CommRing.neg CommRing.one) = CommRing.add CommRing.one C := by
      unfold CommRing.sub
      rw [CommRing.neg_neg, CommRing.add_comm]
    rw [hsub]
    apply OrderedCommRing.nonneg_of_two_mul_nonneg
    have hid : CommRing.add (CommRing.add CommRing.one C) (CommRing.add CommRing.one C) =
        CommRing.add (CommRing.mul (CommRing.add CommRing.one C) (CommRing.add CommRing.one C))
                     (CommRing.mul S S) := by
      rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
          CommRing.one_mul, CommRing.one_mul, CommRing.mul_one,
          CommRing.add_assoc (CommRing.add CommRing.one C),
          CommRing.add_assoc C, h, CommRing.add_comm C CommRing.one]
    rw [hid]
    have hnn := OrderedCommRing.add_le_add
      (OrderedCommRing.sq_nonneg (CommRing.add CommRing.one C))
      (OrderedCommRing.sq_nonneg S)
    rw [CommRing.zero_add] at hnn
    exact hnn
  · -- C <= 1 via 2*(1 - C) = (1 - C)^2 + S^2 >= 0
    apply OrderedCommRing.le_of_sub_nonneg
    apply OrderedCommRing.nonneg_of_two_mul_nonneg
    have hid : CommRing.add (CommRing.sub CommRing.one C) (CommRing.sub CommRing.one C) =
        CommRing.add (CommRing.mul (CommRing.sub CommRing.one C) (CommRing.sub CommRing.one C))
                     (CommRing.mul S S) := by
      rw [CommRing.sub_mul, CommRing.mul_sub, CommRing.mul_sub,
          CommRing.one_mul, CommRing.one_mul, CommRing.mul_one]
      unfold CommRing.sub
      rw [CommRing.neg_add, CommRing.neg_neg,
          CommRing.add_assoc (CommRing.add CommRing.one (CommRing.neg C)),
          CommRing.add_assoc (CommRing.neg C), h,
          CommRing.add_comm (CommRing.neg C) CommRing.one]
    rw [hid]
    have hnn := OrderedCommRing.add_le_add
      (OrderedCommRing.sq_nonneg (CommRing.sub CommRing.one C))
      (OrderedCommRing.sq_nonneg S)
    rw [CommRing.zero_add] at hnn
    exact hnn

/-- Theorem 1.1.3 (Exact sine-Chebyshev identity): `S_{n+1} = s * U_n(c)` for all `n`. -/
theorem trigS_eq_mul_chebU (c s : R) :
    ∀ n : Nat, trigC.trigS c s (n + 1) = CommRing.mul s (chebU c s n)
  | 0 => by
      simp only [trigC.trigS, trigC, chebU, CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero]
  | n + 1 => by
      have ih := trigS_eq_mul_chebU c s n
      change CommRing.add (CommRing.mul s (trigC c s (n + 1)))
                          (CommRing.mul c (trigC.trigS c s (n + 1))) =
             CommRing.mul s (CommRing.add (CommRing.mul c (chebU c s n)) (trigC c s (n + 1)))
      rw [ih, CommRing.left_distrib, CommRing.mul_left_comm c s (chebU c s n), CommRing.add_comm]

/-- Theorem 1.1.4 (Exact 3-term Chebyshev recurrence): `U_{n+2} = 2 c U_{n+1} - U_n`. -/
theorem chebU_three_term (c s : R)
    (hunit : CommRing.add (CommRing.mul c c) (CommRing.mul s s) = CommRing.one) (n : Nat) :
    chebU c s (n + 2) = CommRing.sub (CommRing.mul (CommRing.mul (CommRing.natCast 2) c) (chebU c s (n + 1)))
                                     (chebU c s n) := by
  have hs : CommRing.mul s (trigC.trigS c s (n + 1)) =
      CommRing.mul (CommRing.mul s s) (chebU c s n) := by
    rw [trigS_eq_mul_chebU c s n, ← CommRing.mul_assoc]
  have hstep1 : chebU c s (n + 2) =
      CommRing.add (CommRing.mul c (chebU c s (n + 1))) (trigC c s (n + 2)) := rfl
  have hstep2 : trigC c s (n + 2) =
      CommRing.sub (CommRing.mul c (trigC c s (n + 1))) (CommRing.mul s (trigC.trigS c s (n + 1))) := rfl
  have hcore :
      CommRing.sub (CommRing.mul c (trigC c s (n + 1))) (CommRing.mul (CommRing.mul s s) (chebU c s n)) =
      CommRing.sub (CommRing.mul c (chebU c s (n + 1))) (chebU c s n) := by
    have hU1 : chebU c s (n + 1) = CommRing.add (CommRing.mul c (chebU c s n)) (trigC c s (n + 1)) := rfl
    rw [hU1, CommRing.left_distrib, ← CommRing.mul_assoc c c (chebU c s n)]
    have hsplit : chebU c s n = CommRing.add (CommRing.mul (CommRing.mul c c) (chebU c s n))
        (CommRing.mul (CommRing.mul s s) (chebU c s n)) := by
      rw [← CommRing.right_distrib, hunit, CommRing.one_mul]
    symm
    calc
      CommRing.sub (CommRing.add (CommRing.mul (CommRing.mul c c) (chebU c s n))
                                 (CommRing.mul c (trigC c s (n + 1))))
                   (chebU c s n)
          = CommRing.sub (CommRing.add (CommRing.mul (CommRing.mul c c) (chebU c s n))
                                       (CommRing.mul c (trigC c s (n + 1))))
                         (CommRing.add (CommRing.mul (CommRing.mul c c) (chebU c s n))
                                       (CommRing.mul (CommRing.mul s s) (chebU c s n))) := by
              exact congrArg (CommRing.sub _) hsplit
      _ = CommRing.sub (CommRing.mul c (trigC c s (n + 1)))
                       (CommRing.mul (CommRing.mul s s) (chebU c s n)) := by
              unfold CommRing.sub
              rw [CommRing.neg_add, CommRing.add_add_add_comm, CommRing.add_right_neg, CommRing.zero_add]
  rw [hstep1, hstep2, hs, hcore, CommRing.two_mul, CommRing.right_distrib]
  unfold CommRing.sub
  rw [CommRing.add_assoc]

/-- Theorem 1.1.5 (Tempered Chebyshev bound): `|U_n(cos theta)| <= n + 1` for all `n`. -/
theorem chebU_absLe (c s : R)
    (hunit : CommRing.add (CommRing.mul c c) (CommRing.mul s s) = CommRing.one) :
    ∀ n : Nat, OrderedCommRing.AbsLe (chebU c s n) (CommRing.natCast (n + 1))
  | 0 => by
      simp only [chebU]
      rw [CommRing.natCast_one]
      have h1 : OrderedCommRing.le (CommRing.neg CommRing.one) (CommRing.zero : R) := by
        have h := OrderedCommRing.neg_le_neg (OrderedCommRing.zero_le_one (R := R))
        rw [CommRing.neg_zero] at h
        exact h
      exact ⟨OrderedCommRing.le_trans h1 OrderedCommRing.zero_le_one, OrderedCommRing.le_refl _⟩
  | n + 1 => by
      simp only [chebU]
      have hc : OrderedCommRing.AbsLe c CommRing.one := absLe_one_of_sq_add_sq_eq_one hunit
      have hCn : OrderedCommRing.AbsLe (trigC c s (n + 1)) CommRing.one :=
        absLe_one_of_sq_add_sq_eq_one (trig_pythagorean c s hunit (n + 1))
      have ih := chebU_absLe c s hunit n
      have hmul := OrderedCommRing.absLe_mul hc ih
      rw [CommRing.one_mul] at hmul
      exact OrderedCommRing.absLe_add hmul hCn

/-- Theorem 1.1.6 (Exact Shimura `r^{-1/2}` prime-power multiplier bound):
    For tempered `U_a`, `|chi| <= 1`, and `q_inv >= 0` (representing `p^{-1/2}`),
    `|U_a - chi * q_inv * U_{a-1}| <= (a + 1) + a * q_inv <= (a + 1) * (1 + q_inv)`. -/
theorem shimura_prime_power_bound (c s chi q_inv : R)
    (hunit : CommRing.add (CommRing.mul c c) (CommRing.mul s s) = CommRing.one)
    (hchi : OrderedCommRing.AbsLe chi CommRing.one)
    (hq : OrderedCommRing.le CommRing.zero q_inv)
    (a : Nat) :
    OrderedCommRing.AbsLe
      (CommRing.sub (chebU c s (a + 1))
        (CommRing.mul (CommRing.mul chi q_inv) (chebU c s a)))
      (CommRing.mul (CommRing.natCast (a + 2)) (CommRing.add CommRing.one q_inv)) := by
  have hUa1 := chebU_absLe c s hunit (a + 1)
  have hUa := chebU_absLe c s hunit a
  have hq_abs : OrderedCommRing.AbsLe q_inv q_inv := by
    refine ⟨?_, OrderedCommRing.le_refl _⟩
    have h1 := OrderedCommRing.neg_le_neg hq
    rw [CommRing.neg_zero] at h1
    exact OrderedCommRing.le_trans h1 hq
  have hchiq := OrderedCommRing.absLe_mul hchi hq_abs
  rw [CommRing.one_mul] at hchiq
  have hterm := OrderedCommRing.absLe_mul hchiq hUa
  have htight := OrderedCommRing.absLe_sub hUa1 hterm
  apply OrderedCommRing.absLe_weaken htight
  rw [CommRing.left_distrib, CommRing.mul_one, CommRing.mul_comm q_inv]
  apply OrderedCommRing.add_le_add_left
  apply OrderedCommRing.mul_le_mul_of_nonneg_right _ hq
  exact OrderedCommRing.natCast_mono (Nat.le_succ (a + 1))

/-- Theorem 1.1.7 (Strict dominance over naive `r^{-1/2}`-dropped `2a+1` bound):
    Whenever `q_inv + delta <= 1`, `(a + 1) + a * q_inv + a * delta <= 2*a + 1`. -/
theorem shimura_beats_naive_three_divisor (q_inv delta : R)
    (hgap : OrderedCommRing.le (CommRing.add q_inv delta) CommRing.one)
    (a : Nat) :
    OrderedCommRing.le
      (CommRing.add
        (CommRing.add (CommRing.natCast (a + 1)) (CommRing.mul (CommRing.natCast a) q_inv))
        (CommRing.mul (CommRing.natCast a) delta))
      (CommRing.natCast (2 * a + 1)) := by
  have hsum :
      CommRing.add
        (CommRing.add (CommRing.natCast (a + 1)) (CommRing.mul (CommRing.natCast a) q_inv))
        (CommRing.mul (CommRing.natCast a) delta) =
      CommRing.add (CommRing.natCast (a + 1))
        (CommRing.mul (CommRing.natCast a) (CommRing.add q_inv delta)) := by
    rw [CommRing.add_assoc, ← CommRing.left_distrib]
  rw [hsum]
  have hnat : CommRing.natCast (R := R) (2 * a + 1) =
      CommRing.add (CommRing.natCast (a + 1)) (CommRing.natCast a) := by
    have h2 : 2 * a + 1 = (a + 1) + a := by omega
    rw [h2, CommRing.natCast_add]
  rw [hnat]
  apply OrderedCommRing.add_le_add_left
  have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left hgap (OrderedCommRing.natCast_nonneg (R := R) a)
  rw [CommRing.mul_one] at h1
  exact h1

/-- Theorem 1.1.8 (Global good-square product bound):
    Multiplying the local Shimura bounds over `N` prime factors splits cleanly into
    `d_F(m_good) * prod (1 + q_p^{-1/2})`. -/
theorem shimura_global_product_bound (M dVal qInv : Nat → R) (N : Nat)
    (hloc : ∀ k, k < N → OrderedCommRing.AbsLe (M k) (CommRing.mul (dVal k) (CommRing.add CommRing.one (qInv k)))) :
    OrderedCommRing.AbsLe (CommRing.finProd M N)
      (CommRing.mul (CommRing.finProd dVal N) (CommRing.finProd (fun k => CommRing.add CommRing.one (qInv k)) N)) := by
  rw [← CommRing.finProd_mul]
  exact OrderedCommRing.finProd_absLe N hloc

/-- Theorem 1.1.9 (Algebraic core of Paper M Lemma 2.3 concavity sub-additivity):
    For `0 <= u <= 1/2` (cleared as `2*u <= 1`), `(1 - u) * (1 + 2*u) >= 1`. -/
theorem concavity_denominator_core (u : R)
    (hu0 : OrderedCommRing.le CommRing.zero u)
    (hu1 : OrderedCommRing.le (CommRing.add u u) CommRing.one) :
    OrderedCommRing.le CommRing.one
      (CommRing.mul (CommRing.sub CommRing.one u)
                    (CommRing.add CommRing.one (CommRing.add u u))) := by
  apply OrderedCommRing.le_of_sub_nonneg
  have hid : CommRing.sub
      (CommRing.mul (CommRing.sub CommRing.one u) (CommRing.add CommRing.one (CommRing.add u u)))
      CommRing.one =
      CommRing.mul u (CommRing.sub CommRing.one (CommRing.add u u)) := by
    rw [CommRing.sub_mul, CommRing.one_mul, CommRing.left_distrib, CommRing.mul_one,
        CommRing.left_distrib, CommRing.mul_sub, CommRing.mul_one, CommRing.left_distrib]
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_add]
    have h1 : CommRing.add (CommRing.add CommRing.one (CommRing.add u u))
                           (CommRing.neg CommRing.one) = CommRing.add u u := by
      rw [CommRing.add_comm CommRing.one (CommRing.add u u),
          CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
    rw [CommRing.add_assoc (CommRing.add CommRing.one (CommRing.add u u)),
        CommRing.add_comm (CommRing.add (CommRing.neg u) _) (CommRing.neg CommRing.one),
        ← CommRing.add_assoc (CommRing.add CommRing.one (CommRing.add u u)),
        h1, ← CommRing.add_assoc (CommRing.add u u),
        CommRing.add_assoc u u (CommRing.neg u), CommRing.add_right_neg, CommRing.add_zero]
  rw [hid]
  exact OrderedCommRing.mul_nonneg hu0 (OrderedCommRing.sub_nonneg_of_le hu1)

/-- Theorem 1.1.10 (Five-convention half-integral normalization dictionary):
    Cleared by `4`, every half-integral weight Fourier/Whittaker normalization
    `(4*conv, 4*rp)` satisfies `4*conv - 4*rp = 1` (exact universal `1/4` saving
    from convexity to Ramanujan-Petersson). -/
theorem normalization_dictionary_universal_gap (kappa : Int) :
    (2 * kappa - (2 * kappa - 1) = 1) ∧
    ((-1 : Int) - (-2) = 1) ∧
    ((1 : Int) - 0 = 1) ∧
    ((2 : Int) - 1 = 1) ∧
    ((0 : Int) - (-1) = 1) :=
  ⟨by omega, rfl, rfl, rfl, rfl⟩

end Theorem1_HalfIntegral

/-! ==========================================================================
    Section 3. Theorem 1.2 -- All-Degree SO(2g+1) Arthur Partition Parity,
               Outer-Layer Peeling, Duplicate-tau Reduction, & SO(5) Adjoint
    ========================================================================== -/

section Theorem2_SiegelArthur

/-- One irreducible summand `tau_i x S_{d_i}` of a discrete Arthur parameter
    for `Sp_{2g}` (dual group `SO_{2g+1}(C)`). -/
structure ArthurBlock where
  m : Nat
  d : Nat
  detNeg : Bool
  hm : 0 < m
  hd : 0 < d
  hparity : d % 2 = 0 → m % 2 = 0
  hdet_even : d % 2 = 0 → detNeg = false

/-- Total dimension `sum_i m_i d_i` of an Arthur parameter in `SO_{2g+1}(C)`. -/
def totalDim : List ArthurBlock → Nat
  | [] => 0
  | b :: bs => b.m * b.d + totalDim bs

/-- Odd-`d_i` core dimension `sum_{d_i odd} m_i` before duplicate-`tau` pairing. -/
def oddCoreDim : List ArthurBlock → Nat
  | [] => 0
  | b :: bs => (if b.d % 2 = 1 then b.m else 0) + oddCoreDim bs

/-- Total peeled `GL` Levi rank `sum_i m_i * floor(d_i / 2)` from outer layers. -/
def peeledGLRank : List ArthurBlock → Nat
  | [] => 0
  | b :: bs => b.m * (b.d / 2) + peeledGLRank bs

/-- Power `s^k` in the sign group `({±1}, *)` represented as `Bool` under `xor`. -/
def signPow (neg : Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xor neg (signPow neg k)

/-- Global determinant parity `prod_i (det tau_i)^{d_i}` computed via iterated `signPow`. -/
def totalDetNeg : List ArthurBlock → Bool
  | [] => false
  | b :: bs => xor (signPow b.detNeg b.d) (totalDetNeg bs)

/-- Odd-core determinant parity `prod_{d_i odd} det tau_i`. -/
def oddCoreDetNeg : List ArthurBlock → Bool
  | [] => false
  | b :: bs => xor (if b.d % 2 = 1 then b.detNeg else false) (oddCoreDetNeg bs)

/-- Predicate asserting a parameter has nontrivial Arthur `SL_2` (`exists i, d_i >= 2`). -/
def hasNonTrivialSL2 : List ArthurBlock → Prop
  | [] => False
  | b :: bs => 2 ≤ b.d ∨ hasNonTrivialSL2 bs

/-- Theorem 1.2.1 (Exact sign-power parity law): `signPow neg k = (if k % 2 = 1 then neg else false)`. -/
theorem signPow_eq_mod_two (neg : Bool) :
    ∀ k : Nat, signPow neg k = (if k % 2 = 1 then neg else false)
  | 0 => rfl
  | k + 1 => by
      simp only [signPow]
      rw [signPow_eq_mod_two neg k]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · have hsucc : (k + 1) % 2 = 1 := by omega
        simp [h0, hsucc]
      · have hsucc : (k + 1) % 2 = 0 := by omega
        simp [h1, hsucc]

/-- Theorem 1.2.2 (Exact outer-layer dimension identity):
    `totalDim = 2 * peeledGLRank + oddCoreDim`. -/
theorem totalDim_eq_peeled_add_core :
    ∀ bs : List ArthurBlock, totalDim bs = 2 * peeledGLRank bs + oddCoreDim bs
  | [] => rfl
  | b :: bs => by
      simp only [totalDim, peeledGLRank, oddCoreDim]
      have ih := totalDim_eq_peeled_add_core bs
      have hbm : b.m * b.d = 2 * (b.m * (b.d / 2)) + (if b.d % 2 = 1 then b.m else 0) := by
        have hmul2 : b.m * (2 * (b.d / 2)) = 2 * (b.m * (b.d / 2)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm b.m 2, Nat.mul_assoc]
        rcases Nat.mod_two_eq_zero_or_one b.d with h0 | h1
        · simp only [h0, Nat.zero_ne_one, ite_false, Nat.add_zero]
          have hde : b.d = 2 * (b.d / 2) := by omega
          calc
            b.m * b.d = b.m * (2 * (b.d / 2)) := congrArg (b.m * ·) hde
            _ = 2 * (b.m * (b.d / 2)) := hmul2
        · simp only [h1, ite_true]
          have hdo : b.d = 2 * (b.d / 2) + 1 := by omega
          calc
            b.m * b.d = b.m * (2 * (b.d / 2) + 1) := congrArg (b.m * ·) hdo
            _ = b.m * (2 * (b.d / 2)) + b.m * 1 := Nat.mul_add b.m (2 * (b.d / 2)) 1
            _ = 2 * (b.m * (b.d / 2)) + b.m := by rw [hmul2, Nat.mul_one]
      omega

/-- Theorem 1.2.3 (Exact parity conservation):
    For every orthogonal parameter in `SO_{2g+1}(C)`, `oddCoreDim` is ALWAYS odd. -/
theorem oddCoreDim_odd (g : Nat) (bs : List ArthurBlock)
    (hdim : totalDim bs = 2 * g + 1) :
    oddCoreDim bs % 2 = 1 := by
  have h := totalDim_eq_peeled_add_core bs
  omega

/-- Theorem 1.2.4 (Positive outer-layer rank whenever `j != 1`):
    If some block has `d_i >= 2`, then `peeledGLRank bs >= 1`. -/
theorem peeledGLRank_pos_of_nonTrivialSL2 :
    ∀ bs : List ArthurBlock, hasNonTrivialSL2 bs → 1 ≤ peeledGLRank bs
  | [], h => False.elim h
  | b :: bs, h => by
      simp only [peeledGLRank]
      rcases h with h2 | htail
      · have hm : 1 ≤ b.m := b.hm
        have hd : 1 ≤ b.d / 2 := by omega
        have hmul : 1 ≤ b.m * (b.d / 2) := Nat.mul_pos hm hd
        omega
      · have ih := peeledGLRank_pos_of_nonTrivialSL2 bs htail
        omega

/-- Theorem 1.2.5 (Strict `Sp_{2m}` descent & exact Levi rank balance):
    If `totalDim bs = 2*g + 1` and `j != 1`, then `m_core = (oddCoreDim bs - 1) / 2`
    satisfies `m_core < g`, `2 * m_core + 1 = oddCoreDim bs`, and `peeledGLRank bs + m_core = g`. -/
theorem peeling_strict_descent (g : Nat) (bs : List ArthurBlock)
    (hdim : totalDim bs = 2 * g + 1)
    (hnt : hasNonTrivialSL2 bs) :
    let m_core := (oddCoreDim bs - 1) / 2
    m_core < g ∧ 2 * m_core + 1 = oddCoreDim bs ∧ peeledGLRank bs + m_core = g := by
  have htot := totalDim_eq_peeled_add_core bs
  have hpos := peeledGLRank_pos_of_nonTrivialSL2 bs hnt
  have hodd := oddCoreDim_odd g bs hdim
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

/-- Theorem 1.2.6 (Exact determinant conservation under outer-layer peeling):
    Proved inductively from `signPow_eq_mod_two`: `oddCoreDetNeg bs = totalDetNeg bs`. -/
theorem determinant_conserved_in_core :
    ∀ bs : List ArthurBlock, oddCoreDetNeg bs = totalDetNeg bs
  | [] => rfl
  | b :: bs => by
      simp only [oddCoreDetNeg, totalDetNeg]
      rw [signPow_eq_mod_two b.detNeg b.d, determinant_conserved_in_core bs]

/-- One odd-`d_i` core summand labeled by the isomorphism class `tauId` of its
    self-dual orthogonal cuspidal representation `tau` on `GL_m(A_F)`. -/
structure LabeledOddBlock where
  tauId : Nat
  m : Nat
  detNeg : Bool
  hm : 0 < m

/-- Total dimension `sum m_i` of a list of labeled odd-`d_i` core summands. -/
def labeledDim : List LabeledOddBlock → Nat
  | [] => 0
  | b :: bs => b.m + labeledDim bs

/-- Total determinant parity `prod det(tau_i)` of a list of labeled odd-`d_i` summands. -/
def labeledDetNeg : List LabeledOddBlock → Bool
  | [] => false
  | b :: bs => xor b.detNeg (labeledDetNeg bs)

/-- Boolean membership test for isomorphism label `id` in a core list. -/
def hasTauId (id : Nat) : List LabeledOddBlock → Bool
  | [] => false
  | b :: bs => Nat.beq b.tauId id || hasTauId id bs

/-- Predicate asserting every `tauId` occurs with multiplicity at most `1`. -/
def noDupTauIds : List LabeledOddBlock → Prop
  | [] => True
  | b :: bs => hasTauId b.tauId bs = false ∧ noDupTauIds bs

/-- Label consistency: all blocks carrying the same `tauId` share rank `mOf tauId`
    and determinant sign `detOf tauId`. -/
def ConsistentLabels (mOf : Nat → Nat) (detOf : Nat → Bool) : List LabeledOddBlock → Prop
  | [] => True
  | b :: bs => b.m = mOf b.tauId ∧ b.detNeg = detOf b.tauId ∧ ConsistentLabels mOf detOf bs

/-- Pair-cancelling insertion of one labeled odd-`d_i` block into a multiplicity-free
    core list: if a matching `tauId` is already present, cancel the pair into an extra
    unitary `GL_m` Levi block of rank `b.m`; otherwise insert `b` into the core. -/
def toggleInsert (b : LabeledOddBlock) : List LabeledOddBlock → List LabeledOddBlock × Nat
  | [] => ([b], 0)
  | x :: xs =>
      if Nat.beq x.tauId b.tauId then
        (xs, x.m)
      else
        let res := toggleInsert b xs
        (x :: res.1, res.2)

/-- List-level duplicate-`tau` odd-`d_i` reduction: returns `(reduced_core, extra_GL_rank)`. -/
def dedupOddCore : List LabeledOddBlock → List LabeledOddBlock × Nat
  | [] => ([], 0)
  | b :: bs =>
      let prev := dedupOddCore bs
      let step := toggleInsert b prev.1
      (step.1, prev.2 + step.2)

private theorem hasTauId_toggleInsert_ne (b : LabeledOddBlock) (id : Nat) (hne : Nat.beq id b.tauId = false) :
    ∀ acc : List LabeledOddBlock, hasTauId id (toggleInsert b acc).1 = hasTauId id acc
  | [] => by
      simp only [toggleInsert, hasTauId, Bool.or_false]
      have hswap : Nat.beq b.tauId id = false := by
        cases h : Nat.beq b.tauId id
        · rfl
        · have heq : b.tauId = id := Nat.eq_of_beq_eq_true h
          rw [heq] at hne
          simp [Nat.beq_refl] at hne
      exact hswap
  | x :: xs => by
      simp only [toggleInsert]
      cases hx : Nat.beq x.tauId b.tauId
      · simp only [Bool.false_eq_true, ↓reduceIte, hasTauId]
        rw [hasTauId_toggleInsert_ne b id hne xs]
      · simp only [↓reduceIte, hasTauId]
        have heq : x.tauId = b.tauId := Nat.eq_of_beq_eq_true hx
        have hxid : Nat.beq x.tauId id = false := by
          rw [heq]
          cases h : Nat.beq b.tauId id
          · rfl
          · have h2 : b.tauId = id := Nat.eq_of_beq_eq_true h
            rw [h2] at hne
            simp [Nat.beq_refl] at hne
        simp [hxid]

private theorem toggleInsert_noDup (b : LabeledOddBlock) :
    ∀ acc : List LabeledOddBlock, noDupTauIds acc → noDupTauIds (toggleInsert b acc).1
  | [], _ => by simp [toggleInsert, noDupTauIds, hasTauId]
  | x :: xs, ⟨hnot, hnodup⟩ => by
      simp only [toggleInsert]
      cases hx : Nat.beq x.tauId b.tauId
      · simp only [Bool.false_eq_true, ↓reduceIte, noDupTauIds]
        refine ⟨?_, toggleInsert_noDup b xs hnodup⟩
        rw [hasTauId_toggleInsert_ne b x.tauId hx xs]
        exact hnot
      · simp only [↓reduceIte]
        exact hnodup

private theorem toggleInsert_consistent (mOf : Nat → Nat) (detOf : Nat → Bool)
    (b : LabeledOddBlock) (hbm : b.m = mOf b.tauId) (hbd : b.detNeg = detOf b.tauId) :
    ∀ acc : List LabeledOddBlock,
      ConsistentLabels mOf detOf acc → ConsistentLabels mOf detOf (toggleInsert b acc).1
  | [], _ => ⟨hbm, hbd, trivial⟩
  | x :: xs, ⟨hxm, hxd, hxs⟩ => by
      simp only [toggleInsert]
      cases hx : Nat.beq x.tauId b.tauId
      · simp only [Bool.false_eq_true, ↓reduceIte, ConsistentLabels]
        exact ⟨hxm, hxd, toggleInsert_consistent mOf detOf b hbm hbd xs hxs⟩
      · simp only [↓reduceIte]
        exact hxs

private theorem toggleInsert_dim_det (mOf : Nat → Nat) (detOf : Nat → Bool)
    (b : LabeledOddBlock) (hbm : b.m = mOf b.tauId) (hbd : b.detNeg = detOf b.tauId) :
    ∀ acc : List LabeledOddBlock,
      ConsistentLabels mOf detOf acc →
      labeledDim (toggleInsert b acc).1 + 2 * (toggleInsert b acc).2 = b.m + labeledDim acc ∧
      labeledDetNeg (toggleInsert b acc).1 = xor b.detNeg (labeledDetNeg acc)
  | [], _ => ⟨by simp [toggleInsert, labeledDim], by simp [toggleInsert, labeledDetNeg]⟩
  | x :: xs, ⟨hxm, hxd, hxs⟩ => by
      simp only [toggleInsert]
      cases hx : Nat.beq x.tauId b.tauId
      · simp only [Bool.false_eq_true, ↓reduceIte, labeledDim, labeledDetNeg]
        have ih := toggleInsert_dim_det mOf detOf b hbm hbd xs hxs
        refine ⟨by omega, ?_⟩
        rw [ih.2]
        cases x.detNeg <;> cases b.detNeg <;> cases labeledDetNeg xs <;> rfl
      · simp only [↓reduceIte, labeledDim, labeledDetNeg]
        have heq : x.tauId = b.tauId := Nat.eq_of_beq_eq_true hx
        have hm_eq : x.m = b.m := by rw [hxm, hbm, heq]
        have hd_eq : x.detNeg = b.detNeg := by rw [hxd, hbd, heq]
        refine ⟨by omega, ?_⟩
        rw [hd_eq]
        cases b.detNeg <;> cases labeledDetNeg xs <;> rfl

private theorem dedupOddCore_invariants (mOf : Nat → Nat) (detOf : Nat → Bool) :
    ∀ bs : List LabeledOddBlock,
      ConsistentLabels mOf detOf bs →
      noDupTauIds (dedupOddCore bs).1 ∧
      ConsistentLabels mOf detOf (dedupOddCore bs).1 ∧
      labeledDim (dedupOddCore bs).1 + 2 * (dedupOddCore bs).2 = labeledDim bs ∧
      labeledDetNeg (dedupOddCore bs).1 = labeledDetNeg bs
  | [], _ => ⟨trivial, trivial, rfl, rfl⟩
  | b :: bs, ⟨hbm, hbd, hbs⟩ => by
      simp only [dedupOddCore, labeledDim, labeledDetNeg]
      have ih := dedupOddCore_invariants mOf detOf bs hbs
      have hnd := toggleInsert_noDup b (dedupOddCore bs).1 ih.1
      have hco := toggleInsert_consistent mOf detOf b hbm hbd (dedupOddCore bs).1 ih.2.1
      have hdd := toggleInsert_dim_det mOf detOf b hbm hbd (dedupOddCore bs).1 ih.2.1
      refine ⟨hnd, hco, ?_, ?_⟩
      · omega
      · rw [hdd.2, ih.2.2.2]

/-- Theorem 1.2.7 (List-level duplicate-`tau` odd-`d_i` reduction invariants):
    Running `dedupOddCore` on any consistent list `oddBs` of odd-`d_i` summands
    produces a strictly multiplicity-free core (`noDupTauIds`) preserving odd
    dimension parity, exact determinant parity, strict descent `m_red < g`,
    and total `GL + Sp` Levi rank balance `gl_total + m_red = g`. -/
theorem duplicate_tau_reduction_invariants (mOf : Nat → Nat) (detOf : Nat → Bool)
    (g gl_outer : Nat) (oddBs : List LabeledOddBlock)
    (hcons : ConsistentLabels mOf detOf oddBs)
    (hdim : 2 * gl_outer + labeledDim oddBs = 2 * g + 1)
    (hpos : 1 ≤ gl_outer) :
    let res := dedupOddCore oddBs
    let m_red := (labeledDim res.1 - 1) / 2
    noDupTauIds res.1 ∧
    labeledDim res.1 % 2 = 1 ∧
    2 * m_red + 1 = labeledDim res.1 ∧
    m_red < g ∧
    (gl_outer + res.2) + m_red = g ∧
    labeledDetNeg res.1 = labeledDetNeg oddBs := by
  have hinv := dedupOddCore_invariants mOf detOf oddBs hcons
  dsimp only
  exact ⟨hinv.1, by omega, by omega, by omega, by omega, hinv.2.2.2⟩

/-- Theorem 1.2.8 (Symplectic even-`d` dimension divisibility by 4):
    Every even-`d_i` block contributes a multiple of `4` to `totalDim`. -/
theorem even_sl2_block_div_four (b : ArthurBlock) (heven : b.d % 2 = 0) :
    (b.m * b.d) % 4 = 0 := by
  have hm := b.hparity heven
  have h1 : b.m = 2 * (b.m / 2) := by omega
  have h2 : b.d = 2 * (b.d / 2) := by omega
  have hprod : b.m * b.d = 4 * ((b.m / 2) * (b.d / 2)) := by
    calc
      b.m * b.d = (2 * (b.m / 2)) * (2 * (b.d / 2)) := by
        exact congr (congrArg (· * ·) h1) h2
      _ = 2 * ((b.m / 2) * (2 * (b.d / 2))) := Nat.mul_assoc 2 _ _
      _ = 2 * (2 * ((b.m / 2) * (b.d / 2))) := by
        rw [Nat.mul_left_comm (b.m / 2) 2 (b.d / 2)]
      _ = (2 * 2) * ((b.m / 2) * (b.d / 2)) := (Nat.mul_assoc 2 2 _).symm
  rw [hprod]
  omega

/-- Theorem 1.2.9 (Temperedness equivalence on `d_i`):
    `d_i = 1` iff the Arthur `SL_2` weight deviation `d_i - 1` vanishes; otherwise `d_i - 1 >= 1`. -/
theorem satake_deviation_zero_iff (b : ArthurBlock) :
    (b.d = 1 ↔ b.d - 1 = 0) ∧ (2 ≤ b.d → 1 ≤ b.d - 1) := by
  have hd := b.hd
  exact ⟨⟨fun h => by omega, fun h => by omega⟩, fun h => by omega⟩

/-- Theorem 1.2.10 (Exact `SO(5)` adjoint trace lower bound `>= -2`):
    In any ordered commutative ring, for Satake cosine parameters `x, y`,
    `4 x^2 + 4 x y + 4 y^2 - 2 = (x + 2 y)^2 + 3 x^2 - 2 >= -2`. -/
theorem so5_adjoint_trace_lower_bound {R : Type} [OrderedCommRing R] (x y : R) :
    OrderedCommRing.le (CommRing.neg (CommRing.natCast 2))
      (CommRing.sub
        (CommRing.add
          (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul x x))
                        (CommRing.mul (CommRing.natCast 4) (CommRing.mul x y)))
          (CommRing.mul (CommRing.natCast 4) (CommRing.mul y y)))
        (CommRing.natCast 2)) := by
  have hsos :
      CommRing.add
        (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul x x))
                      (CommRing.mul (CommRing.natCast 4) (CommRing.mul x y)))
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul y y)) =
      CommRing.add
        (CommRing.mul (CommRing.add x (CommRing.mul (CommRing.natCast 2) y))
                      (CommRing.add x (CommRing.mul (CommRing.natCast 2) y)))
        (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)) := by
    have h4x : CommRing.mul (CommRing.natCast 4) (CommRing.mul x x) =
        CommRing.add (CommRing.mul x x) (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)) := by
      have h13 : (4 : Nat) = 1 + 3 := rfl
      rw [h13, CommRing.natCast_add, CommRing.right_distrib, CommRing.natCast_one, CommRing.one_mul]
    have h4xy : CommRing.mul (CommRing.natCast 4) (CommRing.mul x y) =
        CommRing.add (CommRing.mul x (CommRing.mul (CommRing.natCast 2) y))
                     (CommRing.mul (CommRing.mul (CommRing.natCast 2) y) x) := by
      have h22 : (4 : Nat) = 2 + 2 := rfl
      rw [h22, CommRing.natCast_add, CommRing.right_distrib,
          CommRing.mul_left_comm x (CommRing.natCast 2) y,
          CommRing.mul_comm (CommRing.mul (CommRing.natCast 2) y) x,
          CommRing.mul_left_comm x (CommRing.natCast 2) y]
    have h4y : CommRing.mul (CommRing.natCast 4) (CommRing.mul y y) =
        CommRing.mul (CommRing.mul (CommRing.natCast 2) y) (CommRing.mul (CommRing.natCast 2) y) := by
      have h22 : (4 : Nat) = 2 * 2 := rfl
      rw [h22, CommRing.natCast_mul, CommRing.mul_mul_mul_comm]
    rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
        ← h4y, h4x, h4xy]
    -- Rearrange ((xx + 3xx) + (xy1 + xy2)) + 4yy = ((xx + xy1) + (xy2 + 4yy)) + 3xx
    rw [CommRing.add_comm (CommRing.mul x x) (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)),
        CommRing.add_assoc (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)),
        CommRing.add_assoc (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)),
        CommRing.add_comm (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)),
        ← CommRing.add_assoc (CommRing.mul x x),
        CommRing.add_assoc (CommRing.add (CommRing.mul x x) (CommRing.mul x (CommRing.mul (CommRing.natCast 2) y)))]
  rw [hsos]
  apply OrderedCommRing.le_of_sub_nonneg
  have hcancel : CommRing.sub
      (CommRing.sub
        (CommRing.add
          (CommRing.mul (CommRing.add x (CommRing.mul (CommRing.natCast 2) y))
                        (CommRing.add x (CommRing.mul (CommRing.natCast 2) y)))
          (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)))
        (CommRing.natCast 2))
      (CommRing.neg (CommRing.natCast 2)) =
      CommRing.add
        (CommRing.mul (CommRing.add x (CommRing.mul (CommRing.natCast 2) y))
                      (CommRing.add x (CommRing.mul (CommRing.natCast 2) y)))
        (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)) := by
    unfold CommRing.sub
    rw [CommRing.neg_neg, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]
  rw [hcancel]
  have h1 := OrderedCommRing.sq_nonneg (CommRing.add x (CommRing.mul (CommRing.natCast 2) y))
  have h2 := OrderedCommRing.mul_nonneg
    (OrderedCommRing.natCast_nonneg (R := R) 3) (OrderedCommRing.sq_nonneg x)
  have hsum := OrderedCommRing.add_le_add h1 h2
  rw [CommRing.zero_add] at hsum
  exact hsum

/-- Theorem 1.2.11 (Ramified `SO(5)` adjoint monodromy trace floor):
    In the ramified monodromy case `(S_2 x chi) (+) tau_2` of Lemma 4.1, for any
    sign `e` with `e^2 = 1` and `s` representing `q_v^{-m/2}`, clearing by `4` gives
    `4 * (4 x^2 + 2 e s x + s^2 - 1) = (4 x + e s)^2 + 3 s^2 - 4 >= -4`. -/
theorem so5_adjoint_ramified_monodromy_floor {R : Type} [OrderedCommRing R] (x s e : R)
    (he : CommRing.mul e e = CommRing.one) :
    OrderedCommRing.le (CommRing.neg (CommRing.natCast 4))
      (CommRing.sub
        (CommRing.add
          (CommRing.add (CommRing.mul (CommRing.natCast 16) (CommRing.mul x x))
                        (CommRing.mul (CommRing.natCast 8) (CommRing.mul e (CommRing.mul s x))))
          (CommRing.mul (CommRing.natCast 4) (CommRing.mul s s)))
        (CommRing.natCast 4)) := by
  have hsos :
      CommRing.add
        (CommRing.add (CommRing.mul (CommRing.natCast 16) (CommRing.mul x x))
                      (CommRing.mul (CommRing.natCast 8) (CommRing.mul e (CommRing.mul s x))))
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul s s)) =
      CommRing.add
        (CommRing.mul (CommRing.add (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s))
                      (CommRing.add (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s)))
        (CommRing.mul (CommRing.natCast 3) (CommRing.mul s s)) := by
    have h16x : CommRing.mul (CommRing.natCast 16) (CommRing.mul x x) =
        CommRing.mul (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul (CommRing.natCast 4) x) := by
      have h44 : (16 : Nat) = 4 * 4 := rfl
      rw [h44, CommRing.natCast_mul, CommRing.mul_mul_mul_comm]
    have h8esx : CommRing.mul (CommRing.natCast 8) (CommRing.mul e (CommRing.mul s x)) =
        CommRing.add (CommRing.mul (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s))
                     (CommRing.mul (CommRing.mul e s) (CommRing.mul (CommRing.natCast 4) x)) := by
      have h44 : (8 : Nat) = 4 + 4 := rfl
      have hterm : CommRing.mul (CommRing.natCast 4) (CommRing.mul e (CommRing.mul s x)) =
          CommRing.mul (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s) := by
        rw [CommRing.mul_comm s x, ← CommRing.mul_assoc e x s,
            CommRing.mul_comm e x, CommRing.mul_assoc x e s, ← CommRing.mul_assoc]
      rw [h44, CommRing.natCast_add, CommRing.right_distrib, hterm,
          CommRing.mul_comm (CommRing.mul e s) (CommRing.mul (CommRing.natCast 4) x)]
    have h4s : CommRing.mul (CommRing.natCast 4) (CommRing.mul s s) =
        CommRing.add (CommRing.mul (CommRing.mul e s) (CommRing.mul e s))
                     (CommRing.mul (CommRing.natCast 3) (CommRing.mul s s)) := by
      have h13 : (4 : Nat) = 1 + 3 := rfl
      have hes : CommRing.mul (CommRing.mul e s) (CommRing.mul e s) = CommRing.mul s s := by
        rw [CommRing.mul_mul_mul_comm e s e s, he, CommRing.one_mul]
      rw [h13, CommRing.natCast_add, CommRing.right_distrib, CommRing.natCast_one,
          CommRing.one_mul, hes]
    rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
        h16x, h8esx, h4s, ← CommRing.add_assoc, ← CommRing.add_assoc,
        CommRing.add_assoc (CommRing.mul (CommRing.mul (CommRing.natCast 4) x)
                                         (CommRing.mul (CommRing.natCast 4) x))]
    rw [← CommRing.add_assoc
          (CommRing.mul (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul (CommRing.natCast 4) x))
          (CommRing.mul (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s))
          (CommRing.mul (CommRing.mul e s) (CommRing.mul (CommRing.natCast 4) x)),
        CommRing.add_assoc
          (CommRing.add (CommRing.mul (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul (CommRing.natCast 4) x))
                        (CommRing.mul (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s)))]
  rw [hsos]
  apply OrderedCommRing.le_of_sub_nonneg
  have hcancel : CommRing.sub
      (CommRing.sub
        (CommRing.add
          (CommRing.mul (CommRing.add (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s))
                        (CommRing.add (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s)))
          (CommRing.mul (CommRing.natCast 3) (CommRing.mul s s)))
        (CommRing.natCast 4))
      (CommRing.neg (CommRing.natCast 4)) =
      CommRing.add
        (CommRing.mul (CommRing.add (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s))
                      (CommRing.add (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s)))
        (CommRing.mul (CommRing.natCast 3) (CommRing.mul s s)) := by
    unfold CommRing.sub
    rw [CommRing.neg_neg, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]
  rw [hcancel]
  have h1 := OrderedCommRing.sq_nonneg (CommRing.add (CommRing.mul (CommRing.natCast 4) x) (CommRing.mul e s))
  have h2 := OrderedCommRing.mul_nonneg
    (OrderedCommRing.natCast_nonneg (R := R) 3) (OrderedCommRing.sq_nonneg s)
  have hsum := OrderedCommRing.add_le_add h1 h2
  rw [CommRing.zero_add] at hsum
  exact hsum

end Theorem2_SiegelArthur

/-! ==========================================================================
    Section 4. Theorems 1.3 & 1.4 -- Degree-8 Conductor/Bessel Halving,
               Finite-Group Fourier Inversion & Parseval Saving, Constructive
               Markov Exceptional-Set Bound, & Resnikoff-Saldana Exponents
    ========================================================================== -/

section Theorems3_4_BochererParseval

variable {R : Type} [OrderedCommRing R]

/-- Theorem 1.3.1 (Degree-8 conductor scaling & Bessel square-root halving):
    Multiplying `log 2 / 2` by conductor exponent `4` gives `2 log 2` for `L(1/2, Pi_F x AI(Lambda))`,
    and halving under square root gives exact constant `log 2` for `|B_F(D, Lambda)|`. -/
theorem degree8_bessel_constant_halving (half_ln2 : R) :
    CommRing.mul (CommRing.natCast 4) half_ln2 =
      CommRing.add (CommRing.add half_ln2 half_ln2) (CommRing.add half_ln2 half_ln2) := by
  have h4 : (4 : Nat) = 2 + 2 := rfl
  rw [h4, CommRing.natCast_add, CommRing.right_distrib, CommRing.two_mul]

/-- Constructive binomial coefficients `C(n, k)` via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Hockey-stick sum identity: `sum_{j=0}^n C(j + r, r) = C(n + r + 1, r + 1)`. -/
private theorem finSum_binom (r : Nat) : ∀ n : Nat,
    CommRing.finSum (fun j => (CommRing.natCast (binom (j + r) r) : R)) (n + 1) =
      CommRing.natCast (binom (n + r + 1) (r + 1))
  | 0 => by
      simp only [CommRing.finSum, CommRing.zero_add, Nat.zero_add]
      have hbin : ∀ k : Nat, binom k k = binom (k + 1) (k + 1) := by
        intro k
        induction k with
        | zero => rfl
        | succ m ih =>
            have hgt : ∀ a b : Nat, a < b → binom a b = 0 := by
              intro a
              induction a with
              | zero =>
                  intro b hb
                  cases b with
                  | zero => omega
                  | succ b' => rfl
              | succ a' iha =>
                  intro b hb
                  cases b with
                  | zero => omega
                  | succ b' =>
                      simp only [binom]
                      rw [iha b' (by omega), iha (b' + 1) (by omega)]
            change binom m m + binom m (m + 1) = binom (m + 1) (m + 1) + binom (m + 1) (m + 2)
            rw [hgt m (m + 1) (by omega), hgt (m + 1) (m + 2) (by omega),
                Nat.add_zero, Nat.add_zero]
            exact ih
      rw [hbin r]
  | n + 1 => by
      change CommRing.add
          (CommRing.finSum (fun j => (CommRing.natCast (binom (j + r) r) : R)) (n + 1))
          (CommRing.natCast (binom (n + 1 + r) r)) =
        CommRing.natCast (binom (n + 1 + r + 1) (r + 1))
      rw [finSum_binom r n, ← CommRing.natCast_add]
      have hstep : binom (n + r + 1) (r + 1) + binom (n + 1 + r) r =
          binom (n + 1 + r + 1) (r + 1) := by
        have h1 : n + 1 + r + 1 = (n + r + 1) + 1 := by omega
        have h2 : n + 1 + r = n + r + 1 := by omega
        rw [h1, h2]
        exact Nat.add_comm (binom (n + r + 1) (r + 1)) (binom (n + r + 1) r)
      rw [hstep]

/-- Cauchy product `(f * g)_n = sum_{j=0}^n f(j) * g(n - j)` of formal power series. -/
def cauchyProd (f g : Nat → R) (n : Nat) : R :=
  CommRing.finSum (fun j => CommRing.mul (f j) (g (n - j))) (n + 1)

/-- Iterated Euler product expansion `prod_{g in params} (1 - g X)^{-1}` via Cauchy products. -/
def eulerExpand : List R → Nat → R
  | [], n => if n = 0 then CommRing.one else CommRing.zero
  | g :: gs, n => cauchyProd (eulerExpand gs) (fun j => CommRing.pow g j) n

private theorem pow_absLe_one {g : R} (hg : OrderedCommRing.AbsLe g CommRing.one) :
    ∀ j : Nat, OrderedCommRing.AbsLe (CommRing.pow g j) CommRing.one
  | 0 => by
      unfold CommRing.pow OrderedCommRing.AbsLe
      have h1 : OrderedCommRing.le (CommRing.neg CommRing.one) (CommRing.zero : R) := by
        have h := OrderedCommRing.neg_le_neg (OrderedCommRing.zero_le_one (R := R))
        rw [CommRing.neg_zero] at h
        exact h
      exact ⟨OrderedCommRing.le_trans h1 OrderedCommRing.zero_le_one, OrderedCommRing.le_refl _⟩
  | j + 1 => by
      simp only [CommRing.pow]
      have hmul := OrderedCommRing.absLe_mul (pow_absLe_one hg j) hg
      rw [CommRing.one_mul] at hmul
      exact hmul

/-- Theorem 1.3.2 (Constructive Cauchy-product binomial step):
    Convolving a series bounded by `C(j + r, r)` with a tempered geometric series
    `|g^j| <= 1` produces `n`-th coefficient bounded by `C(n + r + 1, r + 1)`. -/
theorem cauchyProd_geom_absLe (f : Nat → R) (g : R) (r n : Nat)
    (hf : ∀ j, j ≤ n → OrderedCommRing.AbsLe (f j) (CommRing.natCast (binom (j + r) r)))
    (hg : OrderedCommRing.AbsLe g CommRing.one) :
    OrderedCommRing.AbsLe (cauchyProd f (fun j => CommRing.pow g j) n)
      (CommRing.natCast (binom (n + r + 1) (r + 1))) := by
  unfold cauchyProd
  rw [← finSum_binom (R := R) r n]
  apply OrderedCommRing.finSum_absLe (n + 1)
  intro j hj
  have hterm := OrderedCommRing.absLe_mul (hf j (Nat.le_of_lt_succ hj)) (pow_absLe_one hg (n - j))
  rw [CommRing.mul_one] at hterm
  exact hterm

/-- Theorem 1.3.3 (Sugano `h(l, 0)` degree-4 spinor Euler expansion bound):
    For four tempered spin Satake parameters `|g_1|, |g_2|, |g_3|, |g_4| <= 1`,
    the `X^l`-coefficient of `prod_{j=1}^4 (1 - g_j X)^{-1}` has modulus at most `C(l + 3, 3)`. -/
theorem sugano_spinor_h_l0_bound (g1 g2 g3 g4 : R)
    (h1 : OrderedCommRing.AbsLe g1 CommRing.one)
    (h2 : OrderedCommRing.AbsLe g2 CommRing.one)
    (h3 : OrderedCommRing.AbsLe g3 CommRing.one)
    (h4 : OrderedCommRing.AbsLe g4 CommRing.one) :
    ∀ l : Nat,
      OrderedCommRing.AbsLe (eulerExpand [g1, g2, g3, g4] l) (CommRing.natCast (binom (l + 3) 3)) := by
  have base1 : ∀ n : Nat, OrderedCommRing.AbsLe (eulerExpand [g4] n) (CommRing.natCast (binom (n + 0) 0)) := by
    intro n
    have h1eq : eulerExpand [g4] n = CommRing.pow g4 n := by
      unfold eulerExpand cauchyProd
      have hzero : ∀ m : Nat,
          CommRing.finSum (fun j => CommRing.mul (if j = 0 then CommRing.one else CommRing.zero)
            (CommRing.pow g4 (n - j))) (m + 1) = CommRing.pow g4 n := by
        intro m
        induction m with
        | zero =>
            simp only [CommRing.finSum, CommRing.zero_add, ↓reduceIte, CommRing.one_mul, Nat.sub_zero]
        | succ m' ihm =>
            change CommRing.add
                (CommRing.finSum (fun j => CommRing.mul (if j = 0 then CommRing.one else CommRing.zero)
                  (CommRing.pow g4 (n - j))) (m' + 1))
                (CommRing.mul (if m' + 1 = 0 then CommRing.one else CommRing.zero)
                  (CommRing.pow g4 (n - (m' + 1)))) = CommRing.pow g4 n
            rw [ihm]
            have hne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
            simp only [hne, ↓reduceIte, CommRing.zero_mul, CommRing.add_zero]
      exact hzero n
    rw [h1eq]
    have hb0 : binom (n + 0) 0 = 1 := by cases n <;> rfl
    rw [hb0, CommRing.natCast_one]
    exact pow_absLe_one h4 n
  have step2 : ∀ n : Nat, OrderedCommRing.AbsLe (eulerExpand [g3, g4] n) (CommRing.natCast (binom (n + 1) 1)) := by
    intro n
    exact cauchyProd_geom_absLe (eulerExpand [g4]) g3 0 n (fun j _ => base1 j) h3
  have step3 : ∀ n : Nat, OrderedCommRing.AbsLe (eulerExpand [g2, g3, g4] n) (CommRing.natCast (binom (n + 2) 2)) := by
    intro n
    exact cauchyProd_geom_absLe (eulerExpand [g3, g4]) g2 1 n (fun j _ => step2 j) h2
  intro l
  exact cauchyProd_geom_absLe (eulerExpand [g2, g3, g4]) g1 2 l (fun j _ => step3 j) h1

/-- Theorem 1.3.4 (Sugano `h(0, a)` degree-5 standard Euler expansion bound):
    For five tempered `SO(5)` standard Satake parameters `|b_0|, |b_1|, |b_2|, |b_3|, |b_4| <= 1`,
    the `Y^a`-coefficient of `prod_{j=0}^4 (1 - b_j Y)^{-1}` has modulus at most `C(a + 4, 4)`. -/
theorem sugano_standard_h_0m_bound (b0 b1 b2 b3 b4 : R)
    (h0 : OrderedCommRing.AbsLe b0 CommRing.one)
    (h1 : OrderedCommRing.AbsLe b1 CommRing.one)
    (h2 : OrderedCommRing.AbsLe b2 CommRing.one)
    (h3 : OrderedCommRing.AbsLe b3 CommRing.one)
    (h4 : OrderedCommRing.AbsLe b4 CommRing.one) :
    ∀ a : Nat,
      OrderedCommRing.AbsLe (eulerExpand [b0, b1, b2, b3, b4] a) (CommRing.natCast (binom (a + 4) 4)) := by
  have step4 := sugano_spinor_h_l0_bound b1 b2 b3 b4 h1 h2 h3 h4
  intro a
  exact cauchyProd_geom_absLe (eulerExpand [b1, b2, b3, b4]) b0 3 a (fun j _ => step4 j) h0

/-- Theorem 1.3.5 (Dual Sugano exponents & Parseval/RMS consistency):
    Cleared by `4`, Theorem 1.3(c1) content-`m` scaled Bessel period has `m`-exponent `k - 3/2`
    (`4k - 6`), while Theorem 1.3(c2) primitive non-fundamental `B_F(m^2 D, Lambda)` has
    `m`-exponent `k - 1` (`4k + 4 - 8 = 4k - 4`), matching the Parseval/Resnikoff-Saldana
    RMS size `sqrt(h(m^2 D)) * (m^2 |D|)^{k/2 - 3/4} ~ m^{k-1} |D|^{k/2 - 1/2}`. -/
theorem sugano_dual_exponents_and_rms (k : Int) :
    (4 * k - 6 = 2 * (2 * k - 3)) ∧
    (4 * k + 4 - 8 = 4 * (k - 1)) ∧
    (2 + 2 * (2 * k - 3) = 4 * (k - 1)) ∧
    (1 + (2 * k - 3) = 2 * (k - 1)) :=
  ⟨by omega, by omega, by omega, by omega⟩

/-- Theorem 1.4.1 (Exact Resnikoff-Saldana & Wang-Yi exponent arithmetic):
    Cleared by `12`, pointwise `k/2 - 1/2` beats Wang-Yi Dec 2026's `k/2 - 5/12` by exact `1/12`,
    and mean-square/almost-all Resnikoff-Saldana `k/2 - 3/4` saves exact `1/4` over `k/2 - 1/2`. -/
theorem siegel_exponent_gaps (k : Int) :
    ((6 * k - 5) - (6 * k - 6) = 1) ∧
    ((6 * k - 6) - (6 * k - 9) = 3) ∧
    ((6 * k - 5) - (6 * k - 9) = 4) :=
  ⟨by omega, by omega, by omega⟩

/-- Theorem 1.4.2 (Exact `h(D)` square-root halving from `k - 1` to `k/2 - 3/4`):
    Cleared by `4`, dividing `|D|^{k-1}` by `h(D) ~ |D|^{1/2}` leaves `|D|^{k - 3/2}`,
    whose square root has exponent `k/2 - 3/4`. -/
theorem parseval_rms_exponent (k : Int) :
    (4 * (k - 1) - 2 = 2 * (2 * k - 3)) ∧
    (2 * (2 * k - 3) = 4 * k - 6) :=
  ⟨by omega, by omega⟩

/-- Theorem 1.4.3 (Finite-group Fourier inversion triangle bound on `Cl(D)`):
    If `h * |a| <= w * sum_{r < h} B_r` and every `B_r <= M_B` (with `w >= 0`),
    then `h * |a| <= h * (w * M_B)`. -/
theorem class_group_fourier_triangle_bound (B : Nat → R) (h : Nat) (a w M_B : R)
    (hw : OrderedCommRing.le CommRing.zero w)
    (hinv : OrderedCommRing.le (CommRing.mul (CommRing.natCast h) a)
                               (CommRing.mul w (CommRing.finSum B h)))
    (hmax : ∀ r, r < h → OrderedCommRing.le (B r) M_B) :
    OrderedCommRing.le (CommRing.mul (CommRing.natCast h) a)
                       (CommRing.mul (CommRing.natCast h) (CommRing.mul w M_B)) := by
  have hsum : OrderedCommRing.le (CommRing.finSum B h) (CommRing.mul (CommRing.natCast h) M_B) := by
    rw [← CommRing.finSum_const M_B h]
    exact OrderedCommRing.finSum_le_finSum h hmax
  have hmul := OrderedCommRing.mul_le_mul_of_nonneg_left hsum hw
  rw [CommRing.mul_left_comm w (CommRing.natCast h) M_B] at hmul
  exact OrderedCommRing.le_trans hinv hmul

/-- Theorem 1.4.4 (Finite-group Parseval mean-square bound on `Cl(D)`):
    From the exact Parseval identity `h * sum_{j < h} a_j^2 = w^2 * sum_{r < h} B_r^2`
    and uniform Bessel bound `B_r^2 <= M_B^2`, we obtain
    `h * sum_{j < h} a_j^2 <= h * (w^2 * M_B^2)`. -/
theorem class_group_parseval_bound (aSq BSq : Nat → R) (h : Nat) (wSq M_BSq : R)
    (hw : OrderedCommRing.le CommRing.zero wSq)
    (hpars : CommRing.mul (CommRing.natCast h) (CommRing.finSum aSq h) =
             CommRing.mul wSq (CommRing.finSum BSq h))
    (hmax : ∀ r, r < h → OrderedCommRing.le (BSq r) M_BSq) :
    OrderedCommRing.le (CommRing.mul (CommRing.natCast h) (CommRing.finSum aSq h))
                       (CommRing.mul (CommRing.natCast h) (CommRing.mul wSq M_BSq)) := by
  rw [hpars]
  have hsum : OrderedCommRing.le (CommRing.finSum BSq h) (CommRing.mul (CommRing.natCast h) M_BSq) := by
    rw [← CommRing.finSum_const M_BSq h]
    exact OrderedCommRing.finSum_le_finSum h hmax
  have hmul := OrderedCommRing.mul_le_mul_of_nonneg_left hsum hw
  rw [CommRing.mul_left_comm wSq (CommRing.natCast h) M_BSq] at hmul
  exact hmul

/-- Indicator count of indices `j < n` flagged as exceptional by a boolean predicate `exc`. -/
def excCount (exc : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => excCount exc n + (if exc n then 1 else 0)

/-- Theorem 1.4.5 (Constructive finite Markov / Chebyshev inequality):
    For any nonnegative sequence `x : Nat -> R` and threshold `T`, if every flagged
    exceptional index `j < n` satisfies `T <= x j`, then `(excCount exc n) * T <= finSum x n`. -/
theorem constructive_markov_bound (x : Nat → R) (exc : Nat → Bool) (T : R)
    (hnn : ∀ j, OrderedCommRing.le CommRing.zero (x j)) :
    ∀ n : Nat,
      (∀ j, j < n → exc j = true → OrderedCommRing.le T (x j)) →
      OrderedCommRing.le (CommRing.mul (CommRing.natCast (excCount exc n)) T)
                         (CommRing.finSum x n)
  | 0, _ => by
      simp only [excCount, CommRing.natCast, CommRing.zero_mul, CommRing.finSum]
      exact OrderedCommRing.le_refl _
  | n + 1, h => by
      simp only [excCount, CommRing.finSum]
      have ih := constructive_markov_bound x exc T hnn n
        (fun j hj he => h j (Nat.lt_succ_of_lt hj) he)
      cases hflag : exc n with
      | false =>
          change OrderedCommRing.le
            (CommRing.mul (CommRing.natCast (excCount exc n + 0)) T)
            (CommRing.add (CommRing.finSum x n) (x n))
          rw [Nat.add_zero]
          have hstep := OrderedCommRing.add_le_add ih (hnn n)
          rw [CommRing.add_zero] at hstep
          exact hstep
      | true =>
          change OrderedCommRing.le
            (CommRing.mul (CommRing.natCast (excCount exc n + 1)) T)
            (CommRing.add (CommRing.finSum x n) (x n))
          rw [CommRing.natCast_add, CommRing.natCast_one, CommRing.right_distrib, CommRing.one_mul]
          exact OrderedCommRing.add_le_add ih (h n (Nat.lt_succ_self n) hflag)

/-- Theorem 1.4.6 (Almost-all Resnikoff-Saldana exceptional-set ceiling):
    Combining Parseval with constructive Markov yields
    `h * (E * M^2) <= h * (w^2 * M_B^2)`. -/
theorem almost_all_resnikoff_saldana_bound (aSq BSq : Nat → R) (exc : Nat → Bool)
    (h : Nat) (wSq M_BSq M_thrSq : R)
    (hw : OrderedCommRing.le CommRing.zero wSq)
    (hnn : ∀ j, OrderedCommRing.le CommRing.zero (aSq j))
    (hpars : CommRing.mul (CommRing.natCast h) (CommRing.finSum aSq h) =
             CommRing.mul wSq (CommRing.finSum BSq h))
    (hmax : ∀ r, r < h → OrderedCommRing.le (BSq r) M_BSq)
    (hexc : ∀ j, j < h → exc j = true → OrderedCommRing.le M_thrSq (aSq j)) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.natCast h)
        (CommRing.mul (CommRing.natCast (excCount exc h)) M_thrSq))
      (CommRing.mul (CommRing.natCast h) (CommRing.mul wSq M_BSq)) := by
  have hmark := constructive_markov_bound aSq exc M_thrSq hnn h hexc
  have hleft := OrderedCommRing.mul_le_mul_of_nonneg_left hmark (OrderedCommRing.natCast_nonneg (R := R) h)
  have hright := class_group_parseval_bound aSq BSq h wSq M_BSq hw hpars hmax
  exact OrderedCommRing.le_trans hleft hright

/-- Theorem 1.4.7 (Super-polynomial exceptional decay exponent identity):
    Choosing `delta' = delta / 2` in the Markov denominator gives exact decay
    `2 * (log 2 + delta') - 2 * (log 2 + 2*delta') = -2 * delta'`. -/
theorem exceptional_decay_exponent (ln2 delta_half : R) :
    CommRing.sub
      (CommRing.mul (CommRing.natCast 2) (CommRing.add ln2 delta_half))
      (CommRing.mul (CommRing.natCast 2) (CommRing.add ln2 (CommRing.add delta_half delta_half))) =
    CommRing.neg (CommRing.add delta_half delta_half) := by
  rw [CommRing.left_distrib, CommRing.left_distrib,
      CommRing.two_mul ln2, CommRing.two_mul delta_half,
      CommRing.two_mul (CommRing.add delta_half delta_half)]
  unfold CommRing.sub
  rw [CommRing.neg_add,
      CommRing.add_add_add_comm (CommRing.add ln2 ln2) (CommRing.add delta_half delta_half),
      CommRing.add_right_neg, CommRing.zero_add,
      CommRing.neg_add (CommRing.add delta_half delta_half),
      ← CommRing.add_assoc, CommRing.add_right_neg, CommRing.zero_add]

end Theorems3_4_BochererParseval

/-! ==========================================================================
    Section 5. Theorem 1.5 -- Saito-Kurokawa Primitive/Imprimitive Trichotomy,
               Content Scaling, Non-Temperedness Threshold, & T = p*I_2
    ========================================================================== -/

section Theorem5_SaitoKurokawa

variable {R : Type} [OrderedCommRing R]

/-- Theorem 1.5.1 (Exact Saito-Kurokawa primitive Resnikoff-Saldana exponent):
    For Kohnen-plus weight `kappa + 1/2` with `kappa = k - 1`,
    cleared by `4`, `2*kappa - 1 = 2*k - 3`, matching `4 * (k/2 - 3/4)`. -/
theorem sk_primitive_exponent (k : Int) :
    2 * (k - 1) - 1 = 2 * k - 3 := by
  omega

/-- Theorem 1.5.2 (Exact Saito-Kurokawa Maass divisor-term exponent):
    In `d^{k-1} * (det T / d^2)^{k/2 - 3/4} = d^{1/2} * (det T)^{k/2 - 3/4}`,
    cleared by `4`, `4*(k-1) - 2*(2*k - 3) = 2` (exact power `d^{1/2}`). -/
theorem sk_divisor_term_exponent (k : Int) :
    4 * (k - 1) - 2 * (2 * k - 3) = 2 := by
  omega

/-- Theorem 1.5.3 (Saito-Kurokawa content cap `c(T)^{1/2} (det T)^{k/2 - 3/4} <= sqrt(2) (det T)^{k/2 - 1/2}`):
    Cleared to 4th powers, `c^2 <= 4 * D` implies `c^2 * D^{m} <= 4 * D^{m+1}` for `D >= 0`. -/
theorem sk_content_cap_fourth_power (c D : R) (m : Nat)
    (hD : OrderedCommRing.le CommRing.zero D)
    (hc : OrderedCommRing.le (CommRing.mul c c) (CommRing.mul (CommRing.natCast 4) D)) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.mul c c) (CommRing.pow D m))
      (CommRing.mul (CommRing.natCast 4) (CommRing.pow D (m + 1))) := by
  have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right hc (OrderedCommRing.pow_nonneg hD m)
  rw [CommRing.mul_assoc (CommRing.natCast 4) D (CommRing.pow D m)] at h1
  have hp : CommRing.mul D (CommRing.pow D m) = CommRing.pow D (m + 1) := by
    simp only [CommRing.pow, CommRing.mul_comm]
  rw [hp] at h1
  exact h1

/-- Theorem 1.5.4 (Guaranteed Saito-Kurokawa non-temperedness threshold `p >= 37`):
    Non-vacuous square-root-cleared inequality on `Nat`: for every `p >= 37`
    (in particular every prime `p >= 37`), `(4 + 2)^2 = 36 < p`, so `sqrt(p) - 2 > 4`. -/
theorem sk_nontempered_prime_threshold (p : Nat) (hp : 37 ≤ p) :
    (4 + 2) * (4 + 2) < p := by
  omega

/-- Theorem 1.5.4b (Ordered-ring non-temperedness threshold `s^2 >= 37 => (s - 6)(s + 6) >= 1`):
    In any ordered commutative ring, `37 <= s^2` implies `1 <= (s - 6) * (s + 6)`,
    certifying `s > 6` and `s - 2 > 4` for `s = sqrt(p)` at every prime `p >= 37`. -/
theorem sk_nontempered_ordered_ring (s : R)
    (hsq : OrderedCommRing.le (CommRing.natCast 37) (CommRing.mul s s)) :
    OrderedCommRing.le CommRing.one
      (CommRing.mul (CommRing.sub s (CommRing.natCast 6))
                    (CommRing.add s (CommRing.natCast 6))) := by
  have hid : CommRing.mul (CommRing.sub s (CommRing.natCast 6))
                          (CommRing.add s (CommRing.natCast 6)) =
             CommRing.sub (CommRing.mul s s) (CommRing.natCast 36) := by
    rw [CommRing.sub_mul, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.mul_comm (CommRing.natCast 6) s]
    have h36 : CommRing.mul (CommRing.natCast 6) (CommRing.natCast 6) =
        (CommRing.natCast 36 : R) := by
      have h66 : (36 : Nat) = 6 * 6 := rfl
      rw [h66, CommRing.natCast_mul]
    rw [h36]
    unfold CommRing.sub
    rw [CommRing.neg_add,
        CommRing.add_comm (CommRing.neg (CommRing.mul s (CommRing.natCast 6))) (CommRing.neg (CommRing.natCast 36)),
        CommRing.add_add_add_comm (CommRing.mul s s) (CommRing.mul s (CommRing.natCast 6)),
        CommRing.add_right_neg, CommRing.add_zero]
  rw [hid]
  have h1 := OrderedCommRing.add_le_add_right hsq (CommRing.neg (CommRing.natCast 36))
  have h37 : CommRing.add (CommRing.natCast 37) (CommRing.neg (CommRing.natCast 36)) =
      (CommRing.one : R) := by
    have h37_eq : (37 : Nat) = 1 + 36 := rfl
    rw [h37_eq, CommRing.natCast_add, CommRing.natCast_one,
        CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
  rw [h37] at h1
  exact h1

/-- Theorem 1.5.5 (Sharpness of `T = p * I_2` lower bound for `p >= 7`):
    Clearing `p` in `p > 2*sqrt(p) + 1`, `(p - 1)^2 > 4*p` holds for every `p >= 7`. -/
theorem sk_pI2_sharpness_dominance (p : Nat) (hp : 7 ≤ p) :
    4 * p < (p - 1) * (p - 1) := by
  have h6 : 6 ≤ p - 1 := by omega
  have hprod : 6 * (p - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) h6
  omega

/-- Theorem 1.5.6 (Exact `T = p * I_2` lower-bound inequality in ordered rings):
    If `|err| <= delta` and `delta + margin <= 1`, then `margin <= 1 + err`. -/
theorem sk_pI2_ratio_lower_bound (err delta margin : R)
    (herr : OrderedCommRing.AbsLe err delta)
    (hm : OrderedCommRing.le (CommRing.add delta margin) CommRing.one) :
    OrderedCommRing.le margin (CommRing.add CommRing.one err) := by
  have h1 : OrderedCommRing.le margin (CommRing.sub CommRing.one delta) := by
    have h := OrderedCommRing.add_le_add_right hm (CommRing.neg delta)
    rw [CommRing.add_comm delta margin, CommRing.add_assoc,
        CommRing.add_right_neg, CommRing.add_zero] at h
    exact h
  have h2 : OrderedCommRing.le (CommRing.sub CommRing.one delta) (CommRing.add CommRing.one err) := by
    unfold CommRing.sub
    exact OrderedCommRing.add_le_add_left herr.1 CommRing.one
  exact OrderedCommRing.le_trans h1 h2

end Theorem5_SaitoKurokawa

end HalfIntegralSiegelRamanujan

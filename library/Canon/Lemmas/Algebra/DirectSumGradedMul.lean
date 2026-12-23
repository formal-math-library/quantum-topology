import Mathlib.Algebra.DirectSum.Algebra

/-!
# Rings and algebras on a direct sum from a graded multiplication

Mathlib derives the ring structure of a direct sum `⨁ i, A i` from a graded ring structure
`DirectSum.GSemiring A`, which has a unit.  For a graded multiplication without a unit
(`DirectSum.GNonUnitalNonAssocSemiring A`) it gives the distributive product only.  Here the
product is shown to be associative as soon as the graded multiplication is.  Scalars are treated
in the same way: they come out of the factors of a product as soon as they come out of the
factors of a graded product, and a graded ring with such a graded product is a graded algebra.
A direct sum of modules with a bilinear associative multiplication is a ring without unit.

## Main statements

* `DirectSum.mul_assoc_of_gradedMonoid`: associativity on homogeneous elements gives
  associativity on the direct sum.
* `DirectSum.nonUnitalRingOfBilinear`: the ring without unit given by a bilinear associative
  multiplication on a direct sum of modules.
* `DirectSum.smul_mul_of_gradedMonoid`, `DirectSum.mul_smul_of_gradedMonoid`: scalars come out of
  either factor of a product as soon as they do for homogeneous elements.
* `DirectSum.GAlgebra.ofSMulMul`: a graded semiring whose graded product is bilinear over a
  commutative semiring `R` is a graded `R`-algebra, a scalar `r` going to `r` times the unit.
-/

/-- Two homogeneous elements of equal degrees whose components agree have the same multiples by a
scalar. -/
theorem GradedMonoid.mk_smul_congr {ι : Type*} {M : ι → Type*} {R : Type*}
    [∀ i, SMul R (M i)] {i j : ι} {a : M i} {b : M j}
    (h : GradedMonoid.mk i a = GradedMonoid.mk j b) (r : R) :
    GradedMonoid.mk i (r • a) = GradedMonoid.mk j (r • b) := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h']

namespace DirectSum

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

/-- The product of a direct sum is associative as soon as the graded product of homogeneous
elements is. -/
theorem mul_assoc_of_gradedMonoid [Add ι] [∀ i, AddCommMonoid (A i)]
    [GNonUnitalNonAssocSemiring A]
    (h : ∀ a b c : GradedMonoid A, a * b * c = a * (b * c)) (x y z : ⨁ i, A i) :
    x * y * z = x * (y * z) := by
  suffices hh : (AddMonoidHom.mulLeft₃ : (⨁ i, A i) →+ (⨁ i, A i) →+ (⨁ i, A i) →+ ⨁ i, A i) =
      AddMonoidHom.mulRight₃ by
    simpa only [AddMonoidHom.mulLeft₃_apply, AddMonoidHom.mulRight₃_apply] using
      DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hh x) y) z
  ext ai ax bi bx ci cx : 6
  dsimp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mulLeft₃_apply,
    AddMonoidHom.mulRight₃_apply]
  simp_rw [of_mul_of]
  exact of_eq_of_gradedMonoid_eq (h (GradedMonoid.mk ai ax) ⟨bi, bx⟩ ⟨ci, cx⟩)

/-- The structure of a ring without unit on a direct sum of modules with a multiplication that is
bilinear and associative. -/
abbrev nonUnitalRingOfBilinear {R : Type*} [CommSemiring R] [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] (μ : (⨁ i, A i) →ₗ[R] (⨁ i, A i) →ₗ[R] ⨁ i, A i)
    (h : ∀ x y z, μ (μ x y) z = μ x (μ y z)) : NonUnitalRing (⨁ i, A i) :=
  { (inferInstance : AddCommGroup (⨁ i, A i)) with
    mul := fun x y => μ x y
    left_distrib := fun x y z => map_add (μ x) y z
    right_distrib := fun x y z => LinearMap.map_add₂ μ x y z
    zero_mul := fun x => LinearMap.map_zero₂ μ x
    mul_zero := fun x => map_zero (μ x)
    mul_assoc := h }

section Module

variable {R : Type*} [Semiring R] [Add ι] [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
  [GNonUnitalNonAssocSemiring A]

/-- A scalar comes out of the first factor of a product in a direct sum as soon as it comes out
of the first factor of the graded product of homogeneous elements. -/
theorem smul_mul_of_gradedMonoid
    (h : ∀ (r : R) {i j : ι} (a : A i) (b : A j),
      GradedMonoid.GMul.mul (r • a) b = r • GradedMonoid.GMul.mul a b)
    (r : R) (x y : ⨁ i, A i) : r • x * y = r • (x * y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j b => rw [← of_smul, of_mul_of, of_mul_of, h, of_smul]
    | add y₁ y₂ h₁ h₂ => rw [mul_add, mul_add, h₁, h₂, smul_add]
  | add x₁ x₂ h₁ h₂ => rw [smul_add, add_mul, add_mul, h₁, h₂, smul_add]

/-- A scalar comes out of the second factor of a product in a direct sum as soon as it comes out
of the second factor of the graded product of homogeneous elements. -/
theorem mul_smul_of_gradedMonoid
    (h : ∀ (r : R) {i j : ι} (a : A i) (b : A j),
      GradedMonoid.GMul.mul a (r • b) = r • GradedMonoid.GMul.mul a b)
    (r : R) (x y : ⨁ i, A i) : x * r • y = r • (x * y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j b => rw [← of_smul, of_mul_of, of_mul_of, h, of_smul]
    | add y₁ y₂ h₁ h₂ => rw [smul_add, mul_add, mul_add, h₁, h₂, smul_add]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, add_mul, h₁, h₂, smul_add]

end Module

/-- A graded semiring whose graded product is bilinear over a commutative semiring `R` is a
graded `R`-algebra: a scalar `r` goes to `r` times the graded unit. -/
abbrev GAlgebra.ofSMulMul {R : Type*} [CommSemiring R] [AddMonoid ι] [∀ i, AddCommMonoid (A i)]
    [∀ i, Module R (A i)] [GSemiring A]
    (h₁ : ∀ (r : R) {i j : ι} (a : A i) (b : A j),
      GradedMonoid.GMul.mul (r • a) b = r • GradedMonoid.GMul.mul a b)
    (h₂ : ∀ (r : R) {i j : ι} (a : A i) (b : A j),
      GradedMonoid.GMul.mul a (r • b) = r • GradedMonoid.GMul.mul a b) :
    GAlgebra R A where
  toFun :=
    { toFun := fun r => r • GradedMonoid.GOne.one
      map_zero' := zero_smul R _
      map_add' := fun r s => add_smul r s _ }
  map_one := one_smul R _
  map_mul r s := by
    have h : GradedMonoid.mk (0 + 0) (GradedMonoid.GMul.mul (GradedMonoid.GOne.one : A 0)
        (GradedMonoid.GOne.one : A 0)) = GradedMonoid.mk 0 GradedMonoid.GOne.one :=
      one_mul (GradedMonoid.mk (A := A) 0 GradedMonoid.GOne.one)
    show GradedMonoid.mk 0 ((r * s) • (GradedMonoid.GOne.one : A 0)) =
      GradedMonoid.mk (0 + 0) (GradedMonoid.GMul.mul (r • (GradedMonoid.GOne.one : A 0))
        (s • (GradedMonoid.GOne.one : A 0)))
    rw [h₁, h₂, smul_smul]
    exact (GradedMonoid.mk_smul_congr h (r * s)).symm
  commutes r := fun ⟨i, x⟩ => by
    have h : GradedMonoid.mk (0 + i) (GradedMonoid.GMul.mul (GradedMonoid.GOne.one : A 0) x) =
        GradedMonoid.mk i x := one_mul (GradedMonoid.mk i x)
    have h' : GradedMonoid.mk (i + 0) (GradedMonoid.GMul.mul x (GradedMonoid.GOne.one : A 0)) =
        GradedMonoid.mk i x := mul_one (GradedMonoid.mk i x)
    show GradedMonoid.mk (0 + i) (GradedMonoid.GMul.mul (r • (GradedMonoid.GOne.one : A 0)) x) =
      GradedMonoid.mk (i + 0) (GradedMonoid.GMul.mul x (r • (GradedMonoid.GOne.one : A 0)))
    rw [h₁, h₂]
    exact (GradedMonoid.mk_smul_congr h r).trans (GradedMonoid.mk_smul_congr h' r).symm
  smul_def r := fun ⟨i, x⟩ => by
    have h : GradedMonoid.mk (0 + i) (GradedMonoid.GMul.mul (GradedMonoid.GOne.one : A 0) x) =
        GradedMonoid.mk i x := one_mul (GradedMonoid.mk i x)
    show GradedMonoid.mk i (r • x) =
      GradedMonoid.mk (0 + i) (GradedMonoid.GMul.mul (r • (GradedMonoid.GOne.one : A 0)) x)
    rw [h₁]
    exact (GradedMonoid.mk_smul_congr h r).symm

end DirectSum

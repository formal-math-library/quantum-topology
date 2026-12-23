import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.Basic

noncomputable section

open DirectSum TensorProduct

namespace AffineSupergroupWidening

section Even

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]

/-- The purely even `ZMod 2`-grading on a `k`-module: `V₀ = V`, `V₁ = 0`.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
def evenGrading : ZMod 2 → Submodule k V := fun i => if i = 0 then ⊤ else ⊥

/-- The even part of the purely even grading is everything.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem evenGrading_zero : evenGrading k V 0 = ⊤ := if_pos rfl

/-- The odd part of the purely even grading is zero.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem evenGrading_one : evenGrading k V 1 = ⊥ := if_neg (by decide)

variable {k V}

/-- Every vector is even for the purely even grading.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem mem_evenGrading_zero (x : V) : x ∈ evenGrading k V 0 := by
  rw [evenGrading_zero]; trivial

/-- Every vector lies in degree `i` when `i = 0`.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem mem_evenGrading_of_eq_zero {i : ZMod 2} (hi : i = 0) (x : V) :
    x ∈ evenGrading k V i := by
  subst hi; exact mem_evenGrading_zero x

/-- The only odd vector of the purely even grading is `0`.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem eq_zero_of_mem_evenGrading_one {x : V} (h : x ∈ evenGrading k V 1) : x = 0 := by
  rwa [evenGrading_one, Submodule.mem_bot] at h

/-- The two residues mod `2`.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

/-- Additivity of the degree-`0` inclusion, in the form the decomposition needs.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem of_even_add (x y : V) :
    DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x + y, mem_evenGrading_zero _⟩ =
      DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩ +
        DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨y, mem_evenGrading_zero y⟩ :=
  map_add _ (⟨x, mem_evenGrading_zero x⟩ : evenGrading k V 0) ⟨y, mem_evenGrading_zero y⟩

/-- The purely even grading is a decomposition: `x ↦ x` in degree `0`.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
instance evenGrading.decomposition : Decomposition (evenGrading k V) where
  decompose' x := DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩
  left_inv x := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
        (map_zero _)
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases zmod_two_cases i with rfl | rfl
      · exact congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.coe_eta a _)
      · obtain rfl : a = 0 := Subtype.ext (eq_zero_of_mem_evenGrading_one a.2)
        exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
          ((map_zero _).trans (map_zero _).symm)
    | add a b ha hb =>
      rw [map_add]
      dsimp only at ha hb ⊢
      rw [of_even_add, ha, hb]

end Even

section EvenAlgebra

variable (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A]

/-- The purely even grading of a commutative algebra is multiplicative.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
instance evenGrading.gradedMonoid : SetLike.GradedMonoid (evenGrading k A) where
  one_mem := mem_evenGrading_zero 1
  mul_mem i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [add_zero]; exact mem_evenGrading_zero _
      · rw [eq_zero_of_mem_evenGrading_one hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading_one ha, zero_mul]; exact zero_mem _

/-- The purely even grading of a commutative algebra is an algebra grading.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
instance evenGrading.gradedAlgebra : GradedAlgebra (evenGrading k A) where
  toGradedMonoid := inferInstance
  toDecomposition := inferInstance

variable {k A}

/-- A commutative algebra, purely even, is supercommutative.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem evenGrading.isSupercommutative :
    GradedAlgebra.IsSupercommutative (evenGrading k A) := by
  intro i j a b ha hb
  rcases zmod_two_cases i with rfl | rfl
  · rcases zmod_two_cases j with rfl | rfl
    · simp [mul_comm]
    · simp [eq_zero_of_mem_evenGrading_one hb]
  · simp [eq_zero_of_mem_evenGrading_one ha]

/-- On a purely even algebra the graded tensor product is the ordinary one: `of` is
multiplicative.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem of_mul_even (x y : A ⊗[k] A) :
    GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) (x * y) =
      GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) x *
        GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ b₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a₂ b₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (evenGrading k A) (evenGrading k A)
        a₁ ⟨b₁, mem_evenGrading_zero b₁⟩ ⟨a₂, mem_evenGrading_zero a₂⟩ b₂).symm
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]

end EvenAlgebra

section EvenHopf

variable {k : Type*} [Field k] (A : Type*) [CommRing A] [HopfAlgebra k A]

/-- A commutative Hopf algebra, purely even, is a Hopf superalgebra.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem evenGrading.hopfSuperalgebra : HopfSuperalgebra (evenGrading k A) where
  supercomm := evenGrading.isSupercommutative
  comul_mem i a ha := by
    rcases zmod_two_cases i with rfl | rfl
    · have hs : Function.Surjective (evenGrading k A 0).subtype := fun x =>
        ⟨⟨x, mem_evenGrading_zero x⟩, rfl⟩
      have hs' : Function.Surjective (evenGrading k A (0 - 0)).subtype := fun x =>
        ⟨⟨x, mem_evenGrading_of_eq_zero (sub_zero _) x⟩, rfl⟩
      obtain ⟨y, hy⟩ := TensorProduct.map_surjective hs hs' (CoalgebraStruct.comul (R := k) a)
      exact Submodule.mem_iSup_of_mem 0 ⟨y, hy⟩
    · rw [eq_zero_of_mem_evenGrading_one ha, map_zero]; exact zero_mem _
  comul_one := by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  comul_mul a b := by rw [Bialgebra.comul_mul, of_mul_even]
  counit_odd a ha := by rw [eq_zero_of_mem_evenGrading_one ha, map_zero]
  counit_one := Bialgebra.counit_one (R := k) (A := A)
  counit_mul a b := Bialgebra.counit_mul a b
  exists_antipode := ⟨HopfAlgebra.antipode k, HopfAlgebra.mul_antipode_rTensor_comul,
    HopfAlgebra.mul_antipode_lTensor_comul⟩

/-- Every algebra map from a purely even commutative Hopf algebra `A` to a purely even commutative
algebra `R` is a point of `Spec(A)` on `R`.

See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem mem_spec_evenGrading {R : Type*} [CommRing R] [Algebra k R] (f : A →ₐ[k] R) :
    f ∈ HopfSuperalgebra.spec (evenGrading k A) (evenGrading.hopfSuperalgebra A)
      (evenGrading k R) evenGrading.isSupercommutative := by
  intro i a ha
  rcases zmod_two_cases i with rfl | rfl
  · exact mem_evenGrading_zero _
  · rw [eq_zero_of_mem_evenGrading_one ha, map_zero]; exact zero_mem _

end EvenHopf

section Instance

/-- The group `ℤ/2`, written multiplicatively.
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
abbrev ZTwo : Type := Multiplicative (ZMod 2)

/-- The group algebra `A = ℚ[ℤ/2]` with Mathlib's Hopf algebra structure (`Δg = g ⊗ g`).
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
abbrev QZTwo : Type := MonoidAlgebra ℚ ZTwo

/-- The non-trivial group element `σ ∈ ℚ[ℤ/2]`.
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
def sigmaElt : QZTwo := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The sign character `ℤ/2 → ℚ`, `σ ↦ -1`.
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
def signZTwo : ZTwo →* ℚ where
  toFun g := (-1 : ℚ) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- The purely even Hopf superalgebra `ℚ[ℤ/2]`.
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem groupAlgebraZTwoHopf : HopfSuperalgebra (evenGrading ℚ QZTwo) :=
  evenGrading.hopfSuperalgebra QZTwo

/-- The point `g ↦ (1, sign g)` of `Spec(ℚ[ℤ/2])` on `R = ℚ × ℚ`: `σ ↦ (1, -1)`.
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
def prodPoint : QZTwo →ₐ[ℚ] ℚ × ℚ :=
  MonoidAlgebra.lift ℚ (ℚ × ℚ) ZTwo ((1 : ZTwo →* ℚ).prod signZTwo)

/-- FACT (1): `prodPoint` is a point of `Spec(ℚ[ℤ/2])` on the purely even `ℚ × ℚ`.
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem prodPoint_mem_spec :
    prodPoint ∈ HopfSuperalgebra.spec (evenGrading ℚ QZTwo) groupAlgebraZTwoHopf
      (evenGrading ℚ (ℚ × ℚ)) evenGrading.isSupercommutative :=
  mem_spec_evenGrading QZTwo prodPoint

/-- The point sends `σ` to `(1, -1)`, which is neither `1` nor `-1`.
(Not proved here: on a commutative local `ℚ`-algebra `r² = 1` forces `r = ±1`.)
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem prodPoint_sigmaElt :
    prodPoint sigmaElt = (1, -1) ∧ prodPoint sigmaElt ≠ 1 ∧ prodPoint sigmaElt ≠ -1 := by
  have h : prodPoint sigmaElt = (1, -1) := by
    simp [prodPoint, sigmaElt, MonoidAlgebra.lift_single, signZTwo, ZMod.val_one]
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> intro h' <;> norm_num [Prod.ext_iff] at h'

/-- FACT (2): `ℚ × ℚ` is not a local ring (neither `(1, 0)` nor `1 - (1, 0)` is a unit), so the
local Artinian assumption on `R` (the source's) fails at
FACT (1)'s instance.
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem not_isLocalRing_prod : ¬ IsLocalRing (ℚ × ℚ) := by
  intro h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self ((1, 0) : ℚ × ℚ) with hu | hu
  · simpa using hu.map (RingHom.snd ℚ ℚ)
  · simpa using hu.map (RingHom.fst ℚ ℚ)

/-- FACT (2), second dropped assumption: the base field `ℚ` is not algebraically closed
(`z² = -1` has no solution).
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) two_pos
  nlinarith [sq_nonneg z]

/-- On the local ring `R = ℚ`, with `k = ℚ` still, the sign character is a point.
See more: EGNO, Tensor categories, Definition 9.11.11, pdf p. 321.
Catalogue: qt-def-affine-proalgebraic-supergroup. -/
theorem signPoint_mem_spec :
    IsLocalRing ℚ ∧ MonoidAlgebra.lift ℚ ℚ ZTwo signZTwo ∈
      HopfSuperalgebra.spec (evenGrading ℚ QZTwo) groupAlgebraZTwoHopf
        (evenGrading ℚ ℚ) evenGrading.isSupercommutative :=
  ⟨inferInstance, mem_spec_evenGrading QZTwo _⟩

end Instance

end AffineSupergroupWidening

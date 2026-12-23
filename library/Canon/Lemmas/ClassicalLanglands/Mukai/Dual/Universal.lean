import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Mukai.Biextension
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.UniversalOrigin

/-!
# Uniqueness in the universal property of the dual abelian variety

Let `P` be a family of line bundles on an abelian variety `A` parametrised by a group scheme `B`
locally of finite type over an algebraically closed field of characteristic zero, whose addition is
the tensor product of bundles and which is trivial at no rational point but the origin. Then two
morphisms to `B` which induce the same bundle are equal.

## Main results

* `AlgebraicGeometry.trivialAlong_iff_along_eq_one`.
* `AlgebraicGeometry.RigidifiedLineBundle.IsTensorLaw.eq_of_along_eq`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

open Scheme (LineClass)
open Scheme.LineClass

variable {k : Type u} [Field k] {A B T : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The class of the bundle of a rigidified family. -/
abbrev RigidifiedLineBundle.lineClass (P : RigidifiedLineBundle η[A] B) : (A ⊗ B).left.LineClass :=
  LineClass.mk P.bundle.1 P.bundle.2

/-- Triviality along a morphism, as an identity of classes. -/
theorem trivialAlong_iff_along_eq_one (P : RigidifiedLineBundle η[A] B) (f : T ⟶ B) :
    TrivialAlong P.bundle.1 f ↔ along (A ◁ f) P.lineClass = 1 :=
  mk_eq_one_iff.symm

variable [GrpObj B] {P : RigidifiedLineBundle η[A] B}

namespace RigidifiedLineBundle.IsTensorLaw

variable (hT : P.IsTensorLaw)

include hT in
/-- The class of the bundle is additive in the parameter. -/
theorem along_whiskerLeft_mul (f g : T ⟶ B) :
    along (A ◁ (f * g)) P.lineClass = along (A ◁ f) P.lineClass * along (A ◁ g) P.lineClass := by
  obtain ⟨e⟩ := hT T f g
  exact mk_eq_mk_iff.2 ⟨e⟩

include hT in
/-- The family is trivial at the origin. -/
theorem along_whiskerLeft_one : along (A ◁ (1 : T ⟶ B)) P.lineClass = 1 :=
  mul_eq_left.1 ((hT.along_whiskerLeft_mul 1 1).symm.trans (by rw [_root_.one_mul]))

include hT in
/-- The class of the bundle of an inverse. -/
theorem along_whiskerLeft_inv (f : T ⟶ B) :
    along (A ◁ f⁻¹) P.lineClass = (along (A ◁ f) P.lineClass)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (by rw [← hT.along_whiskerLeft_mul, inv_mul_cancel, hT.along_whiskerLeft_one])

variable [IsAlgClosed k] [CharZero k] [IsAbelianVariety A] [LocallyOfFiniteType B.hom]
  (hzero : ∀ y : 𝟙_ _ ⟶ B, along (A ◁ y) P.lineClass = 1 → y = 1)

include hT hzero in
/-- A morphism along which the family is trivial is constant at the origin. -/
theorem eq_one_of_along_eq_one (f : T ⟶ B) (hf : along (A ◁ f) P.lineClass = 1) : f = 1 := by
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have hη : η[B] = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  refine eq_one_of_trivialAlong (IsAbelianVariety.bijective_appTop A) P.bundle.2
    ((trivialAlong_iff_along_eq_one P _).2 (hη ▸ hT.along_whiskerLeft_one))
    (fun y hy => (hzero y ((trivialAlong_iff_along_eq_one P y).1 hy)).trans hη.symm)
    (fun S g h hg hh => ?_) f ((trivialAlong_iff_along_eq_one P f).2 hf)
  rw [trivialAlong_iff_along_eq_one] at hg hh ⊢
  rw [hT.along_whiskerLeft_mul, hg, hh, _root_.one_mul]

include hT hzero in
/-- **Uniqueness**: two morphisms inducing the same bundle are equal. -/
theorem eq_of_along_eq {f g : T ⟶ B}
    (h : along (A ◁ f) P.lineClass = along (A ◁ g) P.lineClass) : f = g := by
  rw [← mul_inv_eq_one]
  refine hT.eq_one_of_along_eq_one hzero _ ?_
  rw [hT.along_whiskerLeft_mul, hT.along_whiskerLeft_inv, h, mul_inv_cancel]

end RigidifiedLineBundle.IsTensorLaw

end AlgebraicGeometry

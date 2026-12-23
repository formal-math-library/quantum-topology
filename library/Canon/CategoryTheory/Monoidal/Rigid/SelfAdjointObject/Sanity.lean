import Canon.CategoryTheory.Monoidal.Rigid.SelfAdjointObject
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for self-adjoint objects

* The property does not depend on the dual that is taken: any right dual, or the left dual, gives
  the same property; it is invariant under isomorphism and passes to the dual object.
* Examples: the unit object; every finite-dimensional vector space; in the pointed category of
  a group, exactly the objects whose label is its own inverse.
* Non-examples: the two non-trivial simple objects of the pointed category of `ℤ/3`.
-/

namespace IsSelfAdjointObjectSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat

/-! ### Independence of the dual -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Any right dual `y` of `x` may be used in place of the chosen one. -/
theorem isSelfAdjointObject_iff_of_exactPairing (x y : C) [HasRightDual x] [ExactPairing x y] :
    IsSelfAdjointObject x ↔ Nonempty (x ≅ y) :=
  ⟨fun ⟨e⟩ => ⟨e ≪≫ rightDualIso HasRightDual.exact inferInstance⟩,
    fun ⟨e⟩ => ⟨e ≪≫ rightDualIso inferInstance HasRightDual.exact⟩⟩

/-- The left dual may be used in place of the right dual. -/
theorem isSelfAdjointObject_iff_leftDual (x : C) [HasRightDual x] [HasLeftDual x] :
    IsSelfAdjointObject x ↔ Nonempty (x ≅ ᘁx) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨leftDualIso (exactPairingCongrRight (X := x) e) HasLeftDual.exact⟩
  · rintro ⟨e⟩
    exact ⟨rightDualIso (exactPairingCongrLeft (Y := x) e) HasRightDual.exact⟩

/-- An object isomorphic to a self-adjoint object is self-adjoint. -/
theorem isSelfAdjointObject_of_iso {x y : C} [HasRightDual x] [HasRightDual y] (e : x ≅ y)
    (h : IsSelfAdjointObject x) : IsSelfAdjointObject y := by
  obtain ⟨f⟩ := h
  exact ⟨e.symm ≪≫ f ≪≫
    rightDualIso HasRightDual.exact (exactPairingCongrLeft (Y := yᘁ) e)⟩

/-- The dual of a self-adjoint object is self-adjoint. -/
theorem isSelfAdjointObject_rightDual (x : C) [HasRightDual x] [HasRightDual xᘁ]
    (h : IsSelfAdjointObject x) : IsSelfAdjointObject xᘁ := by
  obtain ⟨f⟩ := h
  exact isSelfAdjointObject_of_iso f ⟨f⟩

/-- A self-adjoint object is its own dual: it carries an exact pairing with itself. -/
theorem nonempty_exactPairing_self_iff (x : C) [HasRightDual x] :
    IsSelfAdjointObject x ↔ Nonempty (ExactPairing x x) :=
  ⟨fun ⟨e⟩ => ⟨exactPairingCongrRight (X := x) e⟩,
    fun ⟨p⟩ => ⟨rightDualIso p HasRightDual.exact⟩⟩

/-- In a braided category the tensor product of two self-adjoint objects is self-adjoint. -/
theorem isSelfAdjointObject_tensor [BraidedCategory C] (x y : C) [HasRightDual x]
    [HasRightDual y] [HasRightDual (x ⊗ y)] (hx : IsSelfAdjointObject x)
    (hy : IsSelfAdjointObject y) : IsSelfAdjointObject (x ⊗ y) := by
  obtain ⟨f⟩ := hx
  obtain ⟨g⟩ := hy
  exact ⟨tensorIso f g ≪≫ β_ xᘁ yᘁ ≪≫ (rightDualTensorIso x y).symm⟩

/-! ### Examples -/

/-- The unit object is self-adjoint. -/
theorem isSelfAdjointObject_unit [HasRightDual (𝟙_ C)] : IsSelfAdjointObject (𝟙_ C) :=
  (isSelfAdjointObject_iff_of_exactPairing (𝟙_ C) (𝟙_ C)).2 ⟨Iso.refl _⟩

end General

/-- In the fusion category of finite-dimensional vector spaces over a field every object is
self-adjoint: a space and its dual space have the same dimension. -/
theorem isSelfAdjointObject_fgModuleCat (K : Type u) [Field K] (V : FGModuleCat.{u} K) :
    IsSelfAdjointObject V :=
  ⟨(LinearEquiv.ofFinrankEq V (Module.Dual K V) Subspace.dual_finrank_eq.symm).toFGModuleCatIso⟩

/-- In the pointed category of a group `G`, whose simple objects are labelled by the elements
of `G` and whose duals are labelled by the inverses, the self-adjoint objects are those whose
label is its own inverse. -/
theorem isSelfAdjointObject_pointedSkel_iff (k : Type v) [CommRing k] [Nontrivial k]
    (G : Type u) [Group G] (X : PointedSkel k G) :
    IsSelfAdjointObject X ↔ X.as = X.as⁻¹ := by
  constructor
  · rintro ⟨e⟩
    by_contra h
    have h1 : (e.hom ≫ e.inv).1 = 1 := by rw [e.hom_inv_id]; rfl
    rw [PointedSkel.comp_val, PointedSkel.val_eq_zero e.hom h, zero_mul] at h1
    exact zero_ne_one h1
  · intro h
    exact ⟨PointedSkel.scalarIso h 1⟩

/-- Every object of the pointed category of `ℤ/2` is self-adjoint. -/
theorem isSelfAdjointObject_zmod_two (X : PointedSkel ℚ (Multiplicative (ZMod 2))) :
    IsSelfAdjointObject X :=
  (isSelfAdjointObject_pointedSkel_iff ℚ _ X).2 (by
    obtain ⟨g⟩ := X
    revert g
    decide)

/-! ### Non-examples -/

/-- The simple object of the pointed category of `ℤ/3` labelled by `1` is not self-adjoint:
its dual is labelled by `2`. -/
theorem not_isSelfAdjointObject_zmod_three :
    ¬ IsSelfAdjointObject
      (⟨Multiplicative.ofAdd (1 : ZMod 3)⟩ : PointedSkel ℚ (Multiplicative (ZMod 3))) :=
  fun h => absurd ((isSelfAdjointObject_pointedSkel_iff ℚ _ _).1 h) (by decide)

/-- In the pointed category of `ℤ/3` only the unit object is self-adjoint. -/
theorem isSelfAdjointObject_zmod_three_iff (X : PointedSkel ℚ (Multiplicative (ZMod 3))) :
    IsSelfAdjointObject X ↔ X.as = 1 := by
  rw [isSelfAdjointObject_pointedSkel_iff]
  obtain ⟨g⟩ := X
  revert g
  decide

end IsSelfAdjointObjectSanity

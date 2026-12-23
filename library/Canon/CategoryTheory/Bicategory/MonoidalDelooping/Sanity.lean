import Canon.CategoryTheory.Bicategory.MonoidalDelooping
import Canon.TensorCat.VecG
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the delooping of a monoidal category

The whiskerings, the associator and the unitors of the delooping are those of the monoidal
category in the reversed order. For the category `Vec_G^ω` of graded vector spaces the
1-morphisms include the invertible `δ_g`, and `δ_g` followed by `δ_h` is `δ_{hg}`: for two
transpositions of three letters it is not `δ_{gh}`.
-/

namespace CategoryTheory.Bicategory.MonoidalDeloopingSanity

universe v u

open MonoidalOpposite

/-- The delooping has one object; its endomorphisms are the objects and morphisms of `A`, and
composition reverses the tensor product. -/
theorem monoidalDelooping_endomorphisms : ∀ (A : Type u) [Category.{v} A] [MonoidalCategory A],
    ∃ b : MonoidalDelooping A, (∀ a, a = b) ∧
      ∃ e : (b ⟶ b) ≌ A, ∀ X Y : b ⟶ b, Nonempty (e.functor.obj (X ≫ Y) ≅
        MonoidalCategory.tensorObj (e.functor.obj Y) (e.functor.obj X)) := fun A _ _ =>
  ⟨MonoidalDelooping.star A, fun _ => rfl, (mopEquiv A).symm, fun _ _ => ⟨Iso.refl _⟩⟩

/-- The identity 1-morphism is the unit of `A`. -/
theorem monoidalDelooping_id : ∀ (A : Type u) [Category.{v} A] [MonoidalCategory A]
    (b : MonoidalDelooping A),
    ∃ e : (b ⟶ b) ≌ A, Nonempty (e.functor.obj (𝟙 b) ≅ MonoidalCategory.tensorUnit A) :=
  fun A _ _ _ => ⟨(mopEquiv A).symm, ⟨Iso.refl _⟩⟩

/-- Whiskering a 2-morphism by a 1-morphism on the left tensors it with that object on the
right. -/
theorem monoidalDelooping_whiskerLeft {A : Type u} [Category.{v} A] [MonoidalCategory A]
    {a b c : MonoidalDelooping A} (X : a ⟶ b) {Y Z : b ⟶ c} (f : Y ⟶ Z) :
    Quiver.Hom.unmop (C := A) (Bicategory.whiskerLeft X f) =
      MonoidalCategory.whiskerRight (Quiver.Hom.unmop (C := A) f) (unmop (C := A) X) :=
  rfl

/-- Whiskering a 2-morphism by a 1-morphism on the right tensors it with that object on the
left. -/
theorem monoidalDelooping_whiskerRight {A : Type u} [Category.{v} A] [MonoidalCategory A]
    {a b c : MonoidalDelooping A} {X Y : a ⟶ b} (f : X ⟶ Y) (Z : b ⟶ c) :
    Quiver.Hom.unmop (C := A) (Bicategory.whiskerRight f Z) =
      MonoidalCategory.whiskerLeft (unmop (C := A) Z) (Quiver.Hom.unmop (C := A) f) :=
  rfl

/-- The associator is the inverse of the associator of `A` on the three objects in the
reversed order. -/
theorem monoidalDelooping_associator {A : Type u} [Category.{v} A] [MonoidalCategory A]
    {a b c d : MonoidalDelooping A} (X : a ⟶ b) (Y : b ⟶ c) (Z : c ⟶ d) :
    Quiver.Hom.unmop (C := A) (Bicategory.associator X Y Z).hom =
      (MonoidalCategory.associator (unmop (C := A) Z) (unmop (C := A) Y)
        (unmop (C := A) X)).inv :=
  rfl

/-- The left unitor is the right unitor of `A`. -/
theorem monoidalDelooping_leftUnitor {A : Type u} [Category.{v} A] [MonoidalCategory A]
    {a b : MonoidalDelooping A} (X : a ⟶ b) :
    Quiver.Hom.unmop (C := A) (Bicategory.leftUnitor X).hom =
      (MonoidalCategory.rightUnitor (unmop (C := A) X)).hom :=
  rfl

/-- The right unitor is the left unitor of `A`. -/
theorem monoidalDelooping_rightUnitor {A : Type u} [Category.{v} A] [MonoidalCategory A]
    {a b : MonoidalDelooping A} (X : a ⟶ b) :
    Quiver.Hom.unmop (C := A) (Bicategory.rightUnitor X).hom =
      (MonoidalCategory.leftUnitor (unmop (C := A) X)).hom :=
  rfl

/-! ### The delooping of graded vector spaces -/

section VecG

open TensorCat

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The 1-morphism `δ_g` of the delooping of `Vec_G^ω`. -/
abbrev delta (g : G) :
    MonoidalDelooping.star (VecG k ω) ⟶ MonoidalDelooping.star (VecG k ω) :=
  mop (VecG.single k ω g)

/-- `δ_g` followed by `δ_h` is `δ_{hg}`. -/
theorem nonempty_delta_comp_iso (g h : G) :
    Nonempty (unmop (C := VecG k ω) (delta ω g ≫ delta ω h) ≅ VecG.single k ω (h * g)) :=
  ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1⟩

/-- `δ_g` is invertible, with inverse `δ_{g⁻¹}`. -/
theorem nonempty_delta_comp_inv_iso (g : G) :
    Nonempty (unmop (C := VecG k ω) (delta ω g ≫ delta ω g⁻¹) ≅
      MonoidalCategory.tensorUnit (VecG k ω)) :=
  ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (inv_mul_cancel g).symm) fun _ => 1⟩

/-- The objects `δ_g` of two different degrees are not isomorphic. -/
theorem isEmpty_single_iso [Nontrivial k] {g h : G} (hgh : g ≠ h) :
    IsEmpty (VecG.single k ω g ≅ VecG.single k ω h) := by
  refine ⟨fun e => ?_⟩
  have h1 : VecG.mat (e.hom ≫ e.inv) PUnit.unit PUnit.unit = 1 := by
    rw [e.hom_inv_id, VecG.mat_id, Matrix.one_apply_eq]
  rw [VecG.mat_comp_apply, Finset.sum_eq_zero fun j _ => by
    rw [VecG.mat_eq_zero e.hom hgh, zero_mul]] at h1
  exact zero_ne_one h1

/-- In the delooping of the graded vector spaces of the symmetric group on three letters,
`δ_g` followed by `δ_h`, for the transpositions `g = (0 1)` and `h = (1 2)`, is not
`δ_{gh}`. -/
theorem isEmpty_delta_comp_iso_perm :
    IsEmpty (unmop (C := VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
        (delta 1 (Equiv.swap 0 1) ≫ delta 1 (Equiv.swap 1 2)) ≅
      VecG.single ℚ 1 (Equiv.swap 0 1 * Equiv.swap 1 2)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := nonempty_delta_comp_iso
    (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) (Equiv.swap 0 1) (Equiv.swap 1 2)
  exact (isEmpty_single_iso (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)
    (by decide)).false (e'.symm ≪≫ e)

end VecG

end CategoryTheory.Bicategory.MonoidalDeloopingSanity

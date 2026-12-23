/-
Monoidal homomorphisms and homotopy categories.
-/
import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal

/-!
# Functors of homotopy categories

A pseudofunctor carries isomorphic 1-cells to isomorphic 1-cells, so it gives a functor of homotopy
categories.  That of a monoidal homomorphism is a monoidal functor: its modifications become the
equations of one.

## Main definitions

* `CategoryTheory.Bicategory.Ho.functor`: the functor.
* `CategoryTheory.Bicategory.Ho.coreMonoidal`: its monoidal structure.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.Ho

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The functor of homotopy categories of a pseudofunctor. -/
def functor (F : A ⥤ᵖ B) : Ho A ⥤ Ho B where
  obj X := ⟨F.obj X.as⟩
  map := _root_.Quotient.map F.map fun _ _ ⟨i⟩ => ⟨F.map₂Iso i⟩
  map_id X := homMk_congr (F.mapId X.as)
  map_comp f g := by
    obtain ⟨f, rfl⟩ := exists_homMk_eq f
    obtain ⟨g, rfl⟩ := exists_homMk_eq g
    exact homMk_congr (F.mapComp f g)

variable {C : MonoidalBicategory A} {C' : MonoidalBicategory B}

/-- The functor of a monoidal homomorphism is monoidal. -/
@[reducible]
def coreMonoidal (H : MonoidalHomomorphism C C') :
    letI := monoidalCategory C
    letI := monoidalCategory C'
    (functor H.toPseudofunctor).CoreMonoidal :=
  letI := monoidalCategory C
  letI := monoidalCategory C'
  { εIso := isoMk H.ι.hom H.ι.inv H.ι.unit.symm H.ι.counit
    μIso := fun X Y => isoMk (H.χ.hom.app (X.as, Y.as)) (H.χ.inv.app (X.as, Y.as))
      (H.χ.appEquivalence (X.as, Y.as)).unit.symm (H.χ.appEquivalence (X.as, Y.as)).counit
    μIso_hom_natural_left := fun {X Y} f X' => by
      obtain ⟨f, rfl⟩ := exists_homMk_eq f
      exact homMk_congr (whiskerRightIso (C'.tensorHomIso (Iso.refl _) (H.mapId X'.as).symm) _ ≪≫
        tensorComparisonNat H.χ.hom f (𝟙 X'.as))
    μIso_hom_natural_right := fun {X Y} X' f => by
      obtain ⟨f, rfl⟩ := exists_homMk_eq f
      exact homMk_congr (whiskerRightIso (C'.tensorHomIso (H.mapId X'.as).symm (Iso.refl _)) _ ≪≫
        tensorComparisonNat H.χ.hom (𝟙 X'.as) f)
    associativity := fun X Y Z => homMk_congr (H.ω X.as Y.as Z.as)
    left_unitality := fun X => homMk_congr (H.γ X.as)
    right_unitality := fun X => homMk_congr (H.δ X.as).symm }

end CategoryTheory.Bicategory.Ho

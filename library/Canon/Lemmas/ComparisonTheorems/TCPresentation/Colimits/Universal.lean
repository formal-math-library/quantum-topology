/-
Universal cocones in a bicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Bicolimit
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.PseudofunctorArrow

/-!
# Universal cocones

A cocone under a diagram in a bicategory is universal if composition with it is an equivalence from
the groupoid of 1-cells out of its vertex to the groupoid of cocones.

* `ComparisonTheorems.TCPresentation.constPseudofunctor`: the constant diagrams.
* `ComparisonTheorems.TCPresentation.Diagrams.IsUniversal`: universal cocones.
* `ComparisonTheorems.TCPresentation.Diagrams.IsBicolimit.isUniversal`: bicolimit cocones are universal.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable (K : SSet.{u}) (B : Type v) [Bicategory.{w, w'} B]

open Diagrams in
/-- The constant diagrams of shape `K`, as a pseudofunctor. -/
def constPseudofunctor : Pseudofunctor B (Diagrams K B) where
  obj := const K
  map := constMap K
  map₂ := constHom K
  map₂_id _ := modification_ext fun _ => rfl
  map₂_comp _ _ := modification_ext fun _ => rfl
  mapId x := isoMk (fun _ => Iso.refl (𝟙 x)) fun _ => by
    have h : 𝟙 x ◁ 𝟙 (𝟙 x) ≫ (ρ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).inv =
        ((λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv) ≫ 𝟙 (𝟙 x) ▷ 𝟙 x := by
      bicategory
    exact h
  mapComp f g := (constComp K (Iso.refl (f ≫ g))).symm
  map₂_whisker_left f _ _ η := modification_ext fun _ => by
    have h : f ◁ η = 𝟙 _ ≫ f ◁ η ≫ 𝟙 _ := by simp
    exact h
  map₂_whisker_right η h := modification_ext fun _ => by
    have h : η ▷ h = 𝟙 _ ≫ η ▷ h ≫ 𝟙 _ := by simp
    exact h
  map₂_associator f g h := modification_ext fun _ => by
    have h : (α_ f g h).hom = 𝟙 _ ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h) ≫ 𝟙 _ := by
      simp
    exact h
  map₂_left_unitor f := modification_ext fun _ => by
    have h : (λ_ f).hom = 𝟙 _ ≫ 𝟙 (𝟙 _) ▷ f ≫ (λ_ f).hom := by simp
    exact h
  map₂_right_unitor f := modification_ext fun _ => by
    have h : (ρ_ f).hom = 𝟙 _ ≫ f ◁ 𝟙 (𝟙 _) ≫ (ρ_ f).hom := by simp
    exact h

namespace Diagrams

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {X : Diagrams K B} {Z : B}

/-- A cocone under `X` is *universal* if composition with it is an equivalence from the groupoid of
1-cells out of its vertex to the groupoid of cocones. -/
abbrev IsUniversal (F : X ⟶ const K Z) : Prop :=
  IsUniversalFor (constPseudofunctor K B) F

/-- Bicolimit cocones are universal. -/
theorem IsBicolimit.isUniversal {F : X ⟶ const K Z} (hF : IsBicolimit F) : IsUniversal F where
  exists_iso {W} G := by
    have := hF W
    exact ⟨(post F W).objPreimage G, ⟨(post F W).objObjPreimageIso G⟩⟩
  bijective {W} g g' := by
    have := hF W
    exact (Functor.FullyFaithful.ofFullyFaithful (post F W)).isoEquiv.bijective

/-- The 2-cell on an edge of the composite of a cocone and a 1-cell. -/
theorem cell_comp_constMap (F : X ⟶ const K Z) {W : B} (g : Z ⟶ W) {x y : K _⦋0⦌} (e : Edge x y) :
    (cell (F ≫ constMap K g) e).hom = (α_ (X.as.map e) (leg F y) g).inv ≫ (cell F e).hom ▷ g := by
  have key : ∀ n : X.as.map e ≫ leg F y ≅ leg F x ≫ 𝟙 Z,
      ((α_ (X.as.map e) (leg F y) g).inv ≫ n.hom ▷ g ≫ (α_ (leg F x) (𝟙 Z) g).hom ≫
        leg F x ◁ ((λ_ g).hom ≫ (ρ_ g).inv) ≫ (α_ (leg F x) g (𝟙 W)).inv) ≫
          (ρ_ (leg F x ≫ g)).hom =
        (α_ (X.as.map e) (leg F y) g).inv ≫ (n.hom ≫ (ρ_ (leg F x)).hom) ▷ g := fun n => by
    simp
  exact key (F.naturality e)

end Diagrams

end ComparisonTheorems.TCPresentation

import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The triangle of an evaluation is a counit

For an exact pairing of objects under the units, the tight arrow into the dual object, beside
the object and followed by the evaluation, is restricted by the identity of the object after a
tight arrow, and restricts itself only along invertible cells as soon as its restrictions are
those of the tight arrow.  So it is the counit of an adjunction.

## Main results

* `FusionFieldTheory.UnderUnits.whiskerRight_evaluation_injective`: transposition is injective.
* `FusionFieldTheory.UnderUnits.isRestriction_id_evaluation`: the identity restricts it.
* `FusionFieldTheory.UnderUnits.exists_adjunction_evaluation`: it is a counit.
-/

universe u

open CategoryTheory MonoidalCategory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

section Transposition

variable {M : Type*} [Category M] [MonoidalCategory M] {Z Y : M} [ExactPairing Z Y]

/-- An arrow out of the unit is determined by its transpose. -/
theorem whiskerRight_evaluation_injective {s t : 𝟙_ M ⟶ Y}
    (h : s ▷ Z ≫ ε_ Z Y = t ▷ Z ≫ ε_ Z Y) : s = t := by
  have key : ∀ f : 𝟙_ M ⟶ Y,
      tensorRightHomEquiv (𝟙_ M) Z Y (𝟙_ M) (f ▷ Z ≫ ε_ Z Y) = f ≫ (λ_ Y).inv := fun f ↦
    calc _ = 𝟙 _ ⊗≫ (𝟙_ M ◁ η_ Z Y ≫ f ▷ (Z ⊗ Y)) ⊗≫ ε_ Z Y ▷ Y := by
          dsimp [tensorRightHomEquiv]; monoidal
      _ = f ⊗≫ (Y ◁ η_ Z Y ⊗≫ ε_ Z Y ▷ Y) := by rw [whisker_exchange]; monoidal
      _ = f ≫ (λ_ Y).inv := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have := congrArg (tensorRightHomEquiv (𝟙_ M) Z Y (𝟙_ M)) h
  rw [key, key] at this
  exact (cancel_mono _).1 this

/-- The zigzag with an arrow into the pair in place of the coevaluation. -/
theorem zigzag_tensorHom (tz : 𝟙_ M ⟶ Z) (ty : 𝟙_ M ⟶ Y) :
    (λ_ Z).inv ≫ ((λ_ (𝟙_ M)).inv ≫ (tz ⊗ₘ ty)) ▷ Z ≫ (α_ Z Y Z).hom ≫ Z ◁ ε_ Z Y ≫
        (ρ_ Z).hom =
      ((λ_ Z).inv ≫ ty ▷ Z ≫ ε_ Z Y) ≫ tz := by
  calc _ = (λ_ Z).inv ⊗≫ 𝟙_ M ◁ (ty ▷ Z) ⊗≫ (tz ▷ (Y ⊗ Z) ≫ Z ◁ ε_ Z Y) ⊗≫ 𝟙 _ := by
        rw [tensorHom_def']; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [MonoidalCategory M] in
/-- An isomorphism in the middle of a conjugated composite drops out. -/
private theorem conj_comp_eq {A B E F G H : M} (f : A ⟶ B) (f' : G ⟶ H) (r : B ⟶ E) (i : E ≅ F)
    (s : E ⟶ G) : (f ≫ r ≫ s) ≫ f' = (f ≫ r ≫ i.hom) ≫ i.inv ≫ s ≫ f' := by
  simp

end Transposition

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  {hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m'}
  {Z Y W : gammaLevel (diagram hU) 1} [ExactPairing Z Y]

/-- The identity restricts the evaluation triangle followed by a tight arrow. -/
theorem isRestriction_id_evaluation {tz : 𝟙_ (gammaLevel (diagram hU) 1) ⟶ Z}
    {ty : 𝟙_ (gammaLevel (diagram hU) 1) ⟶ Y} (hz : BicatCoslice.IsTight tz)
    (hy : BicatCoslice.IsTight ty) :
    BicatCoslice.IsRestriction (𝟙 Z) (((λ_ Z).inv ≫ ty ▷ Z ≫ ε_ Z Y) ≫ tz) := by
  have hstrong : BicatCoslice.IsTight (λ_ (𝟙_ (gammaLevel (diagram hU) 1))).inv :=
    (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ (Iso.isIso_inv _)).isTight
  have h := BicatCoslice.isRestriction_of_isTight (isInvertible_hom_unitObj hU) (η_ Z Y)
    (hstrong.comp (isTight_tensor hU hz hy))
  have h' := ((isRestriction_tensor hU h (BicatCoslice.IsRestriction.refl (𝟙 Z))).comp_left
    (λ_ Z).inv).comp_right ((α_ Z Y Z).hom ≫ Z ◁ ε_ Z Y ≫ (ρ_ Z).hom)
  have e₁ : ((λ_ Z).inv ≫ η_ Z Y ▷ Z) ≫ (α_ Z Y Z).hom ≫ Z ◁ ε_ Z Y ≫ (ρ_ Z).hom = 𝟙 Z := by
    simp
  have e₂ := (Category.assoc _ _ _).trans (zigzag_tensorHom (Z := Z) tz ty)
  exact (congrArg₂ BicatCoslice.IsRestriction e₁ e₂).mp h'

/-- **The evaluation triangle is a counit**, beside an isomorphism, when it restricts itself
only along invertible cells. -/
theorem exists_adjunction_evaluation {tz : 𝟙_ (gammaLevel (diagram hU) 1) ⟶ Z}
    {ty : 𝟙_ (gammaLevel (diagram hU) 1) ⟶ Y} (hz : BicatCoslice.IsTight tz)
    (hy : BicatCoslice.IsTight ty) (φ : Z ≅ Z)
    (i : 𝟙_ (gammaLevel (diagram hU) 1) ≅ (base (U := U) oneLabel : gammaLevel (diagram hU) 1))
    {g : Z.obj ⟶ U oneLabel} {c : Z.hom ≫ g ⟶ 𝟙 (U oneLabel)}
    (hgc : φ.hom ≫ ((λ_ Z).inv ≫ ty ▷ Z ≫ ε_ Z Y) ≫ i.hom =
      (BicatCoslice.homMk (X := Z) (Y := base (U := U) oneLabel) g c :
        Z ⟶ (base (U := U) oneLabel : gammaLevel (diagram hU) 1)))
    (hinj : ∀ η : g ⟶ g, Bicategory.whiskerLeft Z.hom η ≫ c = c → IsIso η) :
    ∃ adj : Bicategory.Adjunction g Z.hom, adj.counit = c := by
  refine BicatCoslice.exists_adjunction_of_isRestriction_id (X := Z)
    (s := i.inv ≫ tz ≫ φ.inv) ?_ ?_ hinj
  · exact ((@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ i.isIso_inv).isTight).comp
      (hz.comp (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ φ.isIso_inv).isTight)
  · have e₁ : (φ.hom ≫ 𝟙 Z) ≫ φ.inv = 𝟙 Z := by simp
    have e₂ : (φ.hom ≫ ((λ_ Z).inv ≫ ty ▷ Z ≫ ε_ Z Y) ≫ tz) ≫ φ.inv =
        (φ.hom ≫ ((λ_ Z).inv ≫ ty ▷ Z ≫ ε_ Z Y) ≫ i.hom) ≫ i.inv ≫ tz ≫ φ.inv :=
      conj_comp_eq φ.hom φ.inv _ i tz
    exact (congrArg₂ BicatCoslice.IsRestriction e₁ (e₂.trans (congrArg (· ≫ _) hgc))).mp
      (((isRestriction_id_evaluation hz hy).comp_left φ.hom).comp_right φ.inv)

end FusionFieldTheory.UnderUnits

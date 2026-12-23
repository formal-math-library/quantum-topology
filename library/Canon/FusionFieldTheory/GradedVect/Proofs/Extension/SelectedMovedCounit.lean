/-
The moved counit at selected loops closes the unit.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.GradedVect
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedFixed
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedUpper
import Canon.Lemmas.FusionFieldTheory.Dualizable.LevelOne

/-!
# The moved counit at selected loops

Let loops select the cells of the first short edge closed by the counit over the labels with fixed
non-zero morphisms into `Y`, and only `j` has these among the labels of value at most one. If the
upper side, a counit moved by a symmetry of the circle, is selected by every loop, it is over the
functional of `j`, so it closes the unit to the identity.

## Main results

* `FusionFieldTheory.Extension.unit_comp_movedCounit_eq_id_of_selection`: **the sides at selected
  loops are inverse.**
-/

open CategoryTheory Simplicial Opposite Module HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace TensorCat CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (TCReading HasEdgesIn EdgeClasses separableEdges)
open FusionFieldTheory.Powers
open MonoidalCategoryStruct (tensorUnit)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  {Fc : Set (EdgeClasses A)} (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMAK : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {R : TCReading k (LabelBicat hN oneLabel)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E} {a b : LabelBicat hM oneLabel} {f₁ : a ⟶ b} {f₂ : b ⟶ a}

include P hD hFc hι in
/-- **The sides at selected loops are inverse.** Let `V` be the functional of `Y`, closed to the
identity by the cap, and a cell `ψ` over the conjugate of `V`. A counit moved by a symmetry of
`ψ`, which every loop selects, closes the unit to the identity. -/
theorem unit_comp_movedCounit_eq_id_of_selection
    (e₀ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a) (R.pt (vect k)))
    (e₁ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b) (R.pt E))
    (j₁ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
      (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₂ ≅
      e₁.hom ≫ R.one T.evaluation ≫ e₀.inv)
    {adjc : R.one c ⊣ R.one T.evaluation} {adj' : R.one T.evaluation ⊣ R.one c} {adjU : f₁ ⊣ f₂}
    (hU : (targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ adjU.unit ≫
        (conjugateMapCompIso (targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel) e₀ e₁ j₁ j₂).hom =
      ((targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a).hom ≫
        e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adjc.unit ▷ e₀.inv))
    {adjF : f₂ ⊣ f₁}
    (hadjF : (targetMap hM hN
        (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ adjF.counit =
      (conjugateMapCompIso (targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel) e₀ e₁ j₁ j₂).hom ≫
        e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫ ((targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a).inv)
    {V : R.one c ≫ R.one T.evaluation ⟶ 𝟙 (R.pt (vect k))} {Y : c ⟶ c}
    (hY : R.two Y ▷ R.one T.evaluation ≫ adj'.counit = V) (hcap : adjc.unit ≫ V = 𝟙 _)
    (hone : ∀ adj₁ : R.one c ⊣ R.one T.evaluation,
      (∀ f : regular (vect k) ⟶ regular (vect k),
        adj₁.unit ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      adj₁.unit ≫ V = 𝟙 _)
    {I : Type*} (θA : I → (Y ⟶ Y)) {j : c ⟶ c} (σ : j ⟶ Y) [IsSplitMono σ]
    {f₀ : regular (vect k) ⟶ regular (vect k)}
    (hf₀ : adjc.unit ≫ R.two j ▷ R.one T.evaluation ≫ adj'.counit =
      (R.unit (vect k)).inv ≫ R.two f₀ ≫ (R.unit (vect k)).hom)
    (hne : finrank k ((show FGModuleCat.{0} k from
      f₀.toFunctor.obj (tensorUnit (FGModuleCat.{0} k)))) ≠ 0)
    (huniq : ∀ (l : c ⟶ c) (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one T.evaluation),
      (∀ {X : c ⟶ c} (τ : l ⟶ X), τ ≠ 0 → IsSplitMono τ) →
      (∀ f : regular (vect k) ⟶ regular (vect k),
        η ≫ R.two l ▷ R.one T.evaluation ≫ adj'.counit =
            (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      (∀ f : regular (vect k) ⟶ regular (vect k),
        η ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (tensorUnit (FGModuleCat.{0} k)))) ≤ 1) →
      (∀ g, ∃ τ : l ⟶ Y, τ ≠ 0 ∧ τ ≫ θA g = τ) → Nonempty (l ≅ j))
    {g₀ : a ⟶ a} (β : g₀ ≅ f₁ ≫ f₂)
    {v : I → ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map g₀ ⟶
      𝟙 ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).obj a))}
    (hloops : ∀ g (κ : f₁ ⟶ f₁) (l : c ⟶ c),
      (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ κ ≫
          j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv →
        HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map₂
            (β.hom ≫ κ ▷ f₂ ≫ adjF.counit) ≫ ((targetMap hM hMK
              (constantModel circle (D ⋙ truncation 2 1)) oneLabel).mapId a).hom) (v g) →
        ∃ τ : l ⟶ Y, τ ≠ 0 ∧ τ ≫ θA g = τ)
    {x : a ⟶ a} {ψ : f₁ ≫ f₂ ⟶ x}
    (t : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map x ≅
      e₀.hom ≫ 𝟙 _ ≫ e₀.inv)
    (hψ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ ψ ≫
        t.hom = (conjugateMapCompIso (targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel) e₀ e₁ j₁ j₂).hom ≫
            e₀.hom ◁ (V ▷ e₀.inv))
    {θ : f₁ ≫ f₂ ⟶ f₁ ≫ f₂} [IsIso θ] (hθ : θ ≫ ψ = ψ) {adj₂ : f₂ ⊣ f₁}
    {g : a ⟶ a} (γ : g ≅ g₀) {K : g ⟶ 𝟙 a} (hK : γ.inv ≫ K = β.hom ≫ θ ≫ adj₂.counit)
    (hsel : ∀ i, HasTwoCells hMAK
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
      ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map₂ γ.hom ≫ v i)
      ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map₂ K ≫
        ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).mapId a).hom)) :
    adjU.unit ≫ θ ≫ adj₂.counit = 𝟙 (𝟙 a) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product T hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have hs := Dualizable.exists_eq_smul_id_product T hV.scalar
    (Dualizable.exists_eq_smul_id_mop hV.scalar)
  let F := targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel
  have : (F.mapFunctor a a).Faithful :=
    (full_faithful_modelMap (fun n K => (hι n _).1) (Dualizable.containsArrows_part hι) a a).2
  have hj : adjc.unit ≫ R.two j ▷ R.one T.evaluation ≫ adj'.counit = 𝟙 _ :=
    Boundary.unit_comp_functional_eq_id R σ (by rw [hY, hcap]) hf₀ hne
  refine Boundary.unit_comp_movedCounit_eq_id R T F e₀ e₁ j₁ j₂ hj hU ?_
  exact Boundary.map₂_movedCounit_eq_of_selected R T F e₀ e₁ j₁ j₂ hE hs hV.scalar adjc adj'
    (Fixed := fun l => ∀ g, ∃ τ : l ⟶ Y, τ ≠ 0 ∧ τ ≫ θA g = τ) hone huniq hadjF t hψ θ hθ adj₂
    fun l hl g' => exists_fixed_of_selected P hD hFc hι e₀ e₁ j₁ j₂ hadjF β
      (Fixed := fun l => ∃ τ : l ⟶ Y, τ ≠ 0 ∧ τ ≫ θA g' = τ) (hloops g') γ hK rfl (hsel g') hl

end FusionFieldTheory.Extension

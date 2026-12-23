/-
Morphisms fixed by the loops at a cell which they select.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection

/-!
# What the upper side fixes

Between constant edges in the power of a part having two different arrows is symmetric. So when
loops select the cells of the first short edge closed by the counit exactly over the labels with
fixed non-zero morphisms, and a cell over the conjugate of the functional of a label is selected
by a loop, read along an invertible cell of the long edge, that label has such a morphism.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_constant_symm`: symmetry between constant edges.
* `FusionFieldTheory.Extension.exists_fixed_of_selected`: **the fixed morphism.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace TensorCat CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (TCReading HasEdgesIn EdgeClasses separableEdges)
open FusionFieldTheory.Powers
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  {Fc : Set (EdgeClasses A)} (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMAK : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}

include P hD hFc hι in
/-- **Symmetry.** Between constant edges in a power of a part having two different arrows is
symmetric. -/
theorem hasTwoCells_constant_symm {a : LabelBicat hM oneLabel} {f g : a ⟶ a}
    {p q : (targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map f ⟶
      (targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map g}
    (h : HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) p q) :
    HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) q p := by
  let S := targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel
  obtain ⟨x, Ψ₀, Ψ, -, h₀s, h₁, ⟨e⟩, -, hrel⟩ :=
    exists_constantSelection circle hD (hM := hM) (hMK := hMK) (hMAK := hMAK)
      (hMA := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
        (isSymmetricMonoidalComplete_fixLast hD ⦋1⦌)) a
  let κ := homSpaceMap ((constantFamilies circle D).app oneLabel) x x
  have himage : ∀ r : a ⟶ a, ∃ x₀, Nonempty (Ψ.obj (hoCat.mk (objMap κ x₀)) ≅ S.map r) := by
    intro r
    obtain ⟨x₀, hx₀⟩ := hoCat.mk_bijective.2 (Ψ₀.objPreimage r)
    exact ⟨x₀, ⟨(e.app (hoCat.mk x₀)).symm ≪≫ (S.mapFunctor a a).mapIso
      (eqToIso (congrArg Ψ₀.obj hx₀) ≪≫ Ψ₀.objObjPreimageIso r)⟩⟩
  obtain ⟨x₀, ⟨i⟩⟩ := himage f
  obtain ⟨y₀, ⟨j⟩⟩ := himage g
  have hX := isCompleteNFoldSegal_homSpace
    ((isSymmetricMonoidalComplete_powerTarget circle hD).2 oneLabel)
    (objMap ((constantFamilies circle D).app oneLabel) x)
    (objMap ((constantFamilies circle D).app oneLabel) x)
  obtain ⟨P₀, rfl⟩ := exists_map_homMk_eq hX Ψ i j p
  obtain ⟨Q₀, rfl⟩ := exists_map_homMk_eq hX Ψ i j q
  have hz := fun p q => fixed_and_symm_powerTarget_part P hD hFc hι x x x₀ y₀ p q
  exact (hasTwoCells_conj_iff _ _ i j _ _).2 ((hrel _ _ (hz _ _).1).2
    ((hz _ _).2 ((hrel _ _ (hz _ _).1).1 ((hasTwoCells_conj_iff _ _ i j _ _).1 h))))

variable {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {R : TCReading k (LabelBicat hN oneLabel)}
  {E : FinTensorCat.{0, 0, 1} k} {c : FinBimodCat k (FinTensorCat.vect k) E}
  {ev : FinBimodCat k E (FinTensorCat.vect k)}
  {a b : LabelBicat hM oneLabel} {f₁ : a ⟶ b} {f₂ : b ⟶ a}

include P hD hFc hι in
/-- **The fixed morphism.** Let the cells of the first short edge closed by the counit be selected
by `v` exactly over the labels with `Fixed`, and let `γ` carry `v` to a cell selecting one over
`n` along the long edge. A label whose functional is under `n` is then `Fixed`. -/
theorem exists_fixed_of_selected
    (e₀ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
        (R.pt (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b) (R.pt E))
    (j₁ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
      (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₂ ≅
      e₁.hom ≫ R.one ev ≫ e₀.inv)
    {adj' : R.one ev ⊣ R.one c} {adjF : f₂ ⊣ f₁}
    (hadjF : (targetMap hM hN
        (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ adjF.counit =
      (conjugateMapCompIso (targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel) e₀ e₁ j₁ j₂).hom ≫
        e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫ ((targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a).inv)
    {g g' : a ⟶ a} (β : g ≅ f₁ ≫ f₂)
    {v : (targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map g ⟶
      𝟙 ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).obj a)}
    {Fixed : (c ⟶ c) → Prop}
    (hloops : ∀ (κ : f₁ ⟶ f₁) (l : c ⟶ c),
      (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ κ ≫
          j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv →
        HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map₂
            (β.hom ≫ κ ▷ f₂ ≫ adjF.counit) ≫ ((targetMap hM hMK
              (constantModel circle (D ⋙ truncation 2 1)) oneLabel).mapId a).hom) v → Fixed l)
    {n : f₁ ≫ f₂ ⟶ 𝟙 a} (γ : g' ≅ g) {K : g' ⟶ 𝟙 a} (hK : γ.inv ≫ K = β.hom ≫ n)
    {v' : (targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map g' ⟶
      𝟙 ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).obj a)}
    (hv : (targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map₂ γ.hom ≫
      v = v')
    (hsel : HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) v'
      ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).map₂ K ≫
        ((targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel).mapId a).hom))
    {l : c ⟶ c}
    (hl : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ n =
      (conjugateMapCompIso (targetMap hM hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel) e₀ e₁ j₁ j₂).hom ≫
        e₀.hom ◁ ((R.two l ▷ R.one ev ≫ adj'.counit) ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫
          e₀.unit.inv ≫ ((targetMap hM hN
            (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a).inv) :
    Fixed l := by
  let F := targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel
  let S := targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel
  have : (F.mapFunctor a b).Full :=
    (full_faithful_modelMap (fun n K => (hι n _).1) (Dualizable.containsArrows_part hι) a b).1
  obtain ⟨κ, hκ⟩ : ∃ κ : f₁ ⟶ f₁,
      F.map₂ κ = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv ≫ j₁.inv :=
    (F.mapFunctor a b).map_surjective _
  have hκ' : F.map₂ κ ≫ j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv :=
    (congrArg (· ≫ j₁.hom) hκ).trans (by simp)
  have hn : κ ▷ f₂ ≫ adjF.counit = n :=
    eq_of_map₂_modelMap_eq (fun n K => (hι n _).1) (Dualizable.containsArrows_part hι)
      (hN := hN) ((map₂_whiskerRight_counit F e₀ e₁ j₁ j₂ hadjF hκ').trans hl.symm)
  refine hloops κ l hκ' ?_
  rw [hn, ← hK]
  let Γ := S.map₂Iso γ
  let J := S.mapId a
  have e : S.map₂ (γ.inv ≫ K) ≫ J.hom = Γ.inv ≫ S.map₂ K ≫ J.hom := by simp [Γ]
  have hv' : v = Γ.inv ≫ v' := by rw [← hv]; exact (Γ.inv_hom_id_assoc v).symm
  rw [e, hv', ← Iso.symm_hom Γ]
  refine (hasTwoCells_comp_iff _ _ Γ.symm _ _).2 ?_
  refine (hasTwoCells_comp_right_iff _ _ J.symm _ _).1 ?_
  have h := (hasTwoCells_comp_right_iff (hAR := hMAK) _ _ J.symm _ _).2 hsel
  exact hasTwoCells_constant_symm P hD hFc hι h

end FusionFieldTheory.Extension

/-
2-morphisms over the circle as a fibred equaliser.
-/
import Canon.FusionFieldTheory.Proofs.Powers.Circle
import Canon.Lemmas.FusionFieldTheory.Powers.EqualizerHoCat
import Canon.FusionFieldTheory.Proofs.Core.Endpoints

/-!
# Morphisms over the circle

The 2-morphisms of the circle power of a complete 3-fold Segal space form a fibred equaliser of
two equivalences onto those at the base point.

* `FusionFieldTheory.exists_circle_fork`: the 2-morphisms over the circle as a fibred equaliser.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (evalPower)

noncomputable section

namespace FusionFieldTheory

/-- A fibred equaliser of two equivalences gives one between the spaces of arrows. -/
theorem exists_fork_homSpace {P L X : NUpleSimplicialSpace.{0} 2} {r : P ⟶ L} {e₀ e₁ : L ⟶ X}
    {b : P ⟶ X} (h₀ : r ≫ e₀ = b) (h₁ : r ≫ e₁ = b)
    (h : ∀ j, IsFibredEqualizer (r.app j) (e₀.app j) (e₁.app j)) (hL : IsCompleteNFoldSegal L)
    (hX : IsCompleteNFoldSegal X) (w₀ : ∀ M, IsWeakEquivalence (e₀.app M))
    (w₁ : ∀ M, IsWeakEquivalence (e₁.app M)) {f g : P.Obj} {f₀ g₀ : X.Obj}
    (hf : objMap b f = f₀) (hg : objMap b g = g₀) :
    ∃ (L' : NUpleSimplicialSpace.{0} 1) (r' : P.homSpace f g ⟶ L')
      (E₀ E₁ : L' ⟶ X.homSpace f₀ g₀),
      r' ≫ E₀ = homSpaceMapOfEq b hf hg ∧ r' ≫ E₁ = homSpaceMapOfEq b hf hg ∧
      (∀ j, IsFibredEqualizer (r'.app j) (E₀.app j) (E₁.app j)) ∧
      IsSegalSpace L'.zeroSlice ∧ (∀ M, SSet.KanComplex (L'.obj M)) ∧
      (hoCat.map E₀).IsEquivalence ∧ (hoCat.map E₁).IsEquivalence := by
  have hf₀ : objMap e₀ (objMap r f) = f₀ := (congrArg (fun k ↦ objMap k f) h₀).trans hf
  have hg₀ : objMap e₀ (objMap r g) = g₀ := (congrArg (fun k ↦ objMap k g) h₀).trans hg
  have hf₁ : objMap e₁ (objMap r f) = f₀ := (congrArg (fun k ↦ objMap k f) h₁).trans hf
  have hg₁ : objMap e₁ (objMap r g) = g₀ := (congrArg (fun k ↦ objMap k g) h₁).trans hg
  exact ⟨L.homSpace (objMap r f) (objMap r g), homSpaceMapOfEq r (x := f) (y := g) rfl rfl,
    homSpaceMapOfEq e₀ hf₀ hg₀, homSpaceMapOfEq e₁ hf₁ hg₁,
    (homSpaceMapOfEq_comp r e₀ rfl rfl hf₀ hg₀ ((congrArg (fun k ↦ objMap k f) h₀).trans hf)
      ((congrArg (fun k ↦ objMap k g) h₀).trans hg)).symm.trans
        (homSpaceMapOfEq_congr h₀ _ _ hf hg),
    (homSpaceMapOfEq_comp r e₁ rfl rfl hf₁ hg₁ ((congrArg (fun k ↦ objMap k f) h₁).trans hf)
      ((congrArg (fun k ↦ objMap k g) h₁).trans hg)).symm.trans
        (homSpaceMapOfEq_congr h₁ _ _ hf hg),
    isFibredEqualizer_homSpaceMapOfEq h rfl rfl hf₀ hg₀ hf₁ hg₁,
    (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hL _ _)).1,
    kanComplex_homSpace_obj (fun N ↦ hL.2.1 N.unop) _ _,
    Core.isEquivalence_map_homSpaceMapOfEq hL hX w₀ hf₀ hg₀,
    Core.isEquivalence_map_homSpaceMapOfEq hL hX w₁ hf₁ hg₁⟩

variable {Y : NUpleSimplicialSpace.{0} 3}
  {x y : NUpleSimplicialSpace.Obj (Y ⋙ ihom circle)} {x₀ y₀ : Y.Obj}
  (hx : objMap (evalPower Y circleBase) x = x₀) (hy : objMap (evalPower Y circleBase) y = y₀)
  {f g : (homSpace (Y ⋙ ihom circle) x y).Obj} {f₀ g₀ : (Y.homSpace x₀ y₀).Obj}
  (hf : objMap (homSpaceMapOfEq (evalPower Y circleBase) hx hy) f = f₀)
  (hg : objMap (homSpaceMapOfEq (evalPower Y circleBase) hx hy) g = g₀)

/-- The values at the base point of the 2-morphisms over the circle. -/
abbrev baseValue : hoCat ((homSpace (Y ⋙ ihom circle) x y).homSpace f g) ⥤
    hoCat ((Y.homSpace x₀ y₀).homSpace f₀ g₀) :=
  hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (evalPower Y circleBase) hx hy) hf hg)

/-- The 2-morphisms over the circle form a fibred equaliser of two equivalences onto those at
the base point. -/
theorem exists_circle_fork (hY : IsCompleteNFoldSegal Y) :
    ∃ (L : NUpleSimplicialSpace.{0} 1)
      (r : (homSpace (Y ⋙ ihom circle) x y).homSpace f g ⟶ L)
      (E₀ E₁ : L ⟶ (Y.homSpace x₀ y₀).homSpace f₀ g₀),
      r ≫ E₀ = homSpaceMapOfEq (homSpaceMapOfEq (evalPower Y circleBase) hx hy) hf hg ∧
      r ≫ E₁ = homSpaceMapOfEq (homSpaceMapOfEq (evalPower Y circleBase) hx hy) hf hg ∧
      (∀ j, IsFibredEqualizer (r.app j) (E₀.app j) (E₁.app j)) ∧
      IsSegalSpace L.zeroSlice ∧ (∀ M, SSet.KanComplex (L.obj M)) ∧
      (hoCat.map E₀).IsEquivalence ∧ (hoCat.map E₁).IsEquivalence := by
  have hev : ∀ i, circleRestrict Y ≫ pathUple.ev Y i = evalPower Y circleBase := fun i ↦
    (circleRestrict_evalPower Y i).symm ▸ rfl
  have hr : ∀ (i : Fin 2) (z : NUpleSimplicialSpace.Obj (Y ⋙ ihom circle)),
      objMap (pathUple.ev Y i) (objMap (circleRestrict Y) z) =
        objMap (evalPower Y circleBase) z := fun i z ↦ congrArg (fun k ↦ objMap k z) (hev i)
  have hx' := fun i ↦ (hr i x).trans hx
  have hy' := fun i ↦ (hr i y).trans hy
  let B := homSpaceMapOfEq (evalPower Y circleBase) hx hy
  let R := homSpaceMapOfEq (circleRestrict Y) (x := x) (y := y) rfl rfl
  let E := fun i ↦ homSpaceMapOfEq (pathUple.ev Y i) (hx' i) (hy' i)
  have hE : ∀ i, R ≫ E i = B := fun i ↦ (homSpaceMapOfEq_comp _ _ rfl rfl (hx' i) (hy' i)
    ((congrArg (fun k ↦ objMap k x) (hev i)).trans hx)
    ((congrArg (fun k ↦ objMap k y) (hev i)).trans hy)).symm.trans
    (homSpaceMapOfEq_congr (hev i) _ _ hx hy)
  exact exists_fork_homSpace (hE 0) (hE 1)
    (isFibredEqualizer_homSpaceMapOfEq
      (fun m ↦ isFibredEqualizer_circleRestrict Y m (hY.2.1 m.unop)) rfl rfl (hx' 0) (hy' 0)
        (hx' 1) (hy' 1))
    (isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hY) _ _)
    (isCompleteNFoldSegal_homSpace hY x₀ y₀)
    (Core.isWeakEquivalence_homSpaceMapOfEq_ev hY 0 (hx' 0) (hy' 0))
    (Core.isWeakEquivalence_homSpaceMapOfEq_ev hY 1 (hx' 1) (hy' 1)) hf hg

end FusionFieldTheory

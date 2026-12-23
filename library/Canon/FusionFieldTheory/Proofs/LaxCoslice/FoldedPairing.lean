/-
Exact pairings from folded snakes.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.FoldedSnake
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelMonoidal
import Canon.FusionFieldTheory.Proofs.LaxCoslice.SegalSnake

/-!
# Exact pairings from folded snakes

Among the objects under compatible units, a pairing out of the fold of an object over two labels
with folded snakes on either component is the evaluation of an exact pairing of the components.

## Main results

* `FusionFieldTheory.UnderUnits.exists_exactPairing_of_hasFoldedSnake`: the exact pairing.
-/

universe u

open CategoryTheory MonoidalCategory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- **The exact pairing of a pairing with folded snakes.** -/
theorem exists_exactPairing_of_hasFoldedSnake {W : gammaLevel (diagram hU) 2}
    {ε : (push hU gammaFold).obj W ⟶ base oneLabel} (h : HasFoldedSnake hU W ε)
    (h' : HasFoldedSnake hU ((push hU TensorObj.swapLabel).obj W)
      (eqToHom (push_swap_gammaFold hU W) ≫ ε))
    {X Y : gammaLevel (diagram hU) 1}
    (a : X ≅ (gammaPr (diagram hU) (SegalGamma.segalMorphism 2 0)).obj W)
    (b : Y ≅ (gammaPr (diagram hU) (SegalGamma.segalMorphism 2 1)).obj W)
    (i : 𝟙_ (gammaLevel (diagram hU) 1) ≅
      (base (U := U) oneLabel : gammaLevel (diagram hU) 1)) :
    ∃ p : ExactPairing Y X, p.evaluation' =
      (segalDiagram hU).fold SegalDiagram.split₂ a.hom b.hom ≫
        (ε : (gammaPr (diagram hU) gammaFold).obj W ⟶
          (base (U := U) oneLabel : gammaLevel (diagram hU) 1)) ≫ i.inv := by
  let hP := segalDiagram hU
  let cap : (gammaPr (diagram hU) gammaFold).obj W ⟶
      (base (U := U) oneLabel : gammaLevel (diagram hU) 1) := ε
  have e₃ : ∀ (S : gammaLevel (diagram hU) 3),
      (gammaPr (diagram hU) (SegalGamma.segalMorphism 3 2)).obj S = (push hU lastLabel).obj S :=
    fun S ↦ congrArg (fun t ↦ (push hU t).obj S) (SegalGamma.hom_ext (by decide))
  obtain ⟨T, S, S', f, g, r, j, ⟨k⟩, ⟨u⟩, hf, hg, hfg, hcap⟩ := h
  have left := SegalSnake.exists_isIso_snake_of_fold hP (X := W) f g r (eqToIso (e₃ T) ≪≫ k) u j i
    cap a b hf hg hfg hcap
  obtain ⟨T', R, R', f', g', r', j', ⟨k'⟩, ⟨u'⟩, hf', hg', hfg', hcap'⟩ := h'
  let sw : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) := TensorObj.swapLabel
  have w₀ : sw ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 2 1 :=
    SegalGamma.hom_ext (by decide)
  have w₁ : sw ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 2 0 :=
    SegalGamma.hom_ext (by decide)
  have w₂ : sw ≫ gammaFold = gammaFold := SegalGamma.hom_ext (by decide)
  have right := SegalSnake.exists_isIso_snake_of_fold hP
    (X := (gammaPr (diagram hU) sw).obj W) f' g' r' (eqToIso (e₃ T') ≪≫ k') u' j' i
    (eqToHom (push_swap_gammaFold hU _) ≫ cap)
    (b ≪≫ (SegalDiagram.cmp sw _ w₀).app W) (a ≪≫ (SegalDiagram.cmp sw _ w₁).app W)
    hf' hg' hfg' hcap'
  have e : hP.fold SegalDiagram.split₂ (b ≪≫ (SegalDiagram.cmp sw _ w₀).app W).hom
      (a ≪≫ (SegalDiagram.cmp sw _ w₁).app W).hom ≫ eqToHom (push_swap_gammaFold hU _) =
      hP.fold (W := W) SegalDiagram.split₂.symm b.hom a.hom := by
    refine (congrArg (· ≫ _) (hP.fold_comp SegalDiagram.split₂ sw w₀ w₁ w₂
      SegalDiagram.split₂.symm (W := W) b.hom a.hom).symm).trans ?_
    have hc : ((SegalDiagram.cmp sw gammaFold w₂).app W).hom ≫
        eqToHom (push_swap_gammaFold hU _) = 𝟙 _ := by
      simp only [SegalDiagram.cmp, Iso.app_hom, eqToIso.hom, eqToHom_app]
      exact eqToHom_trans _ _
    exact (Category.assoc _ _ _).trans ((congrArg _ hc).trans (Category.comp_id _))
  exact SegalSnake.exists_exactPairing_of_folds hP a b i cap left
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ cap ≫ i.inv) e))) right

end FusionFieldTheory.UnderUnits

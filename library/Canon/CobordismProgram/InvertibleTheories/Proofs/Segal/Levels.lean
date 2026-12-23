import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.SliceLoop
import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.SmashGrouplike

/-!
# The spectrum of a grouplike special Γ-space is an Ω-spectrum

Every adjoint structure map of the spectrum of a grouplike special Γ-space becomes a weak
equivalence after replacing the levels by Kan complexes: it is the map of loops of slices of the
Γ-space of the level.

## Main results

* `CobordismProgram.Segal.isWeakEquivalence_adjointStructureMap`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval)

noncomputable section

namespace CobordismProgram.Segal

variable {A : SegalGamma ⥤ SSet.{0}}

/-- The structure map of the spectrum is the slice map of the Γ-space of the level. -/
theorem levelToSmash_slice (n : ℕ) :
    levelToSmash A n ▷ Δ[1] ≫ slice (smashLevel A n) ≫ (nextLevelIso A n).hom =
      (deloopingSpectrumSSet A).σ n := by
  ext k ⟨x, e⟩
  exact (ConcreteCategory.congr_hom ((reducedSimplices A).map_comp
    ((SegalGamma.smashRightOneIso.inv.app ((sphereIndex n).obj k), 𝟙 k) :
      ((sphereIndex n).obj k, k) ⟶ (_, k))
    (((SegalGamma.smashRight.map (SegalGamma.ofSimplex.map
      (SSet.stdSimplex.objEquiv e).op)).app ((sphereIndex n).obj k), 𝟙 k) : (_, k) ⟶ (_, k)))
    x).symm.trans (congrArg (fun f => (reducedSimplices A).map f x)
      (Prod.ext rfl (Category.comp_id _)))

/-- The base point of the bar construction is that of the next level. -/
theorem barBase_nextLevelIso (n : ℕ) :
    barBase (G := smashLevel A n) (smashLevelBase A n (op ⦋0⦌)) ≫ (nextLevelIso A n).hom =
      toUnit Δ[0] ≫ (deloopingSpectrumSSet A).base (n + 1) := by
  ext k t
  rfl

/-- **The spectrum of a grouplike special Γ-space is an Ω-spectrum**: after a levelwise weak
equivalence to a spectrum of Kan complexes, the adjoint structure maps are weak equivalences. -/
theorem isWeakEquivalence_adjointStructureMap (hA : IsGrouplikeSpecial A)
    {Y : SSet.Spectrum.{0}} (hY : ∀ n, SSet.KanComplex (Y.X n))
    (g : deloopingSpectrumSSet A ⟶ Y) (hg : ∀ n, IsWeakEquivalence (g.app n)) (n : ℕ) :
    IsWeakEquivalence (Y.adjointStructureMap n) := by
  have := hY
  let G := smashLevel A n
  let j : Bisimplicial.diag.obj (bar G) ≅ deloopingLevel A (n + 1) := nextLevelIso A n
  let g' : Bisimplicial.diag.obj (bar G) ⟶ Y.X (n + 1) := j.hom ≫ g.app (n + 1)
  have hg' : IsWeakEquivalence g' := (isWeakEquivalence_of_isIso j.hom).comp (hg _)
  have hσ : levelToSmash A n ▷ Δ[1] ≫ slice G ≫ g' = g.app n ▷ Δ[1] ≫ Y.σ n :=
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.app (n + 1)) (levelToSmash_slice n)).trans (g.σ n)))
  have hℓ : barBase (G := G) (smashLevelBase A n (op ⦋0⦌)) ≫ g' =
      toUnit Δ[0] ≫ Y.base (n + 1) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.app (n + 1)) (barBase_nextLevelIso n)).trans
        ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·) (g.base (n + 1)))))
  have h : G.obj ((1 : ℕ) : SegalGamma) ◁ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ≫
      slice G ≫ g' = toUnit _ ≫ Y.base (n + 1) := by
    rw [← cancel_epi
      (levelToSmash A n ▷ ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0})),
      ← whisker_exchange_assoc, hσ]
    refine (whisker_exchange_assoc (g.app n) _ (Y.σ n)).trans ?_
    refine (congrArg (_ ≫ ·) (Y.σ_boundary n)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_toUnit _))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_toUnit _))).symm
  have key : g.app n ≫ Y.adjointStructureMap n = levelToSmash A n ≫ loopLift (slice G ≫ g') h :=
    loopLevel_hom_ext (by
      rw [comp_whiskerRight, Category.assoc]
      refine (congrArg (_ ≫ ·)
        (whiskerRight_loopLift_loopEval (Y.σ n) (Y.σ_boundary n))).trans (hσ.symm.trans ?_)
      exact ((congrArg (· ≫ loopEval) (comp_whiskerRight _ _ _)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (whiskerRight_loopLift_loopEval _ h)))).symm)
  refine (hg n).of_comp_left ?_
  rw [key]
  exact (isWeakEquivalence_levelToSmash A n).comp
    ((hA.smashLevel n).isWeakEquivalence_loopLift_slice (subsingleton_smashLevel_zero A n) _ g'
      hg' hℓ h)

end CobordismProgram.Segal

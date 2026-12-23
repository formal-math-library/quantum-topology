import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.HigherFusion.Condensation.Proofs.Locality.UnderlyingTests
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentComplete
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentLocality

/-!
# The morphisms into a family of condensation complete fibres are condensation complete

Over a complete (n+1)-fold Segal base, let the fibres of a right fibration be complete and
condensation complete, and suppose that condensation complete targets invert the suspended monad
inclusions. Then the maps over the base into it out of an inner constant diagram form, after taking
the underlying n-fold Segal space, a condensation complete one.

## Main results

* `HigherFusion.Condensation.isCondensationComplete_underlyingSegal_mapsAlongLevels`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace HigherFusion.Condensation

open Canon (IsInjectivelyFibrant)

variable {n : ℕ} {B : Canon.MultiSimplicialSpace.{u} (n + 1)} {x y : Over B}

/-- **The morphisms are condensation complete.** -/
theorem isCondensationComplete_underlyingSegal_mapsAlongLevels (hB : IsInjectivelyFibrant B)
    (hBc : IsCompleteNFoldSegal (n := n + 1) B) (hy : IsRightFibration y.hom)
    (hx : IsInnerConstant x.left)
    (hfib : ∀ z, IsCompleteNFoldSegal (n := n)
      ((pullback y.hom (constSection z)).slice.obj (op ⦋0⦌)))
    (hcond : ∀ z, IsCondensationComplete (n := n)
      ((pullback y.hom (constSection z)).slice.obj (op ⦋0⦌)))
    (hK : ∀ {A A' : NUpleSimplicialSpace.{u} n} (f : A ⟶ A'), IsSuspendedMonadInclusion f →
      IsInvertedByComplete f) :
    IsCondensationComplete ((underlyingSegal n).obj (mapsAlongLevels x y)) := by
  have hBc' := Bridge.canon_isCompleteNFoldSegalSpace hBc
  have hfib' := fun z => Bridge.canon_isCompleteNFoldSegalSpace (hfib z)
  have hM := isInjectivelyFibrant_mapsAlongLevels (x := x) hy.isInjectiveFibration
  refine isCondensationComplete_underlyingSegal_of_exists_extension hM
    (fun i m => (isCompleteSegalSpace_slice_mapsAlongLevels hB hBc' hy hfib' i m).1)
    fun f hf v => ?_
  have hloc : ∀ z (T : Canon.MultiSimplicialSpace.{u} n), T.IsCompleteNFoldSegalSpace →
      Canon.IsWeakEquivalence (Canon.mapSpace.precomp (T ◁ f)
        ((pullback y.hom (constSection z)).slice.obj (op ⦋0⦌))) := fun z T hT =>
    (Bridge.isWeakEquivalence_iff _).2 ((isWeakEquivalence_coherentNat_precomp_iff _
      (Canon.MultiSimplicialSpace.isInjectivelyFibrant_slice
        ((hy.isInjectiveFibration.of_isPullback
          (IsPullback.of_hasPullback y.hom (constSection z))).isInjectivelyFibrant
            isInjectivelyFibrant_pointDiagram) ⦋0⦌)).1
      (hK f hf T _ (Bridge.isCompleteNFoldSegal_of_canon hT) (hfib z) (hcond z)))
  obtain ⟨c, hc⟩ := (isWeakEquivalence_precomp_mapsAlongLevels hy hB hBc' hfib' hx f
    hloc).bijective_mapπ₀.2 (SSet.π₀.mk (Canon.mapSpace.ofHom v))
  obtain ⟨w, rfl⟩ := c.mk_surjective
  obtain ⟨w, rfl⟩ := Canon.mapSpace.ofHom_surjective w
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  exact ⟨w, hc⟩

end HigherFusion.Condensation

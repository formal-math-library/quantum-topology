/-
Surgery presentations by closed words.
-/
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Sphere
import Canon.QuantumInvariant.ClosureSurgery

/-!
# Every manifold is surgery along a closed word

## Main results

* `Braid.exists_isClosureSurgery`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Braid

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Every closed connected oriented three-manifold is obtained by surgery along the closure of
some word. -/
theorem exists_isClosureSurgery (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), IsClosureSurgery w M o := by
  let X : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  obtain ⟨N, hN, g, _, _, hg, -⟩ := Canon.exists_isSurgeryEquivalent_orientedSphereThree X
  obtain ⟨-, F, -, hF⟩ := hN.exists_isSurgeryPresentation
  have hMN : Canon.AreOrientedHomeomorphic X.orientation N.orientation := ⟨g, hg⟩
  obtain ⟨h, hh⟩ := hMN.symm
  have : ConnectedSpace N.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  obtain ⟨f, hf⟩ := Canon.exists_diffeomorph_of_homeomorph N.orientation X.orientation h hh
  have hs := (Kirby.isSurgery_of_isIntegralSurgery hF
    (Equiv.refl (Fin F.numComponents))).of_diffeomorphic (o' := o)
      ⟨f, (Manifold.Orientation.preserves_ofOther_iff _ _ f).2 hf⟩
  obtain ⟨n, w, e, he⟩ := Knot.IntFramedLink.exists_isFramedClosure _
  exact ⟨n, w, _, _, e, he, hs⟩

end Braid

end

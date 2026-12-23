import Canon.Lemmas.DefectTQFT.AGS.DiscLift.Proofs.Realisation
import Canon.Lemmas.DefectTQFT.AGS.LoopBasis

/-!
# Lifts and diffeomorphisms of the surface without a disc

Alekseev and Schomerus obtain the mapping class group `M(g,m; B)` from the diffeomorphisms of a
surface of genus `g` with `m` punctures, without a disc, that fix its boundary `B` pointwise; they
may exchange the punctures.  The lifts of a diffeomorphism of the surface itself are the actions of
these diffeomorphisms on the fundamental group of the surface without the disc.

## Main results

* `DefectTQFT.AGS.isLift_iff_exists_compl_disc`
-/

open Set Metric Function FundamentalGroup
open scoped Manifold ContDiff

namespace DefectTQFT.AGS

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}
  {e : FatGraph (_root_.AGS.graphPattern g m) o}

/-- **The lifts are the actions of the diffeomorphisms of the surface without a disc.**  Let `S` be
a surface of genus `g` with `m` punctures.  Take out a disc `D`, the unit disc of a smoothly
embedded plane, where the cilium of the standard fat graph `e` ends, in a plaquette without a
puncture.  Let `c` be a path from the vertex to the boundary of `D` that follows the cilium, up to
turns around `D`: it carries the element around the cilium to the boundary of `D`, run through once.
Then the classes `D.loopHom c a` of `c⁻¹ a c`, for the loops `a` of the graph, are a free basis of
the fundamental group of `S` without `D`.  The automorphism `ρ` of the free group lifts the
diffeomorphism `f` of `S` exactly when some diffeomorphism `h` of `S` without `D`, which fixes the
boundary pointwise and is isotopic to `f` on `S`, acts on this fundamental group by `ρ`.  There are
such a disc and such a path (`nonempty_ciliumDisc`, `CiliumDisc.exists_isCiliumPath`). -/
theorem isLift_iff_exists_compl_disc (hS : Surface.IsOfType S g 0 m) (he : IsCiliumFilled e)
    (D : CiliumDisc e)
    {c : Path (D.graphMap (basePoint _)) D.rimPoint}
    (hc : D.loopHom c (markedBoundaryWord g m) = Concat.mk D.boundaryLoop ∨
      D.loopHom c (markedBoundaryWord g m) = (Concat.mk D.boundaryLoop)⁻¹) :
    Bijective (D.loopHom c) ∧ ∀ (f : Surface.diffeoGroup o (∅ : Set S))
      (ρ : MulAut (FreeGroup (Fin (2 * g + m)))), IsLift g m e f ρ ↔
        ∃ (h : S ≃ₜ S) (k : C(D.Compl, D.Compl)) (hk : k D.rimPoint = D.rimPoint),
          EqOn h id (D.toFun '' closedBall 0 1) ∧
          ContMDiffOn (𝓡 2) (𝓡 2) ∞ h (D.toFun '' ball 0 1)ᶜ ∧
          ContMDiffOn (𝓡 2) (𝓡 2) ∞ h.symm (D.toFun '' ball 0 1)ᶜ ∧
          Homeomorph.IsotopicThrough ⊤ h f ∧ (∀ x, (k x : S) = h x) ∧
          ∀ a, Concat.map k hk (D.loopHom c a) = D.loopHom c (ρ a) := by
  have hJ := D.bijective_loopHom hS he c
  refine ⟨hJ, fun f ρ => (CiliumDisc.isLift_iff_of_bijective hS he hJ hc).trans ⟨?_, ?_⟩⟩
  · rintro ⟨h, ⟨hh, hs, hs'⟩, hi, k, hk, hkh, hkρ⟩
    exact ⟨h, k, hk, hh, hs, hs', hi, hkh, hkρ⟩
  · rintro ⟨h, k, hk, hh, hs, hs', hi, hkh, hkρ⟩
    exact ⟨h, ⟨hh, hs, hs'⟩, hi, k, hk, hkh, hkρ⟩

end DefectTQFT.AGS

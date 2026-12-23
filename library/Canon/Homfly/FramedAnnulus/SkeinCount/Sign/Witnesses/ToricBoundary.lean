/-
The sign of the disc on a toric brane.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign.Witnesses.ToricDisc

/-!
# The sign of the disc on the toric brane

The frames around the axis of three-space are boundary frames of the disc for one of the two spin
structures of the brane, and for this one the sign of the disc is that of `1 - c`.

## Main results

* `SkeinCount.ToricDisc.exists_isBoundaryFrame`: the frames and the spin structures.
* `SkeinCount.ToricDisc.exists_hasSign`: the sign of the disc.
-/

open Manifold Canon.Models.CayleyDisc
open scoped ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (hU : IsTube U) [ConnectedSpace U]
  (p₀ : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U))

omit [ConnectedSpace U] in
/-- The vectors of the frames along the boundary of the disc, in `ℂ³`. -/
theorem frameVector_boundaryFrame (p : (𝓡∂ 2).boundary Surface) (k : Fin 3) :
    frameVector (brane U) (boundaryFrame hU p) k =
      ![(Complex.I * val p.1, 0, 0), (0, 1, conj (val p.1)),
        (0, Complex.I, -Complex.I * conj (val p.1))] k :=
  braneDeriv_axisVector hU p k

/-- The frames close up along the boundary of the disc in one of two spin structures. -/
theorem exists_isBoundaryFrame :
    ∃ s t : SpinStructureB ((Orientation.euclidean 3).restrictOpens U) p₀,
      IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc (brane U) s (boundaryFrame hU) ∧
        ¬IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc (brane U) t (boundaryFrame hU) := by
  obtain ⟨s, t, hs, γ, g, hg, ht⟩ := exists_spinStructure_boundaryFrame hU p₀
  refine ⟨s, t, ⟨fun p => ⟨?_, ?_⟩, hs⟩, fun h => absurd ((h.2 γ g hg).symm.trans ht) (by decide)⟩
  · exact (brane_eq_disc_iff hU).2 ⟨rfl, horizontal_lift _, (mem_boundary_iff p.1).1 p.2⟩
  · obtain ⟨r, hr, hd⟩ := curveDeriv_disc_boundary ((mem_boundary_iff p.1).1 p.2)
    exact ⟨r, hr, (frameVector_boundaryFrame hU p 0).trans hd.symm⟩

include hU in
/-- **The sign of the disc.** In the spin structure in which the frames close up it is the sign of
`1 - c`. -/
theorem exists_hasSign :
    ∃ s : SpinStructureB ((Orientation.euclidean 3).restrictOpens U) p₀, ∀ c : ℝ, 0 ≤ c →
      ∀ σ : ℤˣ, (σ : ℤ) = SignType.sign (1 - c) → HasSign (tamed c) disc (brane U) s σ := by
  obtain ⟨s, -, hs, -⟩ := exists_isBoundaryFrame hU p₀
  exact ⟨s, fun c hc σ hσ => hasSign_disc hU hc hσ hs (isAdapted_rotation c
    (fun p => frameVector_boundaryFrame hU p 1) fun p => frameVector_boundaryFrame hU p 2)⟩

end SkeinCount.ToricDisc

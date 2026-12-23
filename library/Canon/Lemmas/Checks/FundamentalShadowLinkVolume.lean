/-
The hyperbolic volume of the complement of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.DeformedVolume
import Canon.Lemmas.Topology.FundamentalShadowLink.VolumeLimit

/-!
# The volume of the complement of a fundamental shadow link

The complement of a fundamental shadow link with `g` vertices is glued from `2 g` regular ideal
octahedra, each of volume `8 Λ(π/4)`.  Here the number `2 g · 8 Λ(π/4)` is found as the volume of
the complete hyperbolic structures on the complement of the link that the library draws along the
edges of its truncated tetrahedra.

## Main results

* `Checks.FundamentalShadowLink.deformedLinkVolume_zero`.
-/

open Hyperbolic

namespace Checks.FundamentalShadowLink

/-- The complement of a fundamental shadow link with `g` vertices has the volume of `2 g` regular
ideal octahedra. -/
theorem deformedLinkVolume_zero {g : ℕ} (D : _root_.FundamentalShadowLink g) :
    deformedLinkVolume D.link 0 = ENNReal.ofReal (2 * g * (8 * lobachevsky (Real.pi / 4))) := by
  obtain ⟨B⟩ := D.eventually_nonempty_blockModel.self_of_nhds
  have hvol : deformedLinkVolume D.link 0 = ENNReal.ofReal (∑ v, 2 * (B.tet v).volume) :=
    (D.eventually_deformedLinkVolume_eq.self_of_nhds B).trans B.metricVolume_metric
  have h0 : ∀ v, (fun j : Fin 6 => Real.pi * (0 : ConnectedComponents D.link → ℝ) (D.strand v j)) =
      0 := fun v => funext fun j => mul_zero _
  rw [hvol, B.sum_volume_eq_sixjTotal]
  simp only [h0, VolumeConjecture.sixjTotal_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring_nf

end Checks.FundamentalShadowLink

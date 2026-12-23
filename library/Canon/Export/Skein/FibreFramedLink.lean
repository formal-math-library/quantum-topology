import Canon.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Framed links with the fibre framing

Let `p : M → F` be a smooth map, say the projection of a thickened surface or of an interval
bundle over a surface.  Bands presenting a framed link carry the fibre framing when their cores
project to immersed curves and the bands leave the cores in directions that `p` kills.

## Main definition

* `Export.IsFibreFramedOver`: bands which present a framed link with this framing.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]

/-- The bands `b` present the framed link `L` with the **fibre framing**, also called vertical
framing, over the smooth map `p : M → F`: they sweep out `L`, the projections
`t ↦ p (b i (t, 0))` of their cores are immersions, and at every point of a core the transverse
direction of the band lies along the fibre of `p`, that is, the differential of `p` kills it.
For a thickened surface such a link is isotopic to the link of its cores with its vertical
framing.

See more: bonahon-wong-representations-I p.5
See more: takenov-small-surfaces p.2
See more: standard textbooks
Convention: p is any smooth map, the source's case being a thickened surface's projection; only the framing along the cores is fixed; a framing is an unoriented band, as for framed links, so the two senses along a fibre, towards either end, give the same band and link, and the sense is not recorded. -/
def IsFibreFramedOver (J : ModelWithCorners ℝ E' H') (p : M → F) {n : ℕ}
    (L : Skein.FramedLink I M) (b : Fin n → ℝ × ℝ → M) : Prop :=
  ContMDiff I J ∞ p ∧ Skein.IsBandFamily I b ∧ (L : Set M) = Skein.bandSet b ∧
    (∀ i t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) J (fun s => p (b i (s, 0))) t)) ∧
    ∀ i t, mfderiv 𝓘(ℝ, ℝ) J (fun u => p (b i (t, u))) 0 = 0

end Export

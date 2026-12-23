/-
A closure of a knot that is an exterior with a product attached is a preferred closure.
-/
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.ProductSutures
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.SutureDegree
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Proofs.SideRetraction
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.OneAnnulus
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.SurfaceType
import Canon.Lemmas.Surface.KernelCovering.Basic

/-!
# Closures with a product attached are preferred closures

Let a knot in a closed oriented 3-manifold bound a surface.  If the closed manifold of a closure of
the exterior of the knot is a thinner exterior with a product attached, the circles to the meridians
and the boundary of the punctured torus to longitudes, then the closure is a preferred one.

## Main results

* `ComplementaryLemmas.PreferredClosure.isPreferredClosure_of_isProductAttached`
-/

open Set Topology
open GaugeAnalysis GaugeAnalysis.PreferredClosure Sutured
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {G : KnotClosure K oZ}
  {T : Knot.Tube K} {S : Type*} [TopologicalSpace S] {δ : Circle → S} {i : T.exterior → G.Y}
  {k : S × Circle → G.Y}

/-- **A closure is preferred if its closed manifold is the exterior with a product attached.** -/
theorem isPreferredClosure_of_isProductAttached (hK : ∃ F, Knot.IsSeifertSurface K F)
    (h : IsProductAttached T δ i k) (hT : T.exterior ⊆ G.inclusion '' (𝓡∂ 3).interior G.M)
    (hi : ∀ x hx, i ⟨G.inclusion x, hx⟩ = G.closure.inclM x) : IsPreferredClosure G := by
  have hE := G.isKnotExterior
  obtain ⟨-, hj, -, -, -, hn, ht, -⟩ := hE
  have hcap : G.closure.IsSeifertCapping K G.inclusion G.seifertSurface G.cappedDual oZ :=
    have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
    G.isSeifertCapping
  obtain ⟨F, hF⟩ := hK
  obtain ⟨a, b, ha, ha1, hac, hb, hb1, hbc⟩ := exists_retractions G.isKnotExterior hF
  have hC {y z : G.closure.surface} {p p' : Path y z} :=
    homotopic_of_retractions G.closure ht a.continuous ha ha1 hac b.continuous hb hb1 hbc
      (p := p) (p' := p')
  have hS := isOfType_surface_of_isKnotExterior G.isKnotExterior G.closure
  have hi' (x hx) := (hi x hx).symm
  have hm (n) := nullhomotopic_fst_collarLoop h hT hi' G.isKnotExterior hj.injective n
  refine ⟨?_, fun n => ?_, hcap, G.isKnotExterior⟩
  · by_contra h0
    exact not_nullhomotopic_edgeLoop hcap ⟨0, hn ▸ Nat.two_pos⟩ (.inl rfl)
      (nullhomotopic_edgeLoop h hT hi' hj.injective hC _ (hm _) hS (by omega))
  · have := hS.pathConnectedSpace
    exact loopsHomotopicIn_iff_homotopic.2
      (homotopic_edgeLoop h hT hi' hj.injective hC n (hm n))

end ComplementaryLemmas.PreferredClosure

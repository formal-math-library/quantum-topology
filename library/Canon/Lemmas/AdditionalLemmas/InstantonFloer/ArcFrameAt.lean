import Canon.Lemmas.AdditionalLemmas.InstantonFloer.SurfaceNormal
import Canon.Lemmas.AdditionalLemmas.Manifold.FieldAlongAxis
import Canon.Lemmas.AdditionalLemmas.Manifold.StraightFrame

/-!
# Straight coordinates near an inner point of the arc

## Main results

* `AdditionalLemmas.exists_isFrameAt_arc`: near an inner point of the arc of a cobordism of based links
  there are coordinates in which the surface, the arc and the normal field are straight.
-/

open Set Filter Topology InstantonFloer
open scoped Manifold ContDiff

namespace AdditionalLemmas

/-- **Straight coordinates near an inner point of the arc.** -/
theorem exists_isFrameAt_arc {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀)
    {V : ∀ x : c.W, TangentSpace (𝓡∂ (3 + 1)) x}
    (hV : ∀ t, ∀ᶠ y in 𝓝 (c.arc t), ContMDiffAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (3 + 1)) c.W)) y)
    (hVn : ∀ t, V (c.arc t) = c.normal t) {t : unitInterval} (h0 : 0 < t) (h1 : t < 1) :
    ∃ f, IsFrameAt c.surface (range c.arc) V f (c.arc t) := by
  obtain ⟨φ, hφ, hx, h⟩ := c.isSmooth_arc t
  have hax (y) (hy : y ∈ φ.source) (hyA : y ∈ range c.arc) : (φ y).1 = axisPoint ((φ y).1 0) := by
    have h2 := (h y hy).2.1 hyA
    ext i
    fin_cases i <;> simp [axisPoint, h2]
  obtain ⟨b, hb, hbV⟩ := exists_contDiff_field_axis hφ hx (hax _ hx (mem_range_self t)) (hV t)
  have hi : (𝓡∂ (3 + 1)).IsInteriorPoint (c.arc t) := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    exact c.arc_not_mem_range_incl t h0 h1 (c.range_incl.symm.subset hb)
  let Φ := Manifold.interiorFlatChart φ hφ
  have hxΦ : c.arc t ∈ Φ.source := by
    rw [Manifold.interiorFlatChart_source]
    exact ⟨hx, hi⟩
  let L : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 2).prod (EuclideanSpace.proj 3)
  have hS (y) (hy : y ∈ Φ.source) : y ∈ c.surface ↔ L (Φ y) = 0 := by
    rw [Manifold.interiorFlatChart_source] at hy
    exact (h y hy.1).1.trans Prod.mk_eq_zero.symm
  have hn := c.isNormal t
  rw [← hVn, isNormalVector_iff_of_flat hS hxΦ (c.range_arc (mem_range_self t))] at hn
  have hb0 : b ((φ (c.arc t)).1 0) 2 ^ 2 + b ((φ (c.arc t)).1 0) 3 ^ 2 ≠ 0 := by
    intro h2
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h2
    exact hn ((congrArg L (hbV.self_of_nhds (hax _ hx (mem_range_self t)))).trans
      (Prod.ext (sq_eq_zero_iff.1 h3) (sq_eq_zero_iff.1 h4)))
  obtain ⟨f, hf, -⟩ := exists_isFrameAt_of_chart hφ hx
    (mem_of_superset (φ.open_source.mem_nhds hx) fun y hy => (h y hy).1.1)
    (mem_of_superset (φ.open_source.mem_nhds hx) hax) hb hbV hb0
  exact ⟨f, hf⟩

end AdditionalLemmas

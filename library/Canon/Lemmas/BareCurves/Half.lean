/-
The halves of a Riemann surface with a real structure are Riemann surfaces with boundary.
-/
import Canon.Lemmas.BareCurves.RealCharts
import Canon.Lemmas.RiemannSurface.Subdomain

/-!
# Halves of a real Riemann surface

Let a closed subset of a Riemann surface with an antiholomorphic involution cover the surface
together with its image, and meet its image in fixed points only.  Then it is a Riemann surface with
boundary, and the given surface is its double.

## Main results

* `BareCurves.exists_subdomainChart`: charts in which the subset is the upper half-plane.
* `BareCurves.isHalf_subtype_val`: the surface with boundary.
-/

open Canon.Models.CayleyDisc (planeCoord_apply)
open RiemannSurface Set Topology
open scoped ContDiff Manifold

namespace BareCurves

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {τ : D → D}
  {A : Set D}

/-- A closed half is the upper half-plane in charts at its points, with the fixed points on the real
line. -/
theorem exists_subdomainChart (hτ : IsRealStructure τ) (hA : IsClosed A)
    (h : ∀ x, x ∈ A ∨ τ x ∈ A) (h' : ∀ x ∈ A, τ x ∈ A → τ x = x) {x : D} (hx : x ∈ A) :
    ∃ c : SubdomainChart A, x ∈ c.toFlat.source ∧ ((c.toFlat x).im = 0 ↔ τ x = x) := by
  by_cases hfix : τ x = x
  · obtain ⟨ζ, hζ, hxζ, -, h0, ⟨r, -, hr⟩, hconj⟩ := hτ.exists_chart hfix Filter.univ_mem
    have hhalf : IsHalfIn τ A univ := ⟨compl_eq_univ_sdiff A ▸ hA.isOpen_compl,
      fun _ _ => mem_univ _, fun q _ => h q, fun q _ => h' q⟩
    rcases hhalf.mem_iff_or hτ.continuous (subset_univ _) hr hconj with h1 | h1
    · exact ⟨⟨ζ, hζ, h1⟩, hxζ, by simp [h0, hfix]⟩
    · obtain ⟨e, he, hes, hex⟩ := SubdomainChart.exists_mem_maximalAtlas_affine hζ
        (neg_ne_zero.2 one_ne_zero) 0
      exact ⟨⟨e, he, fun q hq => by simp [h1 q (hes ▸ hq), hex]⟩, hes ▸ hxζ,
        by simp [hex, h0, hfix]⟩
  · have hxi : x ∈ interior A := mem_interior.2 ⟨(τ ⁻¹' A)ᶜ, fun q hq => (h q).resolve_right hq,
      (hA.preimage hτ.continuous).isOpen_compl, fun hx' => hfix (h' x hx hx')⟩
    obtain ⟨c, hxc, hc⟩ := SubdomainChart.exists_of_mem_interior hxi
    exact ⟨c, hxc, by simp [hc.ne', hfix]⟩

/-- **A closed half of a Riemann surface with a real structure is a Riemann surface with boundary**
of which it is the double. -/
theorem isHalf_subtype_val {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D]
    {τ : D → D} (hτ : IsRealStructure τ) {A : Set D} (hA : IsClosed A)
    (h : ∀ x, x ∈ A ∨ τ x ∈ A) (h' : ∀ x ∈ A, τ x ∈ A → τ x = x) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) A) (_ : BorderedRiemannSurface A),
      IsHalf τ (Subtype.val : A → D) := by
  have hc : ∀ x : A, ∃ c : SubdomainChart A, (x : D) ∈ c.toFlat.source := fun x =>
    (exists_subdomainChart hτ hA h h' x.2).imp fun _ => And.left
  let _ := SubdomainChart.chartedSpace hc
  have hval : ∀ x : A, ∃ a : ℂ, a ≠ 0 ∧ ∀ v : EuclideanSpace ℝ (Fin 2),
      (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : A → D) x v) = a * ⟨v 1, v 0⟩ := fun x => by
    simpa only [planeCoord_apply] using SubdomainChart.exists_mfderiv_val hc x
  refine ⟨SubdomainChart.chartedSpace hc, SubdomainChart.borderedRiemannSurface hc,
    ⟨hA.isClosedEmbedding_subtypeVal, fun x => ?_, fun s hs => ?_, fun s => ?_,
      SubdomainChart.contMDiff_val hc, fun s => ?_, fun s => ?_⟩⟩
  · simpa using h x
  · exact h' s s.2 (by simpa using hs)
  · obtain ⟨c, hsc, hs⟩ := exists_subdomainChart hτ hA h h' s.2
    rw [SubdomainChart.mem_boundary_iff hc c s hsc, hs]
  · obtain ⟨a, ha, hv⟩ := hval s
    rw [hv]
    simp [ha, Complex.ext_iff]
  · obtain ⟨a, ha, hv⟩ := hval s
    rw [hv, hv]
    apply Complex.ext <;> simp

end BareCurves

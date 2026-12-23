/-
The abstract cobordism that underlies a surface with a neck.
-/
import Canon.Lemmas.BarNatan.Underlying.Neck

/-!
# The record of a surface with a neck

A surface in the cylinder is a neck in a window, and a second surface consists of two caps there and
agrees with the first elsewhere.  Then the abstract cobordism that underlies the first surface is
that of the second one with a tube attached, between the components of the two caps.

## Main results

* `RefinedNotions.EmbeddedLocal.isUnderlying_attach`
-/

open Set Metric Topology FurtherNotions FurtherNotions.AnnularCobordism

namespace RefinedNotions.EmbeddedLocal

open BarNatan BarNatan.CylinderCobordism BarNatan.Underlying ComparisonTheorems.WehrliEmbedded

/-- **The record of a surface with a neck**: cut the neck, and attach a tube between the components
of the two caps. -/
theorem isUnderlying_attach {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C C' : Set (ℂ × ℝ)}
    {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
    {hS' : IsSmoothing (range b) S'} (hC : IsCobordism (range b) S' S C)
    (hC' : IsCobordism (range b) S' S C') {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e)
    (hei : range e ⊆ ball 0 1 ×ˢ Ioo 0 1) (h : e ⁻¹' C = neck) (h' : e ⁻¹' C' = caps)
    (hout : C \ range e = C' \ range e) {X : Cobordism (smoothing hb hS) (smoothing hb hS')}
    (hX : IsUnderlying hb hS hS' C' X) {x y : Port (smoothing hb hS) (smoothing hb hS')}
    {p q : ℂ × ℝ} (hp : p ∈ caps) (hp0 : 0 < p.2) (hpx : e p ∈ component C' (edge hb hS hS' x))
    (hq : q ∈ caps) (hq0 : q.2 < 0) (hqy : e q ∈ component C' (edge hb hS hS' y)) :
    IsUnderlying hb hS hS' C (X.attach x y) := by
  obtain ⟨K, L₀, L₁, hK, h₀, h₁⟩ := exists_isTube_of_neck hC hC' he hei h h' hout
  rw [eq_of_mem_pieces hK.mem_left (component_edge_mem_pieces hb hS hC' x)
      (h₀ (mem_image_of_mem e ⟨hp, hp0⟩)) hpx,
    eq_of_mem_pieces hK.mem_right (component_edge_mem_pieces hb hS hC' y)
      (h₁ (mem_image_of_mem e ⟨hq, hq0⟩)) hqy] at hK
  exact hK.isUnderlying_attach hC hC' hX

end RefinedNotions.EmbeddedLocal

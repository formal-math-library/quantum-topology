/-
The vertices near a point of the rim.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Carriers
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Pullback
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Sides

/-!
# The rim

Over a point of the rim the map of the boundary takes carrier vertices to carrier vertices, among
the old triangles and among the new ones, and between the anchor and the old vertex the pulled
back value is the value between their images.

## Main results

* `LowDimensionalTopology.Tower.exists_rimVertex`: a carrier vertex on the rim and the value there.

This file contains auxiliary lemmas only.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A point of the rim**: the image of an old carrier vertex is one, and a new carrier vertex on
the boundary has as image one, with equal values to the old ones. -/
theorem exists_rimVertex {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [DecidableEq W] [Group G] {β : Type*} [LinearOrder β] {T S : Finset (Finset V)}
    {R S' : Finset (Finset W)} {σ : W → W → G} {h f Φ : V → W} {π : V → V → List W} {L n : ℕ}
    {ρ : V → V} {ρ' : W → W} {M : Finset V} {ψ : V → V → FreeGroup (β × β)} {lab : V → β × β}
    {Lc : V → β → ZMod 2} {M' : Finset W} {ψ' : W → W → FreeGroup (β × β)} {lab' : W → β × β}
    {Lc' : W → β → ZMod 2} (hσ : IsCocycle R σ) (hTP : HasUniqueWeights T)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L n f π)
    (hf : ∀ x ∈ TriangleSurface.vertices (boundary T), f x = h x)
    (hπb : ∀ e ∈ boundary T, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → π x y = [h x, h y])
    (hrim : (⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) =
      ⋃ e ∈ boundary T, convexHull ℝ (e : Set V))
    (hinside : ∀ e ∈ boundary S, ∃ e₀ ∈ boundary T, e.image ρ ⊆ e₀ ∧
      convexHull ℝ (e : Set V) ⊆ convexHull ℝ (e₀ : Set V))
    (hagree : ∀ x ∈ TriangleSurface.vertices (boundary S),
      f (ρ x) = ρ' (linearExtend (boundary T) h x))
    (hh : IsBoundaryMatch S M ψ lab Lc S' M' ψ' lab' Lc' (linearExtend (boundary T) h))
    (hΦ : EqOn Φ (linearExtend (boundary T) h) (⋃ e ∈ boundary T, convexHull ℝ (e : Set V)))
    {z a : V} (hz : z ∈ ⋃ e ∈ boundary T, convexHull ℝ (e : Set V))
    (ha : IsCarrierVertex T z a) :
    IsCarrierVertex R (Φ z) (h a) ∧ f a = h a ∧ ∃ s ∈ S, ∃ x ∈ s,
      x ∈ TriangleSurface.vertices (boundary S) ∧ z ∈ convexHull ℝ (s : Set V) ∧
      IsCarrierVertex S z x ∧ IsCarrierVertex S' (Φ z) (linearExtend (boundary T) h x) ∧
      pullbackValue T σ π (ρ x) a = σ (ρ' (linearExtend (boundary T) h x)) (h a) := by
  set g := linearExtend (boundary T) h with hg
  have hz' := hz
  rw [← hrim] at hz'
  obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz'
  obtain ⟨e₀, he₀, hρe, hhull⟩ := hinside e he
  obtain ⟨h2, t₀, ht₀, het₀⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he₀)
  have hae := ha.mem_of_mem_convexHull hTP ht₀ het₀ (hhull hze)
  have hfv : ∀ w ∈ e₀, f w = h w := fun w hw =>
    hf w (TriangleSurface.mem_vertices.2 ⟨e₀, he₀, hw⟩)
  have hTb := hasUniqueWeights_boundary hTP
  -- the image of the old vertex
  obtain ⟨u₁, hu₁, hsum₁⟩ := mem_convexHull_iff_exists_weight.1 (hhull hze)
  have hpos : 0 < u₁ a := by
    obtain ⟨t₁, ht₁, v, hv, hvsum, hva⟩ := ha
    obtain ⟨hu₁', hsum₁'⟩ := hu₁.mono het₀
    rwa [← hTP ht₁ ht₀ hv hu₁' (by rw [hvsum, hsum₁', hsum₁])]
  obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨r, hr, hr₁, -, hr₂⟩ : triangleFill R (h x₁) (h x₁) (h x₂) := by
    have hw := (hπ.walk x₁ x₂ ⟨t₀, ht₀, het₀ (by simp), het₀ (by simp), het₀ (by simp)⟩).1
    rw [hπb _ he₀ x₁ (by simp) x₂ (by simp) hx₁₂] at hw
    exact (List.isChain_cons_cons.1 hw).1
  have hbz : IsCarrierVertex R (Φ z) (h a) := by
    rw [hΦ hz, hg, ← hsum₁, linearExtend_sum hTb he₀ hu₁]
    exact isCarrierVertex_map hu₁ hpos hr fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      exacts [hr₁, Finset.mem_singleton.1 hy ▸ hr₂]
  -- the image of a new one
  obtain ⟨u₀, hu₀, hsum₀⟩ := mem_convexHull_iff_exists_weight.1 hze
  obtain ⟨x, hxe, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu₀.sum.trans_ne one_ne_zero)
  have hx0 : 0 < u₀ x := (hu₀.nonneg x).lt_of_ne' hne
  obtain ⟨h2e, s, hs, hes⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
  obtain ⟨r', hr', hgr⟩ : ∃ r' ∈ S', ∀ y ∈ e, g y ∈ r' := by
    obtain ⟨y₁, y₂, -, rfl⟩ := Finset.card_eq_two.1 h2e
    obtain ⟨-, r', hr', hrr⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges
      ((hh.edge y₁ (TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩) y₂
        (TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩)).1 he))
    refine ⟨r', hr', fun y hy => hrr ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases hy with rfl | rfl <;> simp
  obtain ⟨hw, hwsum⟩ := hu₀.mono hes
  have hxb : x ∈ TriangleSurface.vertices (boundary S) :=
    TriangleSurface.mem_vertices.2 ⟨e, he, hxe⟩
  refine ⟨hbz, hfv a hae, s, hs, x, hes hxe, hxb, convexHull_mono (Finset.coe_subset.2 hes) hze,
    ⟨s, hs, u₀, hw, hwsum.trans hsum₀, hx0⟩, ?_, ?_⟩
  · rw [hΦ hz, ← hsum₀, hg, linearExtend_sum_of_subset hTb he₀ hhull h hu₀]
    exact isCarrierVertex_map hu₀ hx0 hr' hgr
  have hρx := hρe (Finset.mem_image_of_mem ρ hxe)
  have heq := transfer_pullbackValue_eq (ρ := id) (ω := 1) (ρ' := id) (ω' := 1) (x := ρ x)
    (y := a) (u := h (ρ x)) (v := h a) hσ hf hπb he₀ hρx hae ⟨hfv _ hρx, rfl⟩ ⟨hfv _ hae, rfl⟩
    hπ.self
  simp only [transfer, id_eq, Pi.one_apply, inv_one, one_mul, mul_one] at heq
  rw [heq, ← hagree x hxb, hfv _ hρx]

end LowDimensionalTopology.Tower

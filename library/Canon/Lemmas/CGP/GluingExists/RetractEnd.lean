/-
Product ends of a graph drawn in a slab of the cube.
-/
import Canon.Lemmas.CGP.GluingExists.Side

/-!
# Product ends after a retraction

If an embedding is a product with a collar at a point of a face of the cube, a map carries the
collar, near the boundary, to a second collar and a retraction takes the height of the face to
itself and the interior of the unit interval into itself, then the map composed with the
embedding and the inverse retraction is a product with the second collar at the same point, on
every set that contains the retracted points whose images are near the boundary.

## Main results

* `CGP.GluingExists.isProductEnd_retract`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP.GluingExists

variable {r : ℕ} {F : ClosedOrientedManifold 2} {Y X : Type*}
  {c : EuclideanHalfSpace 1 × F.carrier → Y} {c' : EuclideanHalfSpace 1 × F.carrier → X}
  {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → Y} {top : Bool}
  {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}

/-- **A product end, retracted.**  The number `ε` bounds the part of the collar that is carried to
the second collar. -/
theorem isProductEnd_retract (h : IsProductEnd c N φ top a p) {j : Y → X} {ε : ℝ} (hε : 0 < ε)
    (hj : ∀ u ∈ Ioo (0 : ℝ) ε, ∀ y, j (c (halfLineMk u, y)) = c' (halfLineMk u, y))
    {k b : ℝ} (hk : k ≠ 0) (hlevel : k * level top + b = level top)
    (hmaps : ∀ z ∈ Ioo (0 : ℝ) 1, k * z + b ∈ Ioo (0 : ℝ) 1)
    {Ω : Set (ℝ × ℝ × ℝ)}
    (hΩ : ∀ x ∈ N, (∃ u ∈ Ioo (0 : ℝ) ε, ∃ y, φ x = c (halfLineMk u, y)) → retract k b x ∈ Ω)
    {Φ : ℝ × ℝ × ℝ → X} (hΦ : ∀ x ∈ Ω, Φ x = j (φ (retract k⁻¹ (-(b / k)) x))) :
    IsProductEnd c' Ω Φ top a p := by
  obtain ⟨hcol, hpos, g, l, U, δ, hU, ha, hδ, hl, hlI, hlt, hg, hgv, hprod⟩ := h
  have hin : ∀ u ∈ Ioo (0 : ℝ) (min δ ε), u ∈ Ioo (0 : ℝ) δ ∧ u ∈ Ioo (0 : ℝ) ε := fun u hu =>
    ⟨⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, hu.1, hu.2.trans_le (min_le_right _ _)⟩
  refine ⟨hcol, hpos, g, fun u => k * l u + b, U, min δ ε, hU, ha, lt_min hδ hε,
    ((hl.mono fun u hu => (hin u hu).1).const_smul k).add continuousOn_const,
    fun u hu => hmaps _ (hlI u (hin u hu).1), ?_, hg, hgv, fun q hq u hu => ?_⟩
  · have ht : Tendsto (fun u => k * l u + b) (𝓝[>] 0) (𝓝 (k * level top + b)) :=
      (hlt.const_mul k).add_const b
    rwa [hlevel] at ht
  · obtain ⟨hN, e⟩ := hprod q hq u (hin u hu).1
    have hmem : retract k b (q.1, q.2, l u) ∈ Ω := hΩ _ hN ⟨u, (hin u hu).2, g q, e⟩
    refine ⟨hmem, ?_⟩
    show Φ (retract k b (q.1, q.2, l u)) = _
    rw [hΦ _ hmem, retract_retract hk, e, hj u (hin u hu).2]

end CGP.GluingExists

end

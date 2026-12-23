import Canon.Lemmas.BordismPresentation.StringNet.Marked.BentDisc
import Canon.Lemmas.BordismPresentation.StringNet.Marked.MarkedCorner
import Canon.Lemmas.BordismPresentation.StringNet.Marked.OneVertex

/-!
# The value of one vertex in affine coordinates

The part of a graph in a convex piece that is a disc in affine coordinates has the colour of its
only vertex as value, when the half-edges of one direction there lead out of the piece.

## Main results

* `BordismPresentation.StringNets.IsRun.isLegAt_line`: a run that crosses the rim is a leg.
* `BordismPresentation.StringNets.HasLegs.hasValue_vertex_image`: the value of one vertex.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- The frontier of a closed rectangle is in its four sides. -/
theorem of_mem_frontier_box {a₁ a₂ b₁ b₂ : ℝ} {z : ℂ}
    (hz : z ∈ frontier (Icc a₁ a₂ ×ℂ Icc b₁ b₂)) : z.re ∈ Icc a₁ a₂ ∧ z.im ∈ Icc b₁ b₂ ∧
      (z.re = a₁ ∨ z.re = a₂ ∨ z.im = b₁ ∨ z.im = b₂) := by
  rw [(isClosed_Icc.reProdIm isClosed_Icc).frontier_eq, interior_box] at hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  refine ⟨h1, h2, ?_⟩
  by_contra hn
  simp only [not_or] at hn
  exact h3 ⟨⟨h1.1.lt_of_ne' hn.1, h1.2.lt_of_ne hn.2.1⟩, h2.1.lt_of_ne' hn.2.2.1,
    h2.2.lt_of_ne hn.2.2.2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {g h : ℂ → S} {Q : Set ℂ} {X : C}

/-- **A run on a line that crosses the rim of a piece is a leg.** -/
theorem IsRun.isLegAt_line {G : GraphData C S} {γ : ℝ → ℂ}
    (hγ : ∀ a b t : ℝ, γ ((1 - t) * a + t * b) = ((1 - t : ℝ) : ℂ) * γ a + (t : ℂ) * γ b)
    {x₁ x₂ x₀ : ℝ} (hr : IsRun G g (γ x₁) (γ x₂) X) (h₀ : x₀ ∈ Ioo x₁ x₂) {z : ℂ}
    (hz : h z = g (γ x₀)) {s : Bool}
    (hs : ∀ᶠ x in 𝓝[≠] x₀, (g (γ x) ∈ h '' Q ↔ (x < x₀ ↔ s = true))) :
    IsLegAt G h Q ⟨z, (X, s)⟩ := by
  have hx := sub_pos.2 (h₀.1.trans h₀.2)
  set t₀ := (x₀ - x₁) / (x₂ - x₁)
  have hline : ∀ t, (1 - t) * x₁ + t * x₂ = x₀ + (t - t₀) * (x₂ - x₁) := fun t => by
    have : t₀ * (x₂ - x₁) = x₀ - x₁ := div_mul_cancel₀ _ hx.ne'
    linear_combination this
  refine hr.isLegAt (t₀ := t₀) ⟨div_pos (sub_pos.2 h₀.1) hx, (div_lt_one hx).2 (by linarith [h₀.2])⟩
    (by rw [hz, ← hγ, hline, sub_self, zero_mul, add_zero]) ?_
  have ht : Tendsto (fun t => x₀ + (t - t₀) * (x₂ - x₁)) (𝓝[≠] t₀) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left ?_ nhdsWithin_le_nhds, ?_⟩
    · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [sub_eq_zero, hx.ne'] using ht
  filter_upwards [ht.eventually hs] with t ht
  have h1 : (t - t₀) * (x₂ - x₁) < 0 ↔ t < t₀ :=
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [← hγ, hline, ht, add_lt_iff_neg_left, h1]

/-- A run in the other direction. -/
theorem IsRun.isLegAt_line_neg {G : GraphData C S} {γ : ℝ → ℂ}
    (hγ : ∀ a b t : ℝ, γ ((1 - t) * a + t * b) = ((1 - t : ℝ) : ℂ) * γ a + (t : ℂ) * γ b)
    {x₁ x₂ x₀ : ℝ} (hr : IsRun G g (γ x₁) (γ x₂) X) (h₀ : x₀ ∈ Ioo x₂ x₁) {z : ℂ}
    (hz : h z = g (γ x₀)) {s : Bool}
    (hs : ∀ᶠ x in 𝓝[≠] x₀, (g (γ x) ∈ h '' Q ↔ (x₀ < x ↔ s = true))) :
    IsLegAt G h Q ⟨z, (X, s)⟩ := by
  refine IsRun.isLegAt_line (γ := fun x => γ (-x)) (x₁ := -x₁) (x₂ := -x₂) (x₀ := -x₀)
    (fun a b t => ?_) (by simpa using hr) ⟨neg_lt_neg h₀.2, neg_lt_neg h₀.1⟩ (by simpa using hz) ?_
  · rw [← hγ]
    ring_nf
  · have ht : Tendsto (fun x : ℝ => -x) (𝓝[≠] (-x₀)) (𝓝[≠] x₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left ?_ nhdsWithin_le_nhds, ?_⟩
      · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [neg_eq_iff_eq_neg] using ht
    filter_upwards [ht.eventually hs] with t ht
    rw [ht, lt_neg]

/-- Legs of a convex piece that are counterclockwise seen from one point. -/
theorem hasLegs_of_isCcwList {G : GraphData C S} {L : List (Leg C)} (hQ : Convex ℝ Q) {m : ℂ}
    (hm : m ∈ interior Q) (hccw : IsCcwList m Leg.point L) (hn : (L.map Leg.point).Nodup)
    (hfr : ∀ x ∈ L, x.point ∈ frontier Q) (hat : ∀ x ∈ L, IsLegAt G h Q x)
    (hex : ∀ z ∈ frontier Q, h z ∈ G.support → ∃ x ∈ L, x.point = z)
    (hv : ∀ z ∈ frontier Q, h z ∉ range G.vertex) : HasLegs G h Q L :=
  ⟨hfr, hat, hn, fun _ hz => hccw.of_interior hQ hm hz hfr hn, hex, fun z hz v hvz =>
    hv z hz ⟨v, hvz⟩⟩

/-- The legs in affine coordinates. -/
theorem HasLegs.comp_affine {G : GraphData C S} (E : ℂ ≃ᵃ[ℝ] ℂ)
    (hE : 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ)) {L : List (Leg C)}
    (H : HasLegs G h (E '' Q) L) : HasLegs G (h ∘ E) Q (L.map (moveLeg E.symm)) := by
  have hfr : ∀ {z}, z ∈ frontier Q ↔ E z ∈ frontier (E '' Q) := fun {z} => by
    rw [(affineEquiv_frontier E Q).1]
    exact (E.injective.mem_set_image).symm
  have hdet : 0 < LinearMap.det (E.symm.linear : ℂ →ₗ[ℝ] ℂ) := by
    refine pos_of_mul_pos_left (b := LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ)) ?_ hE.le
    rw [← LinearMap.det_comp]
    convert one_pos (α := ℝ)
    convert LinearMap.det_id
    exact LinearMap.ext fun x => E.linear.symm_apply_apply x
  have hc : ∀ u w : ℂ, E.symm u - w = E.symm.linear (u - E w) := fun u w => by
    simpa using ((E.symm : ℂ →ᵃ[ℝ] ℂ).linearMap_vsub u (E w)).symm
  refine ⟨?_, ?_, ?_, fun z hz => ?_, fun z hz hs => ?_, fun z hz v => ?_⟩
  · exact List.forall_mem_map.2 fun x hx => hfr.2 (by simpa using H.mem_frontier x hx)
  · refine List.forall_mem_map.2 fun x hx => ?_
    obtain ⟨e, τ, hτ, h1, h2, h3⟩ := H.isLegAt x hx
    exact ⟨e, τ, hτ, by simpa using h1, h2, by rwa [image_comp]⟩
  · have := H.nodup.map E.symm.injective
    simpa [Function.comp_def] using this
  · refine List.triplewise_map.2 ((H.isCcw (E z) ?_).imp fun {x y w} hxy => ?_)
    · exact (affineEquiv_frontier E Q).2 ▸ mem_image_of_mem E hz
    · rw [Ccw, hc, hc, hc]
      exact CcwVec.map_linear hdet hxy
  · obtain ⟨x, hx, hxz⟩ := H.exists_leg (E z) (hfr.1 hz) hs
    exact ⟨_, List.mem_map_of_mem hx, by simp [hxz]⟩
  · exact H.vertex_ne (E z) (hfr.1 hz) v

variable [PivotalCategoryB C] [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

/-- **The value of one vertex** in a piece that is a disc in affine coordinates, when the half-edges
of one direction there lead to legs or out of the piece. -/
theorem HasLegs.hasValue_vertex_image {G : ColouredGraph C σ U'} {E : ℂ ≃ᵃ[ℝ] ℂ}
    (hE : 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ)) (hd : IsEmbeddedDisc σ U (h ∘ E))
    (hQ : E '' unitSquare = Q) {L : List (Leg C)} (H : HasLegs G.toGraphData h Q L)
    {v : Fin G.numVertices} (hvQ : G.vertex v ∈ h '' Q) (hone : ∀ w, G.vertex w ∈ h '' Q → w = v)
    (hout : ∃ b : Bool, ∀ e, (e, b) ∈ G.halfEdges v → ∃ t ∈ Icc (0 : ℝ) 1,
      G.edge e t ∉ h '' Q ∨ ∃ x ∈ L, G.edge e t = h x.point)
    (he : G.ends v = L.map Leg.colour) {s : List Bool} (hs : L.map (fun x => x.colour.2) = s)
    (hrot : ∀ n < s.length, s.rotate n = s → n = 0) :
    HasValue G.toGraphData h Q L (G.vertexColour v ≫ castLine he) := by
  subst hQ
  rw [← image_comp] at hvQ hone hout
  have H' := H.comp_affine E hE
  rw [← hasValue_comp_affine_iff E hE, Category.assoc, castLine, castLine, eqToHom_trans]
  refine H'.hasValue_vertex hd isPiece_unitSquare hvQ hone (fun e hsub => ?_)
    (he.trans (map_colour_moveLeg E.symm L).symm) (by simpa [Function.comp_def] using hs) hrot
  obtain ⟨b, hb⟩ := hout
  have hmem : (e, b) ∈ G.halfEdges v := (G.mem_halfEdges v (e, b)).2 (by
    cases b
    · exact hone _ (G.edge_one e ▸ hsub (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)))
    · exact hone _ (G.edge_zero e ▸ hsub (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))))
  obtain ⟨t, ht, h1 | ⟨x, hx, hxt⟩⟩ := hb e hmem
  · exact h1 (hsub (mem_image_of_mem _ ht))
  · exact H'.not_edge_subset isPiece_unitSquare (List.mem_map_of_mem hx) (a := (e, true)) ht
      (hxt.trans (by simp)) hsub

end BordismPresentation.StringNets

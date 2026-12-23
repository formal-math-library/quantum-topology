/-
The combinatorial map of a PLCW decomposition is unique.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Corners

/-!
# The sides of a PLCW decomposition do not depend on the polygons

Two choices of matched polygons for one PLCW decomposition have the same sides, in the same order.

## Main results

* `BordismPresentation.StringNets.Polygons.exists_equiv`: the correspondence of the sides.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

/-- A change of the time does not reverse it. -/
theorem IsPLTimeChange.not_reverse {θ θ' : ℝ → ℝ} (hθ : IsPLTimeChange θ)
    (hθ' : IsPLTimeChange θ') :
    ¬ ∀ t ∈ Ioo (0 : ℝ) 1, θ' t = θ (1 - t) := fun h => by
  have h1 := h (1 / 3) (by norm_num)
  have h2 := h (2 / 3) (by norm_num)
  have h3 := hθ.strictMonoOn (a := 1 / 3) (by norm_num) (b := 2 / 3) (by norm_num) (by norm_num)
  have h4 := hθ'.strictMonoOn (a := 1 / 3) (by norm_num) (b := 2 / 3) (by norm_num) (by norm_num)
  norm_num at h1 h2
  linarith

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S} {P : Set S}
  {𝒜 𝒞 : Set (Set S)}

namespace Polygons

variable {K K' : Polygons σ P 𝒜 𝒞}

/-- The side `s'` runs along the edge of `s` in the same direction. -/
def SameDirection (s : K.Side) (s' : K'.Side) : Prop :=
  ∃ θ, IsPLTimeChange θ ∧ ∀ t ∈ Icc (0 : ℝ) 1, K'.path s' t = K.path s (θ t)

omit [T2Space S] in
theorem SameDirection.edge_eq {s : K.Side} {s' : K'.Side} (h : SameDirection s s') :
    K'.edge s' = K.edge s := by
  obtain ⟨θ, hθ, h⟩ := h
  have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine Subtype.ext (K.isPLCW.edge_eq (K'.edge s').2 (K.edge s).2
    ((K'.map_rim_mem s' (Ioo_subset_Icc_self h1)).2 h1) ?_)
  rw [h _ (Ioo_subset_Icc_self h1)]
  exact (K.map_rim_mem s (hθ.mapsTo (Ioo_subset_Icc_self h1))).2 (hθ.mapsTo_Ioo h1)

variable (hK : K.IsMatched) (hK' : K'.IsMatched)

include hK' in
/-- Every side has one of the other polygons in the same direction. -/
theorem exists_sameDirection (s : K.Side) : ∃ s' : K'.Side, SameDirection s s' := by
  obtain ⟨s', hs'⟩ := K'.exists_edge_eq (K.edge s)
  obtain ⟨θ, hθ, h | h⟩ := (K.isEdgePath s).exists_isPLTimeChange
    (K.isPLCW.disjoint_edge (K.edge s).2) (hs' ▸ K'.isEdgePath s')
  · exact ⟨s', θ, hθ, h⟩
  · refine ⟨K'.flip s', _, hθ.reverse, fun t ht => ?_⟩
    rw [K'.path_flip hK' s' ht, h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]

include hK in
/-- Sides with one side in the same direction are equal. -/
theorem SameDirection.injective {s₁ s₂ : K.Side} {s' : K'.Side} (h₁ : SameDirection s₁ s')
    (h₂ : SameDirection s₂ s') : s₂ = s₁ := by
  rcases (edge_eq_iff hK).1 (h₂.edge_eq.symm.trans h₁.edge_eq) with h | rfl
  · exact h
  obtain ⟨θ₁, hθ₁, h₁⟩ := h₁
  obtain ⟨θ₂, hθ₂, h₂⟩ := h₂
  refine absurd (fun t ht => ?_) (hθ₂.reverse.not_reverse hθ₁)
  have ht' := Ioo_subset_Icc_self ht
  have h3 := hθ₂.mapsTo_Ioo ht
  have := (h₁ t ht').symm.trans ((h₂ t ht').trans (K.path_flip hK s₁ (hθ₂.mapsTo ht')))
  rw [(K.isEdgePath s₁).injOn (hθ₁.mapsTo_Ioo ht) ⟨by linarith [h3.2], by linarith [h3.1]⟩ this,
    sub_sub_cancel]

include hK' in
/-- A side has only one side in the same direction. -/
theorem SameDirection.unique {s : K.Side} {s₁ s₂ : K'.Side} (h₁ : SameDirection s s₁)
    (h₂ : SameDirection s s₂) : s₂ = s₁ := by
  rcases (edge_eq_iff hK').1 (h₂.edge_eq.trans h₁.edge_eq.symm) with h | rfl
  · exact h
  obtain ⟨θ₁, hθ₁, h₁⟩ := h₁
  obtain ⟨θ₂, hθ₂, h₂⟩ := h₂
  refine absurd (fun t ht => ?_) (hθ₁.not_reverse hθ₂)
  have ht' := Ioo_subset_Icc_self ht
  have h3 : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact (K.isEdgePath s).injOn (hθ₂.mapsTo_Ioo ht) (hθ₁.mapsTo_Ioo h3)
    ((h₂ t ht').symm.trans ((K'.path_flip hK' s₁ ht').trans (h₁ _ (Ioo_subset_Icc_self h3))))

omit [T2Space S] in
/-- Sides in the same direction are on one polygon. -/
theorem SameDirection.fst_eq {s : K.Side} {s' : K'.Side} (h : SameDirection s s') : s'.1 = s.1 := by
  obtain ⟨θ, hθ, h⟩ := h
  obtain ⟨z, hz, z', hz', -, -, e⟩ := K.exists_meet_side K' hθ h ⟨le_rfl, zero_le_one⟩ one_pos
  exact Subtype.ext (K.isPLCW.cell_eq s'.1.2 s.1.2 (K'.map_mem hz') (e ▸ K.map_mem hz))

include hK' in
/-- **The order of the sides** does not depend on the polygons. -/
theorem SameDirection.next {s : K.Side} {s' : K'.Side} (h : SameDirection s s') :
    SameDirection (K.next s) (K'.next s') := by
  obtain ⟨u', hu'⟩ := exists_sameDirection hK' (K.next s)
  obtain ⟨δ, hδ⟩ := K'.exists_isCornerRadius
  -- the polygon close to the corner is connected and in the corners of the other polygons
  have hcorner : K.corner (K.next s) ∈ unitSquare :=
    (rim_mem (K.time_mem (K.next s) ⟨le_rfl, zero_le_one⟩)).1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (K.continuousOn_map s.1 _ hcorner
    (K'.iUnion_cornerPart_mem_nhds hδ.pos (K.isEdgePath (K.next s)).zero_mem))
  let O : Set S := K.map s.1 '' (Metric.ball (K.corner (K.next s)) ε ∩ openUnitSquare)
  have hO : IsPreconnected O := ((convex_ball _ ε).inter
    convex_openUnitSquare).isPreconnected.image _ ((K.continuousOn_map s.1).mono
      (inter_subset_right.trans openUnitSquare_subset))
  have hunique : ∀ x y : K'.Side, (O ∩ K'.cornerPart δ x).Nonempty →
      (O ∩ K'.cornerPart δ y).Nonempty → y = x := fun x y hx hy => by
    by_contra hne
    have hsub : O ⊆ K'.cornerPart δ x ∪ ⋃ w ∈ {w | w ≠ x}, K'.cornerPart δ w := by
      rintro - ⟨z, hz, rfl⟩
      obtain ⟨w, -, hw⟩ := mem_iUnion₂.1 (hball ⟨hz.1, openUnitSquare_subset hz.2⟩)
      by_cases h : w = x
      · exact .inl (h ▸ hw)
      · exact .inr (mem_biUnion (show w ∈ {w | w ≠ x} from h) hw)
    obtain ⟨-, ⟨z, hz, rfl⟩, h1, h2⟩ := isPreconnected_closed_iff.1 hO _ _
      (K'.isClosed_cornerPart δ x) ((toFinite _).isClosed_biUnion fun w _ =>
        K'.isClosed_cornerPart δ w) hsub hx
      (hy.mono (inter_subset_inter_right _ (subset_biUnion_of_mem (u := K'.cornerPart δ)
        (show y ∈ {w | w ≠ x} from hne))))
    obtain ⟨w, hw, h2⟩ := mem_iUnion₂.1 h2
    exact hw (eq_of_mem_cornerPart hδ (K.map_mem hz.2) h1 h2)
  -- it meets the corners at both sides
  obtain ⟨θ, hθ, h⟩ := h
  obtain ⟨θ', hθ', h'⟩ := hu'
  have hm : 0 < min ε δ := lt_min hε hδ.pos
  obtain ⟨z₁, hz₁, w₁, hw₁, h1, h2, e₁⟩ := K.exists_meet_side K' hθ h ⟨zero_le_one, le_rfl⟩ hm
  obtain ⟨z₂, hz₂, w₂, hw₂, h3, h4, e₂⟩ := K.exists_meet_side K' hθ' h' ⟨le_rfl, zero_le_one⟩ hm
  rw [hθ.one, ← K.rim_time_next] at h1
  rw [← K'.rim_time_next] at h2
  rw [hθ'.zero] at h3
  have := hunique u' (K'.next s')
    ⟨_, ⟨z₂, ⟨h3.trans_le (min_le_left _ _), hz₂⟩, rfl⟩, w₂,
      ⟨(h4.trans_le (min_le_right _ _)).le, openUnitSquare_subset hw₂⟩, e₂.symm⟩
    ⟨_, ⟨z₁, ⟨h1.trans_le (min_le_left _ _), hz₁⟩, rfl⟩, w₁,
      ⟨(h2.trans_le (min_le_right _ _)).le, openUnitSquare_subset hw₁⟩, e₁.symm⟩
  exact this ▸ ⟨θ', hθ', h'⟩

include hK hK' in
/-- The other sides of sides in the same direction. -/
theorem SameDirection.flip {s : K.Side} {s' : K'.Side} (h : SameDirection s s') :
    SameDirection (K.flip s) (K'.flip s') := by
  obtain ⟨θ, hθ, h⟩ := h
  refine ⟨_, hθ.reverse, fun t ht => ?_⟩
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [K'.path_flip hK' s' ht, K.path_flip hK s (hθ.reverse.mapsTo ht), sub_sub_cancel, h _ ht']

include hK hK' in
/-- **The sides of a PLCW decomposition** and their order do not depend on the polygons. -/
theorem exists_equiv : ∃ φ : K.Side ≃ K'.Side, (∀ s, φ (K.next s) = K'.next (φ s)) ∧
    (∀ s, φ (K.flip s) = K'.flip (φ s)) ∧ ∀ s, SameDirection s (φ s) := by
  choose f hf using exists_sameDirection (K := K) hK'
  choose g hg using exists_sameDirection (K := K') hK
  have hfi : Function.Injective f := fun s₁ s₂ e => ((hf s₂).injective hK (e ▸ hf s₁))
  have hgi : Function.Injective g := fun s₁ s₂ e => ((hg s₂).injective hK' (e ▸ hg s₁))
  have hfb := hfi.bijective_of_nat_card_le (Nat.card_le_card_of_injective g hgi)
  exact ⟨.ofBijective f hfb, fun s => ((hf s).next hK').unique hK' (hf _),
    fun s => ((hf s).flip hK hK').unique hK' (hf _), hf⟩

end Polygons

end BordismPresentation.StringNets

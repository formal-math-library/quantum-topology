import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowFrame
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Agree

/-!
# Runs that end on the rim

A run of a graph that ends at a point of the rim of a piece, near which the graph in the piece is
this run alone, leaves the piece there.

## Main results

* `BordismPresentation.StringNets.IsRun.isLegAt_end`: the leg at the end of a run.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {g h : ℂ → S} {Q : Set ℂ} {p q z z' : ℂ} {X : C}

omit [T2Space S] in
/-- Inside a run there are no vertices. -/
theorem IsRun.notMem_vertex (G : ColouredGraph C σ U) (hr : IsRun G.toGraphData g p q X) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : g ((1 - t : ℝ) * p + (t : ℝ) * q) ∉ range G.vertex := by
  obtain ⟨e, φ, -, hm, -, hI, he⟩ := hr (t / 2) ((t + 1) / 2) (half_pos ht.1) (by linarith [ht.1])
    (by linarith [ht.2])
  have h0 : t ∈ Icc (t / 2) ((t + 1) / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hl : t / 2 ∈ Icc (t / 2) ((t + 1) / 2) := ⟨le_rfl, h0.1.trans h0.2⟩
  have hr' : (t + 1) / 2 ∈ Icc (t / 2) ((t + 1) / 2) := ⟨h0.1.trans h0.2, le_rfl⟩
  rw [← he t h0]
  exact (G.edge_mem e _ ⟨(hI hl).1.trans_lt (hm hl h0 (by linarith [ht.1])),
    (hm h0 hr' (by linarith [ht.2])).trans_le (hI hr').2⟩).2

/-- **A run that ends on the rim of a piece is a leg there**, when near its end the graph in the
piece is the run alone. -/
theorem IsRun.isLegAt_end (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ g) (hpz : p ≠ z)
    (hseg : segment ℝ p z ⊆ unitSquare) {s : Bool}
    (hr : IsRun G.toGraphData g (cond s p z) (cond s z p) X) (hv : g z ∉ range G.vertex)
    (hz' : h z' = g z) (hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), g ((1 - t : ℝ) * p + (t : ℝ) * z) ∈ h '' Q)
    (hnear : ∀ᶠ x in 𝓝 (g z), x ∈ G.support → x ∈ h '' Q → x ∈ g '' segment ℝ p z) :
    IsLegAt G.toGraphData h Q ⟨z', (X, s)⟩ := by
  set γ : ℝ → S := fun t => g ((1 - t : ℝ) * p + (t : ℝ) * z) with hγ
  have hcombo : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * z ∈ unitSquare :=
    fun t ht => hseg (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩)
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (continuousOn_disc hd).comp (by fun_prop) hcombo
  have hγi : InjOn γ (Icc 0 1) := by
    intro a ha b hb hab
    have h1 := hd.injOn (hcombo a ha) (hcombo b hb) hab
    have h2 : ((b - a : ℝ) : ℂ) * (p - z) = 0 := by
      push_cast at h1 ⊢
      linear_combination h1
    rcases mul_eq_zero.1 h2 with h | h
    · exact (sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h)).symm
    · exact absurd (sub_eq_zero.1 h) hpz
  have hsupp : g '' segment ℝ p z ⊆ G.support := by
    cases s
    · rw [segment_symm]
      exact hr.image_segment_subset hd G (by rwa [cond_false, cond_false, segment_symm])
    · exact hr.image_segment_subset hd G hseg
  have hvγ : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ range G.vertex := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | h1
    · simpa [hγ] using hv
    · cases s
      · have := hr.notMem_vertex G (t := 1 - t) ⟨by linarith, by linarith [ht.1]⟩
        simpa [hγ, add_comm] using this
      · exact hr.notMem_vertex G ⟨ht.1, h1⟩
  have hz : γ 1 = g z := by simp [hγ]
  have h12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hI : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  have hl : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨h12, le_rfl⟩
  obtain ⟨e, ψ, hψc, hψ⟩ := exists_edge_time G h12 (hγc.mono hI) fun t ht =>
    ⟨hsupp (mem_image_of_mem g (mem_segment_iff_exists.2 ⟨t, hI ht, rfl⟩)),
      hvγ t ⟨by linarith [ht.1], ht.2⟩⟩
  have hψi : InjOn ψ (Icc (1 / 2) 1) := fun a ha b hb hab =>
    hγi (hI ha) (hI hb) ((hψ a ha).2.symm.trans ((congrArg _ hab).trans (hψ b hb).2))
  -- the colour and the direction
  have hdir : G.colour e = X ∧ (s = true → StrictMonoOn ψ (Icc (1 / 2) 1)) ∧
      (s = false → StrictAntiOn ψ (Icc (1 / 2) 1)) := by
    have hor := hψc.strictMonoOn_of_injOn_Icc' h12 hψi
    have h58 : (5 / 8 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by constructor <;> norm_num
    have h78 : (7 / 8 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by constructor <;> norm_num
    cases s
    · obtain ⟨e₂, φ, hX, hm, -, hφI, he⟩ := hr (1 / 8) (3 / 8) (by norm_num) (by norm_num)
        (by norm_num)
      have key : ∀ t ∈ Icc (1 / 8 : ℝ) (3 / 8), e₂ = e ∧ φ t = ψ (1 - t) := fun t ht => by
        have ht' : 1 - t ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine eq_of_edge_eq G (hψ _ ht').1 (hφI ht) ?_
        rw [(hψ _ ht').2, he t ht]
        simp [hγ, add_comm]
      have h1 : (1 / 8 : ℝ) ∈ Icc (1 / 8 : ℝ) (3 / 8) := by constructor <;> norm_num
      have h3 : (3 / 8 : ℝ) ∈ Icc (1 / 8 : ℝ) (3 / 8) := by constructor <;> norm_num
      refine ⟨(key _ h1).1 ▸ hX, fun h => absurd h (by simp), fun _ => hor.resolve_left fun h => ?_⟩
      have h4 := hm h1 h3 (by norm_num)
      rw [(key _ h1).2, (key _ h3).2] at h4
      norm_num at h4
      exact h4.asymm (h h58 h78 (by norm_num))
    · obtain ⟨e₂, φ, hX, hm, -, hφI, he⟩ := hr (5 / 8) (7 / 8) (by norm_num) (by norm_num)
        (by norm_num)
      have key : ∀ t ∈ Icc (5 / 8 : ℝ) (7 / 8), e₂ = e ∧ φ t = ψ t := fun t ht => by
        have ht' : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact eq_of_edge_eq G (hψ _ ht').1 (hφI ht) ((hψ _ ht').2.trans (he t ht).symm)
      have h1 : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (7 / 8) := by constructor <;> norm_num
      have h3 : (7 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (7 / 8) := by constructor <;> norm_num
      refine ⟨(key _ h1).1 ▸ hX, fun _ => hor.resolve_right fun h => ?_,
        fun h => absurd h (by simp)⟩
      have h4 := hm h1 h3 (by norm_num)
      rw [(key _ h1).2, (key _ h3).2] at h4
      exact h4.asymm (h h58 h78 (by norm_num))
  obtain ⟨hcol, hmono, hanti⟩ := hdir
  have hτ := (hψ 1 hl).1
  have he1 : G.edge e (ψ 1) = g z := (hψ 1 hl).2.trans hz
  have hec : Tendsto (G.edge e) (𝓝 (ψ 1)) (𝓝 (g z)) :=
    he1 ▸ (continuousOn_graph_edge G e).continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  refine ⟨e, ψ 1, hτ, he1.trans hz'.symm, hcol, ?_⟩
  -- near its end the edge is in the piece on the run
  have key : ∀ᶠ τ in 𝓝[≠] ψ 1, (G.edge e τ ∈ h '' Q ↔ τ ∈ ψ '' Icc (1 / 2) 1) := by
    have h1 : ∀ᶠ τ in 𝓝 (ψ 1), G.edge e τ ∉ γ '' Icc 0 (1 / 2) := by
      refine hec.eventually ((isCompact_Icc.image_of_continuousOn (hγc.mono
        (Icc_subset_Icc_right h12))).isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨t, ht, h⟩
      have := hγi ⟨ht.1, ht.2.trans h12⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hz.symm)
      linarith [ht.2]
    obtain ⟨a, ha, hain⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hin
    have ha1 : max a (1 / 2) < 1 := max_lt ha (by norm_num)
    have h2 : ∀ᶠ τ in 𝓝 (ψ 1), τ ∉ ψ '' Icc (1 / 2) (max a (1 / 2)) := by
      refine (isCompact_Icc.image_of_continuousOn (hψc.mono
        (Icc_subset_Icc_right ha1.le))).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨t, ht, h⟩
      have := hψi ⟨ht.1, ht.2.trans ha1.le⟩ hl h
      linarith [ht.2]
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2,
      mem_nhdsWithin_of_mem_nhds (hec.eventually hnear),
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hτ.1 hτ.2), self_mem_nhdsWithin]
      with τ h1 h2 h3 h4 h5
    constructor
    · intro h6
      obtain ⟨w, hw, hwe⟩ := h3 (edge_mem_support G.toGraphData e (Ioo_subset_Icc_self h4)) h6
      obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hw
      have ht' : t ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨(not_le.1 fun h => h1 ⟨t, ⟨ht.1, h⟩, hwe⟩).le, ht.2⟩
      exact ⟨t, ht', (eq_of_edge_eq G h4 (Ioo_subset_Icc_self (hψ t ht').1)
        (hwe.symm.trans (hψ t ht').2.symm)).2⟩
    · rintro ⟨t, ht, rfl⟩
      rw [(hψ t ht).2]
      exact hain ⟨(le_max_left _ _).trans_lt (not_le.1 fun h => h2 ⟨t, ⟨ht.1, h⟩, rfl⟩),
        ht.2.lt_of_ne fun h => h5 (congrArg ψ h)⟩
  have hr2 : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, h12⟩
  cases s
  · filter_upwards [key, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hanti rfl hr2 hl (by norm_num))),
      self_mem_nhdsWithin] with τ h1 h2 h3
    rw [h1]
    simp only [Bool.false_eq_true, iff_false, not_lt]
    refine ⟨?_, fun h => intermediate_value_Icc' h12 hψc ⟨h, h2.le⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact (hanti rfl).antitoneOn ht hl ht.2
  · filter_upwards [key, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hmono rfl hr2 hl (by norm_num))),
      self_mem_nhdsWithin] with τ h1 h2 h3
    rw [h1]
    simp only [iff_true]
    refine ⟨?_, fun h => intermediate_value_Icc h12 hψc ⟨h2.le, h.le⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ((hmono rfl).monotoneOn ht hl ht.2).lt_of_ne h3

end BordismPresentation.StringNets

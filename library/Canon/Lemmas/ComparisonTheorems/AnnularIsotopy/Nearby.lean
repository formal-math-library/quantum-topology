/-
Moving a planar diagram a little.
-/
import Canon.Lemmas.Autonomous.Sweep.Soundness

/-!
# Moving a planar diagram a little

When the vertices of a polygonal diagram are moved a little, its ends being kept, and the winding
numbers are counted again, the result is a diagram, and the class of the sweep is the same.

## Main results

* `ComparisonTheorems.AnnularIsotopy.eventually_exists_diagram`: the moved diagram.
-/

namespace ComparisonTheorems.AnnularIsotopy

universe u

open Autonomous Autonomous.WordCat Autonomous.Diagram Filter Topology

variable {S : Signature.{u}}

/-- Near a diagram the configurations are valid for the winding numbers counted again, and their
sweeps have the same class. -/
theorem exists_eventually_valid (D : Diagram S) : ∃ δ₀ > 0, ∀ᶠ φ in nearId,
    (D.cfg.map φ).Valid 0 (Edge.numAt δ₀ 0) ∧ Eqv D.dom D.cod D.sweep
      (sweepAt 0 (Edge.numAt δ₀ 0) (D.cfg.map φ).edges (D.cfg.map φ).boxes D.dom) := by
  classical
  obtain ⟨δ₀, hδ₀, hval, hgen⟩ := D.exists_tilt
  have hv0 := (hval 0 ⟨le_rfl, hδ₀.le⟩).1
  obtain ⟨hvδ, -, hfw⟩ := hval δ₀ ⟨hδ₀.le, le_rfl⟩
  have hbox : ∀ b ∈ D.cfg.boxes, ∀ e ∈ D.cfg.edges, e.EndsAt b.1 →
      0 < lev 0 (e.tgt - e.src) * lev δ₀ (e.tgt - e.src) := by
    intro b hb e he heb
    have h3 := hfw e he
    simp only [Fwd] at h3
    rcases lt_or_gt_of_ne (hv0.box_side b hb e he heb) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hvδ.box_side b hb e he heb) with h2 | h2
    · exact mul_pos_of_neg_of_neg h1 h2
    · exact absurd (h3.1 (Or.inl h2)) (by rintro (h | ⟨h, -⟩) <;> linarith)
    · exact absurd (h3.2 (Or.inl h1)) (by rintro (h | ⟨h, -⟩) <;> linarith)
    · exact mul_pos h1 h2
  obtain ⟨ε₁, hε₁, H₁⟩ := eventually_nearId_iff.1 (hvδ.eventually_map_robust
    (hgen δ₀ ⟨hδ₀, le_rfl⟩) hv0.ins_before hv0.outs_after hbox)
  obtain ⟨ε₂, hε₂, hsep⟩ := exists_two_mul_le_dist D.cfg.points
  refine ⟨δ₀, hδ₀, eventually_nearId_iff.2 ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun φ hφ => ?_⟩⟩
  have hB : ∀ ψ : ℝ × ℝ → ℝ × ℝ, (∀ p, dist (ψ p) p < min ε₁ ε₂) →
      (D.cfg.map ψ).Robust δ₀ ∧ (D.cfg.map ψ).Generic δ₀ := fun ψ hψ =>
    let h := H₁ ψ fun p => (hψ p).trans_le (min_le_left _ _)
    ⟨h.1, h.2.1⟩
  have hsw : sweepAt 0 (Edge.numAt δ₀ 0) D.cfg.edges D.cfg.boxes D.cfg.dom = D.sweep := by
    rw [cfg_dom]
    exact sweepAt_congr_num (fun e he => by simp [Edge.numAt, corr, hfw e he]) _
  have key := Cfg.eqv_sweepAt_hybrid hδ₀ (lt_min hε₁ hε₂) hB
    (fun u w hu hw huw => (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
      (hsep u (Cfg.mem_points hu) w (Cfg.mem_points hw) huw)) hφ
    (by rw [hsw, cfg_dom, cfg_cod]; exact D.isPath_sweep) D.cfg.points
  rw [Cfg.map_congr (φ' := φ) fun p hp => by simp [Cfg.mem_points hp], hsw, cfg_dom, cfg_cod] at key
  exact ⟨(hB φ hφ).1 0 Set.left_mem_uIcc, key⟩

/-- Points that are close to the vertices of a diagram. -/
def Close (D : Diagram S) (φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p, D.cfg.IsVertex p → (D.left < p.1 → D.left < (φ p).1) ∧ (p.1 < D.right → (φ p).1 < D.right) ∧
    D.bottom < (φ p).2 ∧ (φ p).2 < D.top

/-- Points close enough to those of a diagram are close to its vertices. -/
theorem eventually_close (D : Diagram S) : ∀ᶠ φ in nearId, Close D φ := by
  have key : ∀ p ∈ {p | p ∈ D.cfg.points}, ∀ᶠ φ in nearId, D.cfg.IsVertex p →
      (D.left < p.1 → D.left < (φ p).1) ∧ (p.1 < D.right → (φ p).1 < D.right) ∧
        D.bottom < (φ p).2 ∧ (φ p).2 < D.top := by
    intro p _
    by_cases hp : D.cfg.IsVertex p
    · have ht : Tendsto (fun φ : ℝ × ℝ → ℝ × ℝ => φ p) nearId (𝓝 p) := Metric.tendsto_nhds.2
        fun ε hε => eventually_nearId_iff.2 ⟨ε, hε, fun φ h => h p⟩
      have ht₁ := (continuous_fst.tendsto p).comp ht
      have ht₂ := (continuous_snd.tendsto p).comp ht
      have hb : D.bottom < p.2 ∧ p.2 < D.top := by
        rcases hp with ⟨e, he, hp⟩ | hp
        · exact (D.edge_mem e he p hp).2.2
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
          exact (D.box_mem b hb).2.2
      have h₁ : ∀ᶠ φ in nearId, D.left < p.1 → D.left < (φ p).1 := by
        by_cases h : D.left < p.1
        · filter_upwards [ht₁.eventually_const_lt h] with φ hφ _ using hφ
        · exact Eventually.of_forall fun φ h' => absurd h' h
      have h₂ : ∀ᶠ φ in nearId, p.1 < D.right → (φ p).1 < D.right := by
        by_cases h : p.1 < D.right
        · filter_upwards [ht₁.eventually_lt_const h] with φ hφ _ using hφ
        · exact Eventually.of_forall fun φ h' => absurd h' h
      filter_upwards [h₁, h₂, ht₂.eventually_const_lt hb.1, ht₂.eventually_lt_const hb.2]
        with φ a₁ a₂ a₃ a₄ _ using ⟨a₁, a₂, a₃, a₄⟩
    · exact Eventually.of_forall fun φ h => absurd h hp
  filter_upwards [(eventually_all_finite (List.finite_toSet _)).2 key] with φ h p hp
  exact h p (Cfg.mem_points (Or.inl hp)) hp

/-- A valid configuration close to a diagram, with the same ends, is a diagram. -/
theorem exists_diagram_of_valid {D : Diagram S} {φ : ℝ × ℝ → ℝ × ℝ} {ν : Edge S.Obj → ℤ}
    (hv : (D.cfg.map φ).Valid 0 ν) (hc : Close D φ)
    (hin : ∀ x ∈ D.ins, φ (D.left, x.1) = (D.left, x.1))
    (hout : ∀ x ∈ D.outs, φ (D.right, x.1) = (D.right, x.1)) :
    ∃ D' : Diagram S, D'.left = D.left ∧ D'.right = D.right ∧ D'.ins = D.ins ∧ D'.outs = D.outs ∧
      D'.edges = ((D.cfg.map φ).edges).map (Edge.setNum ν) ∧
      D'.boxes = D.boxes.map (Prod.map φ id) := by
  have hins : (D.cfg.map φ).ins = D.ins.map fun x => ((D.left, x.1), x.2) := by
    simp only [Cfg.map, cfg, List.map_map]
    exact List.map_congr_left fun x hx => by simp [hin x hx]
  have houts : (D.cfg.map φ).outs = D.outs.map fun x => ((D.right, x.1), x.2) := by
    simp only [Cfg.map, cfg, List.map_map]
    exact List.map_congr_left fun x hx => by simp [hout x hx]
  have hleft : ∀ p, (D.cfg.map φ).IsIn p → p.1 = D.left := by
    intro p hp
    rw [Cfg.IsIn, hins, List.map_map] at hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    rfl
  have hright : ∀ p, (D.cfg.map φ).IsOut p → p.1 = D.right := by
    intro p hp
    rw [Cfg.IsOut, houts, List.map_map] at hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    rfl
  have hmem : ∀ e ∈ (D.cfg.map φ).edges, ∀ p, e.EndsAt p → D.left ≤ p.1 ∧ p.1 ≤ D.right ∧
      (p.1 = D.left → (D.cfg.map φ).IsIn p) ∧ (p.1 = D.right → (D.cfg.map φ).IsOut p) ∧
      D.bottom < p.2 ∧ p.2 < D.top := by
    intro e he p hp
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    obtain ⟨p₀, hp₀, rfl⟩ : ∃ p₀, e₀.EndsAt p₀ ∧ φ p₀ = p := by
      rcases hp with hp | hp
      · exact ⟨_, Or.inl rfl, hp⟩
      · exact ⟨_, Or.inr rfl, hp⟩
    obtain ⟨c₁, c₂, c₃⟩ := hc p₀ (Or.inl ⟨e₀, he₀, hp₀⟩)
    obtain ⟨m₁, m₂, -⟩ := D.edge_mem e₀ he₀ p₀ hp₀
    rcases m₁.eq_or_lt with h | h
    · have hi := (D.edge_ins e₀ he₀ p₀ hp₀ h.symm).1
      have hp₁ : (D.left, p₀.2) = p₀ := Prod.ext h rfl
      have hφ := hin _ hi
      simp only [hp₁] at hφ
      have hin' : (D.cfg.map φ).IsIn p₀ := by
        rw [Cfg.IsIn, hins, List.map_map]
        exact List.mem_map.2 ⟨_, hi, hp₁⟩
      rw [hφ] at c₂ c₃ ⊢
      exact ⟨m₁, m₂, fun _ => hin', fun h' => absurd (h.trans h') D.left_lt_right.ne, c₃⟩
    · rcases m₂.eq_or_lt with h' | h'
      · have ho := (D.edge_outs e₀ he₀ p₀ hp₀ h').1
        have hp₁ : (D.right, p₀.2) = p₀ := Prod.ext h'.symm rfl
        have hφ := hout _ ho
        simp only [hp₁] at hφ
        have hout' : (D.cfg.map φ).IsOut p₀ := by
          rw [Cfg.IsOut, houts, List.map_map]
          exact List.mem_map.2 ⟨_, ho, hp₁⟩
        rw [hφ] at c₁ c₃ ⊢
        exact ⟨m₁, m₂, fun h'' => absurd h'' h.ne', fun _ => hout', c₃⟩
      · exact ⟨(c₁ h).le, (c₂ h').le, fun h'' => absurd h'' (c₁ h).ne',
          fun h'' => absurd h'' (c₂ h').ne, c₃⟩
  have hside : ∀ e ∈ (D.cfg.map φ).edges, e.src.1 = e.tgt.1 →
      e.src.1 ≠ D.left ∧ e.src.1 ≠ D.right := by
    intro x hx h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    change (φ e.src).1 = (φ e.tgt).1 at h
    obtain ⟨c₁, c₂, -⟩ := hc e.src (Or.inl ⟨e, he, Or.inl rfl⟩)
    obtain ⟨d₁, d₂, -⟩ := hc e.tgt (Or.inl ⟨e, he, Or.inr rfl⟩)
    obtain ⟨m₁, m₂, -⟩ := D.edge_mem e he e.src (Or.inl rfl)
    obtain ⟨n₁, n₂, -⟩ := D.edge_mem e he e.tgt (Or.inr rfl)
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · change (φ e.src).1 = D.left at h'
      have a₁ := m₁.antisymm' (not_lt.1 fun h₁ => (c₁ h₁).ne' h')
      have a₂ := n₁.antisymm' (not_lt.1 fun h₁ => (d₁ h₁).ne' (h.symm.trans h'))
      exact (D.edge_ins e he e.src (Or.inl rfl) a₁).2 (a₁.trans a₂.symm)
    · change (φ e.src).1 = D.right at h'
      have a₁ := m₂.antisymm (not_lt.1 fun h₁ => (c₂ h₁).ne h')
      have a₂ := n₂.antisymm (not_lt.1 fun h₁ => (d₂ h₁).ne (h.symm.trans h'))
      exact (D.edge_outs e he e.src (Or.inl rfl) a₁).2 (a₁.trans a₂.symm)
  have hrun : ∀ e ∈ (D.cfg.map φ).edges, Runs (e.tgt - e.src) (ν e) := by
    intro e he
    have := hv.runs e he
    simpa only [RunsAt, Fwd, lev_zero, Runs, Forward] using this
  have hne : ∀ e ∈ (D.cfg.map φ).edges, e.src ≠ e.tgt := by
    intro e he h
    have := hrun e he
    rw [h, sub_self] at this
    simp [Runs, Forward] at this
  have hfan : ∀ p s ws, IsFanAt 0 ν (D.cfg.map φ).edges p s ws →
      IsFan (((D.cfg.map φ).edges).map (Edge.setNum ν)) p s ws := by
    rintro p s ws ⟨L, h₁, h₂, h₃, h₄⟩
    refine ⟨L, h₁, h₂, fun x hx => ?_, fun x hx p' hp hlt => ?_⟩
    · obtain ⟨a₁, e, he, a₂, a₃⟩ := h₃ x hx
      rw [lev_zero] at a₁
      exact ⟨a₁, _, List.mem_map_of_mem he, a₂, a₃⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact h₄ e he p' hp (by rwa [lev_zero])
  refine ⟨{
    left := D.left
    right := D.right
    bottom := D.bottom
    top := D.top
    edges := ((D.cfg.map φ).edges).map (Edge.setNum ν)
    boxes := D.boxes.map (Prod.map φ id)
    ins := D.ins
    outs := D.outs
    left_lt_right := D.left_lt_right
    bottom_lt_top := D.bottom_lt_top
    edges_nodup := ?_
    boxes_nodup := hv.boxes_nodup
    edge_ne := ?_
    edge_runs := ?_
    edge_mem := ?_
    box_mem := ?_
    planar := ?_
    box_planar := ?_
    joint_tgt := ?_
    joint_src := ?_
    tgt_inj := ?_
    src_inj := ?_
    joint_mem := ?_
    ins_sorted := D.ins_sorted
    outs_sorted := D.outs_sorted
    ins_edge := ?_
    outs_edge := ?_
    edge_ins := ?_
    edge_outs := ?_
    box_side := ?_
    box_dom := ?_
    box_cod := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- edges_nodup
    refine List.Nodup.map_on (fun e he e' he' h => ?_) hv.edges_nodup
    by_contra hee
    have h₁ : (Edge.setNum ν e).src = (Edge.setNum ν e').src := by rw [h]
    have h₂ : (Edge.setNum ν e).tgt = (Edge.setNum ν e').tgt := by rw [h]
    change e.src = e'.src at h₁
    change e.tgt = e'.tgt at h₂
    have hm := midpoint_mem_segment (𝕜 := ℝ) e.src e.tgt
    rcases (hv.planar e he e' he' hee _ hm (by rwa [← h₁, ← h₂])).1 with h₃ | h₃
    · exact hne e he ((midpoint_eq_left_iff ℝ).1 h₃.symm)
    · exact hne e he ((midpoint_eq_right_iff ℝ).1 h₃.symm)
  · -- edge_ne
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hne e he
  · -- edge_runs
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hrun e he
  · -- edge_mem
    intro x hx p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h₁, h₂, -, -, h₃⟩ := hmem e he p hp
    exact ⟨h₁, h₂, h₃⟩
  · -- box_mem
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h₁, h₂, h₃⟩ := hc b.1 (Or.inr (List.mem_map_of_mem hb))
    exact ⟨h₁ (D.box_mem b hb).1, h₂ (D.box_mem b hb).2.1, h₃⟩
  · -- planar
    intro x hx x' hx' hee p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx'
    exact hv.planar e he e' he' (fun h => hee (by rw [h])) p hp hp'
  · -- box_planar
    intro b hb x hx hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hv.box_planar b hb e he hp
  · -- joint_tgt
    intro x hx h₁ h₂ hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', he', a₁, a₂, a₃⟩ := hv.joint_tgt e he hp
      (fun h => h₁.ne' (hleft _ h)) fun h => h₂.ne (hright _ h)
    exact ⟨_, List.mem_map_of_mem he', a₁, a₂, a₃⟩
  · -- joint_src
    intro x hx h₁ h₂ hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', he', a₁⟩ := hv.joint_src e he hp
      (fun h => h₁.ne' (hleft _ h)) fun h => h₂.ne (hright _ h)
    exact ⟨_, List.mem_map_of_mem he', a₁⟩
  · -- tgt_inj
    intro x hx x' hx' h hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx'
    rw [hv.tgt_inj e he e' he' h hp]
  · -- src_inj
    intro x hx x' hx' h hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx'
    rw [hv.src_inj e he e' he' h hp]
  · -- joint_mem
    intro x hx x' hx' h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx'
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hmem e he e.tgt (Or.inr rfl)
    obtain ⟨h₅, h₆⟩ := hv.joint_inner e he e' he' h
    exact ⟨lt_of_le_of_ne h₁ fun h => h₅ (h₃ h.symm), lt_of_le_of_ne h₂ fun h => h₆ (h₄ h)⟩
  · -- ins_edge
    intro x hx
    obtain ⟨e, he, h₁, h₂⟩ := hv.ins_edge ((D.left, x.1), x.2) (by
      rw [hins]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
    exact ⟨_, List.mem_map_of_mem he, h₁, h₂⟩
  · -- outs_edge
    intro x hx
    obtain ⟨e, he, h₁, h₂⟩ := hv.outs_edge ((D.right, x.1), x.2) (by
      rw [houts]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
    exact ⟨_, List.mem_map_of_mem he, h₁, h₂⟩
  · -- edge_ins
    intro x hx p hp h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    refine ⟨?_, fun h' => (hside e he h').1 ?_⟩
    · have := hv.edge_ins e he p hp ((hmem e he p hp).2.2.1 h)
      rw [hins] at this
      obtain ⟨y, hy, hyp⟩ := List.mem_map.1 this
      have h₁ : y = (p.2, (e.obj, ν e)) :=
        Prod.ext (congrArg (fun x => x.1.2) hyp) (congrArg (fun x => x.2) hyp)
      rwa [h₁] at hy
    · rcases hp with hp | hp
      · rw [← h, ← hp]; rfl
      · rw [← h, ← hp]; exact h'
  · -- edge_outs
    intro x hx p hp h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    refine ⟨?_, fun h' => (hside e he h').2 ?_⟩
    · have := hv.edge_outs e he p hp ((hmem e he p hp).2.2.2.1 h)
      rw [houts] at this
      obtain ⟨y, hy, hyp⟩ := List.mem_map.1 this
      have h₁ : y = (p.2, (e.obj, ν e)) :=
        Prod.ext (congrArg (fun x => x.1.2) hyp) (congrArg (fun x => x.2) hyp)
      rwa [h₁] at hy
    · rcases hp with hp | hp
      · rw [← h, ← hp]; rfl
      · rw [← h, ← hp]; exact h'
  · -- box_side
    intro b hb x hx hp h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    refine hv.box_side b hb e he hp ?_
    rw [lev_zero]
    exact sub_eq_zero.2 h.symm
  · exact fun b hb => hfan _ _ _ (hv.box_dom b hb)
  · exact fun b hb => hfan _ _ _ (hv.box_cod b hb)

/-- When the vertices of a diagram are moved a little and its ends are kept, the result is a diagram
for suitable winding numbers, and its sweep has the same class. -/
theorem eventually_exists_diagram (D : Diagram S) : ∀ᶠ φ in nearId,
    (∀ x ∈ D.ins, φ (D.left, x.1) = (D.left, x.1)) →
    (∀ x ∈ D.outs, φ (D.right, x.1) = (D.right, x.1)) →
    ∃ (D' : Diagram S) (ν : Edge S.Obj → ℤ), D'.ins = D.ins ∧ D'.outs = D.outs ∧
      D'.edges = (D.edges.map (Edge.map φ)).map (Edge.setNum ν) ∧
      D'.boxes = D.boxes.map (Prod.map φ id) ∧ Eqv D.dom D.cod D.sweep D'.sweep := by
  obtain ⟨δ₀, -, h⟩ := exists_eventually_valid D
  filter_upwards [h, eventually_close D] with φ hφ hc hin hout
  obtain ⟨D', -, -, h₁, h₂, h₃, h₄⟩ := exists_diagram_of_valid hφ.1 hc hin hout
  refine ⟨D', _, h₁, h₂, h₃, h₄, ?_⟩
  have h₅ : D'.sweep =
      sweepAt 0 (Edge.numAt δ₀ 0) (D.cfg.map φ).edges (D.cfg.map φ).boxes D.dom := by
    rw [← sweepAt_setNum, ← h₃]
    show sweepAt 0 Edge.num D'.edges D'.boxes D'.dom = _
    rw [h₄, Diagram.dom, h₁]
    rfl
  rw [h₅]
  exact hφ.2

end ComparisonTheorems.AnnularIsotopy

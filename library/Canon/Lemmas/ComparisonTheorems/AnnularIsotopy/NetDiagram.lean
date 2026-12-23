/-
Polygonal pictures with one hole as planar diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Net

/-!
# The diagram of a polygonal picture

The halves of the edges of a polygonal picture are given directions and winding numbers.  In the
middle of every edge that is not vertical there is a mark, where these may change freely, so closed
strings are possible.  The halves, with the hole and the marks as boxes, are a diagram.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.Net.IsLabelled`: directions and winding numbers that fit together.

## Main results

* `ComparisonTheorems.AnnularIsotopy.Net.IsDrawn.exists_diagram_of_isLabelled`: the diagram.
-/

namespace ComparisonTheorems.AnnularIsotopy

open Autonomous

/-! ### Scaling -/

/-- Running forward does not depend on the length of a vector. -/
theorem forward_smul {c : ℝ} (hc : 0 < c) {v : ℝ × ℝ} (h : Forward v) : Forward (c • v) := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (mul_pos hc h)
  · exact Or.inr ⟨by show c * v.1 = 0; rw [h, mul_zero], mul_pos hc h'⟩

/-- The agreement with a winding number does not depend on the length of a vector. -/
theorem runs_smul {c : ℝ} (hc : 0 < c) {v : ℝ × ℝ} {n : ℤ} (h : Runs v n) : Runs (c • v) n := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h, forward_smul hc h'⟩
  · exact Or.inr ⟨h, by rw [← smul_neg]; exact forward_smul hc h'⟩

/-- The cross product of scaled vectors. -/
theorem cross_smul_smul (c c' : ℝ) (u v : ℝ × ℝ) :
    cross (c • u) (c' • v) = c * c' * cross u v := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The rule for consecutive winding numbers does not depend on the lengths of the vectors. -/
theorem turn_smul {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') {u v : ℝ × ℝ} {n m : ℤ}
    (h : Turn u n v m) : Turn (c • u) n (c' • v) m := by
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, by rw [cross_smul_smul]; positivity⟩)
  · exact Or.inr (Or.inr ⟨h, by
      rw [cross_smul_smul]; exact mul_neg_of_pos_of_neg (mul_pos hc hc') h'⟩)

namespace Net

variable {V E : Type} (N : Net V E)

/-- The halves of the edges have directions (away from the vertex if `o`) and winding numbers
`num` that agree with the way they run; they fit together at the vertices, and at the middles of the
vertical edges. -/
structure IsLabelled (q : V → ℝ × ℝ) (o : E × Bool → Bool) (num : E × Bool → ℤ) : Prop where
  runs : ∀ d, Runs (bif o d then q (N.far d) - q (N.vert d) else q (N.vert d) - q (N.far d)) (num d)
  vertical : ∀ d, (q (N.vert d)).1 = (q (N.far d)).1 → o (flip d) = !o d ∧ num (flip d) = num d
  joint : ∀ d d', N.vert d' = N.vert d → d' ≠ d → N.vert d ≠ N.hole → o d' = !o d
  turn : ∀ d d', N.vert d' = N.vert d → d' ≠ d → N.vert d ≠ N.hole → o d = false →
    Turn (q (N.vert d) - q (N.far d)) (num d) (q (N.far d') - q (N.vert d)) (num d')

/-- The half of an edge at one of its ends, with its direction and winding number. -/
noncomputable def half (q : V → ℝ × ℝ) (o : E × Bool → Bool) (num : E × Bool → ℤ)
    (d : E × Bool) : Edge Unit :=
  bif o d then (q (N.vert d), N.mid q d.1, (), num d) else (N.mid q d.1, q (N.vert d), (), num d)

section Half

variable {N} {q : V → ℝ × ℝ} {o : E × Bool → Bool} {num : E × Bool → ℤ} {d : E × Bool}

/-- The label of a half edge. -/
theorem half_label : (N.half q o num d).label = ((), num d) := by
  rw [half]; cases o d <;> rfl

/-- The winding number of a half edge. -/
theorem half_num : (N.half q o num d).num = num d := by
  rw [half]; cases o d <;> rfl

/-- The source of a half edge. -/
theorem half_src : (N.half q o num d).src = bif o d then q (N.vert d) else N.mid q d.1 := by
  rw [half]; cases o d <;> rfl

/-- The target of a half edge. -/
theorem half_tgt : (N.half q o num d).tgt = bif o d then N.mid q d.1 else q (N.vert d) := by
  rw [half]; cases o d <;> rfl

/-- The end points of a half edge. -/
theorem half_endsAt {p : ℝ × ℝ} :
    (N.half q o num d).EndsAt p ↔ q (N.vert d) = p ∨ N.mid q d.1 = p := by
  rw [half, Edge.EndsAt]
  cases o d
  · exact Or.comm
  · exact Iff.rfl

/-- The two end points of a half edge. -/
theorem half_joins {p p' : ℝ × ℝ} : (N.half q o num d).Joins p p' ↔
    (q (N.vert d) = p ∧ N.mid q d.1 = p') ∨ (N.mid q d.1 = p ∧ q (N.vert d) = p') := by
  rw [half, Edge.Joins]
  cases o d
  · show (N.mid q d.1 = p ∧ q (N.vert d) = p') ∨ (N.mid q d.1 = p' ∧ q (N.vert d) = p) ↔ _
    tauto
  · show (q (N.vert d) = p ∧ N.mid q d.1 = p') ∨ (q (N.vert d) = p' ∧ N.mid q d.1 = p) ↔ _
    tauto

/-- The segment of a half edge. -/
theorem half_segment : segment ℝ (N.half q o num d).src (N.half q o num d).tgt = N.halfSeg q d := by
  rw [half]
  cases o d
  · exact segment_symm _ _ _
  · rfl

variable (N q d) in
/-- The vector from the vertex to the middle of an edge. -/
theorem mid_sub : N.mid q d.1 - q (N.vert d) = (2⁻¹ : ℝ) • (q (N.far d) - q (N.vert d)) := by
  rw [mid_eq, midpoint_sub_left, invOf_eq_inv]

variable (N q d) in
/-- The vector from the middle of an edge to the vertex. -/
theorem sub_mid : q (N.vert d) - N.mid q d.1 = (2⁻¹ : ℝ) • (q (N.vert d) - q (N.far d)) := by
  rw [← neg_sub, mid_sub, ← smul_neg, neg_sub]

/-- The direction of a half edge. -/
theorem half_dir : (N.half q o num d).tgt - (N.half q o num d).src =
    (2⁻¹ : ℝ) • (bif o d then q (N.far d) - q (N.vert d) else q (N.vert d) - q (N.far d)) := by
  rw [half_tgt, half_src]
  cases o d
  · exact N.sub_mid q d
  · exact N.mid_sub q d

variable (N q d) in
/-- The abscissa of the middle of an edge. -/
theorem mid_fst : (N.mid q d.1).1 = ((q (N.vert d)).1 + (q (N.far d)).1) / 2 := by
  have := congrArg Prod.fst (N.mid_sub q d)
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
  linarith

variable (N q d) in
/-- The ordinate of the middle of an edge. -/
theorem mid_snd : (N.mid q d.1).2 = ((q (N.vert d)).2 + (q (N.far d)).2) / 2 := by
  have := congrArg Prod.snd (N.mid_sub q d)
  simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at this
  linarith

/-- A half edge is vertical exactly when the edge is. -/
theorem half_side : (N.half q o num d).src.1 ≠ (N.half q o num d).tgt.1 ↔
    (q (N.vert d)).1 ≠ (q (N.far d)).1 := by
  have h := N.mid_fst q d
  have e : (q (N.vert d)).1 = (N.mid q d.1).1 ↔ (q (N.vert d)).1 = (q (N.far d)).1 := by
    rw [h]
    constructor <;> intro h <;> linarith
  rw [half_src, half_tgt]
  cases o d
  · exact not_congr (eq_comm.trans e)
  · exact not_congr e

end Half

open Classical in
/-- The end of an edge that is passed first, when the edge is not vertical. -/
noncomputable def first (q : V → ℝ × ℝ) (e : E) : E × Bool :=
  if (q (N.vert (e, false))).1 < (q (N.vert (e, true))).1 then (e, false) else (e, true)

/-- The end that is passed first belongs to the edge. -/
theorem first_fst (q : V → ℝ × ℝ) (e : E) : (N.first q e).1 = e := by
  rw [first]; split_ifs <;> rfl

/-- The end that is passed first lies on the left of the other end. -/
theorem first_lt (q : V → ℝ × ℝ) {d : E × Bool} (hd : (q (N.vert d)).1 ≠ (q (N.far d)).1) :
    (q (N.vert (N.first q d.1))).1 < (q (N.far (N.first q d.1))).1 := by
  rw [first]
  split_ifs with h
  · exact h
  · refine lt_of_le_of_ne (not_lt.1 h) fun h' => ?_
    obtain ⟨e, _ | _⟩ := d
    · exact hd h'.symm
    · exact hd h'

/-- The halves at a box on one side, in their order. -/
theorem isFan_half {q : V → ℝ × ℝ} {o : E × Bool → Bool} {num : E × Bool → ℤ}
    {es : List (Edge Unit)} (hes : ∀ x, x ∈ es ↔ ∃ d, N.half q o num d = x) {p : ℝ × ℝ}
    {s : ℝ} {L : List (E × Bool)} (F : E × Bool → ℝ × ℝ)
    (h₁ : ∀ d ∈ L, (N.half q o num d).Joins p (F d) ∧ 0 < s * ((F d).1 - p.1))
    (h₂ : ∀ d p', (N.half q o num d).Joins p p' → 0 < s * (p'.1 - p.1) → d ∈ L ∧ p' = F d)
    (h₃ : L.Pairwise fun d d' => s * cross (F d - p) (F d' - p) < 0) :
    IsFan es p s (L.map fun d => ((), num d)) := by
  refine ⟨L.map fun d => (F d, ((), num d)), by simp [Function.comp_def], ?_, ?_, ?_⟩
  · rwa [List.pairwise_map]
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact ⟨(h₁ d hd).2, _, (hes _).2 ⟨d, rfl⟩, (h₁ d hd).1, half_label⟩
  · rintro _ he p' hp hlt
    obtain ⟨d, rfl⟩ := (hes _).1 he
    obtain ⟨hd, rfl⟩ := h₂ d p' hp hlt
    exact List.mem_map.2 ⟨d, hd, by rw [half_label]⟩

namespace IsDrawn

variable {N} {j : ℕ} {l r : ℝ} {q : V → ℝ × ℝ} (h : N.IsDrawn j l r q)
  {o : E × Bool → Bool} {num : E × Bool → ℤ}
include h

/-- Different ends have different half edges. -/
theorem half_injective : Function.Injective (N.half q o num) := by
  intro d d' he
  by_contra hd
  have h₁ : N.halfSeg q d = N.halfSeg q d' := by
    rw [← half_segment (o := o) (num := num), he, half_segment]
  have h₂ := h.vert_eq_of_mem (h₁ ▸ N.vert_mem_halfSeg q d)
  have h₃ := h.eq_of_mid_mem (N.halfSeg_subset q d' (h₁ ▸ N.mid_mem_halfSeg q d))
  rw [eq_flip h₃.symm hd] at h₂
  exact h.ne d h₂.symm

/-- The middle of an edge is not on the two sides of the picture. -/
theorem mid_mem (d : E × Bool) : l < (N.mid q d.1).1 ∧ (N.mid q d.1).1 < r := by
  have h₁ := h.mem d
  have h₂ := h.mem (flip d)
  have h₃ := N.mid_fst q d
  change l ≤ (q (N.far d)).1 ∧ (q (N.far d)).1 ≤ r at h₂
  constructor
  · refine lt_of_le_of_ne (by linarith) fun he => ?_
    have a₁ : (q (N.vert d)).1 = l := by linarith
    have a₂ : (q (N.vert (flip d))).1 = l := by change (q (N.far d)).1 = l; linarith
    exact h.ins_side d ((h.eq_left d).1 a₁) ((h.eq_left _).1 a₂)
  · refine lt_of_le_of_ne (by linarith) fun he => ?_
    have a₁ : (q (N.vert d)).1 = r := by linarith
    have a₂ : (q (N.vert (flip d))).1 = r := by change (q (N.far d)).1 = r; linarith
    exact h.outs_side d ((h.eq_right d).1 a₁) ((h.eq_right _).1 a₂)

/-- The halves at the hole on one side. -/
theorem isFan_hole {es : List (Edge Unit)} (hes : ∀ x, x ∈ es ↔ ∃ d, N.half q o num d = x)
    {s : ℝ} {L : List (E × Bool)}
    (h₁ : ∀ d ∈ L, N.vert d = N.hole ∧ 0 < s * ((q (N.far d)).1 - (q N.hole).1))
    (h₂ : ∀ d, N.vert d = N.hole → 0 < s * ((q (N.far d)).1 - (q N.hole).1) → d ∈ L)
    (h₃ : L.Pairwise fun d d' =>
      s * cross (q (N.far d) - q N.hole) (q (N.far d') - q N.hole) < 0) :
    IsFan es (q N.hole) s (L.map fun d => ((), num d)) := by
  have hs : ∀ d, N.vert d = N.hole →
      s * ((N.mid q d.1).1 - (q N.hole).1) = 2⁻¹ * (s * ((q (N.far d)).1 - (q N.hole).1)) := by
    intro d hd
    rw [N.mid_fst q d, hd]
    ring
  refine N.isFan_half hes (fun d => N.mid q d.1) (fun d hd => ?_) (fun d p' hj hlt => ?_) ?_
  · obtain ⟨hv, hlt⟩ := h₁ d hd
    exact ⟨half_joins.2 (Or.inl ⟨by rw [hv], rfl⟩), by rw [hs d hv]; positivity⟩
  · rcases half_joins.1 hj with ⟨hv, rfl⟩ | ⟨hv, -⟩
    · rw [hs d (h.inj hv)] at hlt
      exact ⟨h₂ d (h.inj hv) (pos_of_mul_pos_right hlt (by norm_num)), rfl⟩
    · exact absurd hv (h.mid_ne _ _)
  · refine h₃.imp_of_mem fun {d d'} hd hd' hc => ?_
    have h₁' := N.mid_sub q d
    have h₂' := N.mid_sub q d'
    rw [(h₁ d hd).1] at h₁'
    rw [(h₁ d' hd').1] at h₂'
    rw [h₁', h₂', cross_smul_smul]
    linarith

/-- The half of an edge on one side of its middle. -/
theorem isFan_mark {es : List (Edge Unit)} (hes : ∀ x, x ∈ es ↔ ∃ d, N.half q o num d = x)
    {s : ℝ} {d : E × Bool} (hd : 0 < s * ((q (N.vert d)).1 - (q (N.far d)).1)) :
    IsFan es (N.mid q d.1) s [((), num d)] := by
  have hs : ∀ d, s * ((q (N.vert d)).1 - (N.mid q d.1).1) =
      2⁻¹ * (s * ((q (N.vert d)).1 - (q (N.far d)).1)) := by
    intro d
    rw [N.mid_fst q d]
    ring
  refine N.isFan_half hes (L := [d]) (fun d => q (N.vert d)) (fun d' hd' => ?_)
    (fun d' p' hj hlt => ?_) (List.pairwise_singleton _ _)
  · obtain rfl := List.mem_singleton.1 hd'
    exact ⟨half_joins.2 (Or.inr ⟨rfl, rfl⟩), by rw [hs]; positivity⟩
  · rcases half_joins.1 hj with ⟨hv, -⟩ | ⟨hv, rfl⟩
    · exact absurd hv.symm (h.mid_ne _ _)
    · have he := h.mid_injective hv
      refine ⟨List.mem_singleton.2 ?_, rfl⟩
      by_contra hne
      obtain rfl := eq_flip he (Ne.symm hne)
      have h₁ := hs (flip d)
      rw [far_flip] at h₁
      change s * ((q (N.far d)).1 - (N.mid q d.1).1) = 2⁻¹ * (s * ((q (N.far d)).1 - _)) at h₁
      change 0 < s * ((q (N.far d)).1 - (N.mid q d.1).1) at hlt
      linarith

omit h in
open Classical in
/-- The marks in the middles of the edges that are not vertical. -/
noncomputable def marks (N : Net V E) [Fintype E] (j : ℕ) (q : V → ℝ × ℝ) (num : E × Bool → ℤ) :
    List ((ℝ × ℝ) × (holeSig j).Mor) :=
  ((Finset.univ : Finset E).toList.filter fun e =>
    (q (N.vert (e, false))).1 ≠ (q (N.vert (e, true))).1).map fun e =>
      (N.mid q e, Sum.inr (num (N.first q e), num (flip (N.first q e))))

omit h in
/-- The marks are those of the edges that are not vertical. -/
theorem mem_marks [Fintype E] {b : (ℝ × ℝ) × (holeSig j).Mor} : b ∈ marks N j q num ↔
    ∃ e, (q (N.vert (e, false))).1 ≠ (q (N.vert (e, true))).1 ∧
      (N.mid q e, Sum.inr (num (N.first q e), num (flip (N.first q e)))) = b := by
  simp only [marks, List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq]

/-- The halves of the edges with the hole and the marks are a diagram. -/
theorem exists_diagram_of_isLabelled [Finite V] [Finite E] (hl : N.IsLabelled q o num) :
    ∃ D : Diagram (holeSig j), D.left = l ∧ D.right = r ∧
      D.ins = N.ins.map (fun d => ((q (N.vert d)).2, ((), num d))) ∧
      D.outs = N.outs.map (fun d => ((q (N.vert d)).2, ((), num d))) ∧
      (∀ x, x ∈ D.edges ↔ ∃ d, N.half q o num d = x) ∧
      (∃ x, (q N.hole, Sum.inl x) ∈ D.boxes) ∧
      ∀ b ∈ D.boxes, b.1 = q N.hole ∨ ∃ e x, b = (N.mid q e, Sum.inr x) := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨B, hB⟩ : ∃ B, ∀ v, |(q v).2| < B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun v => |(q v).2|).bddAbove
    exact ⟨B + 1, fun v => (hB ⟨v, rfl⟩).trans_lt (lt_add_one B)⟩
  have hB' := fun v => abs_lt.1 (hB v)
  let es : List (Edge Unit) := (Finset.univ : Finset (E × Bool)).toList.map (N.half q o num)
  have hes : ∀ x, x ∈ es ↔ ∃ d, N.half q o num d = x := by simp [es]
  let c : (holeSig j).Mor := Sum.inl ⟨(N.up.map num, N.down.map num), by
    simp [h.length_up, h.length_down]⟩
  let bs : List ((ℝ × ℝ) × (holeSig j).Mor) := (q N.hole, c) :: marks N j q num
  have hbs : ∀ b, b ∈ bs ↔ b = (q N.hole, c) ∨ ∃ e,
      (q (N.vert (e, false))).1 ≠ (q (N.vert (e, true))).1 ∧
      (N.mid q e, Sum.inr (num (N.first q e), num (flip (N.first q e)))) = b := by
    intro b
    rw [List.mem_cons, mem_marks]
  have hbox : ∀ p, p ∈ bs.map Prod.fst ↔ p = q N.hole ∨ ∃ e,
      (q (N.vert (e, false))).1 ≠ (q (N.vert (e, true))).1 ∧ N.mid q e = p := by
    intro p
    simp only [List.mem_map, hbs]
    constructor
    · rintro ⟨b, rfl | ⟨e, he, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e, he, rfl⟩
    · rintro (rfl | ⟨e, he, rfl⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr ⟨e, he, rfl⟩, rfl⟩
  have hmark : ∀ d, N.mid q d.1 ∉ bs.map Prod.fst → (q (N.vert d)).1 = (q (N.far d)).1 := by
    intro d hd
    by_contra hne
    refine hd ((hbox _).2 (Or.inr ⟨d.1, fun he => hne ?_, rfl⟩))
    obtain ⟨e, _ | _⟩ := d
    · exact he
    · exact he.symm
  have hhole : ∀ v, q v ∉ bs.map Prod.fst → v ≠ N.hole := fun v hv hv' =>
    hv ((hbox _).2 (Or.inl (congrArg q hv')))
  refine ⟨{
    left := l
    right := r
    bottom := -B
    top := B
    edges := es
    boxes := bs
    ins := N.ins.map (fun d => ((q (N.vert d)).2, ((), num d)))
    outs := N.outs.map (fun d => ((q (N.vert d)).2, ((), num d)))
    left_lt_right := h.hole_mem.1.trans h.hole_mem.2
    bottom_lt_top := (hB' N.hole).1.trans (hB' N.hole).2
    edges_nodup := (Finset.nodup_toList _).map h.half_injective
    boxes_nodup := ?_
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
    ins_sorted := ?_
    outs_sorted := ?_
    ins_edge := ?_
    outs_edge := ?_
    edge_ins := ?_
    edge_outs := ?_
    box_side := ?_
    box_dom := ?_
    box_cod := ?_ }, rfl, rfl, rfl, rfl, hes, ⟨_, (hbs _).2 (Or.inl rfl)⟩, ?_⟩
  · -- boxes_nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, ?_⟩
    · obtain ⟨b, hb, hb'⟩ := List.mem_map.1 hm
      obtain ⟨e, -, rfl⟩ := mem_marks.1 hb
      exact h.mid_ne e _ hb'
    · rw [marks, List.map_map]
      exact ((Finset.nodup_toList _).filter _).map h.mid_injective
  · -- edge_ne
    intro x hx
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    rw [half_src, half_tgt]
    cases o d
    · exact h.mid_ne _ _
    · exact (h.mid_ne _ _).symm
  · -- edge_runs
    intro x hx
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    rw [half_dir, half_num]
    exact runs_smul (by norm_num) (hl.runs d)
  · -- edge_mem
    intro x hx p hp
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    rcases half_endsAt.1 hp with rfl | rfl
    · exact ⟨(h.mem d).1, (h.mem d).2, (hB' _).1, (hB' _).2⟩
    · have h₁ := hB' (N.vert d)
      have h₂ := hB' (N.far d)
      have h₃ := N.mid_snd q d
      exact ⟨(h.mid_mem d).1.le, (h.mid_mem d).2.le, by linarith, by linarith⟩
  · -- box_mem
    intro b hb
    rcases (hbs b).1 hb with rfl | ⟨e, -, rfl⟩
    · exact ⟨h.hole_mem.1, h.hole_mem.2, (hB' _).1, (hB' _).2⟩
    · have h₁ := hB' (N.vert (e, false))
      have h₂ := hB' (N.far (e, false))
      have h₃ := N.mid_snd q (e, false)
      exact ⟨(h.mid_mem (e, false)).1, (h.mid_mem (e, false)).2,
        by show -B < (N.mid q e).2; linarith, by show (N.mid q e).2 < B; linarith⟩
  · -- planar
    intro x hx x' hx' hne p hp hp'
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    obtain ⟨d', rfl⟩ := (hes x').1 hx'
    rw [half_segment] at hp hp'
    rw [half_endsAt, half_endsAt]
    rcases h.halfSeg_inter (fun hd => hne (by rw [hd])) hp hp' with ⟨rfl, rfl⟩ | ⟨rfl, hd⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
    · exact ⟨Or.inl rfl, Or.inl (by rw [hd])⟩
  · -- box_planar
    intro b hb x hx hp
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    rw [half_segment] at hp
    rw [half_endsAt]
    rcases (hbs b).1 hb with rfl | ⟨e, -, rfl⟩
    · exact Or.inl (by rw [h.vert_eq_of_mem hp])
    · exact Or.inr (by rw [h.eq_of_mid_mem (N.halfSeg_subset q d hp)])
  · -- joint_tgt
    intro x hx hlt hgt hp
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    cases hd : o d with
    | true =>
      have ht : (N.half q o num d).tgt = N.mid q d.1 := by rw [half_tgt, hd, cond_true]
      rw [ht] at hp ⊢
      obtain ⟨h₁, h₂⟩ := hl.vertical d (hmark d hp)
      refine ⟨_, (hes _).2 ⟨flip d, rfl⟩, ?_, rfl, Or.inl ?_⟩
      · rw [half_src, h₁, hd]
        rfl
      · rw [half_num, half_num, h₂]
    | false =>
      have ht : (N.half q o num d).tgt = q (N.vert d) := by rw [half_tgt, hd, cond_false]
      rw [ht] at hp hlt hgt
      have hv := hhole _ hp
      obtain ⟨d', hd', hv'⟩ := h.joint d hv (fun hi => hlt.ne' ((h.eq_left d).2 hi))
        fun hi => hgt.ne ((h.eq_right d).2 hi)
      have ho : o d' = true := by rw [hl.joint d d' hv' hd' hv, hd]; rfl
      refine ⟨_, (hes _).2 ⟨d', rfl⟩, ?_, rfl, ?_⟩
      · rw [ht, half_src, ho, cond_true, hv']
      · rw [half_dir, half_dir, half_num, half_num, hd, ho, cond_true, cond_false, hv']
        exact turn_smul (by norm_num) (by norm_num) (hl.turn d d' hv' hd' hv hd)
  · -- joint_src
    intro x hx hlt hgt hp
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    cases hd : o d with
    | false =>
      have ht : (N.half q o num d).src = N.mid q d.1 := by rw [half_src, hd, cond_false]
      rw [ht] at hp ⊢
      refine ⟨_, (hes _).2 ⟨flip d, rfl⟩, ?_⟩
      rw [half_tgt, (hl.vertical d (hmark d hp)).1, hd]
      rfl
    | true =>
      have ht : (N.half q o num d).src = q (N.vert d) := by rw [half_src, hd, cond_true]
      rw [ht] at hp hlt hgt ⊢
      have hv := hhole _ hp
      obtain ⟨d', hd', hv'⟩ := h.joint d hv (fun hi => hlt.ne' ((h.eq_left d).2 hi))
        fun hi => hgt.ne ((h.eq_right d).2 hi)
      refine ⟨_, (hes _).2 ⟨d', rfl⟩, ?_⟩
      rw [half_tgt, hl.joint d d' hv' hd' hv, hd, hv']
      rfl
  · -- tgt_inj
    intro x hx x' hx' he hp
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    obtain ⟨d', rfl⟩ := (hes x').1 hx'
    by_contra hne
    have hne' : d' ≠ d := fun hd => hne (by rw [hd])
    rw [half_tgt] at he hp
    rw [half_tgt] at he
    cases hd : o d <;> cases hd' : o d' <;>
      simp only [hd, hd', cond_true, cond_false] at he hp
    · have := hl.joint d d' (h.inj he.symm) hne' (hhole _ hp)
      rw [hd, hd'] at this
      exact Bool.noConfusion this
    · exact h.mid_ne _ _ he.symm
    · exact h.mid_ne _ _ he
    · obtain rfl := eq_flip (h.mid_injective he.symm) hne'.symm
      have := (hl.vertical d (hmark d hp)).1
      rw [hd, hd'] at this
      exact Bool.noConfusion this
  · -- src_inj
    intro x hx x' hx' he hp
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    obtain ⟨d', rfl⟩ := (hes x').1 hx'
    by_contra hne
    have hne' : d' ≠ d := fun hd => hne (by rw [hd])
    rw [half_src] at he hp
    rw [half_src] at he
    cases hd : o d <;> cases hd' : o d' <;>
      simp only [hd, hd', cond_true, cond_false] at he hp
    · obtain rfl := eq_flip (h.mid_injective he.symm) hne'.symm
      have := (hl.vertical d (hmark d hp)).1
      rw [hd, hd'] at this
      exact Bool.noConfusion this
    · exact h.mid_ne _ _ he
    · exact h.mid_ne _ _ he.symm
    · have := hl.joint d d' (h.inj he.symm) hne' (hhole _ hp)
      rw [hd, hd'] at this
      exact Bool.noConfusion this
  · -- joint_mem
    intro x hx x' hx' he
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    obtain ⟨d', rfl⟩ := (hes x').1 hx'
    rw [half_tgt] at he ⊢
    rw [half_src] at he
    cases hd : o d <;> cases hd' : o d' <;> simp only [hd, hd', cond_true, cond_false] at he ⊢
    · exact absurd he.symm (h.mid_ne _ _)
    · have hne : d' ≠ d := fun hdd => by
        rw [hdd, hd] at hd'
        exact Bool.noConfusion hd'
      have hv := h.inj he.symm
      exact ⟨lt_of_le_of_ne (h.mem d).1 fun e => hne
          (h.end_unique d d' (Or.inl ((h.eq_left d).1 e.symm)) hv),
        lt_of_le_of_ne (h.mem d).2 fun e => hne
          (h.end_unique d d' (Or.inr ((h.eq_right d).1 e)) hv)⟩
    · exact h.mid_mem d
    · exact h.mid_mem d
  · -- ins_sorted
    exact List.pairwise_map.2 h.ins_sorted
  · -- outs_sorted
    exact List.pairwise_map.2 h.outs_sorted
  · -- ins_edge
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, (hes _).2 ⟨d, rfl⟩, half_endsAt.2 (Or.inl (Prod.ext ((h.eq_left d).2 hd) rfl)),
      half_label⟩
  · -- outs_edge
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, (hes _).2 ⟨d, rfl⟩, half_endsAt.2 (Or.inl (Prod.ext ((h.eq_right d).2 hd) rfl)),
      half_label⟩
  · -- edge_ins
    intro x hx p hp hpl
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    rcases half_endsAt.1 hp with rfl | rfl
    · have hi := (h.eq_left d).1 hpl
      refine ⟨List.mem_map.2 ⟨d, hi, by rw [half_label]⟩, half_side.2 fun he => ?_⟩
      exact h.ins_side d hi ((h.eq_left (flip d)).1 (he.symm.trans hpl))
    · exact absurd hpl (h.mid_mem d).1.ne'
  · -- edge_outs
    intro x hx p hp hpl
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    rcases half_endsAt.1 hp with rfl | rfl
    · have hi := (h.eq_right d).1 hpl
      refine ⟨List.mem_map.2 ⟨d, hi, by rw [half_label]⟩, half_side.2 fun he => ?_⟩
      exact h.outs_side d hi ((h.eq_right (flip d)).1 (he.symm.trans hpl))
    · exact absurd hpl (h.mid_mem d).2.ne
  · -- box_side
    intro b hb x hx hp
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    rw [half_side]
    rcases (hbs b).1 hb with rfl | ⟨e, he, rfl⟩
    · rcases half_endsAt.1 hp with hd | hd
      · have hv := h.inj hd
        rw [hv]
        rcases (h.at_hole d).1 hv with hu | hu
        · exact (h.up_lt d hu).ne'
        · exact (h.lt_down d hu).ne
      · exact absurd hd (h.mid_ne _ _)
    · rcases half_endsAt.1 hp with hd | hd
      · exact absurd hd.symm (h.mid_ne _ _)
      · obtain rfl := h.mid_injective hd
        obtain ⟨e, _ | _⟩ := d
        · exact he
        · exact he.symm
  · -- box_dom
    intro b hb
    rcases (hbs b).1 hb with rfl | ⟨e, he, rfl⟩
    · show IsFan es _ _ (rowTerm (N.up.map num)).wires
      rw [wires_rowTerm, List.map_map]
      refine h.isFan_hole hes (fun d hd => ⟨(h.at_hole d).2 (Or.inl hd), ?_⟩) (fun d hd hlt => ?_)
        (h.up_sorted.imp fun hc => by linarith)
      · linarith [h.up_lt d hd]
      · exact ((h.at_hole d).1 hd).resolve_right fun hd => by linarith [h.lt_down d hd]
    · show IsFan es _ _ (wireTerm (num (N.first q e))).wires
      rw [wires_wireTerm]
      have hf := N.first_lt q (d := (e, false)) he
      have := h.isFan_mark hes (s := -1) (d := N.first q e) (by
        change (q (N.vert (N.first q e))).1 < (q (N.far (N.first q e))).1 at hf
        linarith)
      rwa [first_fst] at this
  · -- box_cod
    intro b hb
    rcases (hbs b).1 hb with rfl | ⟨e, he, rfl⟩
    · show IsFan es _ _ (rowTerm (N.down.map num)).wires
      rw [wires_rowTerm, List.map_map]
      refine h.isFan_hole hes (fun d hd => ⟨(h.at_hole d).2 (Or.inr hd), ?_⟩) (fun d hd hlt => ?_)
        (h.down_sorted.imp fun hc => by linarith)
      · linarith [h.lt_down d hd]
      · exact ((h.at_hole d).1 hd).resolve_left fun hd => by linarith [h.up_lt d hd]
    · show IsFan es _ _ (wireTerm (num (flip (N.first q e)))).wires
      rw [wires_wireTerm]
      have hf := N.first_lt q (d := (e, false)) he
      have := h.isFan_mark hes (s := 1) (d := flip (N.first q e)) (by
        change (q (N.vert (N.first q e))).1 < (q (N.far (N.first q e))).1 at hf
        rw [far_flip]
        change 0 < 1 * ((q (N.far (N.first q e))).1 - _)
        linarith)
      change IsFan es (N.mid q (N.first q e).1) _ _ at this
      rwa [first_fst] at this
  · -- the boxes
    intro b hb
    rcases (hbs b).1 hb with rfl | ⟨e, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e, _, rfl⟩

end IsDrawn

end Net

end ComparisonTheorems.AnnularIsotopy

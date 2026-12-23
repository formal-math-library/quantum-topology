/-
The slices of a polygonal picture with one hole.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.NetLabels
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Nearby

/-!
# Reading a polygonal picture

A line sweeps a polygonal picture and passes the hole and the vertices where a string turns back.
Each of them gives a slice, placed by the number of edges above it.  This list of slices is the one
given by the sweep of every diagram made from the picture.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.Net.Reads`: the list of slices of a picture.

## Main results

* `ComparisonTheorems.AnnularIsotopy.plain_sweep`: the list of slices of a diagram.
-/

namespace ComparisonTheorems.AnnularIsotopy

open Autonomous Autonomous.WordCat

/-! ### The list of slices of a diagram -/

section Sweep

variable {j : ℕ}

/-- The slice at a point of a diagram, if there is one. -/
noncomputable def sliceAt (D : Diagram (holeSig j)) (p : ℝ × ℝ) : Option HSlice :=
  ((D.genAt p).bind (kind j)).map (Prod.mk (D.above p))

open Classical in
/-- The list of slices of the events after an initial part of the list of events. -/
theorem plain_foldWord (D : Diagram (holeSig j)) {X : List (holeSig j).wordSig.Label}
    (hX : D.dom = X) (post : List (ℝ × ℝ)) : ∀ pre, D.events = pre ++ post →
      plain (foldWord (foldState X (skelOf 0 Edge.num D.edges D.boxes pre))
        (skelOf 0 Edge.num D.edges D.boxes post)) = post.filterMap (sliceAt D) := by
  induction post with
  | nil => exact fun _ _ => rfl
  | cons p post ih =>
    intro pre h
    have hp : p ∈ D.events := by rw [h]; simp
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (Autonomous.mem_events.1 hp)
    have hpre : (D.events.filter fun q => Before 0 q p) = pre := by
      have hw : D.events.Pairwise (Before 0) := pairwise_events
      rw [h] at hw ⊢
      obtain ⟨-, h₂, h₃⟩ := List.pairwise_append.1 hw
      rw [List.filter_append, List.filter_eq_self.2 fun q hq => decide_eq_true
        (h₃ q hq p List.mem_cons_self), List.filter_eq_nil_iff.2, List.append_nil]
      intro q hq
      rw [decide_eq_true_eq]
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Before.irrefl _ _
      · exact ((List.pairwise_cons.1 h₂).1 q hq).asymm
    have hk := D.above_le_length_foldState hp
    rw [hpre, hX] at hk
    have e₁ : skelOf 0 Edge.num D.edges D.boxes (p :: post) =
        (D.above p, g) :: skelOf 0 Edge.num D.edges D.boxes post :=
      List.filterMap_cons_some (by rw [hg]; rfl)
    have e₂ : skelOf 0 Edge.num D.edges D.boxes (pre ++ [p]) =
        skelOf 0 Edge.num D.edges D.boxes pre ++ [(D.above p, g)] := by
      rw [skelOf, List.filterMap_append]
      exact congrArg _ (List.filterMap_cons_some (by rw [hg]; rfl))
    have ih' := ih (pre ++ [p]) (by rw [h, List.append_assoc]; rfl)
    rw [e₂, foldState_append] at ih'
    rw [e₁, foldWord, plain_cons, List.length_take, min_eq_left hk]
    have hs : D.genAt p = some g := hg
    rw [List.filterMap_cons, sliceAt, hs, Option.bind_some]
    cases hkg : kind j g with
    | none => exact ih'
    | some t => exact congrArg (List.cons _) ih'

/-- The list of slices of the sweep of a diagram is given by the events and the numbers of edges
above them. -/
theorem plain_sweep (D : Diagram (holeSig j)) : plain D.sweep = D.events.filterMap (sliceAt D) :=
  plain_foldWord D rfl D.events [] rfl

end Sweep

/-! ### Points and segments -/

/-- A point is passed before another one exactly when the vector between them runs forward. -/
theorem before_iff_forward {a b : ℝ × ℝ} : Before 0 a b ↔ Forward (b - a) := by
  rw [before_zero, Forward]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_pos, sub_eq_zero]
  exact or_congr Iff.rfl (and_congr_left fun _ => eq_comm)

/-- A vector runs forward exactly when a positive multiple of it does. -/
theorem forward_smul_iff {c : ℝ} (hc : 0 < c) {v : ℝ × ℝ} : Forward (c • v) ↔ Forward v := by
  refine ⟨fun h => ?_, forward_smul hc⟩
  have := forward_smul (inv_pos.2 hc) h
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

/-- The first end is passed before the middle exactly when it is passed before the second end. -/
theorem before_midpoint {a b : ℝ × ℝ} : Before 0 a (midpoint ℝ a b) ↔ Before 0 a b := by
  rw [before_iff_forward, before_iff_forward, midpoint_sub_left, invOf_eq_inv,
    forward_smul_iff (by norm_num)]

/-- The middle is passed before the second end exactly when the first end is. -/
theorem midpoint_before {a b : ℝ × ℝ} : Before 0 (midpoint ℝ a b) b ↔ Before 0 a b := by
  rw [before_iff_forward, before_iff_forward, right_sub_midpoint, invOf_eq_inv,
    forward_smul_iff (by norm_num)]

/-- Of two different points one is passed before the other. -/
theorem not_before_iff {a b : ℝ × ℝ} (h : a ≠ b) : ¬ Before 0 a b ↔ Before 0 b a :=
  ⟨fun h' => (before_or_eq_of_not_before h').resolve_right h.symm, Before.asymm⟩

/-- The segment from `a` to `b` is passed while the line passes `p`, which lies on its right. -/
def Over (a b p : ℝ × ℝ) : Prop := Before 0 a p ∧ Before 0 p b ∧ cross (b - a) (p - a) < 0

/-- A segment passes above a point exactly when one of its halves does. -/
theorem over_iff {a b p : ℝ × ℝ} (hp : p ≠ midpoint ℝ a b) :
    Over a b p ↔ Over a (midpoint ℝ a b) p ∨ Over (midpoint ℝ a b) b p := by
  have h₁ : cross (midpoint ℝ a b - a) (p - a) = 2⁻¹ * cross (b - a) (p - a) := by
    rw [midpoint_sub_left, invOf_eq_inv]
    have := cross_smul_smul 2⁻¹ 1 (b - a) (p - a)
    rwa [one_smul, mul_one] at this
  have h₂ : cross (b - midpoint ℝ a b) (p - midpoint ℝ a b) = 2⁻¹ * cross (b - a) (p - a) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul]
    ring
  unfold Over
  rw [h₁, h₂]
  constructor
  · rintro ⟨ha, hb, hc⟩
    rcases before_trichotomy 0 p (midpoint ℝ a b) with h | h | h
    · exact Or.inl ⟨ha, h, by linarith⟩
    · exact absurd h hp
    · exact Or.inr ⟨h, hb, by linarith⟩
  · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · exact ⟨ha, hb.trans (midpoint_before.2 (before_midpoint.1 (ha.trans hb))), by linarith⟩
    · exact ⟨(before_midpoint.2 (midpoint_before.1 (ha.trans hb))).trans ha, hb, by linarith⟩

namespace Net

variable {V E : Type} (N : Net V E)

/-- The number of edges that pass above a vertex. -/
noncomputable def height (q : V → ℝ × ℝ) (v : V) : ℕ :=
  Nat.card {e // ∃ b, Over (q (N.vert (e, b))) (q (N.far (e, b))) (q v)}

/-- Both edges at the vertex are passed before it. -/
def Closes (q : V → ℝ × ℝ) (v : V) : Prop :=
  v ≠ N.hole ∧ ∃ d d', d' ≠ d ∧ N.vert d = v ∧ N.vert d' = v ∧
    Before 0 (q (N.far d)) (q v) ∧ Before 0 (q (N.far d')) (q v)

/-- Both edges at the vertex are passed after it. -/
def Opens (q : V → ℝ × ℝ) (v : V) : Prop :=
  v ≠ N.hole ∧ ∃ d d', d' ≠ d ∧ N.vert d = v ∧ N.vert d' = v ∧
    Before 0 (q v) (q (N.far d)) ∧ Before 0 (q v) (q (N.far d'))

/-- The slice given by a vertex. -/
def IsSlice (j : ℕ) (q : V → ℝ × ℝ) (v : V) (s : HSlice) : Prop :=
  s.1 = N.height q v ∧ (v = N.hole ∧ s.2 = Sum.inr ⟨j, none⟩ ∨ N.Closes q v ∧ s.2 = Sum.inl false ∨
    N.Opens q v ∧ s.2 = Sum.inl true)

/-- The list of slices of the picture: those of the hole and of the vertices where a string turns
back, in the order in which the line passes them. -/
def Reads (j : ℕ) (q : V → ℝ × ℝ) (w : List HSlice) : Prop :=
  ∃ l : List V, l.Pairwise (fun v v' => Before 0 (q v) (q v')) ∧
    (∀ v, v ∈ l ↔ v = N.hole ∨ N.Closes q v ∨ N.Opens q v) ∧ List.Forall₂ (N.IsSlice j q) l w

/-- The diagram consists of the halves of the edges, with the hole and with marks in the middles of
some edges. -/
structure Draws (j : ℕ) (q : V → ℝ × ℝ) (D : Diagram (holeSig j)) : Prop where
  length_ins : D.ins.length = N.ins.length
  length_outs : D.outs.length = N.outs.length
  edges : ∃ o num, ∀ x, x ∈ D.edges ↔ ∃ d, N.half q o num d = x
  hole : ∃ x, (q N.hole, Sum.inl x) ∈ D.boxes
  boxes : ∀ b ∈ D.boxes, b.1 = q N.hole ∨ ∃ e x, b = (N.mid q e, Sum.inr x)

/-- Every polygonal picture is a diagram. -/
theorem IsDrawn.exists_diagram [Finite V] [Finite E] {N : Net V E} {j : ℕ} {l r : ℝ}
    {q : V → ℝ × ℝ} (h : N.IsDrawn j l r q) :
    ∃ D : Diagram (holeSig j), N.Draws j q D ∧ D.left = l ∧ D.right = r := by
  obtain ⟨o, num, hl⟩ := h.exists_isLabelled
  obtain ⟨D, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.exists_diagram_of_isLabelled hl
  exact ⟨D, ⟨by simp [h₃], by simp [h₄], ⟨o, num, h₅⟩, h₆, h₇⟩, h₁, h₂⟩

namespace Draws

variable {N} {j : ℕ} {l r : ℝ} {q : V → ℝ × ℝ} {D : Diagram (holeSig j)} (hD : N.Draws j q D)
  (h : N.IsDrawn j l r q)
include hD h

/-- The only vertex at a box is the hole. -/
theorem mem_boxes {v : V} : q v ∈ D.boxes.map Prod.fst ↔ v = N.hole := by
  constructor
  · intro hv
    obtain ⟨b, hb, hbv⟩ := List.mem_map.1 hv
    rcases hD.boxes b hb with hb | ⟨e, x, rfl⟩
    · exact h.inj (hbv.symm.trans hb)
    · exact absurd hbv (h.mid_ne _ _)
  · rintro rfl
    obtain ⟨x, hx⟩ := hD.hole
    exact List.mem_map_of_mem (f := Prod.fst) hx

/-- The number of edges above a vertex. -/
theorem above_eq (v : V) : D.above (q v) = N.height q v := by
  classical
  obtain ⟨o, num, hes⟩ := hD.edges
  have hov : ∀ d, (N.half q o num d).PassesAbove 0 (q v) ↔
      Over (q (N.vert d)) (N.mid q d.1) (q v) ∨ Over (N.mid q d.1) (q (N.vert d)) (q v) := by
    intro d
    rw [half]
    cases o d
    · exact or_comm
    · exact Iff.rfl
  have key : ∀ d, Over (q (N.vert d)) (q (N.far d)) (q v) ↔
      Over (q (N.vert d)) (N.mid q d.1) (q v) ∨ Over (N.mid q d.1) (q (N.far d)) (q v) := by
    intro d
    rw [mid_eq]
    exact over_iff (by rw [← mid_eq]; exact (h.mid_ne _ _).symm)
  let F : {d // (N.half q o num d).PassesAbove 0 (q v)} →
      {e // ∃ b, Over (q (N.vert (e, b))) (q (N.far (e, b))) (q v)} := fun d =>
    ⟨d.1.1, by
      obtain ⟨⟨e, b⟩, hd⟩ := d
      rcases (hov _).1 hd with hd | hd
      · exact ⟨b, (key (e, b)).2 (Or.inl hd)⟩
      · refine ⟨!b, (key (e, !b)).2 (Or.inr ?_)⟩
        have := N.far_flip (e, b)
        change N.far (e, !b) = _ at this
        rwa [this]⟩
  have hb : ∀ d, Before 0 (q (N.vert d)) (N.mid q d.1) ↔ Before 0 (N.mid q d.1) (q (N.far d)) := by
    intro d
    rw [mid_eq]
    exact before_midpoint.trans midpoint_before.symm
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨d, hd⟩ ⟨d', hd'⟩ he
      refine Subtype.ext (by_contra fun hne => ?_)
      obtain rfl := eq_flip (congrArg Subtype.val he).symm hne
      have h₂ := (hov (flip d)).1 hd'
      change Over (q (N.far d)) (N.mid q d.1) _ ∨ Over (N.mid q d.1) (q (N.far d)) _ at h₂
      rcases (hov d).1 hd with ⟨a₁, a₂, -⟩ | ⟨a₁, a₂, -⟩ <;>
        rcases h₂ with ⟨c₁, c₂, -⟩ | ⟨c₁, c₂, -⟩
      · exact ((hb d).1 (a₁.trans a₂)).asymm (c₁.trans c₂)
      · exact a₂.asymm c₁
      · exact a₁.asymm c₂
      · exact ((hb d).2 (c₁.trans c₂)).asymm (a₁.trans a₂)
    · rintro ⟨e, b, hd⟩
      rcases (key (e, b)).1 hd with hd | hd
      · exact ⟨⟨(e, b), (hov _).2 (Or.inl hd)⟩, rfl⟩
      · exact ⟨⟨flip (e, b), (hov _).2 (Or.inr hd)⟩, rfl⟩
  let G : {d // (N.half q o num d).PassesAbove 0 (q v)} →
      {x // x ∈ D.edges.filter fun x => x.PassesAbove 0 (q v)} := fun d =>
    ⟨N.half q o num d.1, List.mem_filter.2 ⟨(hes _).2 ⟨_, rfl⟩, decide_eq_true d.2⟩⟩
  have hG : Function.Bijective G := by
    constructor
    · rintro ⟨d, hd⟩ ⟨d', hd'⟩ he
      exact Subtype.ext (h.half_injective (congrArg Subtype.val he))
    · rintro ⟨x, hx⟩
      obtain ⟨hx₁, hx₂⟩ := List.mem_filter.1 hx
      obtain ⟨d, rfl⟩ := (hes x).1 hx₁
      exact ⟨⟨d, of_decide_eq_true hx₂⟩, rfl⟩
  rw [height, ← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_congr (Equiv.ofBijective G hG),
    Nat.subtype_card (D.edges.filter fun x => x.PassesAbove 0 (q v)).toFinset (by simp),
    List.toFinset_card_of_nodup (D.edges_nodup.filter _), ← List.countP_eq_length_filter]
  rfl

/-- The two halves at a vertex run one after the other. -/
theorem dir_eq {o : E × Bool → Bool} {num : E × Bool → ℤ}
    (hes : ∀ x, x ∈ D.edges ↔ ∃ d, N.half q o num d = x) {d d' : E × Bool}
    (hv : N.vert d' = N.vert d) (hd : d' ≠ d) (hh : N.vert d ≠ N.hole) : o d' = !o d := by
  by_contra hne
  have hb : q (N.vert d) ∉ D.boxes.map Prod.fst := fun hb => hh ((hD.mem_boxes h).1 hb)
  refine hd (h.half_injective (o := o) (num := num) ?_)
  cases ho : o d <;> cases ho' : o d' <;> simp only [ho, ho', Bool.not_true, Bool.not_false,
    not_true_eq_false] at hne
  · have e₁ : (N.half q o num d).tgt = q (N.vert d) := by rw [half_tgt, ho, cond_false]
    have e₂ : (N.half q o num d').tgt = q (N.vert d) := by rw [half_tgt, ho', cond_false, hv]
    exact D.tgt_inj _ ((hes _).2 ⟨d', rfl⟩) _ ((hes _).2 ⟨d, rfl⟩) (e₂.trans e₁.symm)
      (by rwa [e₂])
  · have e₁ : (N.half q o num d).src = q (N.vert d) := by rw [half_src, ho, cond_true]
    have e₂ : (N.half q o num d').src = q (N.vert d) := by rw [half_src, ho', cond_true, hv]
    exact D.src_inj _ ((hes _).2 ⟨d', rfl⟩) _ ((hes _).2 ⟨d, rfl⟩) (e₂.trans e₁.symm)
      (by rwa [e₂])

omit hD h in
/-- The winding numbers of two consecutive edges of a diagram. -/
theorem turn_of_joint {e e' : Edge Unit} (he : e ∈ D.edges) (he' : e' ∈ D.edges)
    (hp : e.tgt = e'.src) (hb : e'.src ∉ D.boxes.map Prod.fst) :
    Turn (e.tgt - e.src) e.num (e'.tgt - e'.src) e'.num := by
  obtain ⟨h₁, h₂⟩ := D.joint_mem e he e' he' hp
  obtain ⟨e₂, he₂, h₃, -, h₄⟩ := D.joint_tgt e he h₁ h₂ (by rwa [hp])
  rwa [D.src_inj e₂ he₂ e' he' (h₃.trans hp) (by rwa [h₃, hp])] at h₄

/-- No string turns back in the middle of an edge. -/
theorem not_isTurn_mid (e : E) : ¬ D.IsTurn (N.mid q e) := by
  rintro ⟨hb, x, hx, x', hx', h₁, h₂, hne⟩
  obtain ⟨o, num, hes⟩ := hD.edges
  obtain ⟨d, rfl⟩ := (hes x).1 hx
  obtain ⟨d', rfl⟩ := (hes x').1 hx'
  have ht := turn_of_joint hx hx' (h₁.trans h₂.symm) (by rwa [h₂])
  rw [half_tgt] at h₁
  rw [half_src] at h₂
  rw [half_dir, half_dir, half_num, half_num] at ht
  rw [half_num, half_num] at hne
  cases ho : o d <;> cases ho' : o d' <;> simp only [ho, ho', cond_true, cond_false] at h₁ h₂ ht
  · exact h.mid_ne _ _ h₁.symm
  · exact h.mid_ne _ _ h₁.symm
  · have hdd : d ≠ d' := fun hdd => by rw [hdd, ho'] at ho; exact Bool.noConfusion ho
    obtain rfl := eq_flip (h.mid_injective (h₂.trans h₁.symm)) hdd
    rw [far_flip] at ht
    have hc : ∀ u : ℝ × ℝ, cross u u = 0 := fun u => by simp only [cross]; ring
    rcases ht with ht | ⟨-, ht⟩ | ⟨-, ht⟩
    · exact hne ht.symm
    · exact absurd (hc _) ht.ne'
    · exact absurd (hc _) ht.ne
  · exact h.mid_ne _ _ h₂.symm

/-- The generator at a vertex where two edges meet. -/
theorem genAt_joint {o : E × Bool → Bool} {num : E × Bool → ℤ}
    (hes : ∀ x, x ∈ D.edges ↔ ∃ d, N.half q o num d = x) {d d' : E × Bool}
    (hv : N.vert d' = N.vert d) (hd : d' ≠ d) (hh : N.vert d ≠ N.hole) (ho : o d = false) :
    (Before 0 (q (N.far d)) (q (N.vert d)) → Before 0 (q (N.far d')) (q (N.vert d)) →
      ∃ x, D.genAt (q (N.vert d)) = some (Gen.cap x)) ∧
    (¬ Before 0 (q (N.far d)) (q (N.vert d)) → ¬ Before 0 (q (N.far d')) (q (N.vert d)) →
      ∃ x, D.genAt (q (N.vert d)) = some (Gen.cup x)) ∧
    (num d ≠ num d' → (Before 0 (q (N.far d)) (q (N.vert d)) ↔
      Before 0 (q (N.far d')) (q (N.vert d)))) := by
  have ho' : o d' = true := by rw [hD.dir_eq h hes hv hd hh, ho]; rfl
  have hb : q (N.vert d) ∉ D.boxes.map Prod.fst := fun hb => hh ((hD.mem_boxes h).1 hb)
  have e₁ : (N.half q o num d).tgt = q (N.vert d) := by rw [half_tgt, ho, cond_false]
  have e₂ : (N.half q o num d').src = q (N.vert d) := by rw [half_src, ho', cond_true, hv]
  have m₁ := (hes _).2 ⟨d, rfl⟩
  have m₂ := (hes _).2 ⟨d', rfl⟩
  have hg := D.genAt_of_mem_edges hb m₁ m₂ e₁ e₂
  have ht := turn_of_joint m₁ m₂ (e₁.trans e₂.symm) (by rwa [e₂])
  have r₁ := D.edge_runs _ m₁
  have r₂ := D.edge_runs _ m₂
  have n₁ : q (N.vert d) - q (N.far d) ≠ 0 := sub_ne_zero.2 (h.q_ne d)
  have n₂ : q (N.far d') - q (N.vert d') ≠ 0 := sub_ne_zero.2 (h.q_ne d').symm
  rw [half_dir, half_num, ho, cond_false, runs_iff (smul_ne_zero (by norm_num) n₁),
    forward_smul_iff (by norm_num), ← before_iff_forward] at r₁
  rw [half_dir, half_num, ho', cond_true, runs_iff (smul_ne_zero (by norm_num) n₂),
    forward_smul_iff (by norm_num), ← before_iff_forward, ← not_before_iff (h.q_ne d').symm,
    hv] at r₂
  rw [half_num, half_num] at hg ht
  have hpar : num d ≠ num d' → (Even (num d') ↔ ¬ Even (num d)) := by
    intro hne
    rcases ht with ht | ⟨ht, -⟩ | ⟨ht, -⟩
    · exact absurd ht.symm hne
    · rw [ht, Int.even_add_one]
    · rw [ht, Int.even_sub_one]
  refine ⟨fun p₁ p₂ => ?_, fun p₁ p₂ => ?_, fun hne => ?_⟩
  · have hne : num d ≠ num d' := fun he => (r₂.1 (he ▸ r₁.2 p₁)) p₂
    rw [if_neg hne, if_pos (r₁.2 p₁)] at hg
    exact ⟨_, hg⟩
  · have hne : num d ≠ num d' := fun he => p₁ (r₁.1 (he ▸ r₂.2 p₂))
    rw [if_neg hne, if_neg fun he => p₁ (r₁.1 he)] at hg
    exact ⟨_, hg⟩
  · rw [← r₁, ← not_iff_not, ← r₂, hpar hne]

/-- The slice given by a vertex is that of the diagram. -/
theorem sliceAt_of_isSlice {v : V} {s : HSlice} (hs : N.IsSlice j q v s) :
    sliceAt D (q v) = some s := by
  obtain ⟨o, num, hes⟩ := hD.edges
  obtain ⟨h₁, h₂⟩ := hs
  have key : (D.genAt (q v)).bind (kind j) = some s.2 := by
    rcases h₂ with ⟨rfl, h₂⟩ | ⟨⟨hh, d, d', hd, rfl, hv, b₁, b₂⟩, h₂⟩ |
      ⟨⟨hh, d, d', hd, rfl, hv, b₁, b₂⟩, h₂⟩
    · obtain ⟨x, hx⟩ := hD.hole
      have := D.genAt_box hx
      rw [h₂]
      simp only at this
      rw [this]
      rfl
    · rw [h₂]
      cases ho : o d with
      | false =>
        obtain ⟨x, hx⟩ := (hD.genAt_joint h hes hv hd hh ho).1 b₁ b₂
        rw [hx]
        rfl
      | true =>
        have ho' : o d' = false := by rw [hD.dir_eq h hes hv hd hh, ho]; rfl
        have := hD.genAt_joint h hes hv.symm hd.symm (hv ▸ hh) ho'
        rw [hv] at this
        obtain ⟨x, hx⟩ := this.1 b₂ b₁
        rw [hx]
        rfl
    · rw [h₂]
      cases ho : o d with
      | false =>
        obtain ⟨x, hx⟩ := (hD.genAt_joint h hes hv hd hh ho).2.1 b₁.asymm b₂.asymm
        rw [hx]
        rfl
      | true =>
        have ho' : o d' = false := by rw [hD.dir_eq h hes hv hd hh, ho]; rfl
        have := hD.genAt_joint h hes hv.symm hd.symm (hv ▸ hh) ho'
        rw [hv] at this
        obtain ⟨x, hx⟩ := this.2.1 b₂.asymm b₁.asymm
        rw [hx]
        rfl
  rw [sliceAt, key, hD.above_eq h, ← h₁]
  rfl

/-- Every slice of the diagram is given by a vertex. -/
theorem exists_isSlice {p : ℝ × ℝ} {s : HSlice} (hs : sliceAt D p = some s) :
    ∃ v, q v = p ∧ N.IsSlice j q v s := by
  obtain ⟨o, num, hes⟩ := hD.edges
  rw [sliceAt, Option.map_eq_some_iff] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨g, hg, hk⟩ := Option.bind_eq_some_iff.1 ht
  rcases (D.genAt_isSome_iff p).1 (by rw [hg]; rfl) with hp | hturn
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    have hgb := D.genAt_box hb
    rw [hg, Option.some_inj] at hgb
    subst hgb
    rcases hD.boxes b hb with hb' | ⟨e, x, rfl⟩
    · obtain ⟨x, hx⟩ := hD.hole
      refine ⟨N.hole, hb'.symm, by rw [hb', hD.above_eq h], Or.inl ⟨rfl, ?_⟩⟩
      have := List.inj_on_of_nodup_map D.boxes_nodup hb hx hb'
      subst this
      exact (Option.some_inj.1 hk).symm
    · exact absurd hk (by simp [kind])
  · have hturn' := hturn
    obtain ⟨hb, x, hx, x', hx', h₁, h₂, hne⟩ := hturn
    obtain ⟨d, rfl⟩ := (hes x).1 hx
    obtain ⟨d', rfl⟩ := (hes x').1 hx'
    rw [half_num, half_num] at hne
    rw [half_tgt] at h₁
    rw [half_src] at h₂
    cases ho : o d with
    | true =>
      rw [ho, cond_true] at h₁
      exact absurd (h₁ ▸ hturn') (hD.not_isTurn_mid h _)
    | false =>
    cases ho' : o d' with
    | false =>
      rw [ho', cond_false] at h₂
      exact absurd (h₂ ▸ hturn') (hD.not_isTurn_mid h _)
    | true =>
    rw [ho, cond_false] at h₁
    rw [ho', cond_true] at h₂
    subst h₁
    have hv := h.inj h₂
    have hd : d' ≠ d := fun hdd => hne (by rw [hdd])
    have hh : N.vert d ≠ N.hole := fun hh => hb ((hD.mem_boxes h).2 hh)
    obtain ⟨g₁, g₂, g₃⟩ := hD.genAt_joint h hes hv hd hh ho
    refine ⟨N.vert d, rfl, hD.above_eq h _, Or.inr ?_⟩
    by_cases hP : Before 0 (q (N.far d)) (q (N.vert d))
    · have hP' := (g₃ hne).1 hP
      obtain ⟨x, hgx⟩ := g₁ hP hP'
      rw [hg, Option.some_inj] at hgx
      subst hgx
      exact Or.inl ⟨⟨hh, d, d', hd, rfl, hv, hP, hP'⟩, (Option.some_inj.1 hk).symm⟩
    · have hP' := fun hP' => hP ((g₃ hne).2 hP')
      obtain ⟨x, hgx⟩ := g₂ hP hP'
      rw [hg, Option.some_inj] at hgx
      subst hgx
      exact Or.inr ⟨⟨hh, d, d', hd, rfl, hv, (not_before_iff (h.q_ne d).symm).1 hP,
        (not_before_iff (hv ▸ (h.q_ne d').symm)).1 hP'⟩, (Option.some_inj.1 hk).symm⟩

/-- The vertices that give slices are the hole and those where a string turns back. -/
theorem mem_events_iff {v : V} :
    q v ∈ D.events.filter (fun p => (sliceAt D p).isSome) ↔
      v = N.hole ∨ N.Closes q v ∨ N.Opens q v := by
  rw [List.mem_filter]
  constructor
  · rintro ⟨-, hs⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨v', hv, -, hs'⟩ := hD.exists_isSlice h hs
    obtain rfl := h.inj hv
    exact hs'.imp And.left (Or.imp And.left And.left)
  · intro hv
    obtain ⟨t, ht⟩ : ∃ t, N.IsSlice j q v (N.height q v, t) := by
      rcases hv with hv | hv | hv
      · exact ⟨_, rfl, Or.inl ⟨hv, rfl⟩⟩
      · exact ⟨_, rfl, Or.inr (Or.inl ⟨hv, rfl⟩)⟩
      · exact ⟨_, rfl, Or.inr (Or.inr ⟨hv, rfl⟩)⟩
    have hs := hD.sliceAt_of_isSlice h ht
    refine ⟨Autonomous.mem_events.2 ?_, by rw [hs]; rfl⟩
    rw [sliceAt, Option.map_eq_some_iff] at hs
    obtain ⟨t, ht, -⟩ := hs
    obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.1 ht
    exact Option.isSome_iff_exists.2 ⟨g, hg⟩

/-- The list of slices of a diagram made from a picture is that of the picture. -/
theorem reads_iff {w : List HSlice} : N.Reads j q w ↔ w = plain D.sweep := by
  have hf : plain D.sweep =
      (D.events.filter fun p => (sliceAt D p).isSome).filterMap (sliceAt D) := by
    rw [plain_sweep, List.filterMap_filter]
    refine List.filterMap_congr fun p _ => ?_
    cases sliceAt D p <;> rfl
  have hw : (D.events.filter fun p => (sliceAt D p).isSome).Pairwise (Before 0) :=
    List.Pairwise.filter _ pairwise_events
  rw [hf]
  constructor
  · rintro ⟨l, h₁, h₂, h₃⟩
    have hl : D.events.filter (fun p => (sliceAt D p).isSome) = l.map q := by
      refine eq_of_pairwise_before hw (List.pairwise_map.2 h₁) fun p => ?_
      rw [List.mem_map]
      constructor
      · intro hp
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 hp).2
        obtain ⟨v, rfl, -⟩ := hD.exists_isSlice h hs
        exact ⟨v, (h₂ v).2 ((hD.mem_events_iff h).1 hp), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact (hD.mem_events_iff h).2 ((h₂ v).1 hv)
    rw [hl]
    clear hl h₁ h₂
    induction h₃ with
    | nil => rfl
    | cons hs _ ih => rw [List.map_cons, List.filterMap_cons_some (hD.sliceAt_of_isSlice h hs), ih]
  · rintro rfl
    have key : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, (sliceAt D p).isSome) →
        ∃ l : List V, l.map q = L ∧ List.Forall₂ (N.IsSlice j q) l (L.filterMap (sliceAt D)) := by
      intro L
      induction L with
      | nil => exact fun _ => ⟨[], rfl, List.Forall₂.nil⟩
      | cons p L ih =>
        intro hL
        obtain ⟨l, rfl, hl⟩ := ih fun p hp => hL p (List.mem_cons_of_mem _ hp)
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hL p List.mem_cons_self)
        obtain ⟨v, rfl, hv⟩ := hD.exists_isSlice h hs
        exact ⟨v :: l, rfl, by rw [List.filterMap_cons_some hs]; exact List.Forall₂.cons hv hl⟩
    obtain ⟨l, hl, hl'⟩ := key _ fun p hp => (List.mem_filter.1 hp).2
    refine ⟨l, ?_, fun v => ?_, hl'⟩
    · rw [← hl] at hw
      exact List.pairwise_map.1 hw
    · rw [← hD.mem_events_iff h, ← hl, List.mem_map_of_injective h.inj]

end Draws

end Net

end ComparisonTheorems.AnnularIsotopy

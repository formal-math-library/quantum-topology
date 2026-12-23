import Canon.Bridge.Proofs.ShadowStateSum.Traced.Blocks
import Canon.Bridge.Proofs.ShadowStateSum.Traced.BlockSlices

/-!
# A block of used arcs traced

When the used arcs of a block have one moving end, the word of their staples is traced by a link
along them up to the height `25`. The moving end waits short of the crossings with the staples
still to be carried over it, every other end is at the height `25`.

## Main definitions

* `Canon.ShadowRow.IsMovingEndAt`: where the shadows of the used arcs of a block meet;
* `Canon.ShadowRow.InWindow`: where the moving end waits.

## Main results

* `Canon.ShadowRow.IsBlockRow.exists_traced_stapleWord`: a block is traced, its crossings exact;
* `Canon.ShadowRow.IsBlockRow.isSimplePoint_topPoint`.
-/

open Set

noncomputable section

namespace Canon.ShadowRow

open ChainMail CraneYetter Link SlicedTangle
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

attribute [local instance high] instBEqOfDecidableEq

universe v

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The times of the ends of an arc, the end `c` short of a crossing at the time `t`. -/
def cutTime (t : ℝ) (c e : Bool) : ℝ :=
  if e = c then (if e then t / 2 else (t + 1) / 2) else topTime e

theorem cutTime_of_ne {t : ℝ} {c e : Bool} (h : e ≠ c) : cutTime t c e = topTime e := if_neg h

/-- Between the ends short of a crossing there is no crossing. -/
theorem cutTime_spec {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (c : Bool) :
    -5 / 2 ≤ cutTime t c false ∧ cutTime t c false < cutTime t c true ∧
      cutTime t c true ≤ 7 / 2 ∧ t ∉ Icc (cutTime t c false) (cutTime t c true) := by
  obtain ⟨h0, h1⟩ := ht
  cases c <;> simp [cutTime, topTime] <;> (repeat' apply And.intro) <;>
    intros <;> linarith

variable {σ : Type} [DecidableEq σ] {ν : Type*} {L L' : List (σ × Bool)} {dir : σ → Fin 4 → Bool}
  {place : ν → ℕ} {P : ν → BlockPattern} {side : ν → Fin 5 → σ × Bool}
  {used : σ → Finset (Fin 4)}

variable (P side used) in
/-- The used arcs of the block `ξ` have their shadows apart, but for the crossings of the arcs
round the end `eu` of `u` with it, at the times `s` on them and `r` on `u`. -/
structure IsMovingEndAt (place : ν → ℕ) (K : Link) (ξ : ν) (u : Fin 10) (eu : Bool)
    (s r : Fin 10 → ℝ) : Prop where
  only : ∀ i j e, EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} i j e → j = u ∧ e = eu
  meet : ∀ o, EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} o u eu →
    IsMeetTime (P ξ) o u (s o) (r o) ∧ (P ξ).arcs.arc o (s o) 2 = (P ξ).layer o ∧
    (P ξ).arcs.arc u (r o) 2 = (P ξ).layer u ∧ (P ξ).layer o ≠ (P ξ).layer u ∧
    (0 < Link.planeCross (deriv (fun v => groundPoint ((P ξ).arcs.arc o v)) (s o))
      (deriv (fun v => groundPoint ((P ξ).arcs.arc u v)) (r o)) ↔ (rightEnd (P ξ) o).2 = eu) ∧
    Link.planeCross (deriv (fun v => groundPoint ((P ξ).arcs.arc o v)) (s o))
      (deriv (fun v => groundPoint ((P ξ).arcs.arc u v)) (r o)) ≠ 0
  simple : ∀ i, IsUsedArc P side used (ξ, i) → ∀ t ∈ Icc (-5 / 2 : ℝ) (7 / 2),
    (EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} i u eu → t ≠ s i) →
    (i = u → ∀ o, EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} o u eu → t ≠ r o) →
      K.IsSimplePoint (blockArc place P (ξ, i) t)

variable (P side used) in
/-- A time for the moving end once the arcs `js` are in: past their crossings with it and short
of those of the others. -/
structure InWindow (ξ : ν) (u : Fin 10) (eu : Bool) (r : Fin 10 → ℝ) (js : List (Fin 10))
    (t : ℝ) : Prop where
  mem : t ∈ Icc (-5 / 2 : ℝ) (7 / 2)
  after_base : Before eu (topTime !eu) t
  passed : ∀ o, EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} o u eu → o ∈ js →
    Before eu (r o) t
  ahead : ∀ o, EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} o u eu → o ∉ js →
    Before eu t (r o)

omit [DecidableEq σ] in
theorem InWindow.ne {ξ : ν} {u : Fin 10} {eu : Bool} {r : Fin 10 → ℝ} {js : List (Fin 10)} {t : ℝ}
    (h : InWindow P side used ξ u eu r js t) {o : Fin 10}
    (ho : EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} o u eu) : t ≠ r o := by
  by_cases hm : o ∈ js
  exacts [(h.passed o ho hm).ne.symm, (h.ahead o ho hm).ne]

/-- The time of the point of an end, the moving one at `t`. -/
def pendingTime (u : Fin 10) (eu : Bool) (t : ℝ) (q : Fin 10 × Bool) : ℝ :=
  if q = (u, eu) then t else topTime q.2

variable (place P) in
/-- The crossing, the upper point first. -/
def crossingPair (ξ : ν) (o u : Fin 10) (s r : ℝ) : E × E :=
  if (P ξ).layer u < (P ξ).layer o then (blockArc place P (ξ, o) s, blockArc place P (ξ, u) r)
  else (blockArc place P (ξ, u) r, blockArc place P (ξ, o) s)

open Classical in
variable (P side used place) in
/-- The crossings met by the staples of `js`, from the deepest. -/
def crossingList (ξ : ν) (u : Fin 10) (eu : Bool) (s r : Fin 10 → ℝ) (js : List (Fin 10)) :
    List (E × E) :=
  (js.filter fun o => decide (EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} o u eu)).reverse.map
    fun o => crossingPair place P ξ o u (s o) (r o)

namespace IsBlockRow

variable (R : IsBlockRow L L' dir place (fun ξ => (P ξ).arcs) side) {K : Link}
  (hK : R.rowArcs.IsUsedLink used K)
include R hK

/-- A block with one moving end has its crossings. -/
theorem exists_isMovingEndAt {ξ : ν}
    (hP : HasOneMovingEnd (P ξ) {j | IsUsedArc P side used (ξ, j)}) :
    ∃ u eu s r, IsMovingEndAt P side used place K ξ u eu s r := by
  set J := {j | IsUsedArc P side used (ξ, j)}
  obtain ⟨u, eu, honly⟩ : ∃ u eu, ∀ i j e, EndMeet (P ξ) J i j e → j = u ∧ e = eu := by
    by_cases h : ∃ i j e, EndMeet (P ξ) J i j e
    · obtain ⟨o, u, eu, h⟩ := h
      exact ⟨u, eu, fun i j e h' => hP i j e o u eu h' h⟩
    · exact ⟨0, false, fun i j e h' => absurd ⟨i, j, e, h'⟩ h⟩
  choose! s r hsr hrest using fun o (h : EndMeet (P ξ) J o u eu) => h.exists_isMeetTime
  refine ⟨u, eu, s, r, honly, fun o h => ⟨hsr o h, hrest o h⟩, fun i hi t ht hs hr =>
    R.isSimplePoint_blockArc hK ht fun k hk t' e => ?_⟩
  rcases eq_of_groundPoint_of_endMeet honly hsr hk hi e with h | ⟨h, rfl, -, rfl⟩ | ⟨h, -, -, rfl⟩
  · exact h
  · exact absurd rfl (hr rfl k h)
  · exact absurd rfl (hs h)

/-- The link leads along a used arc between two times without a double point between them. -/
theorem dirLeads_blockArc {ξ : ν} {j : Fin 10} (hj : IsUsedArc P side used (ξ, j)) (e : Bool)
    {a b : ℝ} (ha : -5 / 2 ≤ a) (hab : a < b) (hb : b ≤ 7 / 2)
    (hfree : ∀ s ∈ Ioo a b, K.IsSimplePoint (blockArc place P (ξ, j) s)) :
    if e then K.DirLeads e (blockArc place P (ξ, j) a) (blockArc place P (ξ, j) b)
    else K.DirLeads e (blockArc place P (ξ, j) b) (blockArc place P (ξ, j) a) := by
  have := R.leads_blockArc hK hj ha hab hb hfree
  cases e <;> simpa [Link.DirLeads] using this

/-- The link leads towards the end `e` of a used arc between two of its times in this order. -/
theorem dirLeads_before {ξ : ν} {j : Fin 10} (hj : IsUsedArc P side used (ξ, j)) {e : Bool}
    {a b : ℝ} (ha : a ∈ Icc (-5 / 2 : ℝ) (7 / 2)) (hb : b ∈ Icc (-5 / 2 : ℝ) (7 / 2))
    (hab : Before e a b) (hfree : ∀ v ∈ Icc (-5 / 2 : ℝ) (7 / 2), Before e a v → Before e v b →
      K.IsSimplePoint (blockArc place P (ξ, j) v)) :
    K.DirLeads e (blockArc place P (ξ, j) a) (blockArc place P (ξ, j) b) := by
  cases e <;> simp only [Before, Bool.false_eq_true, if_false, if_true] at hab
  · exact R.leads_blockArc hK hj hb.1 hab ha.2 fun v hv =>
      hfree v ⟨hb.1.trans hv.1.le, hv.2.le.trans ha.2⟩ hv.2 hv.1
  · exact R.leads_blockArc hK hj ha.1 hab hb.2 fun v hv =>
      hfree v ⟨ha.1.trans hv.1.le, hv.2.le.trans hb.2⟩ hv.1 hv.2

/-- The two runs of a crossing arc. -/
theorem dirLeads_cutTime {ξ : ν} {j : Fin 10} (hj : IsUsedArc P side used (ξ, j)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (e : Bool)
    (hfree : ∀ v ∈ Icc (-5 / 2 : ℝ) (7 / 2), v ≠ t →
      K.IsSimplePoint (blockArc place P (ξ, j) v)) :
    K.DirLeads e (blockArc place P (ξ, j) (cutTime t e e)) (blockArc place P (ξ, j) t) ∧
      K.DirLeads e (blockArc place P (ξ, j) t) (blockArc place P (ξ, j) (topTime e)) := by
  obtain ⟨h0, h1⟩ := ht
  have key : ∀ a b, a ∈ Icc (-5 / 2 : ℝ) (7 / 2) → b ∈ Icc (-5 / 2 : ℝ) (7 / 2) →
      Before e a b → (a = t ∨ b = t ∨ Before e t a) →
      K.DirLeads e (blockArc place P (ξ, j) a) (blockArc place P (ξ, j) b) := fun a b ha hb hab h =>
    R.dirLeads_before hK hj ha hb hab fun v hv h₁ h₂ => hfree v hv fun he => by
      subst he
      rcases h with rfl | rfl | h
      exacts [h₁.ne rfl, h₂.ne rfl, (h.trans h₁).ne rfl]
  have hm : cutTime t e e ∈ Icc (-5 / 2 : ℝ) (7 / 2) ∧ Before e (cutTime t e e) t ∧
      Before e t (topTime e) := by
    cases e <;> simp [cutTime, topTime, Before] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  exact ⟨key _ _ hm.1 ⟨by linarith, by linarith⟩ hm.2.1 (.inr (.inl rfl)),
    key _ _ ⟨by linarith, by linarith⟩ (topTime_mem e) hm.2.2 (.inl rfl)⟩

/-- **A staple is traced as a minimum** by a stretch of its arc without double point. -/
theorem tracedSlice_cup {κ : Type v} {ξ : ν} {j : Fin 10} (hj : IsUsedArc P side used (ξ, j))
    (colour : Fin 10 → κ) {T : Bool → ℝ} (hlow : -5 / 2 ≤ T false) (hlt : T false < T true)
    (hhigh : T true ≤ 7 / 2)
    (hfree : ∀ t ∈ Icc (T false) (T true), K.IsSimplePoint (blockArc place P (ξ, j) t))
    {l r : List (TangleEnd κ)} {Pl Pr : List E} (hl : Pl.length = l.length)
    (hr : Pr.length = r.length) (hs : ∀ p ∈ Pl ++ Pr, K.IsSimplePoint p) :
    TracedSlice K ⟨l, .cup (arcEndOf colour (leftEnd (P ξ) j)), r⟩ (Pl ++ Pr)
      (Pl ++ blockArc place P (ξ, j) (T (leftEnd (P ξ) j).2) ::
        blockArc place P (ξ, j) (T (rightEnd (P ξ) j).2) :: Pr) [] := by
  have hT : ∀ e, T e ∈ Icc (T false) (T true) := fun e => by
    cases e
    exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
  refine ⟨fun p hp => ?_, Pl, [], Pr, Pl,
    [blockArc place P (ξ, j) (T (leftEnd (P ξ) j).2),
      blockArc place P (ξ, j) (T (rightEnd (P ξ) j).2)], Pr, by simp, by simp,
    TracedStrands.refl hl, TracedStrands.refl hr, _, _, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hp hs
    rcases hp with (h | h) | h | rfl | rfl | h
    exacts [hs p (.inl h), hs p (.inr h), hs p (.inl h), hfree _ (hT _), hfree _ (hT _),
      hs p (.inr h)]
  · intro e
    have := blockArc_injective place P ξ j e
    simp only [rightEnd] at this
    cases hd : (leftEnd (P ξ) j).2 <;> simp [hd] at this <;> linarith
  · have := R.dirLeads_blockArc hK hj (leftEnd (P ξ) j).2 hlow hlt hhigh fun t ht =>
      hfree t (Ioo_subset_Icc_self ht)
    simp only [arcEndOf, rightEnd]
    cases hd : (leftEnd (P ξ) j).2 <;> simp only [hd] at this ⊢ <;> simpa using this

variable {ξ : ν} {u : Fin 10} {eu : Bool} {s r : Fin 10 → ℝ}

variable (hC : IsMovingEndAt P side used place K ξ u eu s r)
include hC

omit [DecidableEq σ] R hK in
/-- An end of an arc at the height `25` is a simple point. -/
private theorem isSimplePoint_topTime {j : Fin 10} (hj : IsUsedArc P side used (ξ, j)) (e : Bool) :
    K.IsSimplePoint (blockArc place P (ξ, j) (topTime e)) :=
  hC.simple j hj _ (topTime_mem e)
    (fun ho h => topTime_notMem_Ioo e (h ▸ (hC.meet j ho).1.1))
    fun _ o ho h => topTime_notMem_Ioo e (h ▸ (hC.meet o ho).1.2.1)

omit [DecidableEq σ] R hK in
/-- A point of the moving arc off the crossings is simple. -/
private theorem isSimplePoint_moving (hu : IsUsedArc P side used (ξ, u)) {v : ℝ}
    (hv : v ∈ Icc (-5 / 2 : ℝ) (7 / 2))
    (h : ∀ o, EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} o u eu → v ≠ r o) :
    K.IsSimplePoint (blockArc place P (ξ, u) v) :=
  hC.simple u hu v hv (fun ho => absurd rfl ho.ne) fun _ => h

omit [DecidableEq σ] R hK in
/-- The points of the ends are simple. -/
private theorem isSimplePoint_pendingTime {js : List (Fin 10)} {t : ℝ}
    (ht : InWindow P side used ξ u eu r js t) {q : Fin 10 × Bool}
    (hj : IsUsedArc P side used (ξ, q.1)) :
    K.IsSimplePoint (blockArc place P (ξ, q.1) (pendingTime u eu t q)) := by
  rw [pendingTime]
  split_ifs with h
  · subst h
    exact isSimplePoint_moving hC hj ht.mem fun o ho => ht.ne ho
  · exact isSimplePoint_topTime hC hj _

omit [DecidableEq σ] R hK in
/-- Between the crossings of the shallower arcs and of the deeper there is a time for the moving
end. -/
private theorem exists_inWindow {j : Fin 10} {js : List (Fin 10)}
    (hj : EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} j u eu) (hnot : j ∉ js)
    (hrank : ∀ i ∈ js, (P ξ).rank j ≤ (P ξ).rank i)
    (hclosed : ∀ k, IsUsedArc P side used (ξ, k) → (P ξ).rank j < (P ξ).rank k → k ∈ js) :
    ∃ t, InWindow P side used ξ u eu r js t ∧ Before eu t (r j) := by
  classical
  set J := {k | IsUsedArc P side used (ξ, k)}
  set A := insert (topTime !eu) ((js.toFinset.filter fun o => EndMeet (P ξ) J o u eu).image r)
  have base : ∀ o, EndMeet (P ξ) J o u eu → Before eu (topTime !eu) (r o) := fun o ho => by
    obtain ⟨a, b⟩ := (hC.meet o ho).1.2.1
    cases eu <;> simp [Before, topTime] <;> linarith
  have hA : ∀ a ∈ A, Before eu a (r j) := fun a ha => by
    simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at ha
    rcases ha with rfl | ⟨o, ⟨ho, hm⟩, rfl⟩
    · exact base j hj
    · exact hj.before_of_rank_lt hC.only hm (hC.meet j hj).1 (hC.meet o hm).1
        ((hrank o ho).lt_of_ne (hj.rank_ne hm fun e => hnot (e ▸ ho)))
  obtain ⟨t, ht, ht'⟩ := exists_between_times A hA ⟨_, Finset.mem_insert_self _ _⟩
  refine ⟨t, ⟨?_, ht _ (Finset.mem_insert_self _ _), fun o ho hm => ht _ ?_, fun o ho hm => ?_⟩, ht'⟩
  · have h₁ := ht _ (Finset.mem_insert_self _ _)
    obtain ⟨a, b⟩ := (hC.meet j hj).1.2.1
    cases eu <;> simp [Before, topTime] at h₁ ht' ⊢ <;> constructor <;> linarith
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem r
      (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hm, ho⟩))
  · rcases eq_or_ne o j with rfl | hne
    · exact ht'
    · have hle : (P ξ).rank o ≤ (P ξ).rank j :=
        not_lt.1 fun hlt => hm (hclosed o ho.over_mem hlt)
      exact ht'.trans (ho.before_of_rank_lt hC.only hj (hC.meet o ho).1 (hC.meet j hj).1
        (hle.lt_of_ne (ho.rank_ne hj hne)))

/-- **The crossing of a staple with the moving end short of it is traced.** -/
private theorem tracedSlice_crossing {κ : Type v} (colour : Fin 10 → κ) {o : Fin 10}
    (hM : EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} o u eu) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc (-5 / 2 : ℝ) (7 / 2)) (ht : t ∈ Icc (-5 / 2 : ℝ) (7 / 2))
    (hb₀ : Before eu t₀ (r o)) (hb : Before eu (r o) t)
    (hfree : ∀ v ∈ Icc (-5 / 2 : ℝ) (7 / 2), v = t₀ ∨ Before eu t₀ v → v = t ∨ Before eu v t →
      v ≠ r o → K.IsSimplePoint (blockArc place P (ξ, u) v))
    {l r' : List (TangleEnd κ)} {Pl Pr : List E} (hl : Pl.length = l.length)
    (hr : Pr.length = r'.length) (hs : ∀ p ∈ Pl ++ Pr, K.IsSimplePoint p) :
    TracedSlice K ⟨l, .crossing (arcEndOf colour (rightEnd (P ξ) o)) (arcEndOf colour (u, eu))
        (decide ((P ξ).layer u < (P ξ).layer o)), r'⟩
      (Pl ++ blockArc place P (ξ, o) (cutTime (s o) (rightEnd (P ξ) o).2 (rightEnd (P ξ) o).2) ::
        blockArc place P (ξ, u) t₀ :: Pr)
      (Pl ++ blockArc place P (ξ, u) t ::
        blockArc place P (ξ, o) (topTime (rightEnd (P ξ) o).2) :: Pr)
      [crossingPair place P ξ o u (s o) (r o)] := by
  obtain ⟨⟨hs₀, hr₀, hg⟩, zo, zu, hne, hiff, hne0⟩ := hC.meet o hM
  set er := (rightEnd (P ξ) o).2 with her
  have fo : ∀ v ∈ Icc (-5 / 2 : ℝ) (7 / 2), v ≠ s o →
      K.IsSimplePoint (blockArc place P (ξ, o) v) := fun v hv h =>
    hC.simple o hM.over_mem v hv (fun _ => h) fun e => absurd e hM.ne
  have hrI : r o ∈ Icc (-5 / 2 : ℝ) (7 / 2) := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hcut : cutTime (s o) er er ∈ Icc (-5 / 2 : ℝ) (7 / 2) ∧ cutTime (s o) er er ≠ s o := by
    obtain ⟨h0, h1⟩ := hs₀
    cases er <;> simp [cutTime] <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  have su₀ : K.IsSimplePoint (blockArc place P (ξ, u) t₀) :=
    hfree t₀ ht₀ (.inl rfl) (.inr (hb₀.trans hb)) hb₀.ne
  have su : K.IsSimplePoint (blockArc place P (ξ, u) t) :=
    hfree t ht (.inr (hb₀.trans hb)) (.inl rfl) hb.ne.symm
  refine ⟨fun p hp => ?_, Pl,
    [blockArc place P (ξ, o) (cutTime (s o) er er), blockArc place P (ξ, u) t₀], Pr,
    Pl, [blockArc place P (ξ, u) t, blockArc place P (ξ, o) (topTime er)], Pr,
    by simp, by simp, TracedStrands.refl hl, TracedStrands.refl hr,
    _, _, _, _, blockArc place P (ξ, o) (s o), blockArc place P (ξ, u) (r o), rfl, rfl, ?_,
    R.dirLeads_cutTime hK hM.over_mem hs₀ er fo,
    ⟨R.dirLeads_before hK hM.under_mem ht₀ hrI hb₀ fun v hv h₁ h₂ =>
        hfree v hv (.inr h₁) (.inr (h₂.trans hb)) h₂.ne,
      R.dirLeads_before hK hM.under_mem hrI ht hb fun v hv h₁ h₂ =>
        hfree v hv (.inr (hb₀.trans h₁)) (.inr h₂) h₁.ne.symm⟩,
    ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hp hs
    rcases hp with (h | rfl | rfl | h) | h | rfl | rfl | h
    exacts [hs p (.inl h), fo _ hcut.1 hcut.2, su₀, hs p (.inr h), hs p (.inl h), su,
      isSimplePoint_topTime hC hM.over_mem _, hs p (.inr h)]
  · simp [crossingPair]
  · simp only [blockArc, groundPoint_blockShift_add]
    simp only [groundPoint, Prod.mk.injEq] at hg
    simp [hg]
  · simp only [blockArc, blockShift_add_apply_two, zo, zu]
    by_cases h : (P ξ).layer u < (P ξ).layer o
    · simp [h]
    · simpa [h] using lt_of_le_of_ne (not_lt.1 h) hne
  · intro i v j w hv hw
    obtain ⟨a, ha, ea⟩ := (R.follows_usedArc hK hM.over_mem).exists_deriv_shadow
      (Ioo_subset_Icc_self ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)
      (hasDerivAt_groundPoint_blockArc place P (ξ, o) (s o))
    obtain ⟨b, hb, eb⟩ := (R.follows_usedArc hK hM.under_mem).exists_deriv_shadow
      (Ioo_subset_Icc_self ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩)
      (hasDerivAt_groundPoint_blockArc place P (ξ, u) (r o))
    have e := congrArg₂ Link.planeCross (ea i v hv) (eb j w hw)
    simp only [if_true] at e
    rw [show ∀ x y : ℝ × ℝ, Link.planeCross (a • x) (b • y) = a * b * Link.planeCross x y from
      fun x y => by simp [Link.planeCross]; ring] at e
    have hab := mul_pos ha hb
    simp only [arcEndOf, ← her]
    by_cases h : er = eu
    · rw [if_pos h]
      have := hiff.2 (her ▸ h)
      rw [e] at this
      exact pos_of_mul_pos_right this hab.le
    · rw [if_neg h]
      have := lt_of_le_of_ne (not_lt.1 fun h' => h (her ▸ hiff.1 h')) hne0
      rw [e] at this
      exact neg_of_mul_neg_right this hab.le

/-- The word of some arcs, closed towards the deeper ones, is traced with the moving end at any
time of its window. -/
private theorem traced_stapleWord_of {κ : Type v} (colour : Fin 10 → κ) :
    ∀ js : List (Fin 10), js.Nodup → (∀ i ∈ js, IsUsedArc P side used (ξ, i)) →
      js.Pairwise (fun i j => (P ξ).rank i ≤ (P ξ).rank j) →
      (∀ i ∈ js, ∀ k, IsUsedArc P side used (ξ, k) → (P ξ).rank i < (P ξ).rank k → k ∈ js) →
      ∀ t, InWindow P side used ξ u eu r js t →
      Traced K (stapleWord (Coupon := NoCoupon κ) (P ξ) colour js).slices []
        ((stapleEnds (P ξ) js).map fun q =>
          blockArc place P (ξ, q.1) (pendingTime u eu t q))
        (crossingList place P side used ξ u eu s r js)
  | [], _, _, _, _, _, _ => by simpa [stapleWord, stapleEnds, crossingList] using Traced.nil []
  | j :: js, hnd, hused, hsort, hclosed, t, ht => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hrank, hsort'⟩ := List.pairwise_cons.1 hsort
    have hj : IsUsedArc P side used (ξ, j) := hused j List.mem_cons_self
    have hjs : ∀ i ∈ js, IsUsedArc P side used (ξ, i) := fun i hi =>
      hused i (List.mem_cons_of_mem _ hi)
    have hdeep : ∀ k, IsUsedArc P side used (ξ, k) → (P ξ).rank j < (P ξ).rank k → k ∈ js :=
      fun k hk hlt => (List.mem_cons.1 (hclosed j List.mem_cons_self k hk hlt)).resolve_left
        fun e => by subst e; exact hlt.false
    have ih := traced_stapleWord_of colour js hnd' hjs hsort' fun i hi k hk hlt =>
      (List.mem_cons.1 (hclosed i (List.mem_cons_of_mem _ hi) k hk hlt)).resolve_left fun e => by
        subst e; exact absurd (hrank i hi) hlt.not_ge
    set J := {k | IsUsedArc P side used (ξ, k)}
    set pt : ℝ → Fin 10 × Bool → E := fun v q => blockArc place P (ξ, q.1) (pendingTime u eu v q)
    set S := stapleEnds (P ξ) js
    set A := endsBefore (P ξ) j S
    set C := endsAfter (P ξ) j S
    have hA : ∀ q ∈ A, q.1 ∈ js := fun q hq =>
      (mem_stapleEnds _).1 ((List.takeWhile_sublist _).subset hq)
    have hC' : ∀ q ∈ C, q.1 ∈ js := fun q hq => (mem_stapleEnds _).1
      (((List.dropWhile_sublist _).trans (List.dropWhile_sublist _)).subset hq)
    have hsimple : ∀ p ∈ A.map (pt t) ++ C.map (pt t), K.IsSimplePoint p := fun p hp => by
      rw [← List.map_append] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact isSimplePoint_pendingTime hC ht
        (hjs _ ((List.mem_append.1 hq).elim (hA q) (hC' q)))
    rw [stapleWord]
    change Traced K (_ ++ _) _ ((A ++ leftEnd (P ξ) j ::
      (endsBetween (P ξ) j S ++ rightEnd (P ξ) j :: C)).map (pt t)) _
    by_cases hM : EndMeet (P ξ) J j u eu
    · have humem : u ∈ js := hdeep u hM.under_mem hM.rank_lt
      have hb : endsBetween (P ξ) j S = [(u, eu)] :=
        endsBetween_eq_singleton (P ξ) (J := J) hjs hnot hnd'
          hrank (fun i e h => hC.only j i e h) hM humem
      obtain ⟨hnA, hnC⟩ := notMem_endsBefore_endsAfter (P ξ) hnd'
        (j := j) (q := (u, eu)) (hb ▸ List.mem_singleton.2 rfl)
      obtain ⟨t₀, ht₀, hb₀⟩ := exists_inWindow hC hM hnot hrank hdeep
      have hb₁ : Before eu (r j) t := ht.passed j hM List.mem_cons_self
      have hsame : ∀ q : Fin 10 × Bool, q ≠ (u, eu) → pt t₀ q = pt t q := fun q hq => by
        simp [pt, pendingTime, hq]
      have eA : A.map (pt t₀) = A.map (pt t) :=
        List.map_congr_left fun q hq => hsame q fun e => hnA (e ▸ hq)
      have eC : C.map (pt t₀) = C.map (pt t) :=
        List.map_congr_left fun q hq => hsame q fun e => hnC (e ▸ hq)
      have hS : S.map (pt t₀) =
          A.map (pt t) ++ blockArc place P (ξ, u) t₀ :: C.map (pt t) := by
        conv_lhs => rw [← ends_split (P ξ) j S, hb]
        simp only [List.map_append, List.map_cons, List.cons_append, List.nil_append]
        rw [show (endsBefore (P ξ) j S).map (pt t₀) = A.map (pt t) from eA,
          show (endsAfter (P ξ) j S).map (pt t₀) = C.map (pt t) from eC]
        simp [pt, pendingTime]
      have hself : ∀ e, pt t (j, e) = blockArc place P (ξ, j) (topTime e) := fun e => by
        simp [pt, pendingTime, hM.ne]
      obtain ⟨a₁, a₂, a₃, a₄⟩ := cutTime_spec (hC.meet j hM).1.1 (rightEnd (P ξ) j).2
      have hfreej : ∀ v ∈ Icc (cutTime (s j) (rightEnd (P ξ) j).2 false)
          (cutTime (s j) (rightEnd (P ξ) j).2 true),
          K.IsSimplePoint (blockArc place P (ξ, j) v) := fun v hv =>
        hC.simple j hj v ⟨a₁.trans hv.1, hv.2.trans a₃⟩ (fun _ e => a₄ (e ▸ hv))
          fun e => absurd e hM.ne
      have hlt : cutTime (s j) (rightEnd (P ξ) j).2 (leftEnd (P ξ) j).2 =
          topTime (leftEnd (P ξ) j).2 := cutTime_of_ne (by simp [rightEnd])
      have hu₀ := isSimplePoint_pendingTime hC ht₀ (q := (u, eu)) hM.under_mem
      rw [pendingTime, if_pos rfl] at hu₀
      have hcup := R.tracedSlice_cup hK hj colour
        (T := cutTime (s j) (rightEnd (P ξ) j).2) a₁ a₂ a₃ hfreej
        (l := A.map (arcEndOf colour)) (r := arcEndOf colour (u, eu) :: C.map (arcEndOf colour))
        (Pl := A.map (pt t)) (Pr := blockArc place P (ξ, u) t₀ :: C.map (pt t))
        (by simp) (by simp) fun p hp => by
          simp only [List.mem_append, List.mem_cons] at hp hsimple
          rcases hp with h | rfl | h
          exacts [hsimple p (.inl h), hu₀, hsimple p (.inr h)]
      have hcross := R.tracedSlice_crossing hK hC colour hM ht₀.mem ht.mem hb₀ hb₁
        (fun v hv h₁ h₂ hne => isSimplePoint_moving hC hM.under_mem hv fun o ho => by
          rcases eq_or_ne o j with rfl | hoj
          · exact hne
          by_cases hm : o ∈ js
          · refine Ne.symm ?_
            rcases h₁ with rfl | h₁
            exacts [(ht₀.passed o ho hm).ne, ((ht₀.passed o ho hm).trans h₁).ne]
          · have hm' : o ∉ j :: js := by simp [hoj, hm]
            rcases h₂ with rfl | h₂
            exacts [(ht.ahead o ho hm').ne, (h₂.trans (ht.ahead o ho hm')).ne])
        (l := A.map (arcEndOf colour) ++ [arcEndOf colour (leftEnd (P ξ) j)])
        (r' := C.map (arcEndOf colour))
        (Pl := A.map (pt t) ++ [blockArc place P (ξ, j) (topTime (leftEnd (P ξ) j).2)])
        (Pr := C.map (pt t)) (by simp) (by simp) fun p hp => by
          simp only [List.mem_append, List.mem_singleton] at hp hsimple
          rcases hp with (h | rfl) | h
          exacts [hsimple p (.inl h), isSimplePoint_topTime hC hj _, hsimple p (.inr h)]
      rw [hlt] at hcup
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hcross
      have key := Traced.cons hcup (Traced.cons hcross (Traced.nil _))
      rw [slices_insertWord_singleton (P ξ) colour hb, hb]
      have ih₀ := ih t₀ ht₀
      rw [← show S.map (pt t₀) = _ from rfl, hS] at ih₀
      have := ih₀.append key
      have hl := hself (leftEnd (P ξ) j).2
      have hr := hself (rightEnd (P ξ) j).2
      simp only [leftEnd, rightEnd] at hl hr
      simp only [List.map_append, List.map_cons, List.map_nil]
      have hM' : EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} j u eu := hM
      simpa [crossingList, List.filter_cons, hM', hM.ne, pt, pendingTime, hl, hr, leftEnd, rightEnd, A, C]
        using this
    · have hno : ∀ i e, ¬EndMeet (P ξ) J j i e := fun i e h => by
        obtain ⟨rfl, rfl⟩ := hC.only j i e h
        exact hM h
      have hb : endsBetween (P ξ) j S = [] :=
        endsBetween_eq_nil_of_forall_not (P ξ) (J := J) hj hjs hnot hnd' hrank hno
      have ht' : InWindow P side used ξ u eu r js t :=
        ⟨ht.mem, ht.after_base, fun o ho hm => ht.passed o ho (List.mem_cons_of_mem _ hm),
          fun o ho hm => ht.ahead o ho fun h => (List.mem_cons.1 h).elim
            (fun e => hM (e ▸ ho)) hm⟩
      have hS : S.map (pt t) = A.map (pt t) ++ C.map (pt t) := by
        conv_lhs => rw [← ends_split (P ξ) j S, hb]
        simp [A, C]
      set T : Bool → ℝ := fun e => pendingTime u eu t (j, e) with hT
      have hspec : -5 / 2 ≤ T false ∧ T false < T true ∧ T true ≤ 7 / 2 ∧
          ∀ v ∈ Icc (T false) (T true), K.IsSimplePoint (blockArc place P (ξ, j) v) := by
        by_cases hju : j = u
        · subst hju
          have hahead : ∀ o, EndMeet (P ξ) J o j eu → Before eu t (r o) := fun o ho =>
            ht.ahead o ho fun hm => (List.mem_cons.1 hm).elim ho.ne
              fun hm => ho.rank_lt.not_ge (hrank o hm)
          have h₁ := ht.after_base
          obtain ⟨m₁, m₂⟩ := ht.mem
          cases eu <;> simp only [hT, pendingTime, topTime, Before, Prod.mk.injEq, true_and,
            Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, if_false,
            if_true] at h₁ ⊢
          · exact ⟨m₁, h₁, le_rfl, fun v hv => isSimplePoint_moving hC hj
              ⟨m₁.trans hv.1, hv.2⟩ fun o ho e => absurd (e ▸ hv.1)
                (not_le.2 (by simpa [Before] using hahead o ho))⟩
          · exact ⟨le_rfl, h₁, m₂, fun v hv => isSimplePoint_moving hC hj
              ⟨hv.1, hv.2.trans m₂⟩ fun o ho e => absurd (e ▸ hv.2)
                (not_le.2 (by simpa [Before] using hahead o ho))⟩
        · have eT : ∀ e, T e = topTime e := fun e => by simp [hT, pendingTime, hju]
          simp only [eT, topTime, Bool.false_eq_true, if_false, if_true]
          exact ⟨le_rfl, by norm_num, le_rfl, fun v hv => hC.simple j hj v hv
            (fun ho => absurd ho hM) fun e => absurd e hju⟩
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hspec
      have hcup := R.tracedSlice_cup hK hj colour (T := T) a₁ a₂ a₃ a₄
        (l := A.map (arcEndOf colour)) (r := C.map (arcEndOf colour))
        (Pl := A.map (pt t)) (Pr := C.map (pt t)) (by simp) (by simp) hsimple
      have key := Traced.cons hcup (Traced.nil _)
      rw [slices_insertWord_nil (P ξ) colour hb, hb]
      have ih' := ih t ht'
      rw [← show S.map (pt t) = _ from rfl, hS] at ih'
      have := ih'.append key
      have hM' : ¬EndMeet (P ξ) {k | IsUsedArc P side used (ξ, k)} j u eu := hM
      simpa [crossingList, List.filter_cons, hM', pt, hT, leftEnd, rightEnd, A, C] using this

omit hC

/-- An end of a used arc at the height `25` is a simple point. -/
theorem isSimplePoint_topPoint
    (hP : HasOneMovingEnd (P ξ) {j | IsUsedArc P side used (ξ, j)}) {q : Fin 10 × Bool}
    (hq : IsUsedArc P side used (ξ, q.1)) : K.IsSimplePoint (topPoint place P ξ q) := by
  obtain ⟨u, eu, s, r, hC⟩ := R.exists_isMovingEndAt hK hP
  exact isSimplePoint_topTime hC hq q.2

/-- **A block of used arcs is traced**: its staples, shallowest first, up to the height `25`, the
crossings being its double points, in different places. -/
theorem exists_traced_stapleWord {κ : Type v} (colour : Fin 10 → κ) {js : List (Fin 10)}
    (hnd : js.Nodup) (hjs : ∀ j, j ∈ js ↔ IsUsedArc P side used (ξ, j))
    (hsort : js.Pairwise fun i j => (P ξ).rank i ≤ (P ξ).rank j)
    (hP : HasOneMovingEnd (P ξ) {j | IsUsedArc P side used (ξ, j)}) :
    ∃ X, Traced K (stapleWord (Coupon := NoCoupon κ) (P ξ) colour js).slices []
        ((stapleEnds (P ξ) js).map fun q =>
          rowStrand L L' (side ξ ((P ξ).endAt q.1 q.2).1) ((P ξ).endAt q.1 q.2).2 25) X ∧
      (∀ i, IsUsedArc P side used (ξ, i) → ∀ t ∈ Icc (-5 / 2 : ℝ) (7 / 2),
        ¬K.IsSimplePoint (blockArc place P (ξ, i) t) →
          ∃ z ∈ X, blockArc place P (ξ, i) t = z.1 ∨ blockArc place P (ξ, i) t = z.2) ∧
      (∀ z ∈ X, ∃ i, ∃ t ∈ Ioo (0 : ℝ) 1, z.1 = blockArc place P (ξ, i) t) ∧
      (X.map fun z => groundPoint z.1).Nodup := by
  classical
  obtain ⟨u, eu, s, r, hC⟩ := R.exists_isMovingEndAt hK hP
  set J := {k | IsUsedArc P side used (ξ, k)}
  have htop : InWindow P side used ξ u eu r js (topTime eu) := by
    refine ⟨topTime_mem eu, ?_, fun o ho _ => ?_,
      fun o ho hm => absurd ((hjs o).2 ho.over_mem) hm⟩
    · cases eu <;> norm_num [Before, topTime]
    · obtain ⟨a, b⟩ := (hC.meet o ho).1.2.1
      cases eu <;> simp [Before, topTime] <;> linarith
  have key := R.traced_stapleWord_of hK hC colour js hnd (fun i hi => (hjs i).1 hi) hsort
    (fun _ _ k hk _ => (hjs k).2 hk) _ htop
  have hends : ((stapleEnds (P ξ) js).map fun q =>
      blockArc place P (ξ, q.1) (pendingTime u eu (topTime eu) q)) =
      (stapleEnds (P ξ) js).map fun q =>
        rowStrand L L' (side ξ ((P ξ).endAt q.1 q.2).1) ((P ξ).endAt q.1 q.2).2 25 :=
    List.map_congr_left fun q _ => by
      rw [← R.topPoint_eq_rowStrand ξ q, topPoint, pendingTime]
      split_ifs with h
      · subst h; rfl
      · rfl
  rw [hends] at key
  refine ⟨_, key, fun i hi t ht hd => ?_, fun z hz => ?_, ?_⟩
  · by_contra hno
    push Not at hno
    refine hd (hC.simple i hi t ht (fun ho e => ?_) fun hu o ho e => ?_)
    · subst e
      have := hno _ (List.mem_map.2 ⟨i, List.mem_reverse.2
        (List.mem_filter.2 ⟨(hjs i).2 ho.over_mem, decide_eq_true ho⟩), rfl⟩)
      simp only [crossingPair] at this
      split_ifs at this <;> simp at this
    · subst hu e
      have := hno _ (List.mem_map.2 ⟨o, List.mem_reverse.2
        (List.mem_filter.2 ⟨(hjs o).2 ho.over_mem, decide_eq_true ho⟩), rfl⟩)
      simp only [crossingPair] at this
      split_ifs at this <;> simp at this
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hz
    have ho' := of_decide_eq_true (List.mem_filter.1 (List.mem_reverse.1 ho)).2
    obtain ⟨hs₀, hr₀, -⟩ := (hC.meet o ho').1
    rw [crossingPair]
    split_ifs
    exacts [⟨o, s o, hs₀, rfl⟩, ⟨u, r o, hr₀, rfl⟩]
  · rw [crossingList, List.map_map]
    refine (List.nodup_reverse.2 (hnd.filter _)).map_on fun o ho o' ho' e => ?_
    have h := of_decide_eq_true (List.mem_filter.1 (List.mem_reverse.1 ho)).2
    have h' := of_decide_eq_true (List.mem_filter.1 (List.mem_reverse.1 ho')).2
    obtain ⟨-, -, hg⟩ := (hC.meet o h).1
    obtain ⟨-, -, hg'⟩ := (hC.meet o' h').1
    have hpt : ∀ o, groundPoint ((P ξ).arcs.arc o (s o)) = groundPoint ((P ξ).arcs.arc u (r o)) →
        groundPoint (crossingPair place P ξ o u (s o) (r o)).1 =
          groundPoint (blockShift (place ξ) + (P ξ).arcs.arc o (s o)) := fun o ho => by
      simp only [crossingPair, blockArc]
      split_ifs
      · rfl
      · simp only [groundPoint, Prod.mk.injEq] at ho
        rw [groundPoint_blockShift_add, groundPoint_blockShift_add, ho.1, ho.2]
    simp only [Function.comp_apply, hpt o hg, hpt o' hg', groundPoint_blockShift_add,
      Prod.mk.injEq, add_right_inj] at e
    rcases eq_of_groundPoint_of_endMeet hC.only (fun k hk => (hC.meet k hk).1) h.over_mem h'.over_mem
      (t := s o) (t' := s o') (Prod.ext e.1 e.2) with h₁ | ⟨-, h₁, -, -⟩ | ⟨-, h₁, -, -⟩
    exacts [h₁.1, absurd h₁ h'.ne, absurd h₁ h.ne]

end IsBlockRow

end Canon.ShadowRow

end

import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossShadow
import Canon.Bridge.Proofs.ShadowStateSum.RowBlocks

/-!
# Patterns with one moving end

Some arcs of a pattern have one moving end if only one end among theirs lies between those of
shallower ones, as for planar arcs, a cross or a shift. Then their shadows meet only on the upright
part at this end, once with each arc round it and in the order of the depths, and the staples of
the arcs, put in from the deepest, are carried over at most one end.

## Main definitions

* `Canon.ShadowRow.EndMeet`, `Canon.ShadowRow.HasOneMovingEnd`.

## Main results

* `Canon.ShadowRow.hasOneMovingEnd_cross`: a cross has one;
* `Canon.ShadowRow.EndMeet.rank_ne`: the arcs round one end have different depths;
* `Canon.ShadowRow.EndMeet.before_of_rank_lt`: the order of the crossings on the moving end;
* `Canon.ShadowRow.eq_of_groundPoint_of_endMeet`: the shadows meet only at the crossings;
* `Canon.ShadowRow.endMeet_of_mem_endsBetween`: the ends over which a staple is carried.
-/

open Set

noncomputable section

namespace Canon.ShadowRow

open Geometry.SimplicialComplex.ShadowPicture
open Canon.CraneYetter (slotRank)

variable (P : BlockPattern) (J : Set (Fin 10))

/-- The end `e` of the arc `j` is between those of the shallower arc `i`, both among `J`. -/
structure EndMeet (i j : Fin 10) (e : Bool) : Prop where
  over_mem : i ∈ J
  under_mem : j ∈ J
  ne : i ≠ j
  rank_le : P.rank i ≤ P.rank j
  between : IsEndBetween P.endAt i j e

/-- Among the arcs of `J` at most one end is between those of shallower ones. -/
def HasOneMovingEnd : Prop :=
  ∀ i j e i' j' e', EndMeet P J i j e → EndMeet P J i' j' e' → j = j' ∧ e = e'

/-- Along an arc run towards its end `e` the time `a` comes before `b`. -/
def Before (e : Bool) (a b : ℝ) : Prop := if e then a < b else b < a

variable {P J}

theorem Before.ne {e : Bool} {a b : ℝ} (h : Before e a b) : a ≠ b := by
  rintro rfl
  cases e <;> simp [Before] at h

theorem Before.trans {e : Bool} {a b c : ℝ} (h : Before e a b) (h' : Before e b c) :
    Before e a c := by
  cases e <;> simp only [Before, Bool.false_eq_true, if_false, if_true] at h h' ⊢ <;> linarith

/-- There is a time between some times and a later one. -/
theorem exists_between_times {e : Bool} (A : Finset ℝ) {b : ℝ} (h : ∀ a ∈ A, Before e a b)
    (hA : A.Nonempty) : ∃ t, (∀ a ∈ A, Before e a t) ∧ Before e t b := by
  cases e <;> simp only [Before, Bool.false_eq_true, if_false, if_true] at h ⊢
  · obtain ⟨t, ht, ht'⟩ := exists_between (h _ (A.min'_mem hA))
    exact ⟨t, fun a ha => ht'.trans_le (A.min'_le a ha), ht⟩
  · obtain ⟨t, ht, ht'⟩ := exists_between (h _ (A.max'_mem hA))
    exact ⟨t, fun a ha => (A.le_max' a ha).trans_lt ht, ht'⟩

theorem hasOneMovingEnd_of_isPlanarOn (h : P.IsPlanarOn J) : HasOneMovingEnd P J :=
  fun _ _ _ _ _ _ hm _ => absurd hm.between
    (h _ hm.over_mem _ hm.under_mem _ hm.ne hm.rank_le)

private theorem between_cross (high a c : Bool) (i j : Fin 10) (e : Bool) (hi : i < 3)
    (hj : j < 3) (hij : i ≠ j)
    (h : (crossPattern high a c).rank i ≤ (crossPattern high a c).rank j)
    (hb : IsEndBetween (crossPattern high a c).endAt i j e) :
    i = crossOver high ∧ j = crossUnder high ∧ e = true := by
  revert hb h hij hj hi high a c i j e; decide

/-- The first three arcs of a turned cross have one moving end. -/
theorem hasOneMovingEnd_cross {high a c : Bool} {b : Fin 10 → Bool}
    (hJ : ∀ j ∈ J, j < 3) : HasOneMovingEnd ((crossPattern high a c).turn b) J := by
  intro i j e i' j' e' h h'
  obtain ⟨p, q, r⟩ := between_cross high a c i j _ (hJ _ h.over_mem) (hJ _ h.under_mem) h.ne
    h.rank_le (((crossPattern high a c).turn_isEndBetween_iff b i j e).1 h.between)
  obtain ⟨p', q', r'⟩ := between_cross high a c i' j' _ (hJ _ h'.over_mem) (hJ _ h'.under_mem) h'.ne
    h'.rank_le (((crossPattern high a c).turn_isEndBetween_iff b i' j' e').1 h'.between)
  subst p q p' q'
  refine ⟨rfl, ?_⟩
  have := r.trans r'.symm
  revert this
  cases e <;> cases e' <;> cases b (crossUnder high) <;> simp

theorem EndMeet.rank_lt {i j : Fin 10} {e : Bool} (h : EndMeet P J i j e) :
    P.rank i < P.rank j :=
  (P.apart i j e h.ne h.rank_le h.between).1

/-- The times at which the shadows of two meeting arcs cross. -/
def IsMeetTime (P : BlockPattern) (i j : Fin 10) (s r : ℝ) : Prop :=
  s ∈ Ioo (0 : ℝ) 1 ∧ r ∈ Ioo (0 : ℝ) 1 ∧
    groundPoint (P.arcs.arc i s) = groundPoint (P.arcs.arc j r)

/-- The arcs round one end have different depths. -/
theorem EndMeet.rank_ne {i i' j : Fin 10} {e : Bool} (h : EndMeet P J i j e)
    (h' : EndMeet P J i' j e) (hne : i ≠ i') : P.rank i ≠ P.rank i' := fun hr => by
  have hend : ∀ c, ¬IsEndBetween P.endAt i i' c ∧ ¬IsEndBetween P.endAt i' i c := fun c =>
    ⟨fun hc => (P.apart i i' c hne hr.le hc).1.ne hr,
      fun hc => (P.apart i' i c hne.symm hr.ge hc).1.ne hr.symm⟩
  obtain ⟨a₁, a₂⟩ := h.between
  obtain ⟨b₁, b₂⟩ := h'.between
  have d := fun c c' => P.slotRank_end_ne hne c c'
  have := d false false
  have := d false true
  have := d true false
  have := d true true
  have k₁ := hend false
  have k₂ := hend true
  simp only [IsEndBetween] at k₁ k₂
  omega

/-- The crossings on the moving end come, towards the end, from the deeper courses to the
shallower. -/
theorem EndMeet.before_of_rank_lt {o o' u : Fin 10} {eu : Bool}
    (honly : ∀ i j e, EndMeet P J i j e → j = u ∧ e = eu)
    (h : EndMeet P J o u eu) (h' : EndMeet P J o' u eu) {s r s' r' : ℝ}
    (hsr : IsMeetTime P o u s r) (hsr' : IsMeetTime P o' u s' r')
    (hlt : P.rank o < P.rank o') : Before eu r' r := by
  obtain ⟨b, hb, -, -⟩ := BlockPattern.exists_between_of_groundPoint_arc h.ne h.rank_le hsr.2.2
  obtain ⟨b', hb', -, -⟩ :=
    BlockPattern.exists_between_of_groundPoint_arc h'.ne h'.rank_le hsr'.2.2
  obtain ⟨-, rfl⟩ := honly _ _ b ⟨h.over_mem, h.under_mem, h.ne, h.rank_le, hb.between⟩
  obtain ⟨-, rfl⟩ := honly _ _ b' ⟨h'.over_mem, h'.under_mem, h'.ne, h'.rank_le, hb'.between⟩
  have hm := (P.staple u).strictMono_time
  cases b'
  · exact hm.lt_iff_lt.1 (hb.lt_of_upright hb' (by simpa using hlt) hsr.2.2 hsr'.2.2)
  · exact hm.lt_iff_lt.1 (hb'.lt_of_upright hb (by simpa using hlt) hsr'.2.2 hsr.2.2)

/-- **The shadows of arcs with one moving end** meet only at the crossings on it. -/
theorem eq_of_groundPoint_of_endMeet {u : Fin 10} {eu : Bool}
    (honly : ∀ i j e, EndMeet P J i j e → j = u ∧ e = eu) {s r : Fin 10 → ℝ}
    (hsr : ∀ o, EndMeet P J o u eu → IsMeetTime P o u (s o) (r o)) {i j : Fin 10}
    (hi : i ∈ J) (hj : j ∈ J) {t t' : ℝ}
    (e : groundPoint (P.arcs.arc i t) = groundPoint (P.arcs.arc j t')) :
    (i = j ∧ t = t') ∨ (EndMeet P J i u eu ∧ j = u ∧ t = s i ∧ t' = r i) ∨
      (EndMeet P J j u eu ∧ i = u ∧ t = r j ∧ t' = s j) := by
  have key : ∀ {p q : Fin 10} {v w : ℝ}, p ∈ J → q ∈ J → p ≠ q → P.rank p ≤ P.rank q →
      groundPoint (P.arcs.arc p v) = groundPoint (P.arcs.arc q w) →
      EndMeet P J p u eu ∧ q = u ∧ v = s p ∧ w = r p := by
    intro p q v w hp hq hpq hle heq
    obtain ⟨b, hm, -, -⟩ := BlockPattern.exists_between_of_groundPoint_arc hpq hle heq
    have hE : EndMeet P J p q b := ⟨hp, hq, hpq, hle, hm.between⟩
    obtain ⟨rfl, rfl⟩ := honly p q b hE
    have hT := (hsr p hE).2.2
    obtain ⟨b', hm', -, -⟩ := BlockPattern.exists_between_of_groundPoint_arc hpq hle hT
    obtain ⟨-, rfl⟩ := honly p q b' ⟨hp, hq, hpq, hle, hm'.between⟩
    obtain ⟨h1, h2⟩ := hm.unique hm' heq hT
    exact ⟨hE, rfl, (P.staple _).strictMono_time.injective h1,
      (P.staple _).strictMono_time.injective h2⟩
  rcases eq_or_ne i j with rfl | hij
  · refine .inl ⟨rfl, ?_⟩
    simp only [P.arcs_arc, groundPoint, CraneYetter.Staple.curve, CraneYetter.Staple.point,
      Prod.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at e
    exact (P.staple i).strictMono_time.injective ((P.staple i).shadowOffset_inj
      (u := 0) (u' := 0) (by norm_num) (by norm_num) (by simpa using e.1) (by simpa using e.2)).1
  rcases le_total (P.rank i) (P.rank j) with hle | hle
  · exact .inr (.inl (key hi hj hij hle e))
  · obtain ⟨a, b, c, d⟩ := key hj hi hij.symm hle e.symm
    exact .inr (.inr ⟨a, b, d, c⟩)

/-- The crossing of a meet, on top where the layer is higher, and its sense. -/
theorem EndMeet.exists_isMeetTime {o u : Fin 10} {eu : Bool} (h : EndMeet P J o u eu) :
    ∃ s r, IsMeetTime P o u s r ∧ P.arcs.arc o s 2 = P.layer o ∧
      P.arcs.arc u r 2 = P.layer u ∧ P.layer o ≠ P.layer u ∧
      (0 < Link.planeCross (deriv (fun v => groundPoint (P.arcs.arc o v)) s)
        (deriv (fun v => groundPoint (P.arcs.arc u v)) r) ↔ (rightEnd P o).2 = eu) ∧
      Link.planeCross (deriv (fun v => groundPoint (P.arcs.arc o v)) s)
        (deriv (fun v => groundPoint (P.arcs.arc u v)) r) ≠ 0 := by
  obtain ⟨s, hs, r, hr, hm, he, z1, z2, hiff, hne⟩ :=
    P.exists_crossing_arc h.ne h.rank_le h.between
  refine ⟨s, r, ⟨hs, hr, he⟩, z1, z2, hm.layer_ne, ?_, hne⟩
  have hright : (rightEnd P o).2 = P.right o := by
    have : endRank P (o, true) ≠ endRank P (o, false) := fun e => by
      simpa using endRank_injective P e
    simp only [rightEnd, leftEnd, BlockPattern.right, endRank] at this ⊢
    by_cases hd : slotRank (P.endAt o true) < slotRank (P.endAt o false) <;> simp [hd] <;> omega
  rw [hright]
  exact hiff

/-- **The ends over which a staple is carried** are meets with it. -/
theorem endMeet_of_mem_endsBetween {j : Fin 10} {js : List (Fin 10)} (hj : j ∈ J)
    (hjs : ∀ i ∈ js, i ∈ J) (hnot : j ∉ js) (hnd : js.Nodup)
    (hrank : ∀ i ∈ js, P.rank j ≤ P.rank i) {q : Fin 10 × Bool}
    (hq : q ∈ endsBetween P j (stapleEnds P js)) : EndMeet P J j q.1 q.2 := by
  have hmem : q ∈ stapleEnds P js :=
    (List.dropWhile_sublist _).subset ((List.takeWhile_sublist _).subset hq)
  have hi := (mem_stapleEnds P).1 hmem
  have hne : j ≠ q.1 := fun e => hnot (e ▸ hi)
  have hright : endRank P q < endRank P (rightEnd P j) := by
    simpa using List.mem_takeWhile_imp hq
  have hleft : endRank P (leftEnd P j) < endRank P q := by
    have hs := pairwise_stapleEnds P hnd
    have hd := (List.takeWhile_sublist _).subset hq
    have key : ∀ (L : List (Fin 10 × Bool)), L.Pairwise (fun x y => endRank P x < endRank P y) →
        ∀ x ∈ L.dropWhile (fun y => endRank P y < endRank P (leftEnd P j)),
          endRank P (leftEnd P j) ≤ endRank P x := by
      intro L
      induction L with
      | nil => simp
      | cons y L ih =>
        intro hL x hx
        obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hL
        by_cases hy : endRank P y < endRank P (leftEnd P j)
        · rw [List.dropWhile_cons_of_pos (by simpa using hy)] at hx
          exact ih h₂ x hx
        · rw [List.dropWhile_cons_of_neg (by simpa using hy)] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · have := h₁ x hx; omega
    refine (key _ hs q hd).lt_of_ne fun e => hne ?_
    exact congrArg Prod.fst (endRank_injective P e)
  refine ⟨hj, hjs _ hi, hne, hrank _ hi, ?_⟩
  have hlt := endRank_leftEnd_lt P j
  obtain ⟨i, e⟩ := q
  simp only [endRank, leftEnd, rightEnd] at hleft hright hlt
  simp only [IsEndBetween]
  by_cases hd : slotRank (P.endAt j true) < slotRank (P.endAt j false) <;>
    simp [hd] at hleft hright hlt <;> omega

end Canon.ShadowRow

end

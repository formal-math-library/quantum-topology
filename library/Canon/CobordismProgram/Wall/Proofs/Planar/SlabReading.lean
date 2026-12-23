import Canon.CobordismLow.DimensionOne.Proofs.Lists.Words
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic

/-!
# Walks through slabs read along an interval

Values at `k + 1` levels along a line, positive at a lower set of levels, put each time into a
slab: the number of positive values.  Along finitely many times between which the slab moves in
one direction the straight walks between these slabs make up one walk, which does not depend on
the times.  It is read backwards: from the right end to the left end.

## Main definitions

* `CobordismProgram.Walls.Planar.positiveCount w`: the number of positive values.
* `CobordismProgram.Walls.Planar.IsFineList c P`: decreasing times between which the slab `c`
  moves in one direction.
* `CobordismProgram.Walls.Planar.IsReadable c a b`, `readBetween c a b`: the walk of an interval.

## Main results

* `CobordismProgram.Walls.Planar.expand_eq_of_isFineList`: independence of the times.
* `CobordismProgram.Walls.Planar.readBetween_append`, `pullSeq_readBetween`: composition and
  changes of levels.
-/

open Set CobordismLow.DimensionOne.Lists

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {k k' : ℕ}

/-- The number of positive values. -/
def positiveCount (w : Fin (k + 1) → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ 0 < w i).card

/-- The number of positive values is a slab. -/
theorem positiveCount_le (w : Fin (k + 1) → ℝ) : positiveCount w ≤ k + 1 :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Where the positive values form a lower set they are those below their number. -/
theorem pos_iff_lt_positiveCount {w : Fin (k + 1) → ℝ}
    (hw : ∀ i j, i ≤ j → 0 < w j → 0 < w i) (i : Fin (k + 1)) :
    0 < w i ↔ (i : ℕ) < positiveCount w := by
  constructor
  · intro h
    have : (Finset.Iic i).card ≤ positiveCount w := Finset.card_le_card fun j hj ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hw j i (Finset.mem_Iic.1 hj) h⟩
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hi
    have : positiveCount w ≤ (Finset.Iio i).card := Finset.card_le_card fun j hj ↦
      Finset.mem_Iio.2 (not_le.1 fun hij ↦ hi (hw i j hij (Finset.mem_filter.1 hj).2))
    rw [Fin.card_Iio] at this
    omega

/-- The number of positive values over new levels is the image of the number. -/
theorem positiveCount_comp {w : Fin (k + 1) → ℝ} (hw : ∀ i j, i ≤ j → 0 < w j → 0 < w i)
    (θ : Fin (k' + 1) →o Fin (k + 1)) :
    positiveCount (w ∘ θ) = slabMap θ (positiveCount w) :=
  congrArg Finset.card (Finset.filter_congr fun i _ ↦ pos_iff_lt_positiveCount hw (θ i))

/-- Decreasing times between which a slab moves in one direction. -/
def IsFineList (c : ℝ → ℕ) : List ℝ → Prop
  | [] => False
  | [_] => True
  | x :: y :: P => y ≤ x ∧ (MonotoneOn c (Icc y x) ∨ AntitoneOn c (Icc y x)) ∧
      IsFineList c (y :: P)

variable {c : ℝ → ℕ}

/-- A fine list is not empty. -/
theorem IsFineList.ne_nil {P : List ℝ} (h : IsFineList c P) : P ≠ [] := by
  rintro rfl
  exact h

/-- The last time of a fine list is the least. -/
theorem IsFineList.getLast_le : ∀ {x : ℝ} {P : List ℝ}, IsFineList c (x :: P) →
    (x :: P).getLast (List.cons_ne_nil _ _) ≤ x
  | _, [], _ => le_rfl
  | _, y :: P, h => by
    rw [List.getLast_cons_cons]
    exact (IsFineList.getLast_le h.2.2).trans h.1

/-- A fine list from a time to itself has no crossings. -/
theorem expand_eq_nil_of_isFineList : ∀ {x : ℝ} {P : List ℝ}, IsFineList c (x :: P) →
    (x :: P).getLast (List.cons_ne_nil _ _) = x → expand k ((x :: P).map c) = []
  | _, [], _, _ => rfl
  | x, y :: P, h, e => by
    rw [List.getLast_cons_cons] at e
    obtain rfl : y = x := le_antisymm h.1 (e.symm.trans_le (IsFineList.getLast_le h.2.2))
    simp only [List.map_cons, expand, straight_self, List.map_nil, List.nil_append]
    exact expand_eq_nil_of_isFineList h.2.2 e

/-- Between two times with one direction of movement the straight walk can be broken anywhere. -/
theorem straight_break (hc : ∀ t, c t ≤ k + 1) {x y z : ℝ} (hzy : z ≤ y) (hyx : y ≤ x)
    (h : MonotoneOn c (Icc z x) ∨ AntitoneOn c (Icc z x)) :
    straight k (c x) (c y) ++ straight k (c y) (c z) = straight k (c x) (c z) :=
  straight_append (hc x) (hc z) (h.symm.imp
    (fun h ↦ ⟨h ⟨hzy, hyx⟩ (right_mem_Icc.2 (hzy.trans hyx)) hyx,
      h (left_mem_Icc.2 (hzy.trans hyx)) ⟨hzy, hyx⟩ hzy⟩)
    fun h ↦ ⟨h (left_mem_Icc.2 (hzy.trans hyx)) ⟨hzy, hyx⟩ hzy,
      h ⟨hzy, hyx⟩ (right_mem_Icc.2 (hzy.trans hyx)) hyx⟩)

/-- **The walk does not depend on the times.** -/
theorem expand_eq_of_isFineList (hc : ∀ t, c t ≤ k + 1) {P Q : List ℝ} (hP : IsFineList c P)
    (hQ : IsFineList c Q) (hhead : P.head? = Q.head?) (hlast : P.getLast? = Q.getLast?) :
    expand k (P.map c) = expand k (Q.map c) := by
  generalize hn : P.length + Q.length = n
  induction n using Nat.strong_induction_on generalizing P Q with
  | _ n ih =>
    match P, Q with
    | [], _ => exact hP.elim
    | _, [] => exact hQ.elim
    | [x], x' :: Q =>
      obtain rfl : x = x' := by simpa using hhead
      refine (expand_eq_nil_of_isFineList (k := k) hQ ?_).symm
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
      exact (Option.some.inj hlast).symm
    | x :: p :: P, [x'] =>
      obtain rfl : x = x' := by simpa using hhead
      refine expand_eq_nil_of_isFineList (k := k) hP ?_
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
      exact Option.some.inj hlast
    | x :: p :: P, x' :: q :: Q =>
      obtain rfl : x = x' := by simpa using hhead
      rcases le_total q p with hqp | hpq
      · obtain ⟨hpx, hmp, hP'⟩ := hP
        obtain ⟨hqx, hmq, hQ'⟩ := hQ
        have hQ'' : IsFineList c (p :: q :: Q) := ⟨hqp, hmq.imp
          (fun h ↦ h.mono (Icc_subset_Icc le_rfl hpx)) (fun h ↦ h.mono (Icc_subset_Icc le_rfl hpx)),
          hQ'⟩
        have e := ih ((p :: P).length + (p :: q :: Q).length) (by simp at hn ⊢; omega) hP' hQ''
          rfl (by simpa [List.getLast?_cons_cons] using hlast) rfl
        simp only [List.map_cons, expand] at e ⊢
        rw [e, ← straight_break hc hqp hpx hmq, List.map_append, List.append_assoc]
      · obtain ⟨hpx, hmp, hP'⟩ := hP
        obtain ⟨hqx, hmq, hQ'⟩ := hQ
        have hP'' : IsFineList c (q :: p :: P) := ⟨hpq, hmp.imp
          (fun h ↦ h.mono (Icc_subset_Icc le_rfl hqx)) (fun h ↦ h.mono (Icc_subset_Icc le_rfl hqx)),
          hP'⟩
        have e := ih ((q :: p :: P).length + (q :: Q).length) (by simp at hn ⊢; omega) hP'' hQ'
          rfl (by simpa [List.getLast?_cons_cons] using hlast) rfl
        simp only [List.map_cons, expand] at e ⊢
        rw [← e, ← straight_break hc hpq hqx hmp, List.map_append, List.append_assoc]

/-- A slab can be read along an interval. -/
def IsReadable (c : ℝ → ℕ) (a b : ℝ) : Prop :=
  ∃ P, IsFineList c P ∧ P.head? = some b ∧ P.getLast? = some a

open Classical in
/-- The walk of a slab along an interval, from the right end. -/
def readBetween (k : ℕ) (c : ℝ → ℕ) (a b : ℝ) : List (Crossing k Unit) :=
  if h : IsReadable c a b then expand k (h.choose.map c) else []

variable {a b d : ℝ}

/-- The walk is that of any fine list. -/
theorem readBetween_eq (hc : ∀ t, c t ≤ k + 1) {P : List ℝ} (hP : IsFineList c P)
    (hb : P.head? = some b) (ha : P.getLast? = some a) :
    readBetween k c a b = expand k (P.map c) := by
  have h : IsReadable c a b := ⟨P, hP, hb, ha⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
  rw [readBetween, dif_pos h]
  exact expand_eq_of_isFineList hc h₁ hP (h₂.trans hb.symm) (h₃.trans ha.symm)

/-- A time alone is readable and has no crossings. -/
theorem readBetween_self (hc : ∀ t, c t ≤ k + 1) (a : ℝ) : readBetween k c a a = [] :=
  readBetween_eq hc (P := [a]) trivial rfl rfl

/-- The walk of a fine list is a walk. -/
theorem walk_expand_map (hc : ∀ t, c t ≤ k + 1) : ∀ {P : List ℝ} {a b : ℝ},
    P.head? = some b → P.getLast? = some a → Walk (c b) (expand k (P.map c)) (c a)
  | [], _, _, h, _ => by simp at h
  | [x], a, b, h, h' => by
    obtain rfl : x = b := by simpa using h
    obtain rfl : x = a := by simpa using h'
    exact walk_nil.2 rfl
  | x :: y :: P, a, b, h, h' => by
    obtain rfl : x = b := by simpa using h
    rw [List.getLast?_cons_cons] at h'
    exact walk_append.2 ⟨c y, walk_straight () (hc x) (hc y), walk_expand_map hc rfl h'⟩

/-- The walk of an interval is a walk. -/
theorem walk_readBetween (hc : ∀ t, c t ≤ k + 1) (h : IsReadable c a b) :
    Walk (c b) (readBetween k c a b) (c a) := by
  obtain ⟨P, hP, hb, ha⟩ := h
  rw [readBetween_eq hc hP hb ha]
  exact walk_expand_map hc hb ha

/-- Fine lists compose. -/
theorem IsFineList.append : ∀ {P Q : List ℝ}, IsFineList c P → IsFineList c Q →
    P.getLast? = Q.head? → IsFineList c (P ++ Q.tail)
  | [], _, h, _, _ => h.elim
  | [x], [], _, h, _ => h.elim
  | [x], y :: Q, _, h, e => by
    obtain rfl : x = y := by simpa using e
    exact h
  | x :: y :: P, Q, h, hQ, e =>
    ⟨h.1, h.2.1, IsFineList.append h.2.2 hQ (by rwa [List.getLast?_cons_cons] at e)⟩

/-- The ends of composed lists. -/
theorem head?_getLast?_append {P Q : List ℝ} {a b d : ℝ} (hb : P.head? = some b)
    (hd : P.getLast? = some d) (hd' : Q.head? = some d) (ha : Q.getLast? = some a) :
    (P ++ Q.tail).head? = some b ∧ (P ++ Q.tail).getLast? = some a := by
  match Q with
  | [] => simp at hd'
  | [y] =>
    obtain rfl : y = d := by simpa using hd'
    obtain rfl : y = a := by simpa using ha
    simp [hb, hd]
  | y :: z :: Q =>
    refine ⟨by rw [List.head?_append, hb]; rfl, ?_⟩
    rw [List.getLast?_cons_cons] at ha
    rw [List.tail_cons, List.getLast?_append, ha]
    rfl

/-- The walk of composed lists. -/
theorem expand_append_tail : ∀ {P Q : List ℝ}, P ≠ [] → P.getLast? = Q.head? →
    expand k ((P ++ Q.tail).map c) = expand k (P.map c) ++ expand k (Q.map c)
  | [], _, h, _ => absurd rfl h
  | [x], [], _, e => by simp at e
  | [x], y :: Q, _, e => by
    obtain rfl : x = y := by simpa using e
    rfl
  | x :: y :: P, Q, _, e => by
    have ih := expand_append_tail (P := y :: P) (Q := Q) (List.cons_ne_nil _ _)
      (by rwa [List.getLast?_cons_cons] at e)
    simp only [List.cons_append, List.map_cons, expand] at ih ⊢
    rw [ih, List.append_assoc]

/-- Readable intervals compose. -/
theorem IsReadable.trans (h₁ : IsReadable c a d) (h₂ : IsReadable c d b) :
    IsReadable c a b := by
  obtain ⟨P, hP, hb, hd⟩ := h₂
  obtain ⟨Q, hQ, hd', ha⟩ := h₁
  exact ⟨_, hP.append hQ (hd.trans hd'.symm), head?_getLast?_append hb hd hd' ha⟩

/-- **Walks of adjacent intervals compose.** -/
theorem readBetween_append (hc : ∀ t, c t ≤ k + 1) (h₁ : IsReadable c a d)
    (h₂ : IsReadable c d b) :
    readBetween k c a b = readBetween k c d b ++ readBetween k c a d := by
  obtain ⟨P, hP, hb, hd⟩ := h₂
  obtain ⟨Q, hQ, hd', ha⟩ := h₁
  obtain ⟨e₁, e₂⟩ := head?_getLast?_append hb hd hd' ha
  rw [readBetween_eq hc (hP.append hQ (hd.trans hd'.symm)) e₁ e₂, readBetween_eq hc hP hb hd,
    readBetween_eq hc hQ hd' ha, expand_append_tail hP.ne_nil (hd.trans hd'.symm)]

/-- A fine list is one for any slab which agrees on its span, with the same slabs. -/
theorem IsFineList.congr {c' : ℝ → ℕ} : ∀ {x : ℝ} {P : List ℝ}, IsFineList c (x :: P) →
    EqOn c c' (Icc ((x :: P).getLast (List.cons_ne_nil _ _)) x) →
    IsFineList c' (x :: P) ∧ (x :: P).map c' = (x :: P).map c
  | x, [], _, he => ⟨trivial, by simp [he (x := x) (by simp)]⟩
  | x, y :: P, h, he => by
    rw [List.getLast_cons_cons] at he
    have hle := h.2.2.getLast_le
    obtain ⟨h', e'⟩ := IsFineList.congr h.2.2 (he.mono (Icc_subset_Icc le_rfl h.1))
    have hxy : EqOn c c' (Icc y x) := he.mono (Icc_subset_Icc hle le_rfl)
    refine ⟨⟨h.1, h.2.1.imp (fun hm ↦ hm.congr hxy) (fun hm ↦ hm.congr hxy), h'⟩, ?_⟩
    rw [List.map_cons, e', ← he (right_mem_Icc.2 (hle.trans h.1))]
    rfl

/-- The walk depends only on the slabs on the interval. -/
theorem readBetween_congr {c' : ℝ → ℕ} (hc : ∀ t, c t ≤ k + 1) (hc' : ∀ t, c' t ≤ k + 1)
    (he : EqOn c c' (Icc a b)) (h : IsReadable c a b) :
    readBetween k c a b = readBetween k c' a b := by
  obtain ⟨_ | ⟨x, P⟩, hP, hb, ha⟩ := h
  · exact hP.elim
  obtain rfl : x = b := by simpa using hb
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some_inj] at ha
  obtain ⟨hP', e⟩ := hP.congr (c' := c') (by rwa [ha])
  have ha' : (x :: P).getLast? = some a := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), ha]
  rw [readBetween_eq hc hP rfl ha', readBetween_eq hc' hP' rfl ha', e]

/-- A monotone change of slabs keeps fine lists fine. -/
theorem IsFineList.comp {f : ℕ → ℕ} (hf : Monotone f) : ∀ {P : List ℝ}, IsFineList c P →
    IsFineList (f ∘ c) P
  | [], h => h
  | [_], _ => trivial
  | _ :: _ :: _, h =>
    ⟨h.1, h.2.1.imp hf.comp_monotoneOn hf.comp_antitoneOn, IsFineList.comp hf h.2.2⟩

/-- **The walk over new levels is the image of the walk.** -/
theorem pullSeq_readBetween (hc : ∀ t, c t ≤ k + 1) (θ : Fin (k' + 1) →o Fin (k + 1))
    (h : IsReadable c a b) :
    pullSeq θ (readBetween k c a b) = readBetween k' (slabMap θ ∘ c) a b := by
  obtain ⟨P, hP, hb, ha⟩ := h
  rw [readBetween_eq hc hP hb ha,
    readBetween_eq (k := k') (c := slabMap θ ∘ c) (fun t ↦ slabMap_le θ _)
      (hP.comp (slabMap_mono θ)) hb ha,
    pullSeq_expand θ (fun s hs ↦ by obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs; exact hc t),
    List.map_map]

end CobordismProgram.Walls.Planar

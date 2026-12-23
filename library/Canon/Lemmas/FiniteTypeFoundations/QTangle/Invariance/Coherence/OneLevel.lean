import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Blocks
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows

/-!
# Diagrams of one level

A diagram of one level or none has arcs only, each with at most two points. When every pair of
points of an arc lies in one column, the gluing along the diagram first sets the strands of a
column one above the other and then glues the columns.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.closed_eq_false_of_length_le_one`.
* `FiniteTypeFoundations.QTangleDecomposition.next?_turn`: the two ends of a turning strand.
* `FiniteTypeFoundations.QTangleDecomposition.glue_straighten`: gluing by columns.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord StrandChord.CompletedChordAlgebra

namespace QTangleDecomposition

variable {X : Type} {D : QTangleDecomposition X}

/-- A successor in one level lies where its strand leaves. -/
theorem isUp_next (h1 : D.levels.length ≤ 1) {a b : D.Strand}
    (e : QTangle.next? D.top D.levels a.1 = some b.1) :
    (D.isUp a.1 = decide (a.1.1 = 1) ∧ D.isUp b.1 = decide (b.1.1 = 0)) ∧
      QTangle.next? D.top D.levels b.1 = none := by
  obtain ⟨j, hj, x, hx, hin, ha, hb⟩ := QTangle.exists_end_of_next? D.joins a.2 e
  obtain rfl : j = 0 := by omega
  obtain ⟨-, hout⟩ := QTangle.out_of_in D.joins hj hx
  rw [hin, hb] at hout
  rw [← hb] at hout
  obtain ⟨d, i⟩ := x
  have hu : QTangle.isUp D.top D.levels b.1 = decide (b.1.1 = 0) := by
    rw [← hb, hout]
    simp only [QTangle.exitPoint]
    rcases Bool.eq_false_or_eq_true (Diagram.simpleThrough D.levels[0].shape.row (d, i)).1 with
      hy | hy <;> cases d <;> simp [hy]
  refine ⟨⟨?_, hu⟩, ?_⟩
  · unfold QTangleDecomposition.isUp
    rw [← ha, hin]
    cases d <;> simp [QTangle.exitPoint]
  · have hle := (mem_points_iff.mp b.2).1
    unfold QTangle.next?
    rcases Bool.eq_false_or_eq_true (QTangle.isUp D.top D.levels b.1) with hb' | hb' <;>
      rw [hu] at hb' <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hb' <;>
      simp [hu, hb']
    omega

/-- A diagram of at most one level has no circle. -/
theorem closed_eq_false_of_length_le_one (h1 : D.levels.length ≤ 1) (x : X) :
    D.closed x = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have hnext : ∀ a ∈ D.walk x, ∃ b ∈ D.walk x, QTangle.next? D.top D.levels a = some b := by
    intro a ha
    have := List.mem_map_of_mem (f := QTangle.next? D.top D.levels) ha
    rw [D.walk_circle x hc, List.mem_map] at this
    obtain ⟨b, hb, e⟩ := this
    exact ⟨b, List.mem_rotate.mp hb, e.symm⟩
  obtain ⟨b, hb, e⟩ := hnext _ (D.walk_head_mem x)
  obtain ⟨c, -, e'⟩ := hnext b hb
  rw [(isUp_next h1 (a := ⟨_, (D.walk_nodup x).2 _ (D.walk_head_mem x)⟩)
    (b := ⟨b, (D.walk_nodup x).2 _ hb⟩) e).2] at e'
  cases e'

/-- The two points of a step are the two pieces of their arc. -/
theorem piece_of_next (h1 : D.levels.length ≤ 1) {a b : D.Strand}
    (e : QTangle.next? D.top D.levels a.1 = some b.1) :
    D.componentOf b = D.componentOf a ∧ (D.piece a).2 = 0 ∧ (D.piece b).2 = 1 ∧
      ∀ c, D.componentOf c = D.componentOf a → c = a ∨ c = b := by
  have h₀ := fun x => closed_eq_false_of_length_le_one (D := D) h1 x
  have hp := D.piece_next h₀ e
  have hc := D.componentOf_next e
  have ho := D.isOrbit_walk (D.componentOf a)
  rw [h₀] at ho
  have ha : a.1 ∈ D.walk (D.componentOf a) := (D.componentOf_eq_iff a _).mp rfl
  have h0 : (D.piece a).2 = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hlt := List.idxOf_lt_length_of_mem ha
    simp only [piece] at hk
    have hstep := ho.map_getElem k (by omega)
    have e' : (D.walk (D.componentOf a))[k + 1]'(by omega) = a.1 := by
      simp only [← Nat.succ_eq_add_one, ← hk]
      exact List.getElem_idxOf hlt
    rw [e'] at hstep
    have := (isUp_next h1 (a := ⟨_, (D.walk_nodup _).2 _ (List.getElem_mem
      (show k < (D.walk (D.componentOf a)).length by omega))⟩) (b := a) hstep).2
    rw [e] at this
    cases this
  have h1b : (D.piece b).2 = 1 := by rw [hp, h0]
  refine ⟨hc, h0, h1b, fun c hcc => ?_⟩
  have hlen : (D.walk (D.componentOf a)).length ≤ 2 := by
    by_contra hge
    have hstep := ho.map_getElem 1 (by omega)
    have e' : (D.walk (D.componentOf a))[1]'(by omega) = b.1 := by
      have hb : b.1 ∈ D.walk (D.componentOf a) := (D.componentOf_eq_iff b _).mp hc
      simp only [piece, hc] at h1b
      simp only [← h1b, List.getElem_idxOf]
    rw [e', (isUp_next h1 e).2] at hstep
    cases hstep
  have hcm := List.idxOf_lt_length_of_mem ((D.componentOf_eq_iff c _).mp hcc)
  rcases (show (D.piece c).2 = 0 ∨ (D.piece c).2 = 1 by simp only [piece, hcc]; omega) with h | h
  · exact Or.inl (piece_injective D (Prod.ext hcc (h.trans h0.symm)))
  · exact Or.inr (piece_injective D (Prod.ext (hcc.trans hc.symm) (h.trans h1b.symm)))

/-- A strand through the row goes from one cut to the other in its direction. -/
theorem next?_thru {l : Level} (hl : D.levels = [l]) {a b : D.Strand} (ha : a.1.1 = 0)
    (hb : b.1.1 = 1) (hne : ¬ l.shape.IsCupEnd a.1.2) (h : l.shape.thru a.1.2 = b.1.2) :
    if D.isUp a.1 then QTangle.next? D.top D.levels b.1 = some a.1
    else QTangle.next? D.top D.levels a.1 = some b.1 := by
  have hj : 0 < D.levels.length := by simp [hl]
  have hrow : D.levels[0].shape = l.shape := by simp [hl]
  have hw : a.1.2 < D.levels[0].shape.width := by
    have := (mem_points_iff.mp a.2).2
    rwa [ha, D.width_eq_length_dirs ⟨0, hj⟩] at this
  have hx : a.1.2 < Diagram.simpleEnds D.levels[0].shape.row true :=
    Level.Shape.simpleEnds_row.1 ▸ hw
  have hst : Diagram.simpleThrough D.levels[0].shape.row (true, a.1.2) = (false, b.1.2) := by
    rw [hrow, (Level.Shape.simpleThrough_row (hrow ▸ hw) hne).1, h]
  have ea : QTangle.exitPoint 0 (true, a.1.2) = a.1 :=
    Prod.ext (by simp [QTangle.exitPoint, ha]) rfl
  have eb : QTangle.exitPoint 0 (false, b.1.2) = b.1 :=
    Prod.ext (by simp [QTangle.exitPoint, hb]) rfl
  obtain ⟨hy, hout⟩ := QTangle.out_of_in D.joins hj (x := (true, a.1.2)) hx
  rw [hst] at hout hy
  rw [ea, eb] at hout
  unfold QTangleDecomposition.isUp
  rcases Bool.eq_false_or_eq_true (QTangle.isUp D.top D.levels a.1) with hu | hu
  · rw [hu, if_pos rfl, ← eb, (QTangle.exitPoint_step D.joins hj hy).2.2.1
      (by rw [eb, hout, hu]; rfl), ← hst, Diagram.simpleThrough_simpleThrough_of_lt hx, ea]
  · rw [hu, if_neg Bool.false_ne_true, ← ea,
      (QTangle.exitPoint_step D.joins hj hx).2.2.1 (by rw [ea, hu]; rfl), hst, eb]

/-- The two ends of a strand that turns back. -/
theorem next?_turn {l : Level} (hl : D.levels = [l]) {side : Bool} {a b : D.Strand}
    (ha : a.1.1 = if side then 0 else 1) (hb : b.1.1 = if side then 0 else 1)
    (hlt : a.1.2 < Diagram.simpleEnds l.shape.row side)
    (hst : Diagram.simpleThrough l.shape.row (side, a.1.2) = (side, b.1.2)) :
    D.isUp b.1 = !D.isUp a.1 ∧
      (D.isUp a.1 = !side → QTangle.next? D.top D.levels a.1 = some b.1) := by
  have hj : 0 < D.levels.length := by simp [hl]
  have hrow : D.levels[0].shape = l.shape := by simp [hl]
  have ea : QTangle.exitPoint 0 (side, a.1.2) = a.1 :=
    Prod.ext (by cases side <;> simp_all [QTangle.exitPoint]) rfl
  have eb : QTangle.exitPoint 0 (side, b.1.2) = b.1 :=
    Prod.ext (by cases side <;> simp_all [QTangle.exitPoint]) rfl
  rw [← hrow] at hlt hst
  obtain ⟨-, hout⟩ := QTangle.out_of_in D.joins hj (x := (side, a.1.2)) hlt
  rw [hst, ea, eb] at hout
  unfold QTangleDecomposition.isUp
  refine ⟨by rw [hout]; cases side <;> simp, fun hu => ?_⟩
  rw [← ea, (QTangle.exitPoint_step D.joins hj hlt).2.2.1 (by rw [ea]; exact hu), hst, eb]

section Straighten

variable {N : ℕ} {R : Type*} [CommRing R] [DecidableEq X]
  {col : D.Strand → Fin N} {rep : Fin N → D.Strand}

/-- The strands of a column one above the other, the upper cut first. -/
def stacked (col : D.Strand → Fin N) (a : D.Strand) : Fin N × ℕ := (col a, 1 - a.1.1)

omit [CommRing R] [DecidableEq X] in
theorem stacked_injective (h1 : D.levels.length = 1)
    (hcut : ∀ a b : D.Strand, a.1.1 = b.1.1 → col a = col b → a = b) :
    Function.Injective (stacked col) := fun a b e => by
  simp only [stacked, Prod.mk.injEq] at e
  have := (mem_points_iff.mp a.2).1
  have := (mem_points_iff.mp b.2).1
  exact hcut a b (by omega) e.1

/-- **Gluing along a diagram of one level column by column.** -/
theorem glue_straighten (h1 : D.levels.length = 1) (hrep : ∀ c, col (rep c) = c)
    (hcut : ∀ a b : D.Strand, a.1.1 = b.1.1 → col a = col b → a = b)
    (hpair : ∀ a b : D.Strand, a.1.1 = 0 → b.1.1 = 1 → col a = col b →
      if D.isUp a.1 then QTangle.next? D.top D.levels b.1 = some a.1
      else QTangle.next? D.top D.levels a.1 = some b.1)
    (u : CompletedChordAlgebra R D.Strand) :
    glue R D.piece (fun s => !D.isUp s.1) u =
      glue R (fun c => D.piece (rep c)) (fun c => !D.isUp (rep c).1)
        (glue R (stacked col) (fun _ => false) u) := by
  have hle : D.levels.length ≤ 1 := h1.le
  have hcuts : ∀ a : D.Strand, a.1.1 = 0 ∨ a.1.1 = 1 := fun a => by
    have := (mem_points_iff.mp a.2).1
    omega
  have key : ∀ a b : D.Strand, a.1.1 = 0 → b.1.1 = 1 → col a = col b →
      (D.componentOf a = D.componentOf b ∧ D.isUp a.1 = D.isUp b.1) ∧
        (∀ c, D.componentOf c = D.componentOf a → c = a ∨ c = b) ∧
        ((D.piece a).2 < (D.piece b).2 ↔ D.isUp a.1 = false) := by
    intro a b ha hb hab
    have := hpair a b ha hb hab
    rcases Bool.eq_false_or_eq_true (D.isUp a.1) with hu | hu <;>
      simp only [hu, if_true, Bool.false_eq_true, if_false] at this
    · obtain ⟨e1, e2, e3, e4⟩ := piece_of_next hle this
      obtain ⟨⟨u1, -⟩, -⟩ := isUp_next hle this
      refine ⟨⟨e1, by rw [hu, u1]; simp [hb]⟩, fun c hc => (e4 c (hc.trans e1)).symm, ?_⟩
      rw [e2, e3, hu]
      simp
    · obtain ⟨e1, e2, e3, e4⟩ := piece_of_next hle this
      obtain ⟨⟨-, u2⟩, -⟩ := isUp_next hle this
      refine ⟨⟨e1.symm, by rw [hu, u2]; simp [hb]⟩, e4, ?_⟩
      rw [e2, e3, hu]
      simp
  have hlink : ∀ a b : D.Strand, col a = col b → a ≠ b →
      (D.componentOf a = D.componentOf b ∧ D.isUp a.1 = D.isUp b.1) ∧
        ∀ c, D.componentOf c = D.componentOf a → c = a ∨ c = b := by
    intro a b hab hne
    rcases hcuts a with ha | ha <;> rcases hcuts b with hb | hb
    · exact absurd (hcut a b (ha.trans hb.symm) hab) hne
    · exact ⟨(key a b ha hb hab).1, (key a b ha hb hab).2.1⟩
    · obtain ⟨⟨k1, k2⟩, k3, -⟩ := key b a hb ha hab.symm
      exact ⟨⟨k1.symm, k2.symm⟩, fun c hc => (k3 c (hc.trans k1.symm)).symm⟩
    · exact absurd (hcut a b (ha.trans hb.symm) hab) hne
  have hrepc : ∀ a, D.componentOf a = D.componentOf (rep (col a)) ∧
      D.isUp a.1 = D.isUp (rep (col a)).1 := fun a => by
    by_cases e : a = rep (col a)
    · rw [← e]
      exact ⟨rfl, rfl⟩
    · exact (hlink a _ (hrep _).symm e).1
  refine (glue_glue R (p' := fun c => D.piece (rep c)) (stacked_injective h1 hcut)
    (fun c c' e => by rw [← hrep c, piece_injective D e, hrep]) (fun _ => false)
    (fun c => !D.isUp (rep c).1) (piece_injective D) (fun a => (hrepc a).1) ?_
    (fun a => by simp only [Bool.false_xor, stacked]; rw [(hrepc a).2]) u).symm
  intro a b hab hlt
  by_cases hcol : col a = col b
  · refine Or.inr ⟨hcol, ?_⟩
    simp only [stacked, ← (hrepc a).2]
    rcases hcuts a with ha | ha <;> rcases hcuts b with hb | hb
    · exact absurd (hcut a b (ha.trans hb.symm) hcol) fun e => by simp [e] at hlt
    · simp [(key a b ha hb hcol).2.2.mp hlt, ha, hb]
    · obtain ⟨⟨-, hu⟩, -, hiff⟩ := key b a hb ha hcol.symm
      rcases Bool.eq_false_or_eq_true (D.isUp b.1) with hbu | hbu
      · simp [← hu, hbu, ha, hb]
      · exact absurd (hiff.mpr hbu) hlt.asymm
    · exact absurd (hcut a b (ha.trans hb.symm) hcol) fun e => by simp [e] at hlt
  · have hra : rep (col a) = a := by
      by_contra hne
      rcases (hlink a (rep (col a)) (hrep _).symm (Ne.symm hne)).2 b hab.symm with e | e
      · simp [e] at hlt
      · exact hcol (by rw [e, hrep])
    have hrb : rep (col b) = b := by
      by_contra hne
      rcases (hlink b (rep (col b)) (hrep _).symm (Ne.symm hne)).2 a hab with e | e
      · simp [e] at hlt
      · exact hcol (by rw [e, hrep])
    exact Or.inl (by simpa [stacked, hra, hrb] using hlt)

omit [DecidableEq X] in
/-- The places of a cut carried to their columns. -/
theorem glue_stacked_pull_cut (h1 : D.levels.length = 1)
    (hcut : ∀ a b : D.Strand, a.1.1 = b.1.1 → col a = col b → a = b) (k : ℕ)
    {g : Fin N → Option (Fin N)}
    (hg : ∀ c i, g c = some i ↔ ∃ a : D.Strand, a.1 = (k, (i : ℕ)) ∧ col a = c)
    (hk : k ≤ 1) (v : CompletedChordAlgebra R (Fin N)) :
    glue R (stacked col) (fun _ => false) (pull R (cutStrands D N k) v) = pull R g v := by
  classical
  set w := ((QTangle.dirs D.top D.levels).getD k []).length with hw
  let e : Fin w → D.Strand := fun i => ⟨(k, i), mem_points_iff.mpr ⟨by omega, i.isLt⟩⟩
  let f : D.Strand → Option (Fin w) := fun s =>
    if hs : s.1.1 = k ∧ s.1.2 < w then some ⟨s.1.2, hs.2⟩ else none
  let g' : Fin N → Option (Fin w) := fun c =>
    if hc : ∃ i, col (e i) = c then some hc.choose else none
  let inc : Fin w → Option (Fin N) := fun i => if hi : i.1 < N then some ⟨i, hi⟩ else none
  have hcol : Function.Injective fun i => col (e i) := fun i i' hi => by
    have := congrArg (fun s : D.Strand => s.1.2) (hcut (e i) (e i') rfl hi)
    exact Fin.ext this
  have hf : ∀ s i, f s = some i ↔ e i = s := by
    intro s i
    simp only [f]
    split_ifs with hs
    · simp only [Option.some.injEq, Fin.ext_iff, Subtype.ext_iff, Prod.ext_iff, e]
      omega
    · simp only [false_iff, Subtype.ext_iff, Prod.ext_iff, e]
      rintro ⟨e1, e2⟩
      exact hs ⟨e1.symm, e2 ▸ i.isLt⟩
  have hg' : ∀ c i, g' c = some i ↔ col (e i) = c := by
    intro c i
    simp only [g']
    split_ifs with hc
    · rw [Option.some.injEq]
      exact ⟨fun h => h ▸ hc.choose_spec, fun h => hcol (hc.choose_spec.trans h.symm)⟩
    · simp only [false_iff]
      exact fun h => hc ⟨i, h⟩
  have hs : cutStrands D N k = fun s => (f s).bind inc := funext fun s => by
    simp only [cutStrands, f]
    by_cases hs : s.1.1 = k ∧ s.1.2 < w
    · rw [dif_pos hs, Option.bind_some]
      simp only [inc, hs.1, true_and]
    · rw [dif_neg hs, Option.bind_none, dif_neg]
      exact fun h => hs ⟨h.1, by rw [hw, ← h.1]; exact (mem_points_iff.mp s.2).2⟩
  have hgg : g = fun c => (g' c).bind inc := funext fun c => by
    refine Option.ext fun i => ?_
    rw [hg, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hiw : (i : ℕ) < w := by
        have := (mem_points_iff.mp a.2).2
        rwa [ha] at this
      refine ⟨⟨i, hiw⟩, (hg' _ _).mpr (congrArg col (Subtype.ext ha.symm)), ?_⟩
      exact dif_pos i.isLt
    · rintro ⟨j, hj, hji⟩
      simp only [inc] at hji
      split_ifs at hji
      obtain rfl := Option.some.inj hji
      exact ⟨e j, rfl, (hg' c j).mp hj⟩
  rw [hs, hgg, ← pull_pull, ← pull_pull,
    glue_pull_of_injective hf (stacked_injective h1 hcut)]
  conv_rhs => rw [← glue_self R (fun _ => 1 - k) (pull R inc v)]
  exact (pull_glue_of_injective hg' (fun a b hab => (Prod.mk.inj hab).1) _ _).symm

omit [DecidableEq X] in
/-- The two cuts carried to their columns, the upper above. -/
theorem glue_stacked_mul (h1 : D.levels.length = 1)
    (hcut : ∀ a b : D.Strand, a.1.1 = b.1.1 → col a = col b → a = b)
    {g g' : Fin N → Option (Fin N)}
    (hg : ∀ c i, g c = some i ↔ ∃ a : D.Strand, a.1 = (0, (i : ℕ)) ∧ col a = c)
    (hg' : ∀ c i, g' c = some i ↔ ∃ a : D.Strand, a.1 = (1, (i : ℕ)) ∧ col a = c)
    (u v : CompletedChordAlgebra R (Fin N)) :
    glue R (stacked col) (fun _ => false)
        (pull R (cutStrands D N 0) u * pull R (cutStrands D N 1) v) =
      pull R g u * pull R g' v := by
  rw [glue_mul_of_supportedOn (stacked_injective h1 hcut) ?_
    (supportedOn_pull _ _) (supportedOn_pull _ _),
    glue_stacked_pull_cut h1 hcut 0 hg (by omega), glue_stacked_pull_cut h1 hcut 1 hg' le_rfl]
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq, cutStrands] at ha hb
  split_ifs at ha with ha'
  · split_ifs at hb with hb'
    · refine Or.inl ?_
      simp only [stacked, ha'.1, hb'.1]
      omega
    · exact absurd rfl hb
  · exact absurd rfl ha

end Straighten

end QTangleDecomposition

end FiniteTypeFoundations

end

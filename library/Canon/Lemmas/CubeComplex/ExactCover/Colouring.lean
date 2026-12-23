/-
Walks in a convex set driven by colours of hyperplanes.
-/
import Canon.Lemmas.CubeComplex.Filling.Convex

/-!
# Colour walks

Let `C` be a convex set of vertices and give some hyperplanes colours. A hyperplane with a colour
moves a vertex of `C` across its edge inside `C` of that colour, if it has one, and fixes it
otherwise; it fixes every other vertex. Reading a path moves every vertex in turn. When no two
edges of `C` at one vertex have one colour and colours of crossing hyperplanes never osculate in
`C`, the result depends only on the two ends of the path, so colours preserved by a group give an
action of the group on `C`. This is the walker and imitator completion, without a retraction.

## Main definitions

* `CubeComplex.HalfspaceSystem.colourMove`, `colourWalk`.
* `CubeComplex.HalfspaceSystem.IsColouring`: the two conditions.

## Main results

* `IsColouring.walk_eq_of_isPath`: independence of the path.
* `IsColouring.walk_eq_end`: a path inside `C` of coloured hyperplanes moves its start to its end.
* `colourShift`, `colourWalk_congr`, `colourShift_smul`: the walk between two vertices, renaming
  and translation.
-/

open scoped Classical

namespace CubeComplex.HalfspaceSystem

variable {V P κ : Type*} (X : HalfspaceSystem V P) (C : Set V) (col : P → Option κ)

/-- A coloured hyperplane moves a vertex of `C` across its edge inside `C` of the same colour. -/
noncomputable def colourMove (p : P) (v : V) : V :=
  if h : ∃ w, v ∈ C ∧ w ∈ C ∧ col p ≠ none ∧ ∃ q, X.Step v q w ∧ col q = col p then h.choose
  else v

/-- The hyperplanes of a path move a vertex in turn. -/
noncomputable def colourWalk (l : List P) (v : V) : V :=
  l.foldl (fun v p => X.colourMove C col p v) v

/-- Colours for which the moves are involutions and those of crossing hyperplanes commute. -/
structure IsColouring : Prop where
  /-- Two edges of `C` at one vertex have different colours. -/
  unique : ∀ v ∈ C, ∀ w ∈ C, ∀ w' ∈ C, ∀ q q', X.Step v q w → X.Step v q' w' →
    col q ≠ none → col q = col q' → q = q'
  /-- Colours of crossing hyperplanes do not osculate in `C`. -/
  crosses : ∀ v ∈ C, ∀ w ∈ C, ∀ w' ∈ C, ∀ q q' p p', X.Step v q w → X.Step v q' w' →
    col q ≠ none → col q' ≠ none → col q ≠ col q' → X.Crosses p p' → col q = col p →
    col q' = col p' → X.Crosses q q'

variable {X C col}

@[simp]
theorem colourWalk_nil (v : V) : X.colourWalk C col [] v = v := rfl

@[simp]
theorem colourWalk_cons (p : P) (l : List P) (v : V) :
    X.colourWalk C col (p :: l) v = X.colourWalk C col l (X.colourMove C col p v) := rfl

theorem colourWalk_append (l l' : List P) (v : V) :
    X.colourWalk C col (l ++ l') v = X.colourWalk C col l' (X.colourWalk C col l v) :=
  List.foldl_append

/-- Without an edge of the colour a vertex stays. -/
theorem colourMove_of_not {p : P} {v : V}
    (h : ∀ w ∈ C, ∀ q, v ∈ C → col p ≠ none → X.Step v q w → col q ≠ col p) :
    X.colourMove C col p v = v := by
  rw [colourMove, dif_neg]
  rintro ⟨w, hv, hw, hp, q, hq, hqp⟩
  exact h w hw q hv hp hq hqp

/-- The moves keep `C`. -/
theorem colourMove_mem {p : P} {v : V} (hv : v ∈ C) : X.colourMove C col p v ∈ C := by
  unfold colourMove
  split_ifs with h
  exacts [h.choose_spec.2.1, hv]

theorem colourWalk_mem {l : List P} {v : V} (hv : v ∈ C) : X.colourWalk C col l v ∈ C := by
  induction l generalizing v with
  | nil => exact hv
  | cons p l ih => exact ih (colourMove_mem hv)

/-- The moves fix what is outside `C`. -/
theorem colourMove_of_notMem {p : P} {v : V} (hv : v ∉ C) : X.colourMove C col p v = v :=
  colourMove_of_not fun _ _ _ h => absurd h hv

/-- A move stays or crosses an edge of `C` of the colour. -/
theorem colourMove_cases (p : P) (v : V) : X.colourMove C col p v = v ∨
    ∃ q, v ∈ C ∧ X.colourMove C col p v ∈ C ∧ col p ≠ none ∧
      X.Step v q (X.colourMove C col p v) ∧ col q = col p := by
  by_cases h : ∃ w, v ∈ C ∧ w ∈ C ∧ col p ≠ none ∧ ∃ q, X.Step v q w ∧ col q = col p
  · refine Or.inr ?_
    rw [colourMove, dif_pos h]
    obtain ⟨hv, hw, hp, q, hq, hqp⟩ := h.choose_spec
    exact ⟨q, hv, hw, hp, hq, hqp⟩
  · exact Or.inl (by rw [colourMove, dif_neg h])

namespace IsColouring

variable (hcol : X.IsColouring C col)
include hcol

/-- An edge of `C` of the colour is the move. -/
theorem move_eq {p q : P} {v w : V} (hv : v ∈ C) (hw : w ∈ C) (hp : col p ≠ none)
    (hq : X.Step v q w) (hqp : col q = col p) : X.colourMove C col p v = w := by
  have h : ∃ w, v ∈ C ∧ w ∈ C ∧ col p ≠ none ∧ ∃ q, X.Step v q w ∧ col q = col p :=
    ⟨w, hv, hw, hp, q, hq, hqp⟩
  rw [colourMove, dif_pos h]
  obtain ⟨-, hw', -, q', hq', hq'p⟩ := h.choose_spec
  obtain rfl := hcol.unique v hv _ hw' w hw q' q hq' hq (hq'p ▸ hp) (hq'p.trans hqp.symm)
  exact hq'.right_unique hq

/-- Moves are involutions. -/
theorem move_move (p : P) (v : V) :
    X.colourMove C col p (X.colourMove C col p v) = v := by
  rcases colourMove_cases (X := X) (C := C) (col := col) p v with h | ⟨q, hv, hw, hp, hq, hqp⟩
  · rw [h, h]
  · exact hcol.move_eq hw hv hp hq.symm hqp

/-- Moves of crossing hyperplanes commute. -/
theorem move_comm (hC : X.IsConvex C) {p p' : P} (hpp : X.Crosses p p') (v : V) :
    X.colourMove C col p' (X.colourMove C col p v) =
      X.colourMove C col p (X.colourMove C col p' v) := by
  by_cases hv : v ∈ C
  swap
  · simp [colourMove_of_notMem hv]
  by_cases he : col p = col p'
  · unfold colourMove
    simp only [he]
  -- two edges of the two colours at one vertex span a square of `C`
  have square : ∀ {a w w' : V} {r r' q q' : P}, a ∈ C → w ∈ C → w' ∈ C → col r ≠ none →
      col r' ≠ none → col r ≠ col r' → X.Crosses r r' → X.Step a q w → col q = col r →
      X.Step a q' w' → col q' = col r' → ∃ x ∈ C, X.Step w q' x ∧ X.Step w' q x := by
    intro a w w' r r' q q' ha hw hw' hr hr' hne hcr hq hqr hq' hqr'
    have hqq : X.Crosses q q' := hcol.crosses a ha w hw w' hw' q q' r r' hq hq' (hqr ▸ hr)
      (hqr' ▸ hr') (by rwa [hqr, hqr']) hcr hqr hqr'
    obtain ⟨x, hx, hx'⟩ := exists_step_square hq.symm hq' hqq
    refine ⟨x, ?_, hx, hx'.symm⟩
    refine hC w hw w' hw' x fun s hs => ?_
    by_cases hsq : s = q'
    · subst hsq
      exact absurd ((hq.side_eq hqq.symm.ne).trans hs) hq'.side_ne
    · exact (hx.side_eq hsq).symm
  -- an edge of one colour whose far end has one of the other comes with one at the near end
  have follow : ∀ {a : V} {r r' : P}, a ∈ C → col r ≠ col r' → X.Crosses r r' →
      X.colourMove C col r a = a →
      X.colourMove C col r (X.colourMove C col r' a) = X.colourMove C col r' a := by
    intro a r r' ha hne hcr hfix
    rcases colourMove_cases (X := X) (C := C) (col := col) r' a with
      h | ⟨q', -, hb, hr', hq', hqr'⟩
    · rw [h, hfix]
    set b := X.colourMove C col r' a
    refine colourMove_of_not fun c hc q _ hr hq hqr => ?_
    obtain ⟨x, hx, -, hax⟩ := square hb hc ha hr hr' hne hcr hq hqr hq'.symm hqr'
    exact hax.ne (hfix.symm.trans (hcol.move_eq ha hx hr hax hqr))
  rcases colourMove_cases (X := X) (C := C) (col := col) p v with
    h | ⟨q, -, hw, hp, hq, hqp⟩
  · rw [h, follow hv he hpp h]
  rcases colourMove_cases (X := X) (C := C) (col := col) p' v with
    h' | ⟨q', -, hw', hp', hq', hqp'⟩
  · rw [h', follow hv (Ne.symm he) hpp.symm h']
  obtain ⟨x, hx, hwx, hw'x⟩ := square hv hw hw' hp hp' he hpp hq hqp hq' hqp'
  rw [hcol.move_eq hw hx hp' hwx hqp', hcol.move_eq hw' hx hp hw'x hqp]

/-- Two paths without repetitions with the same ends move every vertex alike. -/
theorem walk_eq_of_nodup (hC : X.IsConvex C) {a b : V} {l l' : List P} (hl : X.IsPath a l b)
    (hnd : l.Nodup) (hl' : X.IsPath a l' b) (hnd' : l'.Nodup) :
    X.colourWalk C col l = X.colourWalk C col l' := by
  induction hn : l.length using Nat.strong_induction_on generalizing a l l' with
  | _ n ih =>
    have hlen : l'.length = n := by rw [← hl'.dist_eq hnd', hl.dist_eq hnd, hn]
    cases hl with
    | nil =>
      obtain rfl : l' = [] := List.length_eq_zero_iff.1 (hlen.trans hn.symm)
      rfl
    | @cons _ v _ p r hs hr =>
      cases hl' with
      | nil => simp at hlen; simp [← hlen] at hn
      | @cons _ v' _ p' r' hs' hr' =>
        simp only [List.length_cons] at hn hlen
        by_cases hpp : p = p'
        · subst hpp
          obtain rfl := hs.right_unique hs'
          funext x
          simp only [colourWalk_cons]
          rw [ih r.length (by omega) hr (List.nodup_cons.1 hnd).2 hr'
            (List.nodup_cons.1 hnd').2 rfl]
        have h1 := (IsPath.cons hs hr).side_ne_of_mem hnd List.mem_cons_self
        have h2 := (IsPath.cons hs' hr').side_ne_of_mem hnd' List.mem_cons_self
        have hcr : X.Crosses p p' := crosses_of_quadrants (a := a) (b := v) (c := v') (d := b)
          hs.side_ne (hs.side_eq (Ne.symm hpp)) (hs'.side_eq hpp) hs'.side_ne
          (hr.side_eq_of_notMem (List.nodup_cons.1 hnd).1)
          (by rw [← hs.side_eq (Ne.symm hpp)]; exact h2)
        obtain ⟨z, hvz, hzv'⟩ := exists_step_square hs.symm hs' hcr
        obtain ⟨g, hg, hgnd⟩ := exists_geodesic (X := X) z b
        have hsepz : ∀ s, X.side s z ≠ X.side s b → s ≠ p ∧ s ≠ p' := by
          intro s hs0
          constructor
          · rintro rfl
            refine hs0 ?_
            rw [← hvz.side_eq hpp]
            exact hr.side_eq_of_notMem (List.nodup_cons.1 hnd).1
          · rintro rfl
            refine hs0 ?_
            rw [hzv'.side_eq (Ne.symm hpp)]
            exact hr'.side_eq_of_notMem (List.nodup_cons.1 hnd').1
        have hnd1 : (p' :: g).Nodup := List.nodup_cons.2
          ⟨fun h => (hsepz p' (hg.side_ne_of_mem hgnd h)).2 rfl, hgnd⟩
        have hnd2 : (p :: g).Nodup := List.nodup_cons.2
          ⟨fun h => (hsepz p (hg.side_ne_of_mem hgnd h)).1 rfl, hgnd⟩
        have e1 := ih r.length (by omega) hr (List.nodup_cons.1 hnd).2 (IsPath.cons hvz hg)
          hnd1 rfl
        have e2 := ih r'.length (by omega) hr' (List.nodup_cons.1 hnd').2
          (IsPath.cons hzv'.symm hg) hnd2 rfl
        funext x
        simp only [colourWalk_cons, e1, e2, hcol.move_comm hC hcr]

/-- **Independence of the path.** -/
theorem walk_eq_of_isPath (hC : X.IsConvex C) {a b : V} {l l' : List P} (hl : X.IsPath a l b)
    (hl' : X.IsPath a l' b) : X.colourWalk C col l = X.colourWalk C col l' := by
  suffices key : ∀ {a b : V} {l m : List P}, X.IsPath a l b → X.IsPath a m b → m.Nodup →
      X.colourWalk C col l = X.colourWalk C col m by
    obtain ⟨m, hm, hnd⟩ := exists_geodesic (X := X) a b
    rw [key hl hm hnd, key hl' hm hnd]
  intro a b l m hl hm hnd
  induction hl generalizing m with
  | nil v =>
    obtain rfl : m = [] := List.eq_nil_iff_forall_not_mem.2 fun r hr =>
      hm.side_ne_of_mem hnd hr rfl
    rfl
  | @cons u v w p l hs _ ih =>
    obtain ⟨g, hg, hgnd⟩ := exists_geodesic (X := X) v w
    funext x
    rw [colourWalk_cons, ih hg hgnd]
    by_cases hp : p ∈ g
    · obtain ⟨g', hg', hg'nd⟩ := exists_geodesic (X := X) u w
      have hpg : p ∉ g' := fun h => by
        have h1 := hg'.side_ne_of_mem hg'nd h
        have h2 := hg.side_ne_of_mem hgnd hp
        have h3 := hs.side_ne
        revert h1 h2 h3
        cases X.side p u <;> cases X.side p v <;> cases X.side p w <;> simp
      rw [hcol.walk_eq_of_nodup hC hg hgnd (IsPath.cons hs.symm hg')
        (List.nodup_cons.2 ⟨hpg, hg'nd⟩), hcol.walk_eq_of_nodup hC hm hnd hg' hg'nd]
      rw [colourWalk_cons, hcol.move_move]
    · rw [← colourWalk_cons,
        hcol.walk_eq_of_nodup hC hm hnd (IsPath.cons hs hg) (List.nodup_cons.2 ⟨hp, hgnd⟩)]

/-- A path inside `C` of coloured hyperplanes moves its start to its end. -/
theorem walk_eq_end (hC : X.IsConvex C) {a b : V} {l : List P} (hl : X.IsPath a l b)
    (hnd : l.Nodup) (ha : a ∈ C) (hb : b ∈ C) (hsome : ∀ p ∈ l, col p ≠ none) :
    X.colourWalk C col l a = b := by
  induction hl with
  | nil => rfl
  | @cons u v w p l hs hl ih =>
    have hv : v ∈ C := isConvex_iff.1 hC u ha w hb v [p] l (IsPath.cons hs (IsPath.nil v)) hl hnd
    rw [colourWalk_cons, hcol.move_eq ha hv (hsome p List.mem_cons_self) hs rfl]
    exact ih (List.nodup_cons.1 hnd).2 hv hb fun q hq => hsome q (List.mem_cons_of_mem _ hq)

end IsColouring

/-- Two colourings that single out the same edges of `C` for a list and its image move every
vertex alike along them. -/
theorem colourWalk_congr {κ' : Type*} {col' : P → Option κ'} (f : P → P) {l : List P}
    (hnone : ∀ p ∈ l, col (f p) = none ↔ col' p = none)
    (heq : ∀ p ∈ l, ∀ v ∈ C, ∀ w ∈ C, ∀ q, X.Step v q w → col (f p) ≠ none →
      (col q = col (f p) ↔ col' q = col' p)) :
    X.colourWalk C col (l.map f) = X.colourWalk C col' l := by
  funext v
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    have hp : p ∈ p :: l := List.mem_cons_self
    have hiff : ∀ w, (v ∈ C ∧ w ∈ C ∧ col (f p) ≠ none ∧
        ∃ q, X.Step v q w ∧ col q = col (f p)) ↔
        (v ∈ C ∧ w ∈ C ∧ col' p ≠ none ∧ ∃ q, X.Step v q w ∧ col' q = col' p) := fun w =>
      ⟨fun ⟨hv, hw, hne, q, hq, hqp⟩ => ⟨hv, hw, mt (hnone p hp).2 hne, q, hq,
          (heq p hp v hv w hw q hq hne).1 hqp⟩,
        fun ⟨hv, hw, hne, q, hq, hqp⟩ => ⟨hv, hw, mt (hnone p hp).1 hne, q, hq,
          (heq p hp v hv w hw q hq (mt (hnone p hp).1 hne)).2 hqp⟩⟩
    have e : X.colourMove C col (f p) v = X.colourMove C col' p v := by
      unfold colourMove
      simp only [hiff]
    rw [List.map_cons, colourWalk_cons, colourWalk_cons, e,
      ih (fun q hq => hnone q (List.mem_cons_of_mem _ hq))
        (fun q hq => heq q (List.mem_cons_of_mem _ hq))]

variable (X C col) in
/-- The walk along a geodesic between two vertices. -/
noncomputable def colourShift (a b : V) : V → V :=
  X.colourWalk C col (exists_geodesic (X := X) a b).choose

theorem colourShift_mem {a b x : V} (hx : x ∈ C) : X.colourShift C col a b x ∈ C :=
  colourWalk_mem hx

namespace IsColouring

variable (hcol : X.IsColouring C col)
include hcol

/-- Any path gives the shift. -/
theorem shift_eq (hC : X.IsConvex C) {a b : V} {l : List P} (hl : X.IsPath a l b) :
    X.colourShift C col a b = X.colourWalk C col l :=
  hcol.walk_eq_of_isPath hC (exists_geodesic (X := X) a b).choose_spec.1 hl

@[simp]
theorem shift_self (hC : X.IsConvex C) (a x : V) : X.colourShift C col a a x = x := by
  rw [hcol.shift_eq hC (IsPath.nil a)]
  rfl

/-- Shifts compose. -/
theorem shift_trans (hC : X.IsConvex C) (a b c x : V) :
    X.colourShift C col b c (X.colourShift C col a b x) = X.colourShift C col a c x := by
  obtain ⟨l, hl, -⟩ := exists_geodesic (X := X) a b
  obtain ⟨l', hl', -⟩ := exists_geodesic (X := X) b c
  rw [hcol.shift_eq hC hl, hcol.shift_eq hC hl', hcol.shift_eq hC (hl.append hl'),
    colourWalk_append]

end IsColouring

variable {G : Type*} [Group G] [MulAction G V] [MulAction G P]

/-- Translating the set, the path and the vertex translates the walk. -/
theorem colourWalk_smul
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (g : G)
    (hcol : X.IsColouring C fun p => col (g • p)) {D : Set V} (hD : ∀ v, g • v ∈ D ↔ v ∈ C)
    (l : List P) (v : V) :
    X.colourWalk D col (l.map (g • ·)) (g • v) =
      g • X.colourWalk C (fun p => col (g • p)) l v := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    have e : X.colourMove D col (g • p) (g • v) =
        g • X.colourMove C (fun p => col (g • p)) p v := by
      rcases colourMove_cases (X := X) (C := D) (col := col) (g • p) (g • v) with
        h | ⟨q, hv, hw, hp, hq, hqp⟩
      · rw [h]
        congr 1
        symm
        refine colourMove_of_not fun w hw q hv hp hq hqp => ?_
        have hex : ∃ x, g • v ∈ D ∧ x ∈ D ∧ col (g • p) ≠ none ∧
            ∃ r, X.Step (g • v) r x ∧ col r = col (g • p) :=
          ⟨g • w, (hD v).2 hv, (hD w).2 hw, hp, g • q, hstep g hq, hqp⟩
        rw [colourMove, dif_pos hex] at h
        obtain ⟨-, -, -, r, hr, -⟩ := hex.choose_spec
        exact hr.ne h.symm
      · set w := X.colourMove D col (g • p) (g • v)
        have hs : X.Step v (g⁻¹ • q) (g⁻¹ • w) := by simpa using hstep g⁻¹ hq
        rw [hcol.move_eq ((hD v).1 hv) ((hD _).1 (by simpa using hw)) hp hs (by simpa using hqp),
          smul_inv_smul]
    rw [List.map_cons, colourWalk_cons, colourWalk_cons, e, ih]

/-- A colouring translates back. -/
theorem IsColouring.comp_smul
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (g : G) {D : Set V}
    (hD : ∀ v, g • v ∈ D ↔ v ∈ C) (hcol : X.IsColouring D col) :
    X.IsColouring C fun p => col (g • p) where
  unique v hv w hw w' hw' q q' hq hq' hne he := smul_left_cancel g <|
    hcol.unique _ ((hD v).2 hv) _ ((hD w).2 hw) _ ((hD w').2 hw') _ _ (hstep g hq) (hstep g hq')
      hne he
  crosses v hv w hw w' hw' q q' p p' hq hq' hne hne' hd hcr he he' :=
    (crosses_smul_iff hstep g).1 <| hcol.crosses _ ((hD v).2 hv) _ ((hD w).2 hw) _ ((hD w').2 hw')
      _ _ _ _ (hstep g hq) (hstep g hq') hne hne' hd (hcr.smul hstep g) he he'

/-- Translating everything translates the shift. -/
theorem colourShift_smul
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (g : G) {D : Set V}
    (hD : ∀ v, g • v ∈ D ↔ v ∈ C) (hDc : X.IsConvex D) (hcol : X.IsColouring D col) (a b x : V) :
    X.colourShift D col (g • a) (g • b) (g • x) =
      g • X.colourShift C (fun p => col (g • p)) a b x := by
  rw [hcol.shift_eq hDc ((exists_geodesic (X := X) a b).choose_spec.1.smul hstep g)]
  exact colourWalk_smul hstep g (hcol.comp_smul hstep g hD) hD _ x

/-- Translating the ends by an element keeping the colours does not change the shift. -/
theorem IsColouring.shift_smul_ends
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (hC : X.IsConvex C)
    (hcol : X.IsColouring C col) {g : G} (hg : ∀ p, col (g • p) = col p) (a b : V) :
    X.colourShift C col (g • a) (g • b) = X.colourShift C col a b := by
  rw [hcol.shift_eq hC ((exists_geodesic (X := X) a b).choose_spec.1.smul hstep g)]
  refine colourWalk_congr (g • ·) (fun p _ => ?_) fun p _ _ _ _ _ q _ _ => ?_ <;> simp [hg]

end CubeComplex.HalfspaceSystem

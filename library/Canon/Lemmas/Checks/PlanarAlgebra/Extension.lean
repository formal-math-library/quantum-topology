/-
The extension of a map of labels to a general planar algebra, after V. F. R. Jones, Planar
algebras I, Proposition 1.14.
-/
import Canon.Lemmas.PlanarAlgebra.Generation
import Canon.Lemmas.PlanarAlgebra.SelfLabelled
import Canon.PlanarAlgebra.AnnularTL.SubfactorAction

/-!
# Boxes generate, and maps of labels extend

A map from any sets of labels to the levels of a general planar algebra extends in exactly one way
to the formal combinations of tangles on these labels, so that products, added strings and
surrounding by the annular tangles without labelled boxes are respected.  Uniqueness holds
because every labelled tangle is obtained from single boxes by products and by surrounding with
annular tangles without labelled boxes; zigzags give neighbouring slices the same number of strings,
so that no closed string appears and none has to be divided by.  The same argument shows that
the kernels of homomorphisms of filtered algebras are stable under all labelled annular tangles as
soon as they are stable under those without labelled boxes.

## Main definitions and results

* `Checks.PlanarAlgebra.relabelAnnular`: an annular tangle with its labels changed.
* `Checks.PlanarAlgebra.mem_of_annular`: generation by single boxes.
* `Checks.PlanarAlgebra.annular_of_ofEmpty`: stability under unlabelled annular tangles suffices.
* `Checks.PlanarAlgebra.existsUnique_extension`: the extension of a map of labels.
-/

open PlanarAlgebraB PlanarAlgebraB.Generation

namespace Checks.PlanarAlgebra

universe u v w

variable {L : ℕ → Type u} {L' : ℕ → Type v}

/-! ### Change of labels in annular tangles -/

/-- A slice of an annular tangle with the label of its box changed by `f`; the hole is kept. -/
def relabelSlice (f : ∀ k, L k → L' k) : Slice (Holed L) → Slice (Holed L') :=
  Slice.relabel fun k => Option.map (f k)

/-- Changing labels keeps the holes of a list of slices. -/
theorem holes_map_relabelSlice (f : ∀ k, L k → L' k) (w : List (Slice (Holed L))) :
    holes (w.map (relabelSlice f)) = holes w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, holes_cons, ih, holes_cons]
    rcases g with ⟨i, c | ⟨k, _ | x⟩⟩ <;> rfl

/-- An isotopy move that keeps the hole fixed stays one after a change of labels. -/
theorem step_map_relabelSlice (f : ∀ k, L k → L' k) {w w' : List (Slice (Holed L))}
    (h : Step (fun x => x.2.isSome) w w') :
    Step (fun x => x.2.isSome) (w.map (relabelSlice f)) (w'.map (relabelSlice f)) := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  refine ⟨u.map (relabelSlice f), v.map (relabelSlice f), l.map (relabelSlice f),
    l'.map (relabelSlice f), by simp, by simp, ?_⟩
  rcases h with ⟨⟨x, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨x, k, y, hy, rfl, hr⟩
  · exact Or.inl ⟨⟨x, Or.inl rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨x, Or.inr rfl⟩, rfl⟩
  · refine Or.inr (Or.inl ⟨relabelSlice f g, t.map id fun x => ⟨x.1, x.2.map (f x.1)⟩, d, ?_, ?_⟩)
    · simp [relabelSlice, Slice.relabel_mk, Slice.pos_relabel, Slice.bot_relabel]
    · simp [relabelSlice, Slice.relabel_mk, Slice.pos_relabel, Slice.top_relabel]
  · refine Or.inr (Or.inr ⟨x, k, y.map (f k), by simpa using hy, rfl, ?_⟩)
    rcases hr with rfl | rfl
    · refine Or.inl ?_
      simp [relabelSlice, Slice.relabel_cap, Slice.relabel_cup, Slice.relabel_box,
        Function.comp_def]
    · refine Or.inr ?_
      simp [relabelSlice, Slice.relabel_cap, Slice.relabel_cup, Slice.relabel_box,
        Function.comp_def]

/-- The annular tangle with the labels of its boxes changed by `f`. -/
def relabelAnnular (f : ∀ k, L k → L' k) {j k : ℕ} : AnnularTangle L j k → AnnularTangle L' j k :=
  Quot.map (fun w => ⟨w.1.map (relabelSlice f), (valid_map_relabel _).2 w.2.1,
    (holes_map_relabelSlice f w.1).trans w.2.2⟩) fun _ _ h => step_map_relabelSlice f h

/-- Filling the hole commutes with changing labels. -/
theorem fill_map_relabelSlice (f : ∀ k, L k → L' k) (t : List (Slice L))
    (w : List (Slice (Holed L))) :
    fill (t.map (Slice.relabel f)) (w.map (relabelSlice f)) = (fill t w).map (Slice.relabel f) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, fill_cons, fill_cons, List.map_append, ih]
    congr 1
    rcases g with ⟨i, c | ⟨k, _ | x⟩⟩
    · rfl
    · exact (TangleB.map_shift_relabel f i t).symm
    · rfl

/-- Surrounding by an annular tangle commutes with changing labels. -/
theorem act_relabelAnnular (f : ∀ k, L k → L' k) {j k : ℕ} (A : AnnularTangle L j k)
    (T : TangleB L false j j) :
    (relabelAnnular f A).act (TangleB.relabel f T) = TangleB.relabel f (A.act T) := by
  obtain ⟨w⟩ := A
  obtain ⟨t⟩ := T
  exact congrArg (Quot.mk _) (Subtype.ext (fill_map_relabelSlice f t.1 w.1))

/-- An annular tangle without labelled boxes, over any labels. -/
def ofEmpty {j k : ℕ} : AnnularTangle (fun _ => Empty) j k → AnnularTangle L j k :=
  relabelAnnular fun _ x => x.elim

/-- Changing labels keeps an annular tangle without labelled boxes. -/
theorem relabelAnnular_ofEmpty (f : ∀ k, L k → L' k) {j k : ℕ}
    (A : AnnularTangle (fun _ => Empty) j k) : relabelAnnular f (ofEmpty A) = ofEmpty A := by
  obtain ⟨w⟩ := A
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  change (w.1.map (relabelSlice fun _ (x : Empty) => x.elim)).map (relabelSlice f) =
    w.1.map (relabelSlice fun _ (x : Empty) => x.elim)
  rw [List.map_map]
  refine List.map_congr_left fun g _ => ?_
  rcases g with ⟨i, c | ⟨k, _ | x⟩⟩
  · rfl
  · rfl
  · exact x.elim

/-- Cups and caps above and below a place with straight strings beside it are an annular tangle
without labelled boxes. -/
theorem exists_ofEmpty_act {j k c p : ℕ} {u v : List (ℕ × Bool)} (hu : PlainValid k u c)
    (hp : p + j ≤ c) (hs : shade false p = false) (hv : PlainValid c v k) :
    ∃ A : AnnularTangle (fun _ => Empty) j k, ∀ (t : List (Slice L)) (ht : Valid false j t j),
      ∃ h : Valid false k (plainWord u ++ t.map (Slice.shift p) ++ plainWord v) k,
        (ofEmpty A).act (TangleB.ofWord t ht) = TangleB.ofWord _ h := by
  have hA : Valid (L := Holed fun _ => Empty) false k ((plainWord u).map Slice.unholed ++
      (p, Sum.inr ⟨j, none⟩) :: (plainWord v).map Slice.unholed) k ∧
      holes (L := fun _ => Empty) ((plainWord u).map Slice.unholed ++
        (p, Sum.inr ⟨j, none⟩) :: (plainWord v).map Slice.unholed) = [j] := by
    constructor
    · refine (Valid.map_unholed hu).append ⟨⟨hp, hs⟩, ?_⟩
      change Valid false (c - j + j) _ k
      rw [show c - j + j = c by omega]
      exact Valid.map_unholed hv
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  refine ⟨AnnularTangle.ofWord _ hA, fun t ht =>
    ⟨((hu.valid false).append (valid_map_shift hs hp ht)).append (hv.valid false), ?_⟩⟩
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  have e : ∀ w : List (ℕ × Bool), ((plainWord w).map (Slice.unholed (L := fun _ => Empty))).map
      (relabelSlice fun _ (x : Empty) => x.elim) =
        (plainWord w : List (Slice L)).map Slice.unholed := by
    intro w
    simp [plainWord, plainSlice, Slice.unholed, relabelSlice, Slice.relabel, Function.comp_def]
  change fill t (List.map (relabelSlice fun _ (x : Empty) => x.elim) _) =
    plainWord u ++ t.map (Slice.shift p) ++ plainWord v
  rw [List.map_append, List.map_cons, e, e, fill_append, fill_cons, fill_map_unholed,
    fill_map_unholed, List.append_assoc]
  rfl

/-- One more string on the right of a tangle with end points is taken away by an annular tangle
without labelled boxes: joined to the last string it is a zigzag. -/
theorem exists_ofEmpty_act_addStrand (k : ℕ) :
    ∃ A : AnnularTangle (fun _ => Empty) (k + 2) (k + 1),
      ∀ T : TangleB L false (k + 1) (k + 1), (ofEmpty A).act T.addStrand = T := by
  obtain ⟨A, hA⟩ := exists_ofEmpty_act (L := L) (j := k + 2) (k := k + 1) (c := k + 3) (p := 0)
    (u := [(k + 1, true)]) (v := [(k, false)]) ⟨le_rfl, rfl⟩ (by omega) rfl
    ⟨show k + 2 ≤ k + 3 by omega, rfl⟩
  refine ⟨A, fun T => ?_⟩
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  obtain ⟨h, e⟩ := hA w (hw.add_right 1)
  refine e.trans (IsotopicB.ofWord_eq ?_ h hw)
  have hv : Valid false (k + 1) ([] ++ (w ++ [Slice.cap (k + 1)]) ++ [Slice.cup k]) (k + 1) := by
    rw [List.nil_append, List.append_assoc]
    exact hw.append ⟨le_rfl, show k + 2 ≤ k + 3 by omega, rfl⟩
  have h₁ := IsotopicB.block_up_zero (s := false) hw 0 (Sum.inl true) [] [Slice.cup k] hv
  have h₂ := IsotopicB.of_snake (s := false) (u := w) (v := []) ⟨k, Or.inr rfl⟩
    (by simpa using hv)
  rw [List.append_nil, List.append_nil] at h₂
  refine (IsotopicB.trans ?_ h₁.symm).trans ?_
  · rw [map_shift_zero]
    exact IsotopicB.refl _ _ _ _
  · rw [List.nil_append, List.append_assoc]
    exact h₂

/-! ### Generation by boxes -/

/-- A property of labelled tangles that holds for the empty tangle and for single boxes and is
stable under products and under surrounding by annular tangles without labelled boxes. -/
structure IsAnnularFamily (C : ∀ k, TangleB L false k k → Prop) : Prop where
  one : C 0 1
  mul : ∀ {k : ℕ} (T T' : TangleB L false k k), C k T → C k T' → C k (T * T')
  box : ∀ {k : ℕ} (x : L k), C k (TangleB.box x)
  act : ∀ {j k : ℕ} (A : AnnularTangle (fun _ => Empty) j k) (T : TangleB L false j j),
    C j T → C k ((ofEmpty A).act T)

variable {C : ∀ k, TangleB L false k k → Prop} (hC : IsAnnularFamily C)

include hC

namespace IsAnnularFamily

/-- Cups and caps may be put above and below a tangle, with straight strings beside it. -/
theorem surround {j k c p : ℕ} {t : List (Slice L)} (ht : Holds C j t) {u v : List (ℕ × Bool)}
    (hu : PlainValid k u c) (hp : p + j ≤ c) (hs : shade false p = false) (hv : PlainValid c v k) :
    Holds C k (plainWord u ++ t.map (Slice.shift p) ++ plainWord v) := by
  obtain ⟨hj, hCt⟩ := ht
  obtain ⟨A, hA⟩ := exists_ofEmpty_act (L := L) hu hp hs hv
  obtain ⟨h, e⟩ := hA t hj
  exact ⟨h, e ▸ hC.act A _ hCt⟩

/-- Lists of cups and caps have the property. -/
theorem plain {k : ℕ} {u : List (ℕ × Bool)} (hu : PlainValid k u k) : Holds C k (plainWord u) := by
  have h := hC.surround (t := []) ⟨rfl, hC.one⟩ hu (Nat.zero_le k) rfl
    (v := []) (show PlainValid k [] k from rfl)
  refine h.of_eq ?_
  simp [plainWord]

omit hC in
/-- Caps one after the other at the same place. -/
theorem plainValid_caps {a c : ℕ} (h : c ≤ a) (m : ℕ) :
    PlainValid a (List.replicate m (c, true)) (a + 2 * m) := by
  induction m generalizing a with
  | zero => exact (rfl : a = a)
  | succ m ih =>
    refine ⟨h, ?_⟩
    change PlainValid (a - 0 + 2) (List.replicate m (c, true)) (a + 2 * (m + 1))
    exact (ih (a := a + 2) (by omega)).cast (by omega) (by omega)

omit hC in
/-- Cups one after the other at the same place. -/
theorem plainValid_cups {a c : ℕ} (h : c ≤ a) (m : ℕ) :
    PlainValid (a + 2 * m) (List.replicate m (c, false)) a := by
  induction m with
  | zero => exact (rfl : a = a)
  | succ m ih =>
    refine ⟨show c + 2 ≤ a + 2 * (m + 1) by omega, ?_⟩
    change PlainValid (a + 2 * (m + 1) - 2 + 0) (List.replicate m (c, false)) a
    exact ih.cast (by omega) rfl

omit hC in
/-- Caps followed by as many cups that share one leg with them straighten to strings. -/
theorem isotopicB_zigzags {a c : ℕ} (h : c < a) (m : ℕ) : IsotopicB (L := L) false a a
    (plainWord (List.replicate m (c + 1, true)) ++ plainWord (List.replicate m (c, false))) [] := by
  induction m with
  | zero => exact IsotopicB.refl _ _ _ _
  | succ m ih =>
    have e : (plainWord (List.replicate (m + 1) (c + 1, true)) ++
        plainWord (List.replicate (m + 1) (c, false)) : List (Slice L)) =
        plainWord (List.replicate m (c + 1, true)) ++ [Slice.cap (c + 1), Slice.cup c] ++
          plainWord (List.replicate m (c, false)) := by
      rw [List.replicate_succ', List.replicate_succ, plainWord_append, List.append_assoc,
        List.append_assoc]
      rfl
    rw [e]
    refine (IsotopicB.of_snake ⟨c, Or.inr rfl⟩ ?_).trans ih
    rw [← e]
    exact ((plainValid_caps h (m + 1)).valid false).append
      ((plainValid_cups (by omega) (m + 1)).valid false)

/-- A slice between lists of cups above it and caps below it, which give both edges `n` end
points, has the property. -/
theorem padded {c n m m' : ℕ} {g : Slice L} (hg : g.Fits false (c + 1))
    (hm : c + 1 + 2 * m = n) (hm' : c + 1 - g.top + g.bot + 2 * m' = n) :
    Holds C n (plainWord (List.replicate m (c, false)) ++ g ::
      plainWord (List.replicate m' (c + 1 - g.top + g.bot, true))) := by
  have hu : PlainValid n (List.replicate m (c, false)) (c + 1) :=
    (plainValid_cups (Nat.le_succ c) m).cast hm rfl
  have hv : PlainValid (c + 1 - g.top + g.bot)
      (List.replicate m' (c + 1 - g.top + g.bot, true)) n :=
    (plainValid_caps le_rfl m').cast rfl hm'
  obtain ⟨p, b | ⟨j, x⟩⟩ := g
  · refine (hC.plain (u := _ ++ (p, b) :: _) (hu.append ?_)).of_eq (plainWord_append _ _)
    rcases b <;> exact ⟨hg, hv⟩
  · have hg' : p + j ≤ c + 1 ∧ shade false p = false := hg
    have e : c + 1 - Slice.top ((p, Sum.inr ⟨j, x⟩) : Slice L) +
        Slice.bot ((p, Sum.inr ⟨j, x⟩) : Slice L) = c + 1 := by
      change c + 1 - j + j = c + 1
      omega
    rw [e] at hv ⊢
    have hb : Valid false j [Slice.box 0 x] j :=
      ⟨⟨Nat.le_of_eq (Nat.zero_add j), rfl⟩, by show j - j + j = j; omega⟩
    refine (hC.surround ⟨hb, hC.box x⟩ hu hg'.1 hg'.2 hv).of_eq ?_
    simp [Slice.shift, Slice.box]

/-- A list of slices read on one more string has the property, up to zigzags at its two edges. -/
theorem exists_pad : ∀ (w : List (Slice L)) {a b : ℕ}, Valid false a w b →
    ∃ N, ∀ n m m', N ≤ n → a + 1 + 2 * m = n → b + 1 + 2 * m' = n → ∃ w', Holds C n w' ∧
      IsotopicB false (a + 1) (b + 1)
        (plainWord (List.replicate m (a + 1, true)) ++ w' ++
          plainWord (List.replicate m' (b, false)))
        w
  | [], a, b, h => by
    obtain rfl : a = b := h
    refine ⟨0, fun n m m' _ hm hm' => ⟨[], hC.plain (u := []) rfl, ?_⟩⟩
    obtain rfl : m = m' := by omega
    rw [List.append_nil]
    exact isotopicB_zigzags (Nat.lt_succ_self a) m
  | g :: w, a, b, h => by
    obtain ⟨hg, hw⟩ := h
    obtain ⟨N, hN⟩ := exists_pad w hw
    have htop := hg.pos_add_top_le
    have hpar := (show Valid false a [g] (a - g.top + g.bot) from ⟨hg, rfl⟩).mod_two_eq
    refine ⟨max N (a - g.top + g.bot + 1), fun n m m' hn hm hm' => ?_⟩
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, a - g.top + g.bot + 1 + 2 * m₁ = n :=
      ⟨(n - (a - g.top + g.bot + 1)) / 2, by omega⟩
    obtain ⟨w', hw', hiso⟩ := hN n m₁ m' (le_of_max_le_left hn) hm₁ hm'
    have e : a + 1 - g.top + g.bot = a - g.top + g.bot + 1 := by omega
    have hp := hC.padded (hg.mono (Nat.le_succ a)) hm (m' := m₁) (by rw [e]; exact hm₁)
    rw [e] at hp
    have hv : Valid false (a + 1) [g] (a - g.top + g.bot + 1) := ⟨hg.mono (Nat.le_succ a), e⟩
    refine ⟨_, ⟨hp.1.append hw'.1, hC.mul _ _ hp.2 hw'.2⟩, ?_⟩
    have h₁ := (isotopicB_zigzags (L := L) (Nat.lt_succ_self a) m).append_right
      (hv.append ((IsotopicB.valid_iff hiso).2 (hw.add_right 1)))
    refine IsotopicB.trans ?_ (hiso.append_left hv)
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append]
      using h₁

/-- A tangle with one more string has the property. -/
theorem holds_succ {k : ℕ} {w : List (Slice L)} (hw : Valid false k w k) : Holds C (k + 1) w := by
  obtain ⟨N, hN⟩ := hC.exists_pad w hw
  obtain ⟨w', hw', hiso⟩ := hN (k + 1 + 2 * N) N N (by omega) rfl rfl
  refine (hC.surround hw' (plainValid_caps le_rfl N) (Nat.zero_add _).le rfl
    (plainValid_cups (Nat.le_succ k) N)).of_isotopic ?_
  rwa [map_shift_zero]

/-- A tangle with end points has the property: one more string on the right is taken back by a
zigzag. -/
theorem holds_of_pos {k : ℕ} {w : List (Slice L)} (hw : Valid false (k + 1) w (k + 1)) :
    Holds C (k + 1) w := by
  obtain ⟨A, hA⟩ := exists_ofEmpty_act_addStrand (L := L) k
  obtain ⟨h, hCw⟩ := hC.holds_succ hw
  exact ⟨hw, hA (TangleB.ofWord w hw) ▸ hC.act A _ hCw⟩

/-- A closed network has the property. -/
theorem holds_zero : ∀ (w : List (Slice L)), Valid false 0 w 0 → Holds C 0 w
  | [], _ => ⟨rfl, hC.one⟩
  | (p, Sum.inl false) :: w, hw => absurd hw.1 (by simp [Slice.Fits])
  | (p, Sum.inl true) :: w, hw => by
    obtain rfl : p = 0 := Nat.le_zero.1 hw.1
    have hw2 : Valid false 2 w 0 := hw.2
    have h := hC.surround (hC.holds_of_pos (k := 0) (w := Slice.cap 1 :: w)
      ⟨le_rfl, hw2.add_right 1⟩) (k := 0) (c := 2) (p := 0) (u := [(0, true)]) (v := [(0, false)])
      ⟨le_rfl, rfl⟩ (by omega) rfl ⟨le_rfl, rfl⟩
    have hv : Valid false 0 ([Slice.cap 0, Slice.cap 1] ++ (w.map (Slice.shift 0) ++
        [(0 + 0 + 0, Sum.inl false)]) ++ []) 0 := by
      rw [map_shift_zero, List.append_nil]
      exact ⟨le_rfl, show 1 ≤ 2 by omega, (hw2.add_right 2).append ⟨le_rfl, rfl⟩⟩
    have h₁ := IsotopicB.block_up w 0 0 (Sum.inl false) hw2 [Slice.cap 0, Slice.cap 1] [] hv
    have hv' := (IsotopicB.valid_iff h₁).1 hv
    rw [map_shift_zero, List.append_nil, List.append_nil] at h₁
    rw [map_shift_zero, List.append_nil] at hv'
    have h₂ : IsotopicB false 0 0 ([Slice.cap 0] ++ [Slice.cap 1, Slice.cup 2] ++ w)
        ([Slice.cap 0] ++ w) := IsotopicB.of_snake ⟨1, Or.inl rfl⟩ hv'
    rw [map_shift_zero] at h
    exact h.of_isotopic (h₁.trans h₂)
  | (p, Sum.inr ⟨j, x⟩) :: w, hw => by
    have hp : p + j ≤ 0 := hw.1.1
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ j = 0 := by omega
    have hw' : Valid false 0 w 0 := hw.2
    have hb : Valid false 0 [Slice.box 0 x] 0 := ⟨⟨le_rfl, rfl⟩, rfl⟩
    obtain ⟨h, hCw⟩ := holds_zero w hw'
    exact ⟨hb.append h, hC.mul _ _ (hC.box x) hCw⟩

end IsAnnularFamily

/-- **Generation by boxes.** A property of labelled tangles that holds for the empty tangle and for
single boxes, and is stable under products and under surrounding by annular tangles without labelled
boxes, holds for every tangle. -/
theorem mem_of_annular : ∀ {k : ℕ} (T : TangleB L false k k), C k T
  | 0, T => by
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    exact (hC.holds_zero w hw).2
  | k + 1, T => by
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    exact (hC.holds_of_pos hw).2

omit hC

/-! ### Extension of maps of labels -/

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- An annular tangle acts linearly on the elements that tangles present. -/
theorem exists_linearMap_act (Φ : Presentation K L P incl) {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ F : P j →ₗ[K] P k, ∀ T : TangleB L false j j,
      F (Φ.toFun j (MonoidAlgebra.of K _ T)) = Φ.toFun k (MonoidAlgebra.of K _ (A.act T)) := by
  let G : MonoidAlgebra K (TangleB L false j j) →ₗ[K] P k :=
    (Φ.toFun k).toLinearMap ∘ₗ MonoidAlgebra.mapDomainLinearMap K K A.act
  have hker : LinearMap.ker (Φ.toFun j).toLinearMap ≤ LinearMap.ker G :=
    fun x hx => Φ.annular j k A x hx
  let e := LinearMap.quotKerEquivOfSurjective (Φ.toFun j).toLinearMap (Φ.surjective j)
  refine ⟨(LinearMap.ker (Φ.toFun j).toLinearMap).liftQ G hker ∘ₗ e.symm.toLinearMap, fun T => ?_⟩
  have he : e.symm (Φ.toFun j (MonoidAlgebra.of K _ T)) =
      Submodule.Quotient.mk (MonoidAlgebra.of K _ T) :=
    LinearEquiv.symm_apply_eq _ |>.2 rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, Submodule.liftQ_apply]
  change Φ.toFun k (MonoidAlgebra.mapDomain A.act (MonoidAlgebra.single _ 1)) = _
  rw [MonoidAlgebra.mapDomain_single]
  rfl

/-- A linear map on a level is determined by its values on the elements that tangles present. -/
theorem linearMap_ext_toFun (Φ : Presentation K L P incl) {j : ℕ} {M : Type*} [AddCommGroup M]
    [Module K M] {F G : P j →ₗ[K] M} (h : ∀ T : TangleB L false j j,
      F (Φ.toFun j (MonoidAlgebra.of K _ T)) = G (Φ.toFun j (MonoidAlgebra.of K _ T))) : F = G := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Φ.surjective j x
  induction y using MonoidAlgebra.induction_on with
  | of T => exact h T
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, map_smul, ha]

/-- An annular tangle with one more string on the right of everything is, on every tangle, made by
surrounding with an annular tangle without labelled boxes, by multiplying with two tangles, and by
surrounding again. -/
theorem exists_addStrand_act_eq {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ (n : ℕ) (B : AnnularTangle (fun _ => Empty) j n) (Y Z : TangleB L false n n)
      (B' : AnnularTangle (fun _ => Empty) n (k + 1)), ∀ X,
        (A.act X).addStrand = (ofEmpty B').act (Y * (ofEmpty B).act X * Z) := by
  obtain ⟨u, v, p, c, hu, hp, hs, hv, hA⟩ := A.exists_act_eq_context
  have hC : IsAnnularFamily (L := L) fun _ _ => True := ⟨trivial, by simp, by simp, by simp⟩
  obtain ⟨N, hN⟩ := hC.exists_pad u hu
  obtain ⟨N', hN'⟩ := hC.exists_pad v hv
  have hpar := hu.mod_two_eq
  obtain ⟨m, m', n, hn, hm, hm'⟩ : ∃ m m' n,
      max N N' ≤ n ∧ k + 1 + 2 * m = n ∧ c + 1 + 2 * m' = n :=
    ⟨max N N' + c, (k + 2 * (max N N' + c) - c) / 2, _, by omega, rfl, by omega⟩
  obtain ⟨u', hu', hiu⟩ := hN n m m' (le_of_max_le_left hn) hm hm'
  obtain ⟨v', hv', hiv⟩ := hN' n m' m (le_of_max_le_right hn) hm' hm
  obtain ⟨B, hB⟩ := exists_ofEmpty_act (L := L) (p := p) (j := j)
    ((IsAnnularFamily.plainValid_cups (Nat.le_succ c) m').cast hm' rfl) (by omega) hs
    ((IsAnnularFamily.plainValid_caps (le_refl (c + 1)) m').cast rfl hm')
  obtain ⟨B', hB'⟩ := exists_ofEmpty_act (L := L) (p := 0) (j := n)
    ((IsAnnularFamily.plainValid_caps (le_refl (k + 1)) m).cast rfl hm) (Nat.zero_add n).le rfl
    ((IsAnnularFamily.plainValid_cups (Nat.le_succ k) m).cast hm rfl)
  refine ⟨n, B, TangleB.ofWord u' hu'.1, TangleB.ofWord v' hv'.1, B', fun X => ?_⟩
  obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
  obtain ⟨h, e⟩ := hA x hx
  obtain ⟨h₁, e₁⟩ := hB x hx
  obtain ⟨h₂, e₂⟩ := hB' _ ((hu'.1.append h₁).append hv'.1)
  rw [e, e₁]
  refine Eq.trans ?_ e₂.symm
  refine (IsotopicB.ofWord_eq ?_ h₂ (h.add_right 1)).symm
  have hxp := valid_map_shift (n := c + 1) hs (by omega) hx
  rw [map_shift_zero]
  have i₁ := (hiu.append_right hxp).append_right
    ((IsotopicB.valid_iff hiv).2 (hv.add_right 1))
  have i₂ := hiv.append_left ((hu.add_right 1).append hxp)
  refine IsotopicB.trans ?_ i₂
  simpa only [List.append_assoc] using i₁

/-- **Annular tangles without labels suffice.** If homomorphisms of filtered algebras from the
formal combinations of tangles have kernels that are stable under the annular tangles without
labelled boxes, then their kernels are stable under all labelled annular tangles. -/
theorem annular_of_ofEmpty {Φ : ∀ k, MonoidAlgebra K (TangleB L false k k) →ₐ[K] P k}
    (hincl : ∀ k, Function.Injective (incl k))
    (hadd : ∀ (k : ℕ) (T : TangleB L false k k), Φ (k + 1) (MonoidAlgebra.of K _ T.addStrand) =
      incl k (Φ k (MonoidAlgebra.of K _ T)))
    (hann : ∀ (j k : ℕ) (A : AnnularTangle (fun _ => Empty) j k)
      (x : MonoidAlgebra K (TangleB L false j j)), Φ j x = 0 →
        Φ k (MonoidAlgebra.mapDomain (ofEmpty A).act x) = 0)
    {j k : ℕ} (A : AnnularTangle L j k) {x : MonoidAlgebra K (TangleB L false j j)}
    (hx : Φ j x = 0) : Φ k (MonoidAlgebra.mapDomain A.act x) = 0 := by
  obtain ⟨n, B, Y, Z, B', h⟩ := exists_addStrand_act_eq A
  have h₀ : Φ n (MonoidAlgebra.of K _ Y * MonoidAlgebra.mapDomain (ofEmpty B).act x *
      MonoidAlgebra.of K _ Z) = 0 := by
    rw [map_mul, map_mul, hann j n B x hx, mul_zero, zero_mul]
  have h₁ := hann n (k + 1) B' _ h₀
  refine hincl k ((?_ : incl k _ = _).trans (h₁.trans (map_zero (incl k)).symm))
  clear hx h₀ h₁
  induction x using MonoidAlgebra.induction_on with
  | of T =>
    have hT := hadd k (A.act T)
    rw [h] at hT
    simpa [MonoidAlgebra.single_mul_single] using hT.symm
  | add a b ha hb =>
    simp only [MonoidAlgebra.mapDomain_add, map_add, mul_add, add_mul, ha, hb]
  | smul r a ha =>
    simp only [MonoidAlgebra.mapDomain_smul, map_smul, mul_smul_comm, smul_mul_assoc, ha]

/-- **Proposition 1.14.** Let `Φ` present a general planar algebra on `L`, and let `α` be a map from
any sets of labels to its levels.  There is exactly one homomorphism of filtered algebras `Θ` from
the formal combinations of tangles on these labels that commutes with the action of the annular
tangles without labelled boxes, that takes the box labelled `R` to `α R`, and whose kernel is stable
under all labelled annular tangles. -/
theorem existsUnique_extension (Φ : Presentation K L P incl) {S : ℕ → Type*} (α : ∀ k, S k → P k) :
    ∃! Θ : ∀ k, MonoidAlgebra K (TangleB S false k k) →ₐ[K] P k,
      (∀ (k : ℕ) (T : TangleB S false k k), Θ (k + 1) (MonoidAlgebra.of K _ T.addStrand) =
        incl k (Θ k (MonoidAlgebra.of K _ T))) ∧
      (∀ (j k : ℕ) (A : AnnularTangle (fun _ => Empty) j k), ∃ F : P j →ₗ[K] P k,
        (∀ T : TangleB L false j j, F (Φ.toFun j (MonoidAlgebra.of K _ T)) =
          Φ.toFun k (MonoidAlgebra.of K _ ((ofEmpty A).act T))) ∧
        ∀ T : TangleB S false j j, F (Θ j (MonoidAlgebra.of K _ T)) =
          Θ k (MonoidAlgebra.of K _ ((ofEmpty A).act T))) ∧
      (∀ (k : ℕ) (R : S k), Θ k (MonoidAlgebra.of K _ (TangleB.box R)) = α k R) ∧
      ∀ (j k : ℕ) (A : AnnularTangle S j k) (x : MonoidAlgebra K (TangleB S false j j)),
        Θ j x = 0 → Θ k (MonoidAlgebra.mapDomain A.act x) = 0 := by
  obtain ⟨Ψ, hbox, hΨ⟩ := Φ.exists_selfLabelled
  let r : ∀ k, TangleB S false k k →* TangleB P false k k := fun k =>
    { toFun := TangleB.relabel α
      map_one' := TangleB.relabel_one α
      map_mul' := TangleB.relabel_mul α }
  let Θ : ∀ k, MonoidAlgebra K (TangleB S false k k) →ₐ[K] P k := fun k =>
    (Ψ.toFun k).comp (MonoidAlgebra.mapDomainAlgHom K K (r k))
  have hΘ : ∀ (k : ℕ) (T : TangleB S false k k), Θ k (MonoidAlgebra.of K _ T) =
      Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.relabel α T)) := fun k T => by
    simp [Θ, r]
  have hact : ∀ (j k : ℕ) (A : AnnularTangle (fun _ => Empty) j k), ∃ F : P j →ₗ[K] P k,
      (∀ T : TangleB L false j j, F (Φ.toFun j (MonoidAlgebra.of K _ T)) =
        Φ.toFun k (MonoidAlgebra.of K _ ((ofEmpty A).act T))) ∧
      ∀ T : TangleB S false j j, F (Θ j (MonoidAlgebra.of K _ T)) =
        Θ k (MonoidAlgebra.of K _ ((ofEmpty A).act T)) := fun j k A => by
    obtain ⟨F, hF⟩ := exists_linearMap_act Ψ (ofEmpty A)
    refine ⟨F, fun T => ?_, fun T => ?_⟩
    · rw [hΨ, hF, hΨ, ← act_relabelAnnular, relabelAnnular_ofEmpty]
    · rw [hΘ, hF, hΘ, ← act_relabelAnnular, relabelAnnular_ofEmpty]
  refine ⟨Θ, ⟨fun k T => ?_, hact, fun k R => ?_, fun j k A x hx => ?_⟩, fun Θ' hΘ' => ?_⟩
  · rw [hΘ, hΘ, TangleB.relabel_addStrand]
    exact Ψ.map_addStrand k _
  · rw [hΘ, TangleB.relabel_box]
    exact hbox k _
  · have e : MonoidAlgebra.mapDomain (r k) (MonoidAlgebra.mapDomain A.act x) =
        MonoidAlgebra.mapDomain (relabelAnnular α A).act (MonoidAlgebra.mapDomain (r j) x) := by
      have h : ∀ T, (relabelAnnular α A).act (r j T) = r k (A.act T) := act_relabelAnnular α A
      ext
      simp [← Finsupp.mapDomain_comp, Function.comp_def, h]
    exact (congrArg (Ψ.toFun k) e).trans (Ψ.annular j k (relabelAnnular α A) _ hx)
  · funext k
    suffices h : ∀ T : TangleB S false k k, Θ' k (MonoidAlgebra.of K _ T) =
        Θ k (MonoidAlgebra.of K _ T) by
      refine AlgHom.ext fun y => ?_
      induction y using MonoidAlgebra.induction_on with
      | of T => exact h T
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | smul r a ha => rw [map_smul, map_smul, ha]
    refine mem_of_annular (C := fun k T => Θ' k (MonoidAlgebra.of K _ T) =
      Θ k (MonoidAlgebra.of K _ T)) ⟨?_, ?_, ?_, ?_⟩
    · exact (map_one (Θ' 0)).trans (map_one (Θ 0)).symm
    · intro k T T' h h'
      rw [map_mul, map_mul, map_mul, h, h']
    · intro k R
      rw [hΘ'.2.2.1, hΘ, TangleB.relabel_box]
      exact (hbox k _).symm
    · intro j k A T h
      obtain ⟨F, hF, hFΘ⟩ := hact j k A
      obtain ⟨F', hF', hFΘ'⟩ := hΘ'.2.1 j k A
      have hFF : F' = F := linearMap_ext_toFun Φ fun T => (hF' T).trans (hF T).symm
      rw [← hFΘ, ← hFΘ', hFF, h]

end Checks.PlanarAlgebra

/-
How the strands of a disc join the arcs on its rim.
-/
import Canon.JonesUnknot.Proofs.Halves.Closing
import Canon.JonesUnknot.Proofs.Halves.Table
import Canon.Lemmas.Diagram.Component

/-!
# The strands of a disc

A strand of a disc runs from one arc on the rim to another one, straight ahead at each crossing.  If
a new crossing joins the two ends of one strand, a closed curve arises, and the disc is no part of a
knot diagram.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc.HasStrands`: a list with one number for each arc on the rim, such
  that the two ends of a strand have the same number.
* `RefinedNotions.JonesUnknot.Disc.strandsAfter`: the list after a crossing has been added.

## Main results

* `RefinedNotions.JonesUnknot.Disc.HasStrands.shrinks_step`: letters that make closed curves.
* `RefinedNotions.JonesUnknot.DiscTable.IsRooted.hasStrands`: the strands of the classes of a table.
-/

open Diagram

namespace RefinedNotions.JonesUnknot

open Disc

namespace Disc

variable {A : Disc} {L : List ℕ} {k : ℕ}

/-- The number `f d` of a dart `d` tells to which strand of the disc the dart belongs. -/
structure IsColouring (A : Disc) (f : ℕ → ℕ) : Prop where
  /-- Strands run straight ahead at a crossing. -/
  opposite : ∀ c < A.size, f (4 * c + 2) = f (4 * c) ∧ f (4 * c + 3) = f (4 * c + 1)
  /-- Strands follow the arcs. -/
  edge : ∀ e ∈ A.edges, f e.1 = f e.2

/-- The strands of the disc have numbers, and `L` lists the numbers at the arcs on the rim. -/
def HasStrands (A : Disc) (L : List ℕ) : Prop := ∃ f, A.IsColouring f ∧ A.rim.map f = L

/-- The strands of a single crossing. -/
theorem hasStrands_single (b : Bool) : (single b).HasStrands [0, 1, 0, 1] :=
  ⟨(· % 2), ⟨fun c _ => by omega, by simp [single]⟩, rfl⟩

/-- The rim may be read from another place. -/
theorem HasStrands.rotate (h : A.HasStrands L) (p : ℕ) : (A.rotate p).HasStrands (L.rotate p) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨f, ⟨hf.opposite, hf.edge⟩, List.map_rotate f A.rim p⟩

/-- The numbers may be changed. -/
theorem HasStrands.map (h : A.HasStrands L) (g : ℕ → ℕ) : A.HasStrands (L.map g) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨g ∘ f, ⟨fun c hc => ⟨congrArg g (hf.opposite c hc).1, congrArg g (hf.opposite c hc).2⟩,
    fun e he => congrArg g (hf.edge e he)⟩, by rw [List.map_map]⟩

/-- The numbers of the strands after a crossing has been added: the darts of the new crossing have
the numbers `x`, `y`, `x` and `y`. -/
theorem HasStrands.exists_attach (hA : A.IsWellFormed) {r x y : ℕ} {l : List ℕ} (hr : r ≤ 4)
    (h : A.HasStrands (([x, y, x, y].take r).reverse ++ l)) (b : Bool) :
    ∃ f, (A.attach r b).IsColouring f ∧ f (4 * A.size) = x ∧ f (4 * A.size + 1) = y ∧
      (A.attach r b).rim.map f = [x, y, x, y].drop r ++ l := by
  obtain ⟨f, hf, hL⟩ := h
  have hlen : r ≤ A.rim.length := by
    have := congrArg List.length hL
    simp at this
    lia
  set n := 4 * A.size with hn
  let f' : ℕ → ℕ := fun d => if d < n then f d else if (d - n) % 2 = 0 then x else y
  have hold : ∀ d < n, f' d = f d := fun d hd => if_pos hd
  have hnew : ∀ i, f' (n + i) = if i % 2 = 0 then x else y := fun i => by
    simp only [f', if_neg (not_lt.2 (Nat.le_add_right n i)), Nat.add_sub_cancel_left]
  have hnew' : (List.range' n 4).map f' = [x, y, x, y] := by
    change [f' (n + 0), f' (n + 1), f' (n + 2), f' (n + 3)] = _
    rw [hnew, hnew, hnew, hnew]
    rfl
  have hmap : ∀ m : List ℕ, (∀ d ∈ m, d < n) → m.map f' = m.map f := fun m hm =>
    List.map_congr_left fun d hd => hold d (hm d hd)
  have htake : (A.rim.take r).map f = ([x, y, x, y].take r).reverse := by
    rw [List.map_take, hL, List.take_left' (by simp; omega)]
  have hdrop : (A.rim.drop r).map f = l := by
    rw [List.map_drop, hL, List.drop_left' (by simp; omega)]
  refine ⟨f', ⟨fun c hc => ?_, fun e he => ?_⟩, hnew 0, hnew 1, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h1 | rfl
    · rw [hold _ (by omega), hold _ (by omega), hold _ (by omega), hold _ (by omega)]
      exact hf.opposite c h1
    · have h0 := hnew 0
      rw [add_zero] at h0
      exact ⟨(hnew 2).trans h0.symm, (hnew 3).trans (hnew 1).symm⟩
  · rcases List.mem_append.1 he with he | he
    · rw [hold _ (hA.edge_lt e he).1, hold _ (hA.edge_lt e he).2]
      exact hf.edge e he
    · refine List.forall_mem_zip_of_map_eq ?_ e he
      have e1 : List.range' n r = (List.range' n 4).take r := by interval_cases r <;> rfl
      rw [hmap _ fun d hd => hA.rim_lt d (List.mem_of_mem_take hd), htake, List.map_reverse, e1,
        List.map_take, hnew']
  · change (List.range' (n + r) (4 - r) ++ A.rim.drop r).map f' = _
    rw [List.map_append, hmap _ fun d hd => hA.rim_lt d (List.mem_of_mem_drop hd), hdrop, ← hnew',
      ← List.map_drop, List.drop_range', mul_one]

/-- A disc with a closed curve is no part of a knot diagram, if other strands end on its rim. -/
theorem IsColouring.shrinks {f : ℕ → ℕ} (hf : A.IsColouring f) (hA : A.IsGrown k) {d d' : ℕ}
    (hd : d < 4 * A.size) (hd' : d' < 4 * A.size) (hne : f d' ≠ f d)
    (hrim : ∀ e ∈ A.rim, f e ≠ f d) : A.Shrinks := by
  rintro K B ⟨P, o, φ, ψ, hK, hAB, -⟩
  have hφ := hAB.left
  -- the places on the closed curve
  let Z : P.Dart → Prop := fun δ => ∃ e < 4 * A.size, φ e = δ ∧ f e = f d
  have hZ : ∀ δ, Z δ → Z (P.edge δ) ∧ Z (P.opp δ) := by
    rintro _ ⟨e, he, rfl, h⟩
    constructor
    · rcases hA.mem_rim_or_edge he with h1 | ⟨a, ha, rfl | rfl⟩
      · exact absurd h (hrim e h1)
      · exact ⟨_, (hφ.edge_lt a ha).2, (hφ.edge a ha).symm, (hf.edge a ha).symm.trans h⟩
      · refine ⟨_, (hφ.edge_lt a ha).1, ?_, (hf.edge a ha).trans h⟩
        rw [← hφ.edge a ha, P.edge_edge]
    · obtain ⟨h1, h2⟩ := hf.opposite (e / 4) (by lia)
      have h3 := hφ.turn (e / 4) (by omega)
      have h4 := hφ.eq_turn he
      have h5 : (2 : ZMod 4) + 2 = 0 := rfl
      obtain ⟨j, hj⟩ : ∃ j, e % 4 = j := ⟨_, rfl⟩
      have hj4 : j < 4 := by lia
      rw [hj] at h4
      rw [h4, PD.opp]
      interval_cases j
      · exact ⟨4 * (e / 4) + 2, by lia, by simpa using h3 2 (by norm_num), by
          rw [h1, ← h, show 4 * (e / 4) = e by lia]⟩
      · refine ⟨4 * (e / 4) + 3, by lia, ?_, by rw [h2, ← h, show 4 * (e / 4) + 1 = e by lia]⟩
        rw [h3 3 (by norm_num), add_assoc]
        rfl
      · refine ⟨4 * (e / 4), by lia, ?_, by rw [← h1, ← h, show 4 * (e / 4) + 2 = e by lia]⟩
        rw [add_assoc, Nat.cast_ofNat, h5, add_zero]
      · refine ⟨4 * (e / 4) + 1, by omega, ?_, by
          rw [← h2, ← h, show 4 * (e / 4) + 3 = e by lia]⟩
        rw [h3 1 (by norm_num), add_assoc]
        rfl
  have hcard : Fintype.card P.Component = 1 := P.card_component.trans hK.numComponents_eq
  have h1 : P.componentOf (φ d) = P.componentOf (φ d') :=
    (Fintype.card_le_one_iff_subsingleton.1 hcard.le).elim _ _
  have h3 : ∀ a b, P.componentSetoid.r a b → (Z a ↔ Z b) := fun a b h => by
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact ⟨fun h => (hZ _ h).1, fun h => P.edge_edge a ▸ (hZ _ h).1⟩
      · exact ⟨fun h => (hZ _ h).2, fun h => P.opp_opp a ▸ (hZ _ h).2⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨e, he, h4, h5⟩ := (h3 _ _ (Quotient.exact (Sum.inl_injective h1))).1 ⟨d, hd, rfl, rfl⟩
  rw [hφ.eq_of_apply_eq he hd' h4] at h5
  exact hne h5

/-- If a crossing joins the two ends of one strand, a closed curve arises. -/
theorem HasStrands.shrinks_attach (hA : A.IsGrown k) {x y : ℕ} {l : List ℕ}
    (h : A.HasStrands (x :: y :: x :: l)) (h3 : 3 < A.rim.length) (hx : x ∉ y :: l) (b : Bool) :
    (A.attach 3 b).Shrinks := by
  obtain ⟨f, hf, h0, h1, hrim⟩ := HasStrands.exists_attach hA.isWellFormed (r := 3) (by norm_num)
    (show A.HasStrands (([x, y, x, y].take 3).reverse ++ l) from h) b
  refine hf.shrinks ((hA.mono (le_max_left k _)).attach (by norm_num) (by norm_num) h3 b
    (le_max_right _ _)) (d := 4 * A.size) (d' := 4 * A.size + 1) ?_ ?_ ?_ fun e he hex => ?_
  · change _ < 4 * (A.size + 1)
    lia
  · change _ < 4 * (A.size + 1)
    lia
  · rw [h0, h1]
    rintro rfl
    exact hx List.mem_cons_self
  · have := List.mem_map_of_mem (f := f) he
    rw [hrim, hex, h0] at this
    exact hx this

/-- The numbers of the strands at the arcs on the rim after the letter for a crossing. -/
def strandsAfter (L : List ℕ) (i : ℕ) : List ℕ :=
  match i % 6 / 2, L.rotate (i / 6) with
  | 0, a :: l => [L.sum + 1, a, L.sum + 1] ++ l
  | 1, a :: c :: l => c :: a :: l
  | _, a :: y :: x :: l => (y :: l).map fun t => if t = a then x else t
  | _, _ => []

/-- The strands after the letter for a crossing. -/
theorem HasStrands.act (hA : A.IsWellFormed) (h : A.HasStrands L) (h3 : 3 ≤ A.rim.length) (i : ℕ) :
    (A.act i).HasStrands (strandsAfter L i) := by
  have hl : L.length = A.rim.length := by
    obtain ⟨f, -, rfl⟩ := h
    rw [List.length_map]
  have h1 := h.rotate (i / 6)
  have hA' := hA.rotate (i / 6)
  obtain ⟨a, y, x, l, hL⟩ : ∃ a y x l, L.rotate (i / 6) = a :: y :: x :: l := by
    have h4 : 3 ≤ (L.rotate (i / 6)).length := by rw [List.length_rotate, hl]; exact h3
    match L.rotate (i / 6), h4 with
    | a :: y :: x :: l, _ => exact ⟨a, y, x, l, rfl⟩
  rw [hL] at h1
  unfold strandsAfter Disc.act
  rw [hL]
  have key : ∀ {r x y : ℕ} {l : List ℕ}, r ≤ 4 →
      (A.rotate (i / 6)).HasStrands (([x, y, x, y].take r).reverse ++ l) →
      ((A.rotate (i / 6)).attach r (i % 2 == 1)).HasStrands ([x, y, x, y].drop r ++ l) :=
    fun hr h => by
      obtain ⟨f, hf, -, -, h⟩ := h.exists_attach hA' hr (i % 2 == 1)
      exact ⟨f, hf, h⟩
  obtain ⟨r, hr⟩ : ∃ r, i % 6 / 2 = r := ⟨_, rfl⟩
  have hr3 : r < 3 := by lia
  rw [hr]
  interval_cases r
  · exact key (r := 1) (x := a) (y := L.sum + 1) (by norm_num) h1
  · exact key (r := 2) (x := y) (y := a) (by norm_num) h1
  · have h2 := h1.map fun t => if t = a then x else t
    simp only [List.map_cons, if_true] at h2
    have h3 : (if x = a then x else x) = x := by simp
    rw [h3] at h2
    exact key (r := 3) (x := x) (y := if y = a then x else y) (by norm_num) h2

/-- Where the first list has equal numbers, the second one has equal numbers, too. -/
def Refines (M M' : List ℕ) : Prop :=
  M.length = M'.length ∧ ∀ e ∈ M.zip M', ∀ e' ∈ M.zip M', e.1 = e'.1 → e.2 = e'.2

instance (M M' : List ℕ) : Decidable (Refines M M') := by unfold Refines; infer_instance

/-- Only the places with equal numbers matter. -/
theorem HasStrands.of_refines (h : A.HasStrands L) {L' : List ℕ} (hL : Refines L L') :
    A.HasStrands L' := by
  classical
  let g : ℕ → ℕ := fun t => if h : ∃ e ∈ L.zip L', e.1 = t then h.choose.2 else 0
  have hg : ∀ e ∈ L.zip L', g e.1 = e.2 := fun e he => by
    have h1 : ∃ e' ∈ L.zip L', e'.1 = e.1 := ⟨e, he, rfl⟩
    simp only [g, dif_pos h1]
    exact hL.2 _ h1.choose_spec.1 _ he h1.choose_spec.2
  have h1 : L.map g = L' := by
    conv_lhs => rw [← List.map_fst_zip hL.1.le, List.map_map]
    conv_rhs => rw [← List.map_snd_zip hL.1.ge]
    exact List.map_congr_left hg
  exact h1 ▸ h.map g

/-- The letter joins the two ends of one strand. -/
def closesUp (L : List ℕ) (i : ℕ) : Bool :=
  if i < 48 then
    i % 6 / 2 == 2 && match L.rotate (i / 6) with
      | x :: y :: z :: l => x == z && !(y :: l).contains x
      | _ => false
  else match L.rotate (i / 2 - 24) with
    | x :: y :: l => x == y && !l.contains x
    | _ => false

/-- A letter that joins the two ends of one strand makes no part of a knot diagram. -/
theorem HasStrands.shrinks_step (hA : A.IsGrown k) (h : A.HasStrands L) (h4 : 4 ≤ A.rim.length)
    {i : ℕ} (hi : CanRead A.rim.length i) (hL : closesUp L i = true) : (A.step i).Shrinks := by
  have hl : L.length = A.rim.length := by
    obtain ⟨f, -, rfl⟩ := h
    rw [List.length_map]
  rcases hi with ⟨hi, -⟩ | ⟨hi, hi', h8⟩
  · rw [closesUp, if_pos hi, Bool.and_eq_true, beq_iff_eq] at hL
    rw [step_of_lt A hi, Disc.act, hL.1]
    have h1 := h.rotate (i / 6)
    have h5 := hL.2
    generalize L.rotate (i / 6) = M at h1 h5
    match M, h5 with
    | x :: y :: z :: l, h5 =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h5
      obtain ⟨rfl, h5⟩ := h5
      exact h1.shrinks_attach (hA.rotate _) (by rw [length_rim_rotate]; lia) h5 _
  · rw [closesUp, if_neg (not_lt.2 hi)] at hL
    rw [step_of_le A hi]
    set g := 6 * (i / 2 - 24) + i % 2 with hg
    have hg6 : g / 6 = i / 2 - 24 := by omega
    have hg2 : g % 6 / 2 = 0 := by omega
    have h1 := h.act hA.isWellFormed (by lia) g
    have hA' : (A.act g).IsGrown (max k 10) := (hA.mono (le_max_left k 10)).act h4 (by
      rw [h8, hg2]
      exact le_max_right k 10)
    have h10 : (A.act g).rim.length = 10 := by rw [length_rim_act (by omega), h8, hg2]
    have hsum : ∀ x ∈ L.rotate (i / 2 - 24), x ≤ L.sum := fun x hx =>
      List.single_le_sum (fun _ _ => Nat.zero_le _) x (List.mem_rotate.1 hx)
    rw [strandsAfter, hg2, hg6] at h1
    generalize L.rotate (i / 2 - 24) = M at h1 hL hsum
    match M, hL with
    | x :: y :: l, hL =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hL
      obtain ⟨rfl, hL⟩ := hL
      have hx := hsum x List.mem_cons_self
      rw [Disc.act, show (11 - i % 2) / 6 = 1 by lia, show (11 - i % 2) % 6 / 2 + 1 = 3 by lia]
      refine (h1.rotate 1).shrinks_attach (hA'.rotate 1) (by rw [length_rim_rotate]; lia)
        (l := l ++ [L.sum + 1]) ?_ _
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      exact ⟨by lia, hL, by omega⟩

/-- The strands after a word of crossings. -/
theorem HasStrands.foldl : ∀ {w : List ℕ} {A : Disc} {L : List ℕ}, A.HasStrands L →
    A.IsWellFormed → Fits A.rim.length w → (w.foldl Disc.act A).HasStrands (w.foldl strandsAfter L)
  | [], _, _, h, _, _ => h
  | i :: w, A, L, h, hA, hw => HasStrands.foldl (w := w) (A := A.act i) (L := strandsAfter L i)
      (h.act hA hw.1 i) (hA.act i) (by rw [length_rim_act hw.1]; exact hw.2)

end Disc

namespace DiscTable

/-- **The strands of all classes of a table**, if they are right for the first class and follow from
each other along the roots. -/
theorem IsRooted.hasStrands {T : DiscTable} {level : ℕ → ℕ} (h : T.IsRooted level) (hT : T.IsSized)
    {L : ℕ → List ℕ}
    (h0 : ∀ c, T.root c ≠ 0 → c ≤ T.root c / 64 → T.base.HasStrands (L c))
    (hL : ∀ c, T.root c ≠ 0 → T.root c / 64 < c →
      Refines ((spell (T.root c % 64)).foldl strandsAfter (L (T.root c / 64))) (L c)) (c : ℕ)
    (hc : T.root c ≠ 0) : (T.disc c).HasStrands (L c) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    have h1 := (h c hc).2
    rw [disc]
    by_cases h2 : T.root c / 64 < c
    · rw [if_pos h2] at h1
      rw [dif_pos h2]
      refine HasStrands.of_refines ?_ (hL c hc h2)
      exact (ih _ h2 h1.1).foldl (hT.isWellFormed h1.1) ((hT _ h1.1).1 ▸ fits_spell h1.2.1)
    · rw [dif_neg h2]
      exact h0 c hc (not_lt.1 h2)

end DiscTable

end RefinedNotions.JonesUnknot

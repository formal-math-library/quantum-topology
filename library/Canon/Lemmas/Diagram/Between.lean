/-
Two large parts of a diagram with few crossings between them.
-/
import Canon.Lemmas.Diagram.Ring
import Canon.Lemmas.Diagram.Walks

/-!
# Two large parts of a diagram

Let two large parts of a prime diagram have six ends each, and let them be as large as parts with at
most six ends can be.  If a few crossings are left, then the diagram is explored by a walk through
its sketches: at the end of each way some union of pieces has too few open ends, or all arcs are
known.

## Main definitions

* `RefinedNotions.Sketch.isRuledOut`: a union of pieces has too few open ends.
* `RefinedNotions.Sketch.betweenLeaf`: the test at the end of a way.

## Main results

* `RefinedNotions.Sketch.IsDrawn.of_isRuledOut`: what follows if a union has too few open ends.
* `RefinedNotions.Sketch.IsDrawn.exists_of_walk`: what follows if a walk comes to its ends.
-/

open Diagram

namespace RefinedNotions

namespace Sketch

/-- The number of ends of the pieces with the bits `U`, if `E` are the numbers of ends of all
pieces. -/
def endSum (E : List ℕ) (U : ℕ) : ℕ :=
  E.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun e _ f U =>
    (Nat.beq (Nat.mod U 2) 1).rec (f (Nat.div U 2)) (Nat.add e (f (Nat.div U 2)))) U

/-- What is left of `e` ends when those of the arcs between pieces with the bits `U` are taken
away. -/
def openEnds (U : ℕ) (M : List ℕ) (e : ℕ) : ℕ :=
  M.rec (motive := fun _ => ℕ → ℕ) (fun e => e)
    (fun m _ f e => (Nat.beq (Nat.land m U) m).rec (f e) (f (Nat.sub e 2))) e

/-- The union of the pieces with the bits `U` has too few open ends.  There are `k` pieces of at
most `q + 2`, and the large ones have the numbers `0` and `b`. -/
def isRuledOut (E : List ℕ) (b m q k : ℕ) (M : List ℕ) (U : ℕ) : Bool :=
  bif Nat.ble k (q + 2) then
    FastDecide.withValue (openEnds U M (endSum E U)) fun e => Nat.blt U (Nat.pow 2 k) &&
    bif Nat.beq (Nat.mod U 2) 0 then
      bif Nat.beq (Nat.mod (Nat.div U (Nat.pow 2 b)) 2) 0 then
        Nat.ble e 2 && !Nat.beq U 0
      else
        Nat.ble e 4 || (Nat.ble e 6 &&
          !Nat.beq U (Nat.pow 2 b) && !Nat.beq (Nat.lor U 1) (Nat.pow 2 (q + 2) - 1))
    else
      bif Nat.beq (Nat.mod (Nat.div U (Nat.pow 2 b)) 2) 0 then
        Nat.ble e 4 || (Nat.ble e 6 &&
          !Nat.beq U 1 && !Nat.beq (Nat.lor U (Nat.pow 2 b)) (Nat.pow 2 (q + 2) - 1))
      else
        (Nat.ble e 2 && !Nat.beq U (Nat.pow 2 (q + 2) - 1)) ||
          (Nat.ble e m && Nat.beq U (Nat.lor (Nat.pow 2 b) 1))
  else true

theorem endSum_cons (e : ℕ) (E : List ℕ) (U : ℕ) :
    endSum (e :: E) U = (if U % 2 = 1 then e else 0) + endSum E (U / 2) := by
  change ((Nat.beq (U % 2) 1).rec (endSum E (U / 2)) (e + endSum E (U / 2)) : ℕ) = _
  rcases Nat.mod_two_eq_zero_or_one U with h | h <;> rw [h]
  exacts [(Nat.zero_add _).symm, rfl]

theorem openEnds_cons (U m : ℕ) (M : List ℕ) (e : ℕ) :
    openEnds U (m :: M) e = openEnds U M (if m &&& U = m then e - 2 else e) := by
  change ((Nat.beq (m &&& U) m).rec (openEnds U M e) (openEnds U M (e - 2)) : ℕ) = _
  by_cases h : m &&& U = m
  · rw [if_pos h, Nat.beq_eq.mpr h]
  · rw [if_neg h, Bool.eq_false_iff.2 fun h1 => h (Nat.beq_eq.mp h1)]

theorem total_le_endSum {l : List Piece} {E : List ℕ} (h : l.map Piece.ends <+: E) (U : ℕ) :
    Piece.total Piece.ends l U ≤ endSum E U := by
  induction l generalizing E U with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    obtain ⟨E', rfl⟩ := h
    rw [Piece.total, List.map_cons, List.cons_append, endSum_cons]
    exact Nat.add_le_add_left (ih ⟨E', rfl⟩ (U / 2)) _

theorem joinBits_and_eq_iff {x y U : ℕ} :
    joinBits x y &&& U = joinBits x y ↔ (U.testBit (x / 16) && U.testBit (y / 16)) = true := by
  rw [show joinBits x y = 2 ^ (x / 16) ||| 2 ^ (y / 16) from rfl]
  generalize x / 16 = v, y / 16 = w
  constructor
  · intro h
    have h1 := congrArg (fun x => x.testBit v) h
    have h2 := congrArg (fun x => x.testBit w) h
    simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_self] using And.intro h1 h2
  · intro h
    rw [Bool.and_eq_true] at h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases h1 : v = i
    · subst h1
      simp [h.1]
    · by_cases h2 : w = i
      · subst h2
        simp [h.2]
      · simp [h1, h2]

theorem total_eq_sum {f : Piece → ℕ} {l : List Piece} {U : ℕ}
    (h : ∀ v < l.length, U.testBit v = true) : Piece.total f l U = (l.map f).sum := by
  induction l generalizing U with
  | nil => rfl
  | cons p l ih =>
    have h1 := h 0 (by simp)
    rw [Nat.testBit_zero, decide_eq_true_eq] at h1
    rw [Piece.total, if_pos h1, List.map_cons, List.sum_cons, ih fun v hv => ?_]
    rw [← Nat.testBit_succ]
    exact h _ (by simpa using hv)

theorem openEnds_eq (s : Sketch) (U e : ℕ) :
    openEnds U (s.arcs.map fun a => joinBits a.1 a.2) e = e - 2 * s.inner U := by
  rw [inner]
  induction s.arcs generalizing e with
  | nil => rfl
  | cons a A ih =>
    rw [List.map_cons, openEnds_cons, List.countP_cons, ih, if_congr joinBits_and_eq_iff rfl rfl]
    split_ifs <;> lia

variable {D : PD} {s : Sketch} {V : ℕ → Set D.Crossing} {φ : ℕ → D.Dart} {S B : Set D.Crossing}
  {q b m p U : ℕ} {E : List ℕ} {C : List (List (ℕ × ℕ))} {P : Prop}

/-- Every crossing belongs to one of the pieces with the bits `U` only if all pieces are known and
`U` has the bits of all of them. -/
theorem IsDrawn.eq_of_unionOf_eq_univ (h : s.IsDrawn D V φ) (hpos : ∀ p ∈ s.pieces, 0 < p.size)
    (hn : (s.pieces.map Piece.size).sum + (q + 2) = D.numCrossings + s.pieces.length)
    (hU : U < 2 ^ s.pieces.length) (h1 : unionOf s.pieces.length V U = Set.univ) :
    U = 2 ^ (q + 2) - 1 := by
  have h2 : ∀ v < s.pieces.length, U.testBit v = true := by
    intro v hv
    have h3 := h.ncard_eq v s.pieces[v] (List.getElem?_eq_getElem hv)
    obtain ⟨c, hc⟩ := (Set.ncard_pos (Set.toFinite _)).1 (h3 ▸ hpos _ (List.getElem_mem hv))
    obtain ⟨w, hw, hwU, hcw⟩ := (h1 ▸ Set.mem_univ c : c ∈ unionOf s.pieces.length V U)
    rwa [h.eq_of_mem v hv w hw c hc hcw]
  have h3 := h.ncard_unionOf U
  rw [h1, total_eq_sum h2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  have h4 : s.pieces.length = q + 2 := by omega
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_two_pow_sub_one]
  rcases lt_or_ge i (q + 2) with hi | hi
  · rw [h2 i (h4 ▸ hi), decide_eq_true hi]
  · rw [decide_eq_false (not_lt.2 hi)]
    exact Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right two_pos (h4 ▸ hi)))

/-- A union of pieces with too few open ends does not occur, or few arcs lead out of the large
pieces together. -/
theorem IsDrawn.of_isRuledOut (h : s.IsDrawn D V φ) (hD : D.IsPrime) (h0 : V 0 = S) (hb : V b = B)
    (hbs : b < s.pieces.length)
    (hE : s.pieces.length ≤ q + 2 → s.pieces.map Piece.ends <+: E)
    (hpos : ∀ p ∈ s.pieces, 0 < p.size)
    (hn : (s.pieces.map Piece.size).sum + (q + 2) = D.numCrossings + s.pieces.length)
    (hS4 : 4 < D.numOut S) (hB4 : 4 < D.numOut B)
    (hS : ∀ X, S ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ)
    (hB : ∀ X, B ⊂ X → Disjoint X S → D.numOut X ≤ 6 → X = Sᶜ)
    (hm : D.numOut (S ∪ B) ≤ m → P)
    (hU : isRuledOut E b m q s.pieces.length (s.arcs.map fun a => joinBits a.1 a.2) U = true) :
    P := by
  rw [isRuledOut] at hU
  have hk : s.pieces.length ≤ q + 2 := by
    have h1 := h.ncard_unionOf (2 ^ s.pieces.length - 1)
    have h2 := Set.ncard_le_ncard (Set.subset_univ
      (unionOf s.pieces.length V (2 ^ s.pieces.length - 1)))
    rw [h1, total_eq_sum fun v hv => by rw [Nat.testBit_two_pow_sub_one, decide_eq_true hv],
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
    omega
  rw [show Nat.ble s.pieces.length (q + 2) = true from Nat.ble_eq.mpr hk, cond_true,
    FastDecide.withValue_eq, Bool.and_eq_true] at hU
  obtain ⟨hU1, hU2⟩ := hU
  have hU1 : U < 2 ^ s.pieces.length := by simpa using hU1
  set k := s.pieces.length
  set X := unionOf k V U with hXdef
  have he : D.numOut X ≤ openEnds U (s.arcs.map fun a => joinBits a.1 a.2) (endSum E U) := by
    rw [openEnds_eq]
    have h1 : D.numOut X + 2 * s.inner U ≤ _ := h.numOut_le U
    have h2 := total_le_endSum (hE hk) U
    lia
  set e := openEnds U (s.arcs.map fun a => joinBits a.1 a.2) (endSum E U)
  have hk0 : 0 < k := (Nat.zero_le b).trans_lt hbs
  have hV : ∀ v < k, (V v).Nonempty := fun v hv => (Set.ncard_pos (Set.toFinite _)).1
    (h.ncard_eq v s.pieces[v] (List.getElem?_eq_getElem hv) ▸ hpos _ (List.getElem_mem hv))
  have hX : ∀ {W v : ℕ} {c : D.Crossing}, v < k → c ∈ V v →
      (c ∈ unionOf k V W ↔ W.testBit v = true) := fun {W v c} hv hc =>
    ⟨fun ⟨w, hw, hwW, hcw⟩ => h.eq_of_mem v hv w hw c hc hcw ▸ hwW, fun hW => ⟨v, hv, hW, hc⟩⟩
  have hfull := fun {W : ℕ} => h.eq_of_unionOf_eq_univ (U := W) hpos hn
  have hs0 : U.testBit 0 = decide (U % 2 = 1) := Nat.testBit_zero U
  have hsb : U.testBit b = decide (U / 2 ^ b % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have h4 : ∀ Y : Set D.Crossing, Y.Nonempty → D.numOut Y ≤ 2 → Y = Set.univ := fun Y hY hY2 => by
    by_contra hne
    have := hD.four_le_numOut hY (Set.nonempty_compl.2 hne)
    lia
  have key : ∀ u < k, ∀ w < k, U.testBit u = true → U.testBit w = false → 4 < D.numOut (V u) →
      4 < D.numOut (V w) →
      (∀ X, V u ⊂ X → Disjoint X (V w) → D.numOut X ≤ 6 → X = (V w)ᶜ) →
      e ≤ 4 ∨ e ≤ 6 ∧ U ≠ 2 ^ u ∧ U ||| 2 ^ w ≠ 2 ^ (q + 2) - 1 → False := by
    intro u hu w hw hUu hUw hu4 hw4 hX' h5
    have h6 : X = V u ∨ X = (V w)ᶜ := by
      refine (Set.eq_or_ssubset_of_subset fun c hc => (hX hu hc).2 hUu).imp Eq.symm fun h6 =>
        hX' X h6 (Set.disjoint_right.2 fun c hc h7 => ?_) (he.trans (by lia))
      rw [hX hw hc, hUw] at h7
      exact Bool.false_ne_true h7
    rcases h6 with h6 | h6
    · rcases h5 with h5 | ⟨-, h5, -⟩
      · rw [h6] at he
        lia
      · refine h5 (Nat.eq_of_testBit_eq fun i => ?_)
        rw [Nat.testBit_two_pow]
        rcases eq_or_ne u i with rfl | hui
        · rw [hUu, decide_eq_true rfl]
        rw [decide_eq_false hui, Bool.eq_false_iff]
        intro h7
        rcases lt_or_ge i k with hi | hi
        · obtain ⟨c, hc⟩ := hV i hi
          exact hui (h.eq_of_mem u hu i hi c (h6 ▸ (hX hi hc).2 h7) hc)
        · rw [Nat.testBit_lt_two_pow (hU1.trans_le (Nat.pow_le_pow_right two_pos hi))] at h7
          exact Bool.false_ne_true h7
    · rcases h5 with h5 | ⟨-, -, h5⟩
      · rw [h6, PD.numOut_compl] at he
        lia
      · refine h5 (hfull (Nat.or_lt_two_pow hU1 (Nat.pow_lt_pow_right one_lt_two hw))
          (Set.eq_univ_of_forall fun c => ?_))
        by_cases hc : c ∈ V w
        · exact ⟨w, hw, by simp, hc⟩
        · obtain ⟨v, hv, hUv, hcv⟩ : c ∈ X := h6 ▸ hc
          exact ⟨v, hv, by simp [hUv], hcv⟩
  have hbeq : ∀ a c : ℕ, Nat.beq a c = decide (a = c) := fun a c =>
    Bool.eq_iff_iff.2 (by rw [Nat.beq_eq, decide_eq_true_eq])
  have hne : ∀ {a c : ℕ}, (!Nat.beq a c) = true → a ≠ c := fun h' => by simpa [hbeq] using h'
  have hle : ∀ {a c : ℕ}, Nat.ble a c = true → a ≤ c := Nat.ble_eq.mp
  have hU0 : ∀ i < 2, U % 2 = i → Nat.beq (Nat.mod U 2) 0 = Nat.beq i 0 := fun i _ h' =>
    congrArg (Nat.beq · 0) h'
  have hUb : ∀ i < 2, U / 2 ^ b % 2 = i →
      Nat.beq (Nat.mod (Nat.div U (Nat.pow 2 b)) 2) 0 = Nat.beq i 0 := fun i _ h' =>
    congrArg (Nat.beq · 0) h'
  rcases Nat.mod_two_eq_zero_or_one U with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (U / 2 ^ b) with h2 | h2 <;>
    rw [hU0 _ (by lia) h1, hUb _ (by lia) h2] at hU2 <;>
    rw [h1] at hs0 <;> rw [h2] at hsb
  · -- none of the large pieces
    obtain ⟨h3, h5⟩ := (Bool.and_eq_true_iff.1 hU2)
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (hne h5)
    have hik : i < k := by
      by_contra hik
      rw [Nat.testBit_lt_two_pow (hU1.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hik)))] at hi
      exact Bool.false_ne_true hi
    obtain ⟨c, hc⟩ := hV i hik
    obtain ⟨c', hc'⟩ := hV 0 hk0
    have h6 := (hX hk0 hc').1 (h4 X ⟨c, (hX hik hc).2 hi⟩ (he.trans (hle h3)) ▸ Set.mem_univ c')
    rw [hs0] at h6
    simp at h6
  · exact (key b hbs 0 hk0 hsb hs0 (hb ▸ hB4) (h0 ▸ hS4) (by rwa [h0, hb]) (by
      simpa [hbeq, and_assoc] using hU2)).elim
  · exact (key 0 hk0 b hbs hs0 hsb (h0 ▸ hS4) (hb ▸ hB4) (by rwa [h0, hb]) (by
      simpa [hbeq, and_assoc] using hU2)).elim
  · have h3 : e ≤ 2 ∧ U ≠ 2 ^ (q + 2) - 1 ∨ e ≤ m ∧ U = 2 ^ b ||| 1 := by
      simpa [hbeq] using hU2
    rcases h3 with ⟨h3, h5⟩ | ⟨h3, h5⟩
    · obtain ⟨c, hc⟩ := hV 0 hk0
      exact (h5 (hfull hU1 (h4 X ⟨c, (hX hk0 hc).2 (by simp [hs0])⟩ (he.trans h3)))).elim
    · refine hm ((le_of_eq (congrArg D.numOut ?_)).trans (he.trans h3))
      ext c
      constructor
      · rintro (hc | hc)
        · exact (hX hk0 (h0 ▸ hc)).2 (by simp [hs0])
        · exact (hX hbs (hb ▸ hc)).2 (by simp [hsb])
      · rintro ⟨v, hv, hUv, hc⟩
        rw [h5, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at hUv
        rcases hUv with rfl | rfl
        · exact Or.inr (hb ▸ hc)
        · exact Or.inl (h0 ▸ hc)

/-- Whether the arcs `A` are listed in `C`. -/
def isListed (C : List (List (ℕ × ℕ))) (A : List (ℕ × ℕ)) : Bool :=
  FastDecide.anyOf C <| FastDecide.eqList (fun a b => Nat.beq a.1 b.1 && Nat.beq a.2 b.2) A

theorem isListed_iff {A : List (ℕ × ℕ)} : isListed C A = true ↔ A ∈ C := by
  simp [isListed, FastDecide.anyOf_iff, FastDecide.eqList_iff, Prod.ext_iff]

/-- The end of a way: a union of pieces has too few open ends, or all arcs are known and they are
listed in `C`. -/
def betweenLeaf (E : List ℕ) (b m q : ℕ) (C : List (List (ℕ × ℕ))) (k : ℕ) (A : List (ℕ × ℕ))
    (M : List ℕ) (H : List (List ℕ)) (p : ℕ) : ℕ :=
  FastDecide.withValue (Nat.mod p 1024) fun U =>
    bif Nat.beq U 0 then
      bif isListed C A && FastDecide.allOf H List.isEmpty then Nat.div p 1024 else 0
    else bif isRuledOut E b m q k M U then Nat.div p 1024 else 0

theorem betweenLeaf_zero (E : List ℕ) (b m q : ℕ) (C : List (List (ℕ × ℕ))) (k : ℕ)
    (A : List (ℕ × ℕ)) (M : List ℕ) (H : List (List ℕ)) : betweenLeaf E b m q C k A M H 0 = 0 := by
  change (bif isListed C A && FastDecide.allOf H List.isEmpty then 0 else 0) = 0
  exact Bool.cond_self _ _

/-- The end of a way means that few arcs lead out of the large pieces together, or that all arcs are
known and listed in `C`. -/
theorem IsDrawn.of_betweenLeaf (h : s.IsDrawn D V φ) (hD : D.IsPrime) (h0 : V 0 = S) (hb : V b = B)
    (hbs : b < s.pieces.length) (hE : s.pieces.length ≤ q + 2 → s.pieces.map Piece.ends <+: E)
    (hpos : ∀ p ∈ s.pieces, 0 < p.size)
    (hn : (s.pieces.map Piece.size).sum + (q + 2) = D.numCrossings + s.pieces.length)
    (hS4 : 4 < D.numOut S) (hB4 : 4 < D.numOut B)
    (hS : ∀ X, S ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ)
    (hB : ∀ X, B ⊂ X → Disjoint X S → D.numOut X ≤ 6 → X = Sᶜ)
    (hw : betweenLeaf E b m q C s.pieces.length s.arcs (s.arcs.map fun a => joinBits a.1 a.2)
      s.holes p ≠ 0) :
    D.numOut (S ∪ B) ≤ m ∨ s.arcs ∈ C ∧ s.holes.flatten = [] := by
  rw [betweenLeaf, FastDecide.withValue_eq] at hw
  cases h1 : Nat.beq (Nat.mod p 1024) 0 with
  | true =>
    rw [h1, cond_true] at hw
    cases h2 : isListed C s.arcs && FastDecide.allOf s.holes List.isEmpty with
    | true =>
      rw [Bool.and_eq_true, isListed_iff, FastDecide.allOf_iff] at h2
      exact Or.inr ⟨h2.1, List.flatten_eq_nil_iff.2 fun l hl => List.isEmpty_iff.1 (h2.2 l hl)⟩
    | false =>
      rw [h2, cond_false] at hw
      exact absurd rfl hw
  | false =>
    rw [h1, cond_false] at hw
    cases h2 : isRuledOut E b m q s.pieces.length (s.arcs.map fun a => joinBits a.1 a.2)
      (Nat.mod p 1024) with
    | true => exact h.of_isRuledOut hD h0 hb hbs hE hpos hn hS4 hB4 hS hB Or.inl h2
    | false =>
      rw [h2, cond_false] at hw
      exact absurd rfl hw

/-- **The walk between two large pieces.**  If the instructions fit, then few arcs lead out of the
large pieces together, or all arcs are known and listed in `C`. -/
theorem IsDrawn.exists_of_walk (h : s.IsDrawn D V φ) (hD : D.IsPrime) (h0 : V 0 = S) (hb : V b = B)
    (hbs : b < s.pieces.length) {r n : ℕ} (hr : s.pieces.length + r = q + 2)
    (hpos : ∀ p ∈ s.pieces, 0 < p.size)
    (hn : (s.pieces.map Piece.size).sum + (q + 2) = D.numCrossings + s.pieces.length)
    (hS4 : 4 < D.numOut S) (hB4 : 4 < D.numOut B)
    (hS : ∀ X, S ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ)
    (hB : ∀ X, B ⊂ X → Disjoint X S → D.numOut X ≤ 6 → X = Sᶜ)
    (hE : s.pieces.map Piece.ends ++ List.replicate r 4 <+: E)
    (hw : walk (betweenLeaf E b m q C) n s.pieces.length s.arcs
      (s.arcs.map fun a => joinBits a.1 a.2) s.holes p ≠ 0) :
    D.numOut (S ∪ B) ≤ m ∨ ∃ (s' : Sketch) (V : _) (φ' : _) (j : ℕ), s'.IsDrawn D V φ' ∧ V 0 = S ∧
      V b = B ∧ (∀ q < 16 * s.pieces.length, φ' q = φ q) ∧
        s'.pieces = s.pieces ++ List.replicate j ⟨4, 1, true⟩ ∧ s'.arcs ∈ C ∧
          s'.holes.flatten = [] := by
  refine h.of_walk (L := s.pieces) (V₀ := V) (φ₀ := φ) (betweenLeaf_zero _ _ _ _ _)
    (fun s' V' φ' j p hs hV hφ hsp hp => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (j := 0)
    (List.append_nil _).symm hw
  have hlen : s'.pieces.length = s.pieces.length + j := by simp [hsp]
  have h0' := (hV 0 ((Nat.zero_le b).trans_lt hbs)).trans h0
  have hb' := (hV b hbs).trans hb
  refine (hs.of_betweenLeaf hD h0' hb' (by lia) (fun hj => List.IsPrefix.trans ?_ hE)
    (fun p hp => ?_) ?_ hS4 hB4 hS hB hp).imp id fun h7 =>
      ⟨s', V', φ', j, hs, h0', hb', hφ, hsp, h7⟩
  · obtain ⟨i, rfl⟩ : ∃ i, r = j + i := Nat.exists_eq_add_of_le (by lia)
    rw [hsp, List.map_append, List.map_replicate, List.replicate_add, ← List.append_assoc]
    exact List.prefix_append _ _
  · rw [hsp, List.mem_append, List.mem_replicate] at hp
    exact hp.elim (hpos p) fun h => h.2 ▸ one_pos
  · rw [hlen, hsp, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      smul_eq_mul, mul_one]
    lia

end Sketch

end RefinedNotions

/-
Functionals modulo two on coded chains: the generators whose differential meets them.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.CubeCode
import Canon.Knot.BallSurface.Proofs.Khovanov.StateTrie
import Canon.Other.Proofs.LinkHomology.Khovanov.MorseMoves
import Mathlib.Data.ZMod.Basic

/-!
# Coded functionals modulo two

The transpose of a merge is a split with the labels `1` and `x` exchanged, and conversely.  So a
move read backwards on complemented masks lists the generators whose differential meets a given
one.  A functional modulo two is a collection of codes, grouped by their states so that each
circle is walked once, and the generators that a group meets are counted in a trie.

## Main results

* `FarFloer.HaydenSundberg.groupTrie_count`.
-/

noncomputable section

open Canon Canon.LinkHomology Function
open Canon.LinkHomology.KhovanovGenerator (differentialCoeff edgeCoeff)

namespace FarFloer.HaydenSundberg

/-- The codes of a group: a state with masks of labellings. -/
def groupCodes (G : ℕ × List ℕ) : List Code := G.2.map fun o => (G.1, o)

/-- The circles through the slots of the list outside `seen`, each once. -/
def circleList (E n B : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | s :: ss, seen =>
    bif Nat.beq (Nat.land (Nat.shiftRight seen s) 1) 1 then circleList E n B ss seen
    else circleMask E n B s :: circleList E n B ss (Nat.lor seen (circleMask E n B s))

/-- The first mask of the list with the bit `s`, `0` if there is none. -/
def circleAt (cs : List ℕ) (s : ℕ) : ℕ :=
  List.rec 0 (fun c _ r => bif Nat.beq (Nat.land (Nat.shiftRight c s) 1) 1 then c else r) cs

/-- The masks of the group are labellings of the circles of its state. -/
def isValidGroup (E n f : ℕ) (G : ℕ × List ℕ) : Bool :=
  Nat.blt G.1 (2 ^ n) &&
    let cs := circleList E n G.1 (List.range (4 * n)) 0
    G.2.all fun o => Nat.blt o (2 ^ (4 * n + f)) &&
      cs.all fun c => Nat.beq (Nat.land o c) c || Nat.beq (Nat.land o c) 0

/-- The labellings at the state without `a` whose differential meets the masks `os` at `B`;
`cs` are the circles of `B`. -/
def coedgeImages (E n f B a : ℕ) (cs : List ℕ) : List ℕ → Option (List ℕ)
  | [] => some []
  | o :: os =>
    (moveImage (circleAt cs (4 * a)) (circleAt cs (4 * a + 2))
      (circleMask E n (clearBits B (2 ^ a)) (4 * a))
      (circleMask E n (clearBits B (2 ^ a)) (4 * a + 2)) (4 * a) (4 * a + 2) (4 * a + 2)
      (Nat.xor (2 ^ (4 * n + f) - 1) o)).bind fun L =>
        (coedgeImages E n f B a cs os).map (L.map (Nat.xor (2 ^ (4 * n + f) - 1)) ++ ·)

/-- The trie with the generators whose differential meets a group added. -/
def groupTrie (E n f : ℕ) (G : ℕ × List ℕ) : List ℕ → StateTrie → Option StateTrie
  | [], t => some t
  | a :: as, t =>
    if G.1.testBit a then
      (coedgeImages E n f G.1 a (circleList E n G.1 (List.range (4 * n)) 0) G.2).bind fun L =>
        (groupTrie E n f G as t).map (StateTrie.insert n (clearBits G.1 (2 ^ a)) L)
    else groupTrie E n f G as t

/-- The value of the functional on the coded chain `V`. -/
def parityPairing (F : List (List (ℕ × List ℕ))) (V : List (Code × ℤ)) : ℤ :=
  (F.map fun c => (c.map fun G => (G.2.map fun o =>
    ((V.filter fun u => Nat.beq u.1.1 G.1 && Nat.beq u.1.2 o).map (·.2)).sum).sum).sum).sum

variable {R : Type*} [CommRing R]

/-- The label `1` for `x` and `x` for `1`. -/
def flipLabel : KhovanovLabel → KhovanovLabel
  | .one => .x
  | .x => .one

theorem frobeniusComul_flip (a b c : KhovanovLabel) :
    frobeniusComul (0 : R) 0 (flipLabel a) (flipLabel b) (flipLabel c) =
      frobeniusMul 0 0 b c a := by
  cases a <;> cases b <;> cases c <;> simp [flipLabel, frobeniusComul, frobeniusMul]

theorem frobeniusMul_flip (a b c : KhovanovLabel) :
    frobeniusMul (0 : R) 0 (flipLabel a) (flipLabel b) (flipLabel c) =
      frobeniusComul 0 0 c a b := by
  cases a <;> cases b <;> cases c <;> simp [flipLabel, frobeniusComul, frobeniusMul]

/-- **The transpose of a move.**  Where the move backwards has an answer, the coefficient is that
of the move backwards on exchanged labels. -/
theorem frobeniusEdge_transpose {Z C C' : Type*} [DecidableEq C] [DecidableEq C'] {idx : Z → ℕ}
    {c : Z → C} {c' : Z → C'} {a b : Z} {l : C → KhovanovLabel} {l' : C' → KhovanovLabel}
    {s₀ s₂ t₀ t₂ o : ℕ} (hs₀ : IsCircleMask idx c' a s₀) (hs₂ : IsCircleMask idx c' b s₂)
    (ht₀ : IsCircleMask idx c a t₀) (ht₂ : IsCircleMask idx c b t₂) {L : List ℕ}
    (h : moveImage s₀ s₂ t₀ t₂ (idx a) (idx b) (idx b) o = some L) :
    frobeniusEdge R c c' a b a b l l' =
      frobeniusEdge R c' c a b a b (fun C => flipLabel (l' C)) (fun C => flipLabel (l C)) := by
  classical
  have hflip : ∀ v w : KhovanovLabel, flipLabel v = flipLabel w ↔ v = w := fun v w => by
    cases v <;> cases w <;> simp [flipLabel]
  have hs : s₀.testBit (idx b) = decide (c' b = c' a) := hs₀ b
  have ht : t₀.testBit (idx b) = decide (c b = c a) := ht₀ b
  by_cases hc' : c' b = c' a
  · by_cases hc : c b = c a
    · simp [frobeniusEdge, hc, hc']
    · simp only [moveImage, hs, ht, hc, hc', decide_true, decide_false, Bool.false_eq_true,
        if_true, if_false] at h
      split at h
      swap
      · simp at h
      next e =>
      have hu : ∀ z, c' z = c' a ↔ c z = c a ∨ c z = c b := fun z => by
        have := congrArg (fun m => m.testBit (idx z)) (eq_of_beq e)
        simpa only [Nat.testBit_or, hs₀ z, ht₀ z, ht₂ z, ← Bool.decide_or, decide_eq_decide]
          using this
      have hagree : AgreeAway c' c a b (fun C => flipLabel (l' C)) (fun C => flipLabel (l C)) ↔
          AgreeAway c c' a b l l' :=
        forall_congr' fun z => by
          simp only [ne_eq, hc', hflip, eq_comm (a := l (c z))]
          rw [hu z]
          tauto
      simp only [frobeniusEdge, hagree, ne_eq, eq_comm (a := c a), hc, hc',
        not_false_eq_true, not_true_eq_false, if_true, if_false, frobeniusComul_flip]
  · simp only [moveImage, hs, hc', decide_false, Bool.false_eq_true, if_false] at h
    split at h
    swap
    · simp at h
    next e =>
    have hu : ∀ z, c z = c a ↔ c' z = c' a ∨ c' z = c' b := fun z => by
      have := congrArg (fun m => m.testBit (idx z)) (eq_of_beq e)
      simpa only [Nat.testBit_or, hs₀ z, hs₂ z, ht₀ z, ← Bool.decide_or, decide_eq_decide]
        using this
    have hc : c b = c a := (hu b).2 (Or.inr rfl)
    have hagree : AgreeAway c' c a b (fun C => flipLabel (l' C)) (fun C => flipLabel (l C)) ↔
        AgreeAway c c' a b l l' :=
      forall_congr' fun z => by
        simp only [ne_eq, hc, hflip, eq_comm (a := l (c z))]
        rw [hu z]
        tauto
    simp only [frobeniusEdge, hagree, ne_eq, eq_comm (a := c' a), hc, hc',
      not_false_eq_true, not_true_eq_false, if_true, if_false, frobeniusMul_flip]

variable {D : UnorientedDiagram}

theorem isLabelMask_flip (g : KhovanovGenerator D) :
    IsLabelMask pointIndex (4 * D.numCrossings + D.numFreeCircles) (D.circleOf g.state)
      (fun C => flipLabel (g.label C))
      ((2 ^ (4 * D.numCrossings + D.numFreeCircles) - 1) ^^^ (generatorCode g).2) := by
  refine ⟨Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
    (generatorCode_label g).lt, fun z => ?_⟩
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, (generatorCode_label g).testBit_eq,
    decide_eq_true (pointIndex_lt z)]
  cases g.label (D.circleOf g.state z) <;> simp [flipLabel]

theorem beq_shiftRight_testBit (o s : ℕ) :
    Nat.beq (Nat.land (Nat.shiftRight o s) 1) 1 = o.testBit s := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  show Nat.beq (o >>> s &&& 1) 1 = true ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.beq_eq]

theorem circleList_spec {E : ℕ} (hE : ReadsEdges D E) {B : Finset (Fin D.numCrossings)} {m : ℕ}
    (hB : IsStateMask B m) : ∀ (ss : List ℕ) (seen : ℕ), (∀ s ∈ ss, s < 4 * D.numCrossings) →
      (∀ c ∈ circleList E D.numCrossings m ss seen, ∃ z : MarkedPoint D,
        IsCircleMask pointIndex (D.circleOf B) z c) ∧
      ∀ s ∈ ss, seen.testBit s = true ∨
        ∃ c ∈ circleList E D.numCrossings m ss seen, c.testBit s = true := by
  intro ss
  induction ss with
  | nil => simp [circleList]
  | cons s ss ih =>
    intro seen hss
    obtain ⟨z, hz⟩ := exists_pointIndex_eq D s
      ((hss s List.mem_cons_self).trans_le (Nat.le_add_right _ _))
    simp only [circleList, beq_shiftRight_testBit, Bool.cond_eq_ite]
    split_ifs with h
    · obtain ⟨h₁, h₂⟩ := ih seen fun u hu => hss u (List.mem_cons_of_mem _ hu)
      refine ⟨h₁, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact .inl h
      · exact h₂ u hu
    · obtain ⟨h₁, h₂⟩ := ih (Nat.lor seen (circleMask E D.numCrossings m s)) fun u hu =>
        hss u (List.mem_cons_of_mem _ hu)
      refine ⟨fun c hc => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨z, hz ▸ isCircleMask_circleMask hE hB z⟩
        · exact h₁ c hc
      · rcases List.mem_cons.1 hu with rfl | hu
        · refine .inr ⟨_, List.mem_cons_self, ?_⟩
          rw [← hz, isCircleMask_circleMask hE hB z z, decide_eq_true_iff]
        · rcases h₂ u hu with h' | ⟨c, hc, hcu⟩
          · have h'' : (seen.testBit u ||
                (circleMask E D.numCrossings m s).testBit u) = true :=
              (Nat.testBit_or _ _ _).symm.trans h'
            rcases (Bool.or_eq_true _ _).mp h'' with e | e
            · exact .inl e
            · exact .inr ⟨_, List.mem_cons_self, e⟩
          · exact .inr ⟨c, List.mem_cons_of_mem _ hc, hcu⟩

theorem circleAt_spec : ∀ (cs : List ℕ) (s : ℕ), (∃ c ∈ cs, c.testBit s = true) →
    circleAt cs s ∈ cs ∧ (circleAt cs s).testBit s = true
  | [], s, ⟨c, hc, _⟩ => by simp at hc
  | c :: cs, s, ⟨d, hd, hds⟩ => by
    show (bif Nat.beq (Nat.land (Nat.shiftRight c s) 1) 1 then c else circleAt cs s) ∈ c :: cs ∧
      (bif Nat.beq (Nat.land (Nat.shiftRight c s) 1) 1 then c else circleAt cs s).testBit s = true
    rw [beq_shiftRight_testBit]
    cases h : c.testBit s
    · rcases List.mem_cons.1 hd with rfl | hd
      · simp [h] at hds
      · obtain ⟨h₁, h₂⟩ := circleAt_spec cs s ⟨d, hd, hds⟩
        exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩
    · exact ⟨List.mem_cons_self, h⟩

theorem isCircleMask_circleAt {E : ℕ} (hE : ReadsEdges D E) {B : Finset (Fin D.numCrossings)}
    {m : ℕ} (hB : IsStateMask B m) (x : Fin D.numCrossings × Fin 4) :
    IsCircleMask pointIndex (D.circleOf B) (.inl x)
      (circleAt (circleList E D.numCrossings m (List.range (4 * D.numCrossings)) 0)
        (slotIndex x)) := by
  obtain ⟨hmask, hcover⟩ := circleList_spec hE hB _ 0 fun s hs => List.mem_range.1 hs
  obtain ⟨hmem, hbit⟩ := circleAt_spec _ _
    ((hcover _ (List.mem_range.2 (slotIndex_lt x))).resolve_left (by simp))
  obtain ⟨z, hz⟩ := hmask _ hmem
  have hxz := hz (.inl x)
  rw [show pointIndex (D := D) (.inl x) = slotIndex x from rfl, hbit, eq_comm,
    decide_eq_true_iff] at hxz
  exact fun w => by rw [hz w, hxz]

theorem coedgeImages_count {E : ℕ} (hE : ReadsEdges D E) (g₁ : KhovanovGenerator D)
    (B : Finset (Fin D.numCrossings)) {m : ℕ} (hB : IsStateMask B m) (a : Fin D.numCrossings)
    (ha : a ∈ B) (hs : g₁.state = B.erase a) :
    ∀ (gs : List (KhovanovGenerator D)), (∀ g ∈ gs, g.state = B) → ∀ L : List ℕ,
      coedgeImages E D.numCrossings D.numFreeCircles m a
          (circleList E D.numCrossings m (List.range (4 * D.numCrossings)) 0)
          (gs.map fun g => (generatorCode g).2) =
        some L →
      (L.count (generatorCode g₁).2 : R) =
        (gs.map fun g => edgeCoeff (0 : R) 0 a g₁ g).sum
  | [], _, L, h => by
    obtain rfl : [] = L := Option.some.inj h
    simp
  | g :: gs, hgs, L, h => by
    classical
    simp only [List.map_cons, coedgeImages, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨L', hL', L₂, h₂, rfl⟩ := h
    have hg : g.state = B := hgs g List.mem_cons_self
    subst hg
    set P := 4 * D.numCrossings + D.numFreeCircles with hP
    have hB₁ : IsStateMask g₁.state (clearBits m (2 ^ (a : ℕ))) := by
      rw [hs]
      refine ⟨clearBits_lt hB.lt, fun i => ?_⟩
      rw [testBit_clearBits, hB.testBit_eq, Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp [Fin.val_inj, eq_comm (a := i), and_comm]
    have hinj : Injective (Nat.xor (2 ^ P - 1)) := fun u v e => Nat.xor_right_inj.1 e
    have hcount : (L'.map (Nat.xor (2 ^ P - 1))).count (generatorCode g₁).2 =
        L'.count ((2 ^ P - 1) ^^^ (generatorCode g₁).2) := by
      conv_lhs => rw [show (generatorCode g₁).2 = Nat.xor (2 ^ P - 1)
        ((2 ^ P - 1) ^^^ (generatorCode g₁).2) from (Nat.xor_xor_cancel_left _ _).symm]
      exact List.count_map_of_injective _ _ hinj _
    have key := frobeniusEdge_eq_count (R := R) (exists_pointIndex_eq D)
      (c := D.circleOf g.state) (c' := D.circleOf g₁.state) (a := .inl (a, 0)) (b := .inl (a, 2))
      (a' := .inl (a, 0)) (b' := .inl (a, 2)) (isLabelMask_flip g) (isLabelMask_flip g₁)
      (isCircleMask_circleAt hE hB _) (isCircleMask_circleAt hE hB _)
      (isCircleMask_circleMask hE hB₁ _) (isCircleMask_circleMask hE hB₁ _) (L := L') hL'
    rw [← frobeniusEdge_transpose (isCircleMask_circleAt hE hB (a, 0))
      (isCircleMask_circleAt hE hB (a, 2)) (isCircleMask_circleMask hE hB₁ _)
      (isCircleMask_circleMask hE hB₁ _) (l := g₁.label) (l' := g.label) (o := _) hL',
      frobeniusEdge_circleOf] at key
    rw [List.map_cons, List.sum_cons, List.count_append, Nat.cast_add, hcount, ← key,
      coedgeImages_count hE g₁ g.state hB a ha hs gs
        (fun g' h' => hgs g' (List.mem_cons_of_mem _ h')) L₂ h₂]

theorem groupTrie_count {E : ℕ} (hE : ReadsEdges D E) (h₂ : (2 : R) = 0)
    (g₁ : KhovanovGenerator D) (B : Finset (Fin D.numCrossings)) {m : ℕ} (hB : IsStateMask B m)
    (gs : List (KhovanovGenerator D)) (hgs : ∀ g ∈ gs, g.state = B) :
    ∀ (as : List ℕ) (t₀ t : StateTrie), (∀ a ∈ as, a < D.numCrossings) →
      groupTrie E D.numCrossings D.numFreeCircles (m, gs.map fun g => (generatorCode g).2) as t₀ =
        some t →
      ((t.count D.numCrossings (generatorCode g₁).1 (generatorCode g₁).2 : ℕ) : R) =
        (t₀.count D.numCrossings (generatorCode g₁).1 (generatorCode g₁).2 : ℕ) +
            (as.map fun a => if h : a < D.numCrossings then (gs.map fun g =>
          if ⟨a, h⟩ ∉ g₁.state ∧ g.state = insert ⟨a, h⟩ g₁.state then
            (-1) ^ (g₁.state.filter fun b => (⟨a, h⟩ : Fin D.numCrossings) < b).card *
              edgeCoeff (0 : R) 0 ⟨a, h⟩ g₁ g else 0).sum else 0).sum
  | [], t₀, t, _, h => by
    obtain rfl : t₀ = t := Option.some.inj h
    simp
  | a :: as, t₀, t, hlt, h => by
    classical
    have ha' := hlt a List.mem_cons_self
    have hneg : (-1 : R) = 1 := by rw [neg_eq_iff_add_eq_zero, ← two_mul, mul_one, h₂]
    simp only [groupTrie, hB.testBit_eq ⟨a, ha'⟩] at h
    rw [List.map_cons, List.sum_cons, dif_pos ha']
    simp only [hneg, one_pow, one_mul]
    by_cases ha : (⟨a, ha'⟩ : Fin D.numCrossings) ∈ B
    swap
    · simp only [ha, decide_false, Bool.false_eq_true, if_false] at h
      rw [groupTrie_count hE h₂ g₁ B hB gs hgs as t₀ t
        (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) h]
      simp only [hneg, one_pow, one_mul]
      rw [List.sum_eq_zero (l := gs.map _) ?_, zero_add]
      intro z hz
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hz
      refine if_neg fun (H : (⟨a, ha'⟩ : Fin D.numCrossings) ∉ g₁.state ∧
        g.state = insert ⟨a, ha'⟩ g₁.state) => ha ?_
      rw [← hgs g hg, H.2]
      exact Finset.mem_insert_self _ _
    simp only [ha, decide_true, if_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨L, hL, t₂, ht₂, rfl⟩ := h
    rw [StateTrie.count_insert _ _ _ _ _ _ (clearBits_lt hB.lt) (generatorCode_state g₁).lt,
      Nat.cast_add,
      groupTrie_count hE h₂ g₁ B hB gs hgs as t₀ t₂ (fun b hb => hlt b (List.mem_cons_of_mem _ hb))
        ht₂]
    simp only [hneg, one_pow, one_mul]
    rw [add_assoc, add_comm ((as.map _).sum)]
    congr 2
    have hB₁ : IsStateMask (B.erase ⟨a, ha'⟩) (clearBits m (2 ^ a)) := by
      refine ⟨clearBits_lt hB.lt, fun i => ?_⟩
      rw [testBit_clearBits, hB.testBit_eq, Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp [Fin.ext_iff, eq_comm (a := a), and_comm]
    have hstate : clearBits m (2 ^ a) = (generatorCode g₁).1 ↔ g₁.state = B.erase ⟨a, ha'⟩ := by
      refine ⟨fun e => Finset.ext fun i => ?_, fun e => Nat.eq_of_testBit_eq fun i => ?_⟩
      · have := hB₁.testBit_eq i
        rw [e, (generatorCode_state g₁).testBit_eq i] at this
        exact decide_eq_decide.1 this
      · rcases lt_or_ge i D.numCrossings with hi | hi
        · rw [hB₁.testBit_eq ⟨i, hi⟩, (generatorCode_state g₁).testBit_eq ⟨i, hi⟩, e]
        · rw [Nat.testBit_lt_two_pow (hB₁.lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hi)),
            Nat.testBit_lt_two_pow ((generatorCode_state g₁).lt.trans_le
              (Nat.pow_le_pow_right Nat.two_pos hi))]
    by_cases hs : g₁.state = B.erase ⟨a, ha'⟩
    · rw [if_pos (hstate.2 hs), coedgeImages_count hE g₁ B hB ⟨a, ha'⟩ ha hs gs hgs L hL]
      refine congrArg _ (List.map_congr_left fun g hg => (if_pos ⟨?_, ?_⟩).symm)
      · rw [hs]
        exact Finset.notMem_erase _ _
      · rw [hgs g hg, hs, Finset.insert_erase ha]
    · rw [if_neg fun e => hs (hstate.1 e), Nat.cast_zero, List.sum_eq_zero]
      intro z hz
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hz
      refine if_neg fun H => hs ?_
      rw [← hgs g hg, H.2, Finset.erase_insert H.1]

theorem exists_generators_of_isValidGroup {E : ℕ} (hE : ReadsEdges D E) {G : ℕ × List ℕ}
    (hG : isValidGroup E D.numCrossings D.numFreeCircles G = true) :
    ∃ B, IsStateMask B G.1 ∧ ∃ gs : List (KhovanovGenerator D), (∀ g ∈ gs, g.state = B) ∧
      gs.map generatorCode = groupCodes G := by
  classical
  obtain ⟨m, os⟩ := G
  simp only [isValidGroup, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hG
  obtain ⟨hm, hos⟩ := hG
  have hm' : m < 2 ^ D.numCrossings := Nat.le_of_ble_eq_true hm
  set B : Finset (Fin D.numCrossings) := Finset.univ.filter fun i => m.testBit i with hBdef
  have hB : IsStateMask B m := ⟨hm', fun i => by simp [hBdef]⟩
  obtain ⟨hmask, hcover'⟩ := circleList_spec hE hB _ 0 fun s hs => List.mem_range.1 hs
  have hcover := fun s hs => (hcover' s hs).resolve_left (by simp)
  have hgen : ∀ o ∈ os, ∃ g : KhovanovGenerator D, generatorCode g = (m, o) := by
    intro o ho
    obtain ⟨hlt, hcs⟩ := hos o ho
    have hconst : ∀ x y : Fin D.numCrossings × Fin 4, D.circleThrough B x = D.circleThrough B y →
        o.testBit (slotIndex x) = o.testBit (slotIndex y) := by
      intro x y hxy
      obtain ⟨c, hc, hcx⟩ := hcover _ (List.mem_range.2 (slotIndex_lt x))
      obtain ⟨z, hz⟩ := hmask c hc
      have hzx : c.testBit (slotIndex x) = decide (D.circleOf B (.inl x) = D.circleOf B z) :=
        hz (.inl x)
      have hzy : c.testBit (slotIndex y) = decide (D.circleOf B (.inl y) = D.circleOf B z) :=
        hz (.inl y)
      rw [hcx, eq_comm, decide_eq_true_iff] at hzx
      have hcy : c.testBit (slotIndex y) = true := by
        rw [hzy, decide_eq_true_iff]
        exact hxy.symm.trans hzx
      have hsub : ∀ s, c.testBit s = true → o.testBit s = (o &&& c).testBit s := fun s hs => by
        rw [Nat.testBit_and, hs, Bool.and_true]
      rw [hsub _ hcx, hsub _ hcy]
      rcases hcs c hc with e | e <;> rw [show o &&& c = _ from Nat.eq_of_beq_eq_true e]
      · rw [hcx, hcy]
      · simp
    refine exists_generatorCode_eq hE ?_
    simp only [isValidCode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq]
    refine ⟨⟨hm', Nat.le_of_ble_eq_true hlt⟩, fun s hs => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x : Fin D.numCrossings × Fin 4, slotIndex x = s :=
      ⟨(⟨s / 4, by omega⟩, ⟨s % 4, by omega⟩), Nat.div_add_mod s 4⟩
    rw [hE x, partnerAt_slotIndex hB x]
    exact ⟨hconst _ _ (D.circleThrough_edge B x).symm,
      hconst _ _ (D.circleThrough_smoothPartner B x).symm⟩
  refine ⟨B, hB, os.attach.map fun o => (hgen o.1 o.2).choose, fun g hg => ?_, ?_⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
    refine Finset.ext fun i => ?_
    have h := (generatorCode_state (hgen o.1 o.2).choose).testBit_eq i
    rw [(hgen o.1 o.2).choose_spec, hB.testBit_eq i] at h
    exact (decide_eq_decide.1 h).symm
  · rw [List.map_map, groupCodes]
    conv_rhs => rw [← List.attach_map_subtype_val os, List.map_map]
    exact List.map_congr_left fun o _ => (hgen o.1 o.2).choose_spec

theorem map_differentialCoeff {S : Type*} [CommRing S] (φ : R →+* S)
    (g g' : KhovanovGenerator D) :
    φ (differentialCoeff (0 : R) 0 g g') = differentialCoeff (0 : S) 0 g g' := by
  have hm : ∀ a b c, φ (frobeniusMul (0 : R) 0 a b c) = frobeniusMul (0 : S) 0 a b c := fun a b c =>
    by cases a <;> cases b <;> cases c <;> simp [frobeniusMul]
  have hc : ∀ a b c, φ (frobeniusComul (0 : R) 0 a b c) = frobeniusComul (0 : S) 0 a b c :=
    fun a b c => by cases a <;> cases b <;> cases c <;> simp [frobeniusComul]
  simp only [differentialCoeff, map_sum, apply_ite φ, map_mul, map_pow, map_neg, map_one, map_zero,
    edgeCoeff, hm, hc]

end FarFloer.HaydenSundberg

end

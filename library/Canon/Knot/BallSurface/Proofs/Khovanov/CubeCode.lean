/-
The differential of the cube computed on generators written as pairs of numbers.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.CircleMask
import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Batteries.Data.Nat.Lemmas

/-!
# The cube of resolutions on codes

A generator is coded by the mask of its `1`-smoothed crossings and the mask of the points on its
circles labelled `1`, a chain by a list of codes with integer coefficients.  The differential is
then a computation with numbers, so that a long cycle or boundary can be checked in the kernel.

## Main results

* `FarFloer.HaydenSundberg.khovanovDifferential_codeChain`.
* `FarFloer.HaydenSundberg.codeChain_eq_zero`.
-/

noncomputable section

open Canon Canon.LinkHomology Function
open Canon.LinkHomology.KhovanovGenerator (differentialCoeff edgeCoeff)

namespace FarFloer.HaydenSundberg

/-- A generator as numbers: the mask of the `1`-smoothings and that of the points labelled `1`. -/
abbrev Code : Type := ℕ × ℕ

/-- The sign of the cube edge at `a` out of the state with mask `B`. -/
def crossingSign (n B a : ℕ) : ℤ :=
  if ((List.range n).filter fun b => a < b && B.testBit b).length % 2 == 0 then 1 else -1

/-- The terms of the differential at one crossing. -/
def edgeTerms (E n : ℕ) (k : Code) (a : ℕ) : Option (List (Code × ℤ)) :=
  if k.1.testBit a then some [] else
    (moveImage (circleMask E n k.1 (4 * a)) (circleMask E n k.1 (4 * a + 2))
      (circleMask E n (k.1 ||| 2 ^ a) (4 * a)) (circleMask E n (k.1 ||| 2 ^ a) (4 * a + 2))
      (4 * a) (4 * a + 2) (4 * a + 2) k.2).map
        (·.map fun o => ((k.1 ||| 2 ^ a, o), crossingSign n k.1 a))

/-- The terms of the differential of one generator. -/
def columnTerms (E n : ℕ) (k : Code) : List ℕ → Option (List (Code × ℤ))
  | [] => some []
  | a :: as => (edgeTerms E n k a).bind fun L => (columnTerms E n k as).map (L ++ ·)

/-- The mask `o` is constant on the circles of the state `B` and has no further bits. -/
def isValidCode (E n f : ℕ) (k : Code) : Bool :=
  decide (k.1 < 2 ^ n) && decide (k.2 < 2 ^ (4 * n + f)) &&
    (List.range (4 * n)).all fun s =>
      k.2.testBit s == k.2.testBit (edgeAt E s) && k.2.testBit s == k.2.testBit (partnerAt k.1 s)

/-- The terms of the differential of a chain of valid codes. -/
def differentialTerms (E n f : ℕ) : List (Code × ℤ) → Option (List (Code × ℤ))
  | [] => some []
  | t :: ts =>
    if isValidCode E n f t.1 then
      (columnTerms E n t.1 (List.range n)).bind fun L =>
        (differentialTerms E n f ts).map (L.map (fun u => (u.1, t.2 * u.2)) ++ ·)
    else none

/-- The coefficients of every code add up to zero. -/
def sumsToZero (L : List (Code × ℤ)) : Bool :=
  L.all fun t => ((L.filter fun u => u.1.1 == t.1.1 && u.1.2 == t.1.2).map (·.2)).sum == 0

variable {R : Type*} [CommRing R] {D : UnorientedDiagram}

/-- The code of a generator. -/
def generatorCode (g : KhovanovGenerator D) : Code :=
  open Classical in
  (Nat.ofBits fun i : Fin D.numCrossings => decide (i ∈ g.state),
    Nat.ofBits fun p : Fin (4 * D.numCrossings + D.numFreeCircles) =>
      decide (∃ z, pointIndex z = (p : ℕ) ∧ g.label (D.circleOf g.state z) = .one))

/-- The coefficient of a code in a list. -/
def coefficientOf (L : List (Code × ℤ)) (k : Code) : ℤ :=
  ((L.filter fun u => u.1 = k).map (·.2)).sum

/-- The chain of a list of codes. -/
def codeChain (R : Type*) [CommRing R] (D : UnorientedDiagram) (L : List (Code × ℤ)) :
    KhovanovGenerator D → R :=
  fun g => (coefficientOf L (generatorCode g) : R)

theorem coefficientOf_append (L L' : List (Code × ℤ)) (k : Code) :
    coefficientOf (L ++ L') k = coefficientOf L k + coefficientOf L' k := by
  simp [coefficientOf]

theorem coefficientOf_map_pair (B : ℕ) (c : ℤ) (L : List ℕ) (k : Code) :
    coefficientOf (L.map fun o => ((B, o), c)) k = if B = k.1 then c * L.count k.2 else 0 := by
  induction L with
  | nil => simp [coefficientOf]
  | cons o L ih =>
    rw [List.map_cons, ← List.singleton_append, coefficientOf_append, ih]
    simp only [coefficientOf, List.filter_cons, List.filter_nil, Prod.ext_iff, List.count_cons,
      beq_iff_eq]
    split_ifs <;> simp_all
    ring

theorem codeChain_append (L L' : List (Code × ℤ)) :
    codeChain R D (L ++ L') = codeChain R D L + codeChain R D L' :=
  funext fun g => by simp [codeChain, coefficientOf_append]

theorem coefficientOf_map_scale (c : ℤ) (L : List (Code × ℤ)) (k : Code) :
    coefficientOf (L.map fun u => (u.1, c * u.2)) k = c * coefficientOf L k := by
  simp only [coefficientOf, List.filter_map, List.map_map, comp_def]
  rw [List.sum_map_mul_left]

/-- A list whose coefficients cancel is the zero chain. -/
theorem codeChain_eq_zero {L : List (Code × ℤ)} (h : sumsToZero L = true) :
    codeChain R D L = 0 := by
  funext g
  show ((coefficientOf L (generatorCode g) : ℤ) : R) = 0
  by_cases hg : ∃ t ∈ L, t.1 = generatorCode g
  · obtain ⟨t, ht, he⟩ := hg
    have h' := List.all_eq_true.1 h t ht
    have e : (L.filter fun u => u.1 = generatorCode g) =
        L.filter fun u => u.1.1 == t.1.1 && u.1.2 == t.1.2 :=
      List.filter_congr fun u _ => by rw [← he, Bool.eq_iff_iff]; simp [Prod.ext_iff]
    rw [coefficientOf, e, beq_iff_eq.1 h', Int.cast_zero]
  · have : (L.filter fun u => u.1 = generatorCode g) = [] := by
      simpa [List.filter_eq_nil_iff] using fun u v w (hu : ((u, v), w) ∈ L) e =>
        hg ⟨_, hu, e⟩
    simp [coefficientOf, this]

theorem generatorCode_state (g : KhovanovGenerator D) :
    IsStateMask g.state (generatorCode g).1 :=
  ⟨Nat.ofBits_lt_two_pow _, fun i => by simp [generatorCode, Nat.testBit_ofBits_lt]⟩

theorem generatorCode_label (g : KhovanovGenerator D) :
    IsLabelMask pointIndex (4 * D.numCrossings + D.numFreeCircles) (D.circleOf g.state) g.label
      (generatorCode g).2 := by
  refine ⟨Nat.ofBits_lt_two_pow _, fun z => ?_⟩
  show (Nat.ofBits _).testBit (pointIndex z) = _
  rw [Nat.testBit_ofBits_lt _ _ (pointIndex_lt z), decide_eq_decide]
  exact ⟨fun ⟨w, e, h⟩ => pointIndex_injective e ▸ h, fun h => ⟨z, rfl, h⟩⟩

theorem generatorCode_injective : Injective (generatorCode (D := D)) := by
  rintro ⟨B, l⟩ ⟨B', l'⟩ h
  obtain rfl : B = B' := Finset.ext fun i => by
    have h₁ := (generatorCode_state ⟨B, l⟩).testBit_eq i
    rw [h, (generatorCode_state ⟨B', l'⟩).testBit_eq i] at h₁
    exact decide_eq_decide.1 h₁.symm
  obtain rfl : l = l' := funext fun C => by
    obtain ⟨z, rfl⟩ := D.circleOf_surjective B C
    have h₁ := (generatorCode_label ⟨B, l⟩).testBit_eq z
    rw [h, (generatorCode_label ⟨B, l'⟩).testBit_eq z] at h₁
    revert h₁
    dsimp only
    have : ∀ v w : KhovanovLabel, decide (v = .one) = decide (w = .one) → v = w := fun v w => by
      cases v <;> cases w <;> simp
    exact fun h => (this _ _ h).symm
  rfl

theorem exists_generatorCode_eq {E : ℕ} (hE : ReadsEdges D E) {k : Code}
    (hk : isValidCode E D.numCrossings D.numFreeCircles k = true) :
    ∃ g : KhovanovGenerator D, generatorCode g = k := by
  classical
  simp only [isValidCode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hk
  obtain ⟨⟨hB, ho⟩, hinv⟩ := hk
  set B : Finset (Fin D.numCrossings) := Finset.univ.filter fun i => k.1.testBit i with hBdef
  have hmask : IsStateMask B k.1 := ⟨hB, fun i => by simp [hBdef]⟩
  have hconst : ∀ z w : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles,
      D.circleOf B z = D.circleOf B w →
        k.2.testBit (pointIndex z) = k.2.testBit (pointIndex w) := by
    rintro (x | i) (y | j) h
    · have h' : D.stateSetoid B x y := (D.circleThrough_eq_iff B).1 h
      clear h
      induction h' with
      | rel u v h =>
        rcases h with rfl | rfl
        · exact ((hinv _ (slotIndex_lt u)).1).trans (by rw [hE]; rfl)
        · exact ((hinv _ (slotIndex_lt u)).2).trans (by rw [partnerAt_slotIndex hmask]; rfl)
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ i₁ i₂ => exact i₁.trans i₂
    · simp [UnorientedDiagram.circleOf, UnorientedDiagram.circleThrough] at h
    · simp [UnorientedDiagram.circleOf, UnorientedDiagram.circleThrough] at h
    · obtain rfl : i = j := by simpa [UnorientedDiagram.circleOf] using h
      rfl
  let g : KhovanovGenerator D :=
    ⟨B, fun C => if k.2.testBit (pointIndex (D.circleOf_surjective B C).choose) then .one else .x⟩
  refine ⟨g, Prod.ext (Nat.eq_of_testBit_eq fun i => ?_)
    (((generatorCode_label g).eq_iff (exists_pointIndex_eq D) ho).2 fun z => ?_)⟩
  · rcases lt_or_ge i D.numCrossings with hi | hi
    · exact ((generatorCode_state g).testBit_eq ⟨i, hi⟩).trans (hmask.testBit_eq ⟨i, hi⟩).symm
    · rw [Nat.testBit_lt_two_pow ((generatorCode_state g).lt.trans_le
          (Nat.pow_le_pow_right Nat.two_pos hi)),
        Nat.testBit_lt_two_pow (hB.trans_le (Nat.pow_le_pow_right Nat.two_pos hi))]
  · show _ = decide ((if _ then KhovanovLabel.one else KhovanovLabel.x) = _)
    rw [hconst z _ (D.circleOf_surjective B (D.circleOf B z)).choose_spec.symm]
    split_ifs with h <;> simp [h]

theorem crossingSign_eq (g : KhovanovGenerator D) (a : Fin D.numCrossings) :
    crossingSign D.numCrossings (generatorCode g).1 a =
      (-1) ^ (g.state.filter fun b => a < b).card := by
  have hB := generatorCode_state g
  have : ((List.range D.numCrossings).filter fun b =>
      decide ((a : ℕ) < b) && (generatorCode g).1.testBit b).length =
      (g.state.filter fun b => a < b).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    symm
    refine Finset.card_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ e => Fin.ext e)
      fun b hb => ?_
    · simp only [Finset.mem_filter] at hi
      simp [hi, hB.testBit_eq i]
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hb
      exact ⟨⟨b, hb.1⟩, Finset.mem_filter.2
        ⟨of_decide_eq_true ((hB.testBit_eq ⟨b, hb.1⟩).symm.trans hb.2.2), hb.2.1⟩, rfl⟩
  simp only [crossingSign, this, beq_iff_eq]
  rcases Nat.even_or_odd (g.state.filter fun b => a < b).card with h | h
  · simp [Nat.even_iff.1 h, h.neg_one_pow]
  · simp [Nat.odd_iff.1 h, h.neg_one_pow]

theorem frobeniusEdge_circleOf (g g' : KhovanovGenerator D) (a : Fin D.numCrossings) :
    frobeniusEdge R (D.circleOf g.state) (D.circleOf g'.state) (.inl (a, 0)) (.inl (a, 2))
      (.inl (a, 0)) (.inl (a, 2)) g.label g'.label = edgeCoeff (0 : R) 0 a g g' := by
  classical
  simp only [frobeniusEdge, edgeCoeff]
  have hagree : AgreeAway (D.circleOf g.state) (D.circleOf g'.state) (.inl (a, 0)) (.inl (a, 2))
      g.label g'.label ↔ KhovanovGenerator.AgreeAwayFrom a g g' := by
    constructor
    · refine fun H => ⟨fun x h₁ h₂ => (H (.inl x) h₁ h₂).symm, fun i => (H (.inr i) ?_ ?_).symm⟩
      all_goals simp [UnorientedDiagram.circleOf, UnorientedDiagram.circleThrough]
    · rintro ⟨H, H'⟩ (x | i) h₁ h₂
      · exact (H x h₁ h₂).symm
      · exact (H' i).symm
  simp only [hagree]
  rfl

/-- A signed cube edge as a number of occurrences. -/
theorem coefficientOf_edgeTerms {E : ℕ} (hE : ReadsEdges D E) (g g' : KhovanovGenerator D)
    (a : Fin D.numCrossings) {L : List (Code × ℤ)}
    (h : edgeTerms E D.numCrossings (generatorCode g) a = some L) :
    (coefficientOf L (generatorCode g') : R) = if a ∉ g.state ∧ g'.state = insert a g.state then
      (-1) ^ (g.state.filter fun b => a < b).card * edgeCoeff (0 : R) 0 a g g' else 0 := by
  classical
  have hB := generatorCode_state g
  by_cases ha : a ∈ g.state
  · simp only [edgeTerms, hB.testBit_eq a, ha, decide_true, if_true, Option.some.injEq] at h
    subst h
    simp [coefficientOf, ha]
  simp only [edgeTerms, hB.testBit_eq a, ha, decide_false, Bool.false_eq_true, if_false,
    Option.map_eq_some_iff] at h
  obtain ⟨L', hL', rfl⟩ := h
  have hB' : IsStateMask (insert a g.state) ((generatorCode g).1 ||| 2 ^ (a : ℕ)) := by
    refine ⟨Nat.or_lt_two_pow hB.lt (Nat.pow_lt_pow_right one_lt_two a.isLt), fun i => ?_⟩
    rw [Nat.testBit_or, hB.testBit_eq, Nat.testBit_two_pow, ← Bool.decide_or, decide_eq_decide,
      Finset.mem_insert, Fin.val_inj, eq_comm (a := a), or_comm]
  have hstate : (generatorCode g).1 ||| 2 ^ (a : ℕ) = (generatorCode g').1 ↔
      g'.state = insert a g.state := by
    refine ⟨fun e => Finset.ext fun i => ?_, fun e => Nat.eq_of_testBit_eq fun i => ?_⟩
    · have := hB'.testBit_eq i
      rw [e, (generatorCode_state g').testBit_eq i] at this
      exact decide_eq_decide.1 this
    · rcases lt_or_ge i D.numCrossings with hi | hi
      · rw [hB'.testBit_eq ⟨i, hi⟩, (generatorCode_state g').testBit_eq ⟨i, hi⟩, e]
      · rw [Nat.testBit_lt_two_pow (hB'.lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hi)),
          Nat.testBit_lt_two_pow ((generatorCode_state g').lt.trans_le
            (Nat.pow_le_pow_right Nat.two_pos hi))]
  rw [coefficientOf_map_pair]
  simp only [hstate, ha, not_false_eq_true, true_and]
  split_ifs with hs
  swap
  · simp
  rw [Int.cast_mul, Int.cast_natCast]
  congr 1
  · rw [crossingSign_eq]
    push_cast
    rfl
  · have key := frobeniusEdge_eq_count (R := R) (exists_pointIndex_eq D)
      (c := D.circleOf g.state) (c' := D.circleOf g'.state) (a := .inl (a, 0)) (b := .inl (a, 2))
      (a' := .inl (a, 0)) (b' := .inl (a, 2)) (generatorCode_label g) (generatorCode_label g')
      (isCircleMask_circleMask hE hB _) (isCircleMask_circleMask hE hB _)
      (isCircleMask_circleMask hE (hs ▸ hB') _) (isCircleMask_circleMask hE (hs ▸ hB') _) (L := L')
      hL'
    rw [← key, frobeniusEdge_circleOf]

theorem coefficientOf_columnTerms {E : ℕ} (hE : ReadsEdges D E) (g g' : KhovanovGenerator D) :
    ∀ (as : List ℕ) (L : List (Code × ℤ)), (∀ a ∈ as, a < D.numCrossings) →
      columnTerms E D.numCrossings (generatorCode g) as = some L →
      (coefficientOf L (generatorCode g') : R) = (as.map fun a => if h : a < D.numCrossings then
        (if ⟨a, h⟩ ∉ g.state ∧ g'.state = insert ⟨a, h⟩ g.state then
          (-1) ^ (g.state.filter fun b => (⟨a, h⟩ : Fin D.numCrossings) < b).card *
            edgeCoeff (0 : R) 0 ⟨a, h⟩ g g' else 0) else 0).sum
  | [], L, _, h => by
    obtain rfl : [] = L := Option.some.inj h
    simp [coefficientOf]
  | a :: as, L, hlt, h => by
    simp only [columnTerms, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨L₁, h₁, L₂, h₂, rfl⟩ := h
    rw [coefficientOf_append, Int.cast_add,
      coefficientOf_columnTerms hE g g' as L₂ (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) h₂,
      coefficientOf_edgeTerms hE g g' ⟨a, hlt a List.mem_cons_self⟩ h₁, List.map_cons,
      List.sum_cons, dif_pos (hlt a List.mem_cons_self)]

theorem exists_codeChain_singleton {E : ℕ} (hE : ReadsEdges D E) {t : Code × ℤ}
    (ht : isValidCode E D.numCrossings D.numFreeCircles t.1 = true) :
    ∃ g, generatorCode g = t.1 ∧ codeChain R D [t] = (t.2 : R) • Pi.single g 1 := by
  classical
  obtain ⟨g, hg⟩ := exists_generatorCode_eq hE ht
  refine ⟨g, hg, funext fun g' => ?_⟩
  by_cases e : g' = g
  · subst e; simp [codeChain, coefficientOf, hg]
  · have : t.1 ≠ generatorCode g' := fun h => e (generatorCode_injective (h ▸ hg).symm)
    simp [codeChain, coefficientOf, this, e]

/-- **The differential of a coded chain.** -/
theorem khovanovDifferential_codeChain {D : LinkDiagram} {E : ℕ}
    (hE : ReadsEdges D.toUnorientedDiagram E) :
    ∀ {L L' : List (Code × ℤ)},
      differentialTerms E D.numCrossings D.numFreeCircles L = some L' →
        khovanovDifferential R D (codeChain R D.toUnorientedDiagram L) =
          codeChain R D.toUnorientedDiagram L'
  | [], L', h => by
    obtain rfl : [] = L' := Option.some.inj h
    rw [codeChain_eq_zero (L := []) rfl, map_zero]
  | t :: ts, L', h => by
    classical
    rw [differentialTerms] at h
    split at h
    swap
    · simp at h
    next hv =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨L₁, h₁, L₂, h₂, rfl⟩ := h
    obtain ⟨g, hg, hsingle⟩ := exists_codeChain_singleton (R := R) hE hv
    rw [← List.singleton_append, codeChain_append, map_add, hsingle, map_smul,
      khovanovDifferential_codeChain hE h₂, codeChain_append]
    congr 1
    funext g'
    rw [Pi.smul_apply, khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one]
    show (t.2 : R) * differentialCoeff (0 : R) 0 g g' = _
    simp only [codeChain, coefficientOf_map_scale, Int.cast_mul]
    congr 1
    rw [coefficientOf_columnTerms hE g g' _ L₁ (fun a ha => List.mem_range.1 ha) (hg ▸ h₁),
      differentialCoeff, Finset.sum_fin_eq_sum_range,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- **A coded preimage.**  If the terms of the differential of `L` less those of `T` cancel, the
chain of `L` goes to that of `T`; for empty `T` it is a cycle. -/
theorem khovanovDifferential_codeChain_eq {D : LinkDiagram} {E : ℕ}
    (hE : ReadsEdges D.toUnorientedDiagram E) {L T : List (Code × ℤ)}
    (h : (differentialTerms E D.numCrossings D.numFreeCircles L).any
      (fun L' => sumsToZero (L' ++ T.map fun u => (u.1, -u.2))) = true) :
    khovanovDifferential R D (codeChain R D.toUnorientedDiagram L) =
      codeChain R D.toUnorientedDiagram T := by
  obtain ⟨L', h₁, h₂⟩ := (Option.any_eq_true _ _).1 h
  rw [khovanovDifferential_codeChain hE h₁]
  have h₀ := codeChain_eq_zero (R := R) (D := D.toUnorientedDiagram) h₂
  rw [codeChain_append, add_eq_zero_iff_eq_neg] at h₀
  rw [h₀]
  funext g
  have : ∀ k, coefficientOf (T.map fun u => (u.1, -u.2)) k = -coefficientOf T k := fun k => by
    clear h h₁ h₂ h₀
    induction T with
    | nil => rfl
    | cons u T ih =>
      rw [List.map_cons, ← List.singleton_append, coefficientOf_append, ih,
        ← List.singleton_append (l := T), coefficientOf_append, neg_add]
      congr 1
      by_cases e : u.1 = k <;> simp [coefficientOf, e]
  simp [codeChain, this]

end FarFloer.HaydenSundberg

end

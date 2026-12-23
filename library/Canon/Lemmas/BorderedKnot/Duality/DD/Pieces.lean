/-
One more crossing below a matrix of a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.PointLetters
import Canon.Lemmas.BorderedKnot.Duality.DD.Push
import Canon.Lemmas.BorderedKnot.Duality.DD.WordCorners

/-!
# A crossing below a matrix of a window

A frame of a word of crossings extends to the box product with one more crossing.  If the matrix
of the word is that of the letters outside the window and a matrix of the window, then the
crossing takes it to the letters outside and the pushed matrix of the window.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.pushMatrix_eq`: the pushed matrix.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD

variable {m k i o w c : ℕ} {p : Bool} {S S₂ : Finset ℕ}

/-- A generator of a crossing of either kind as a state of the crossing. -/
def crossState : (p : Bool) → (crossingOf p m k S i).Gen → CrossingState m k i
  | true, g => g
  | false, g => g

/-- The states and the corner of a generator of a crossing. -/
theorem crossingOf_gen (g : (crossingOf p m k S i).Gen) :
    (crossingOf p m k S i).left g = (crossState p g).lower ∧
      (crossingOf p m k S i).right g = (crossState p g).upper ∧
        cornerOf p g = (crossState p g).corner := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

/-- Two generators of a crossing with the same state of the crossing are equal. -/
theorem crossState_injective : Function.Injective (crossState (m := m) (k := k) (S := S) (i := i) p) := by
  cases p <;> exact fun _ _ h => h

/-- Every state of a crossing is one of a generator. -/
theorem crossState_surjective :
    Function.Surjective (crossState (m := m) (k := k) (S := S) (i := i) p) := by
  cases p <;> exact fun x => ⟨x, rfl⟩

variable {st : List Cross} {Y : DAOperations m k S₂ m k S}

namespace Frame

variable (P : Frame m k o w (gensOf w st) Y.Gen) (hb : P.bot = Y.left) (hc : 1 ≤ c)
  (hcw : c + 1 ≤ w) (hw : o + w ≤ m)

include hb hc hcw in
/-- The code of a generator below one more crossing. -/
theorem code_below (g : ((crossingOf p m k S₂ (o + c)).box Y).Gen) :
    (⟨cornerOf p g.1.1 :: P.corners g.1.2, bitsAt o w (P.top g.1.2).1,
        bitsAt o w ((crossingOf p m k S₂ (o + c)).left g.1.1).1⟩ : Gen) =
      ⟨cornerOf p g.1.1 :: P.corners g.1.2, (P.code g.1.2).top,
        lowerBits w c (P.code g.1.2).bot (cornerOf p g.1.1)⟩ := by
  obtain ⟨h1, h2, h3⟩ := crossingOf_gen g.1.1
  have e : (crossState p g.1.1).upper = P.bot g.1.2 := by rw [hb, ← h2]; exact g.2
  simp only [code, h1, bitsAt_lower hc hcw, h3, e]

/-- The frame below one more crossing. -/
noncomputable def below : Frame m k o w (gensOf w ((p, c) :: st)) ((crossingOf p m k S₂ (o + c)).box Y).Gen where
  bot g := (crossingOf p m k S₂ (o + c)).left g.1.1
  top g := P.top g.1.2
  corners g := cornerOf p g.1.1 :: P.corners g.1.2
  code_mem g := by
    rw [P.code_below hb hc hcw g]
    refine List.mem_flatMap.2 ⟨P.code g.1.2, P.code_mem _, List.mem_map.2
      ⟨cornerOf p g.1.1, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩⟩
    · cases cornerOf p g.1.1 <;> simp
    · obtain ⟨h1, h2, h3⟩ := crossingOf_gen g.1.1
      have e : (crossState p g.1.1).upper = P.bot g.1.2 := by rw [hb, ← h2]; exact g.2
      refine (fits_iff hc hcw _ _).2 ?_
      rw [h3, ← e]
      exact (crossState p g.1.1).2.2
  sameOutside g a ha := by
    obtain ⟨h1, h2, -⟩ := crossingOf_gen g.1.1
    have e : (crossState p g.1.1).upper = P.bot g.1.2 := by rw [hb, ← h2]; exact g.2
    rw [h1]
    exact ((sameOutside_lower hc hcw _ a ha).trans (by rw [e])).trans (P.sameOutside _ a ha)
  ext g g' hq ht := by
    obtain ⟨hq1, hq2⟩ := List.cons.inj hq
    have hz : g.1.2 = g'.1.2 := P.ext _ _ hq2 ht
    refine Subtype.ext (Prod.ext (crossState_injective ?_) hz)
    obtain ⟨-, h2, h3⟩ := crossingOf_gen g.1.1
    obtain ⟨-, h2', h3'⟩ := crossingOf_gen g'.1.1
    refine crossingState_ext (h3 ▸ h3' ▸ hq1) ?_
    rw [← h2, ← h2', g.2, g'.2, hz]
  exists_of g hg u hu := by
    obtain ⟨g₀, hg₀, hg'⟩ := List.mem_flatMap.1 hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨z, hz1, hz2⟩ := P.exists_of g₀ hg₀ u hu
    have hfit : q.Fits (o + c) (P.bot z).1 := (fits_iff hc hcw _ _).1 (by
      rw [show bitsAt o w (P.bot z).1 = g₀.bot from congrArg Gen.bot hz2]
      exact (List.mem_filter.1 hq).2)
    obtain ⟨x, hx⟩ := crossState_surjective (p := p) (S := S₂)
      (⟨(q, P.bot z), ⟨by omega, by omega⟩, hfit⟩ : CrossingState m k (o + c))
    obtain ⟨h1, h2, h3⟩ := crossingOf_gen x
    refine ⟨⟨(x, z), by rw [h2, hx, ← hb]; rfl⟩, hz1, ?_⟩
    rw [P.code_below hb hc hcw ⟨(x, z), by rw [h2, hx, ← hb]; rfl⟩]
    simp only [h3, hx, show P.code z = g₀ from hz2,
      show P.corners z = g₀.corners from congrArg Gen.corners hz2]
    rfl

end Frame

/-- Searches with conditions that agree on a list agree. -/
theorem findIdx_congr {α : Type*} {f g : α → Bool} : ∀ l : List α, (∀ a ∈ l, f a = g a) →
    l.findIdx f = l.findIdx g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.findIdx_cons, h a List.mem_cons_self,
      findIdx_congr l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- A generator is found from its corners and its state above. -/
theorem findIdx_code {G : List Gen} {Z : Type*} (P : Frame m k o w G Z) (z : Z) :
    G.findIdx (fun h => h.corners == P.corners z && h.top == bitsAt o w (P.top z).1) = P.num z := by
  rw [Frame.num, List.idxOf]
  refine findIdx_congr G fun h hh => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun e => by subst e; exact ⟨rfl, rfl⟩⟩
  obtain ⟨z', hz1, hz2⟩ := P.exists_of h hh (P.top z) fun a ha => by
    rw [h2, bit_bitsAt]
    simp [ha]
  have : z' = z := P.ext z' z ((congrArg Gen.corners hz2).trans h1) hz1
  rw [← this]
  exact hz2.symm

/-- The row of a generator in a matrix given on all generators. -/
theorem rowAt_map_num {G : List Gen} {Z : Type*} (P : Frame m k o w G Z)
    (f : Gen → List (ℕ × Data)) (z : Z) : rowAt (G.map f) (P.num z) = f (P.code z) := by
  rw [rowAt, List.getD_eq_getElem _ _ (by simpa using P.num_lt z), List.getElem_map,
    show G[P.num z]'(P.num_lt z) = P.code z from
      (List.getD_eq_getElem _ _ (P.num_lt z)).symm.trans (P.genNum_num z)]

open Classical in
/-- A sum over rows that lead to all numbers keeps the row of the number of the end. -/
theorem sum_flatMap_range {G G' : List Gen} {Z Z' : Type*} (P : Frame m k o w G Z)
    (Q : Frame m k o w G' Z') (g : Z) (h : Z') (L : ℕ → List Data) :
    ((((List.range G'.length).flatMap fun j => (L j).map fun d => (j, d)).map
      (P.termValue Q g h)).sum : Coef m k S₂ S) = ((L (Q.num h)).map (P.value Q g h)).sum := by
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [Finset.sum_eq_single (Q.num h) (fun j _ hj => ?_)
    (fun hn => absurd (Finset.mem_range.2 (Q.num_lt h)) hn)]
  · simp only [Function.comp_apply, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun d _ => by simp [Frame.termValue, Frame.value])
  · refine List.sum_eq_zero fun v hv => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hv
    obtain ⟨d, -, rfl⟩ := hv
    simp [Frame.termValue, Ne.symm hj]

/-- Data of the second factor are at least their generators. -/
def IsRoomy (o w : ℕ) (T : List ℕ) (J : List Bool) : Prop :=
  ∀ u, (if u ∈ spreadGens o w J then 2 else 0) ≤ spreadWt o w T u

theorem isRoomy_of_isData {l : ℕ} {S' : Finset ℕ} {x y : IdemState m l} {T : List ℕ}
    {J : List Bool} (h : IsData S' x y (spreadWt o w T) (spreadGens o w J)) : IsRoomy o w T J :=
  fun u => by
    have := h.min_le u
    have := abs_nonneg (countFrom x.1 u - countFrom y.1 u)
    split_ifs at * <;> omega

theorem IsRoomy.add {T T' : List ℕ} {J J' : List Bool} (h : IsRoomy o w T J)
    (h' : IsRoomy o w T' J') : IsRoomy o w (addWt w T T') (unionGens w J J') := fun u => by
  have h1 := h u
  have h2 := h' u
  rw [spreadWt_addWt, spreadGens_unionGens]
  simp only [Finset.mem_union]
  split_ifs at * <;> simp_all <;> omega

theorem isRoomy_zero : IsRoomy o w (List.replicate w 0) (noGens w) := fun u => by
  rw [if_neg fun hu => ?_]
  · exact Nat.zero_le _
  · have := (mem_spreadGens.1 hu).2.2
    simp [noGens, genAt, List.getD_eq_getElem?_getD, List.getElem?_replicate] at this
    split_ifs at this <;> simp at this

section Push

variable {upA upB : List Bool} (P : Frame m k o w (gensOf w st) Y.Gen) (hb : P.bot = Y.left)
  (ht : P.top = Y.right) (hc : 1 ≤ c) (hcw : c + 1 ≤ w) (hw : o + w ≤ m)
include hb hc hcw hw

open Classical in
/-- The surviving outputs with fixed second factor. -/
theorem sum_survives (hB : upB = upAt o w (Finset.Icc 1 m \ S))
    (q r : ((crossingOf p m k S₂ (o + c)).box Y).Gen)
    (hso : SameOutside o w (P.top q.1.2).1 (P.top r.1.2).1) (L : List (List ℕ × List Bool))
    {T' : List ℕ} {J' : List Bool} (hroom : IsRoomy o w T' J') :
    (((L.map fun u => (⟨u.1, u.2, T', J'⟩ : Data)).filter fun d =>
        survives w (upAt o w (S₂.image (Equiv.swap (o + c) (o + c + 1)))) upB
          ((P.below hb hc hcw hw (p := p)).code q) ((P.below hb hc hcw hw (p := p)).code r) d).map
        ((P.below hb hc hcw hw (p := p)).value (P.below hb hc hcw hw (p := p)) q r)).sum =
      (outValue (o := o) (w := w) (crossState p q.1.1).lower (crossState p r.1.1).lower
          (S₂.image (Equiv.swap (o + c) (o + c + 1))) L) ⊗ₜ[ZMod 2]
        (place o w (P.top q.1.2).compl (P.top r.1.2).compl T' J' :
          SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) := by
  rw [outValue]
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [List.map_cons, List.filter_cons, survives, Frame.code, Frame.below,
      (crossingOf_gen q.1.1).1, (crossingOf_gen r.1.1).1, ← bitsAt_compl hw, hB] at ih ⊢
    by_cases hA : isPure w (upAt o w (S₂.image (Equiv.swap (o + c) (o + c + 1))))
        (bitsAt o w (crossState p q.1.1).lower.1) (bitsAt o w (crossState p r.1.1).lower.1)
        u.1 u.2 = true
    swap
    · simpa [hA] using ih
    by_cases hB' : isPure w (upAt o w (Finset.Icc 1 m \ S)) (bitsAt o w (P.top q.1.2).compl.1)
        (bitsAt o w (P.top r.1.2).compl.1) T' J' = true
    · simp only [IdemState.compl] at hB' ih ⊢
      simp only [hA, hB', Bool.and_self, if_true, List.map_cons, List.sum_cons,
        TensorProduct.add_tmul, ← ih, Frame.value, (crossingOf_gen q.1.1).1,
        (crossingOf_gen r.1.1).1]
      rfl
    · simp only [IdemState.compl] at hB'
      rw [place_eq_zero_of_not_isPure (x := (P.top q.1.2).compl) (y := (P.top r.1.2).compl)
        (Frame.sameOutside_compl hso) hw hroom (Bool.eq_false_iff.2 hB'), TensorProduct.tmul_zero]
      rw [place_eq_zero_of_not_isPure (x := (P.top q.1.2).compl) (y := (P.top r.1.2).compl)
        (Frame.sameOutside_compl hso) hw hroom (Bool.eq_false_iff.2 hB'),
        TensorProduct.tmul_zero] at ih
      simp only [hA, hB', Bool.and_false, Bool.false_eq_true, if_false]
      exact ih

open Classical in
/-- One input of the crossing on the letters outside the window. -/
theorem opOne_pointLetter {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) (htw : t ≤ o ∨ o + w < t)
    (q r : ((crossingOf p m k S₂ (o + c)).box Y).Gen) :
    opOne (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1
        ((P.pointLetter t : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) q.1.2 r.1.2) =
      ((P.below hb hc hcw hw (p := p)).pointLetter t :
        Matrix _ _ (Coef m k (S₂.image (Equiv.swap (o + c) (o + c + 1))) S)) q r := by
  obtain ⟨-, hq2, hq3⟩ := crossingOf_gen q.1.1
  obtain ⟨-, hr2, hr3⟩ := crossingOf_gen r.1.1
  have eq' : (crossState p q.1.1).upper = P.bot q.1.2 := by rw [hb, ← hq2]; exact q.2
  have er' : (crossState p r.1.1).upper = P.bot r.1.2 := by rw [hb, ← hr2]; exact r.2
  have key : ∀ (v : ℕ) (b : Bool), v = 1 ∧ b = false ∨ v = 2 →
      extend (fun a => (crossingOf p m k S₂ (o + c)).op q.1.1 [a] r.1.1)
          (place (t - 1) 1 (P.bot q.1.2) (P.bot r.1.2) [v] [b] : SliceAlgebra m k S₂) =
        if cornerOf p q.1.1 = cornerOf p r.1.1 then
          place (t - 1) 1 (crossState p q.1.1).lower (crossState p r.1.1).lower [v] [b] else 0 := by
    intro v b hv
    rw [← eq', ← er', hq3, hr3]
    obtain ⟨⟨gq, zq⟩, hgq⟩ := q
    obtain ⟨⟨gr, zr⟩, hgr⟩ := r
    have := extend_crossingOf_point (S := S₂) p (i := o + c) (by omega) (by omega) ht1 htm
      (by omega) (crossState p gq) (crossState p gr) hv
    cases p <;> exact this
  have hmem : t ∈ S₂.image (Equiv.swap (o + c) (o + c + 1)) ↔ t ∈ S₂ := by
    rw [mem_image_swap, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  simp only [Frame.pointLetter, Frame.below, List.cons.injEq]
  by_cases hz : P.corners q.1.2 = P.corners r.1.2
  swap
  · rw [if_neg hz, if_neg fun e => hz e.2, map_zero]
  rw [if_pos hz]
  simp only [letterTerm, map_add, opOne_tmul, key 1 false (Or.inl ⟨rfl, rfl⟩),
    key 2 _ (Or.inr rfl), hmem]
  by_cases hcor : cornerOf p q.1.1 = cornerOf p r.1.1
  · rw [if_pos hcor, if_pos hcor, if_pos ⟨hcor, hz⟩, (crossingOf_gen q.1.1).1,
      (crossingOf_gen r.1.1).1]
  · rw [if_neg hcor, if_neg hcor, if_neg fun e => hcor e.1, TensorProduct.zero_tmul,
      TensorProduct.zero_tmul, add_zero]

omit hb hw in
open Classical in
/-- Pairs with a letter outside the window give nothing. -/
theorem opTwo_pointLetter {t : ℕ} (ht1 : 1 ≤ t) (htw : t ≤ o ∨ o + w < t)
    (x y : (crossingOf p m k S₂ (o + c)).Gen) (g h : Y.Gen) (s : Coef m k S₂ S) :
    opTwo (crossingOf p m k S₂ (o + c)) x y
        ((P.pointLetter t : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) g h) s = 0 ∧
      opTwo (crossingOf p m k S₂ (o + c)) x y s
        ((P.pointLetter t : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) g h) = 0 := by
  have key := fun u v b => extend_crossingOf_pair_eq_zero (S := S₂) p (t := t) (i := o + c) ht1
    (by omega) x y (P.bot g) (P.bot h) v b u
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' h1 h2 => simp [h1.1, h1.2, h2.1, h2.2]
  | tmul u u' =>
    rw [Frame.pointLetter]
    split_ifs
    · simp only [letterTerm, map_add, LinearMap.add_apply, opTwo_tmul, (key u _ _).1,
        (key u _ _).2, TensorProduct.zero_tmul, add_zero, and_self]
    · simp

open Classical in
/-- One input of the crossing on a term of the window. -/
theorem opOne_value (hB : upB = upAt o w (Finset.Icc 1 m \ S))
    (q r : ((crossingOf p m k S₂ (o + c)).box Y).Gen)
    (hso : SameOutside o w (P.top q.1.2).1 (P.top r.1.2).1) {d : Data}
    (hd : survives w (upAt o w S₂) upB (P.code q.1.2) (P.code r.1.2) d = true) :
    opOne (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1
        (P.value P q.1.2 r.1.2 d : Coef m k S₂ S) =
      (((crossOne w (p, c) (cornerOf p q.1.1) (cornerOf p r.1.1) d).filter fun d =>
        survives w (upAt o w (S₂.image (Equiv.swap (o + c) (o + c + 1)))) upB
          ((P.below hb hc hcw hw (p := p)).code q) ((P.below hb hc hcw hw (p := p)).code r) d).map
        ((P.below hb hc hcw hw (p := p)).value (P.below hb hc hcw hw (p := p)) q r)).sum := by
  have hd' : survives w (upAt o w S₂) upB (genNum (gensOf w st) (P.num q.1.2))
      (genNum (gensOf w st) (P.num r.1.2)) d = true := by rwa [P.genNum_num, P.genNum_num]
  have hs : Frame.Sees o w S₂ m S (upAt o w S₂) upB := ⟨hw, rfl, hB⟩
  obtain ⟨dA, dB⟩ := Frame.isData_of_survives (P := P) (Q := P) hs hso hd'
  obtain ⟨hpA, -⟩ := Frame.isPure_of_survives (P := P) (Q := P) hs hd'
  obtain ⟨-, a, ha, hal, har, haw, hag⟩ := place_ne_zero (P.sameOutside_bot P hso) hw hpA
  obtain ⟨-, hq2, hq3⟩ := crossingOf_gen q.1.1
  obtain ⟨-, hr2, hr3⟩ := crossingOf_gen r.1.1
  have eq' : (crossState p q.1.1).upper = P.bot q.1.2 := by rw [hb, ← hq2]; exact q.2
  have er' : (crossState p r.1.1).upper = P.bot r.1.2 := by rw [hb, ← hr2]; exact r.2
  have hop : (crossingOf p m k S₂ (o + c)).op q.1.1 [a] r.1.1 =
      outValue (o := o) (w := w) (crossState p q.1.1).lower (crossState p r.1.1).lower _
        (if p then oneInput w c (cornerOf p q.1.1) (cornerOf p r.1.1) d.wt d.gens
          else oneInput w c (cornerOf p r.1.1) (cornerOf p q.1.1) d.wt d.gens) := by
    rw [hq3, hr3]
    obtain ⟨⟨gq, zq⟩, hgq⟩ := q
    obtain ⟨⟨gr, zr⟩, hgr⟩ := r
    have := crossingOf_op_one S₂ hc hcw hw p (crossState p gq) (crossState p gr)
      (by rw [eq', er']; exact P.sameOutside_bot P hso) (hal.trans eq'.symm) (har.trans er'.symm)
      (⟨haw, hag⟩ : HasData o w a d.wt d.gens)
    cases p <;> exact this
  rw [Frame.value, opOne_tmul, ha, extend_basisElem, hop]
  exact (sum_survives P hb hc hcw hw hB q r hso _ (isRoomy_of_isData dB)).symm

open Classical in
/-- Two inputs of the crossing on terms of the window. -/
theorem opTwo_value (hB : upB = upAt o w (Finset.Icc 1 m \ S))
    (q r : ((crossingOf p m k S₂ (o + c)).box Y).Gen) (z : Y.Gen)
    (h1 : SameOutside o w (P.top q.1.2).1 (P.top z).1)
    (h2 : SameOutside o w (P.top z).1 (P.top r.1.2).1) {d e : Data}
    (hd : survives w (upAt o w S₂) upB (P.code q.1.2) (P.code z) d = true)
    (he : survives w (upAt o w S₂) upB (P.code z) (P.code r.1.2) e = true) :
    opTwo (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1
        (P.value P q.1.2 z d : Coef m k S₂ S) (P.value P z r.1.2 e) =
      (((crossTwo w (p, c) (cornerOf p q.1.1) (cornerOf p r.1.1) d e).filter fun d =>
        survives w (upAt o w (S₂.image (Equiv.swap (o + c) (o + c + 1)))) upB
          ((P.below hb hc hcw hw (p := p)).code q) ((P.below hb hc hcw hw (p := p)).code r) d).map
        ((P.below hb hc hcw hw (p := p)).value (P.below hb hc hcw hw (p := p)) q r)).sum := by
  have hso : SameOutside o w (P.top q.1.2).1 (P.top r.1.2).1 := fun a ha =>
    (h1 a ha).trans (h2 a ha)
  have hd' : survives w (upAt o w S₂) upB (genNum (gensOf w st) (P.num q.1.2))
      (genNum (gensOf w st) (P.num z)) d = true := by rwa [P.genNum_num, P.genNum_num]
  have he' : survives w (upAt o w S₂) upB (genNum (gensOf w st) (P.num z))
      (genNum (gensOf w st) (P.num r.1.2)) e = true := by rwa [P.genNum_num, P.genNum_num]
  have hs : Frame.Sees o w S₂ m S (upAt o w S₂) upB := ⟨hw, rfl, hB⟩
  obtain ⟨dA, dB⟩ := Frame.isData_of_survives (P := P) (Q := P) hs h1 hd'
  obtain ⟨eA, eB⟩ := Frame.isData_of_survives (P := P) (Q := P) hs h2 he'
  obtain ⟨hpA, -⟩ := Frame.isPure_of_survives (P := P) (Q := P) hs hd'
  obtain ⟨heA, -⟩ := Frame.isPure_of_survives (P := P) (Q := P) hs he'
  obtain ⟨-, a, ha, hal, har, haw, hag⟩ := place_ne_zero (P.sameOutside_bot P h1) hw hpA
  obtain ⟨-, b, hb', hbl, hbr, hbw, hbg⟩ := place_ne_zero (P.sameOutside_bot P h2) hw heA
  obtain ⟨-, hq2, hq3⟩ := crossingOf_gen q.1.1
  obtain ⟨-, hr2, hr3⟩ := crossingOf_gen r.1.1
  have eq' : (crossState p q.1.1).upper = P.bot q.1.2 := by rw [hb, ← hq2]; exact q.2
  have er' : (crossState p r.1.1).upper = P.bot r.1.2 := by rw [hb, ← hr2]; exact r.2
  have hop : (crossingOf p m k S₂ (o + c)).op q.1.1 [a, b] r.1.1 =
      outValue (o := o) (w := w) (crossState p q.1.1).lower (crossState p r.1.1).lower _
        (if p then twoInputs w c (cornerOf p q.1.1) (cornerOf p r.1.1) d.wt d.gens e.wt e.gens
          else twoInputs w c (cornerOf p r.1.1) (cornerOf p q.1.1) e.wt e.gens d.wt d.gens) := by
    rw [hq3, hr3]
    obtain ⟨⟨gq, zq⟩, hgq⟩ := q
    obtain ⟨⟨gr, zr⟩, hgr⟩ := r
    have := crossingOf_op_two S₂ hc hcw hw p (crossState p gq) (crossState p gr)
      (by rw [eq', er']; exact P.sameOutside_bot P hso) (hal.trans eq'.symm) (har.trans hbl.symm)
      (hbr.trans er'.symm) (⟨haw, hag⟩ : HasData o w a d.wt d.gens)
      (⟨hbw, hbg⟩ : HasData o w b e.wt e.gens)
    cases p <;> exact this
  rw [Frame.value, Frame.value, opTwo_tmul, ha, hb', extend_basisElem, extend_basisElem, hop,
    place_mul_place dB eB, crossTwo]
  by_cases hdis : disjointGens w d.gens' e.gens' = true
  · rw [if_pos hdis, if_pos hdis]
    exact (sum_survives P hb hc hcw hw hB q r hso _
      ((isRoomy_of_isData dB).add (isRoomy_of_isData eB))).symm
  · rw [if_neg hdis, if_neg hdis]
    simp

open Classical in
/-- One and two inputs of the crossing on a matrix of the window. -/
theorem push_terms {X : Tab} (hX : isTab w (upAt o w S₂) (upAt o w (Finset.Icc 1 m \ S))
      (gensOf w st) (gensOf w st) X = true)
    (hnodup : (gensOf w st).Nodup) (q r : ((crossingOf p m k S₂ (o + c)).box Y).Gen)
    (hso : SameOutside o w (P.top q.1.2).1 (P.top r.1.2).1) :
    opOne (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1
        ((rowAt X (P.num q.1.2)).map (P.termValue P q.1.2 r.1.2) : List (Coef m k S₂ S)).sum +
      ∑ z, opTwo (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1
        ((P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) q.1.2 z)
        ((P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) z r.1.2) =
      ((((rowAt X (P.num q.1.2)).flatMap fun t =>
          (if t.1 = P.num r.1.2 then
            crossOne w (p, c) (cornerOf p q.1.1) (cornerOf p r.1.1) t.2 else []) ++
          (rowAt X t.1).flatMap fun u => if u.1 = P.num r.1.2 then
            crossTwo w (p, c) (cornerOf p q.1.1) (cornerOf p r.1.1) t.2 u.2 else []).filter fun d =>
        survives w (upAt o w (S₂.image (Equiv.swap (o + c) (o + c + 1))))
          (upAt o w (Finset.Icc 1 m \ S)) ((P.below hb hc hcw hw (p := p)).code q)
          ((P.below hb hc hcw hw (p := p)).code r) d).map
        ((P.below hb hc hcw hw (p := p)).value (P.below hb hc hcw hw (p := p)) q r)).sum := by
  have hs : Frame.Sees o w S₂ m S (upAt o w S₂) (upAt o w (Finset.Icc 1 m \ S)) := ⟨hw, rfl, rfl⟩
  have hz : ∀ z, (P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) q.1.2 z =
      if SameOutside o w (P.top q.1.2).1 (P.top z).1 then
        ((rowAt X (P.num q.1.2)).map (P.termValue P q.1.2 z)).sum else 0 := fun z => rfl
  calc opOne (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1 ((rowAt X (P.num q.1.2)).map (P.termValue P q.1.2 r.1.2)).sum +
        ∑ z, opTwo (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1 ((P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) q.1.2 z)
          ((P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) z r.1.2)
      = ((rowAt X (P.num q.1.2)).map fun t => opOne (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1 (P.termValue P q.1.2 r.1.2 t)).sum +
        ((rowAt X (P.num q.1.2)).map fun t => ∑ z, if SameOutside o w (P.top q.1.2).1 (P.top z).1 then
          opTwo (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1 (P.termValue P q.1.2 z t)
            ((P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) z r.1.2) else 0).sum := by
        refine congrArg₂ (· + ·) (by rw [map_list_sum, List.map_map]; rfl) ?_
        rw [← sum_map_finsetSum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hz]
        split_ifs with h1
        · rw [map_list_sum, List.map_map]
          generalize rowAt X (P.num q.1.2) = l
          induction l with
          | nil => simp
          | cons t l ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, LinearMap.add_apply, ih]
        · simp
    _ = _ := by
        rw [← List.sum_map_add, List.flatMap, List.filter_flatten, List.map_map,
          List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun t htm => ?_)
        obtain ⟨hlt, hsurv⟩ := Frame.of_isTab hX q.1.2 t htm
        simp only [Function.comp_apply, List.filter_append, List.map_append, List.sum_append]
        refine congrArg₂ (· + ·) ?_ ?_
        · by_cases h1 : t.1 = P.num r.1.2
          · rw [if_pos h1, Frame.termValue, if_pos h1.symm]
            refine opOne_value P hb hc hcw hw rfl q r hso ?_
            rwa [h1, P.genNum_num, P.genNum_num] at hsurv
          · rw [if_neg h1, Frame.termValue, if_neg (Ne.symm h1), map_zero]
            rfl
        · obtain ⟨z, ⟨hzn, hzo⟩, huniq⟩ :=
            Frame.existsUnique_end (P := P) (Q := P) hs q.1.2 hlt hsurv hnodup
          rw [Finset.sum_eq_single z (fun z' _ hne => by
            by_cases hn : P.num z' = t.1
            · rw [if_neg fun e => hne (huniq z' ⟨hn, e⟩)]
            · simp [Frame.termValue, hn]) (by simp), if_pos hzo, Frame.termValue, if_pos hzn,
            Frame.real, if_pos (show SameOutside o w (P.top z).1 (P.top r.1.2).1 from fun a ha =>
              ((hzo a ha).symm).trans (hso a ha)), hzn,
            map_list_sum, List.map_map, List.flatMap, List.filter_flatten, List.map_map,
            List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
          refine congrArg List.sum (List.map_congr_left fun u hum => ?_)
          obtain ⟨hult, husurv⟩ := Frame.of_isTab hX z u (hzn ▸ hum)
          simp only [Function.comp_apply]
          by_cases h1 : u.1 = P.num r.1.2
          · rw [if_pos h1, Frame.termValue, if_pos h1.symm]
            refine opTwo_value P hb hc hcw hw rfl q r z hzo
              (fun a ha => ((hzo a ha).symm).trans (hso a ha)) ?_ ?_
            · rwa [← hzn, P.genNum_num, P.genNum_num] at hsurv
            · rwa [h1, P.genNum_num, P.genNum_num] at husurv
          · rw [if_neg h1, Frame.termValue, if_neg (Ne.symm h1), map_zero]
            rfl


open Classical in
/-- The part of the window. -/
theorem push_core (ht : P.top = Y.right) (hA : upAt o w S₂ = upBelowAll w st (upAt o w S))
    {X : Tab} (hX : isTab w (upAt o w S₂) (upAt o w (Finset.Icc 1 m \ S)) (gensOf w st)
      (gensOf w st) X = true)
    (hnodup : (gensOf w st).Nodup) (q r : ((crossingOf p m k S₂ (o + c)).box Y).Gen) :
    (if q.1.2 = r.1.2 then (crossingOf p m k S₂ (o + c)).op q.1.1 [] r.1.1 ⊗ₜ[ZMod 2]
        basisElem (PureElement.idem (Y.right q.1.2).compl) else 0) +
      opOne (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1
        ((P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) q.1.2 r.1.2) +
      ∑ z, opTwo (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1
        ((P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) q.1.2 z)
        ((P.real P X : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) z r.1.2) =
      ((P.below hb hc hcw hw (p := p)).real (P.below hb hc hcw hw (p := p))
        (push w (upAt o w S) st (p, c) X) :
          Matrix _ _ (Coef m k (S₂.image (Equiv.swap (o + c) (o + c + 1))) S)) q r := by
  have hs : Frame.Sees o w S₂ m S (upAt o w S₂) (upAt o w (Finset.Icc 1 m \ S)) := ⟨hw, rfl, rfl⟩
  have hup : upBelowAll w ((p, c) :: st) (upAt o w S) =
      upAt o w (S₂.image (Equiv.swap (o + c) (o + c + 1))) := by
    rw [upBelowAll, ← hA, upAt_image_swap hc hcw]
  have hupB : (upAt o w S).map (fun b => !b) = upAt o w (Finset.Icc 1 m \ S) := by
    simp only [upAt, List.map_map]
    refine List.map_congr_left fun s hs' => ?_
    rw [List.mem_range] at hs'
    simp [show o + s + 1 ≤ m by omega]
  by_cases hso : SameOutside o w (P.top q.1.2).1 (P.top r.1.2).1
  swap
  · rw [Frame.real, if_neg hso, Frame.real, if_neg (show ¬ SameOutside o w
      ((P.below hb hc hcw hw (p := p)).top q).1 ((P.below hb hc hcw hw (p := p)).top r).1 from hso),
      map_zero, add_zero,
      if_neg fun e => hso (by rw [e]; exact fun _ _ => Iff.rfl), zero_add]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [Frame.real]
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hso
    all_goals simp
  set P' := P.below hb hc hcw hw (p := p)
  set i₀ := P.num q.1.2
  rw [Frame.real, if_pos hso, Frame.real, if_pos (show SameOutside o w (P'.top q).1 (P'.top r).1
    from hso)]
  simp only [push]
  rw [rowAt_map_num P', sum_flatMap_range P' P' q r, hupB, hup, P'.genNum_num]
  have hold : ∀ x : ((crossingOf p m k S₂ (o + c)).box Y).Gen,
      (gensOf w st).findIdx (fun h => h.corners == (P'.code x).corners.tail &&
        h.top == (P'.code x).top) = P.num x.1.2 := fun x => findIdx_code P x.1.2
  have habove : (List.map (fun g => ((gensOf w st).findIdx (fun h => h.corners == g.corners.tail &&
      h.top == g.top), g.corners.headD .north)) (gensOf w ((p, c) :: st))).getD (P'.num r)
        (0, .north) = (P.num r.1.2, cornerOf p r.1.1) := by
    rw [List.getD_eq_getElem _ _ (by simpa using P'.num_lt r), List.getElem_map,
      show (gensOf w ((p, c) :: st))[P'.num r]'(P'.num_lt r) = P'.code r from
        (List.getD_eq_getElem _ _ (P'.num_lt r)).symm.trans (P'.genNum_num r), hold]
    rfl
  rw [habove, hold, show (P'.code r).corners.headD .north = cornerOf p r.1.1 from rfl,
    show (P'.code q).corners.headD .north = cornerOf p q.1.1 from rfl, List.filter_append,
    List.map_append, List.sum_append]
  have hiff : q.1.2 = r.1.2 ↔ i₀ = P.num r.1.2 := by
    refine ⟨fun e => congrArg P.num e, fun e => ?_⟩
    have hc' : P.code q.1.2 = P.code r.1.2 := by rw [← P.genNum_num, ← P.genNum_num]; exact congrArg _ e
    refine P.ext _ _ (congrArg Gen.corners hc') (Subtype.ext (Finset.ext fun a => ?_))
    by_cases ha : a < o ∨ o + w < a
    · exact hso a ha
    · have hb' := congrArg (fun c : Gen => bit c.top (a - o)) hc'
      simp only [Frame.code, bit_bitsAt, Nat.add_sub_cancel' (show o ≤ a by omega),
        show a - o ≤ w by omega, true_and] at hb'
      exact decide_eq_decide.1 hb'
  refine (add_assoc _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · by_cases he : q.1.2 = r.1.2
    · rw [if_pos he, if_pos (hiff.1 he)]
      obtain ⟨-, hq2, hq3⟩ := crossingOf_gen q.1.1
      obtain ⟨-, hr2, hr3⟩ := crossingOf_gen r.1.1
      have euu : (crossState p q.1.1).upper = (crossState p r.1.1).upper := by
        rw [← hq2, ← hr2, q.2, r.2, he]
      have hop : (crossingOf p m k S₂ (o + c)).op q.1.1 [] r.1.1 =
          outValue (o := o) (w := w) (crossState p q.1.1).lower (crossState p r.1.1).lower _
            ((crossNone w (p, c) (cornerOf p q.1.1) (cornerOf p r.1.1)).map fun d =>
              (d.wt, d.gens)) := by
        rw [hq3, hr3]
        obtain ⟨⟨gq, zq⟩, hgq⟩ := q
        obtain ⟨⟨gr, zr⟩, hgr⟩ := r
        have := crossingOf_op_nil S₂ hc hcw hw p (crossState p gq) (crossState p gr) euu
        cases p <;> exact this
      rw [hop, ← ht, ← place_zero (o := o) (w := w), show
        crossNone w (p, c) (cornerOf p q.1.1) (cornerOf p r.1.1) =
          ((crossNone w (p, c) (cornerOf p q.1.1) (cornerOf p r.1.1)).map fun d =>
            (d.wt, d.gens)).map fun u => (⟨u.1, u.2, List.replicate w 0, noGens w⟩ : Data) from ?_]
      · rw [sum_survives P hb hc hcw hw rfl q r hso _ isRoomy_zero, List.map_map]
        exact congrArg₂ (fun a b => a ⊗ₜ[ZMod 2] b) (congrArg _ (by simp [Function.comp_def])) (by rw [he])
      · simp only [crossNone]
        split_ifs <;> simp [List.map_map, Function.comp_def]
    · rw [if_neg he, if_neg (mt hiff.2 he)]
      rfl
  exact push_terms P hb hc hcw hw hX hnodup q r hso

open Classical in
/-- The crossing takes the letters outside and a matrix of the window to those of the pushed
matrix. -/
theorem pushMatrix_eq (ht : P.top = Y.right)
    (hA : upAt o w S₂ = upBelowAll w st (upAt o w S)) {X : Tab}
    (hX : isTab w (upAt o w S₂) (upAt o w (Finset.Icc 1 m \ S)) (gensOf w st) (gensOf w st) X =
      true)
    (hnodup : (gensOf w st).Nodup) {M : Matrix Y.Gen Y.Gen (Coef m k S₂ S)}
    (hM : M = P.farPart + P.real P X) (q r : ((crossingOf p m k S₂ (o + c)).box Y).Gen) :
    pushMatrix (crossingOf p m k S₂ (o + c))
        (fun z => basisElem (PureElement.idem (Y.right z).compl)) M q.1 r.1 =
      (((P.below hb hc hcw hw (p := p)).farPart + (P.below hb hc hcw hw (p := p)).real
        (P.below hb hc hcw hw (p := p)) (push w (upAt o w S) st (p, c) X) :
          Matrix _ _ (Coef m k (S₂.image (Equiv.swap (o + c) (o + c + 1))) S))) q r := by
  have hs : Frame.Sees o w S₂ m S (upAt o w S₂) (upAt o w (Finset.Icc 1 m \ S)) := ⟨hw, rfl, rfl⟩
  have hup : upBelowAll w ((p, c) :: st) (upAt o w S) =
      upAt o w (S₂.image (Equiv.swap (o + c) (o + c + 1))) := by
    rw [upBelowAll, ← hA, upAt_image_swap hc hcw]
  have hupB : (upAt o w S).map (fun b => !b) = upAt o w (Finset.Icc 1 m \ S) := by
    simp only [upAt, List.map_map]
    refine List.map_congr_left fun s hs' => ?_
    rw [List.mem_range] at hs'
    simp [show o + s + 1 ≤ m by omega]
  have hfar : ∀ g h, opOne (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1
      ((P.farPart : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) g h) = ∑ t ∈ (Finset.Icc 1 m).filter
        (fun t => t ≤ o ∨ o + w < t), opOne (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1 (P.pointLetter t g h) := fun g h => by
    rw [Frame.farPart_apply, map_sum]
  have hfar2 : ∀ (g h : Y.Gen) (s : Coef m k S₂ S),
      opTwo (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1 ((P.farPart : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) g h) s = 0 ∧
        opTwo (crossingOf p m k S₂ (o + c)) q.1.1 r.1.1 s ((P.farPart : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) g h) = 0 :=
    fun g h s => by
    simp only [Frame.farPart_apply, map_sum, LinearMap.sum_apply]
    constructor <;> refine Finset.sum_eq_zero fun t ht' => ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht'
    · exact (opTwo_pointLetter P hc hcw ht'.1.1 ht'.2 _ _ g h s).1
    · exact (opTwo_pointLetter P hc hcw ht'.1.1 ht'.2 _ _ g h s).2
  simp only [pushMatrix, hM, Matrix.add_apply, map_add, LinearMap.add_apply, (hfar2 _ _ _).1,
    (hfar2 _ _ _).2, zero_add]
  rw [hfar, Frame.farPart_apply, Finset.sum_congr rfl fun t ht' => opOne_pointLetter P hb hc hcw hw
    (Finset.mem_Icc.1 (Finset.mem_filter.1 ht').1).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 ht').1).2
    (Finset.mem_filter.1 ht').2 q r]
  refine Eq.trans ?_ (congrArg _ (push_core P hb hc hcw hw ht hA hX hnodup q r))
  abel

end Push

end BorderedKnot.DDWindow

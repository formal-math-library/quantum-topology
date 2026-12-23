/-
The matrices of a window realised in a slice.
-/
import Canon.Lemmas.BorderedKnot.Duality.CanonicalDD
import Canon.Lemmas.BorderedKnot.Duality.DD.Window
import Mathlib.Data.List.GetD

/-!
# Matrices of a window in a slice

A frame numbers the generators of a word of crossings in a window of a slice by the corners and
the states seen in the window.  A matrix of the window becomes a matrix over the tensor product,
and sums, products and differentials of these are computed in the window.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.Frame.real_mul_real`: products.
* `BorderedKnot.DDWindow.Frame.map_dTensor_real`: differentials.
* `BorderedKnot.DDWindow.Frame.real_eq_zero`: a matrix that vanishes in the window.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD

variable {m k o w : ℕ} {S S₂ : Finset ℕ}

/-- The coefficients over a slice. -/
abbrev Coef (m k : ℕ) (S₂ S : Finset ℕ) : Type :=
  Tensor m k S₂ m (m + 1 - k) (Finset.Icc 1 m \ S)

/-- A list summed after a map. -/
theorem sum_map_finsetSum {α β M : Type*} [AddCommMonoid M] (l : List α) (s : Finset β)
    (f : α → β → M) : ∑ b ∈ s, (l.map fun a => f a b).sum = (l.map fun a => ∑ b ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

/-- The generators of crossings in a window, seen in a slice: each is known from its corners and
its state above. -/
structure Frame (m k o w : ℕ) (G : List Gen) (Z : Type*) where
  /-- The state below. -/
  bot : Z → IdemState m k
  /-- The state above. -/
  top : Z → IdemState m k
  /-- The corners. -/
  corners : Z → List Corner
  code_mem : ∀ z, (⟨corners z, bitsAt o w (top z).1, bitsAt o w (bot z).1⟩ : Gen) ∈ G
  sameOutside : ∀ z, SameOutside o w (bot z).1 (top z).1
  ext : ∀ z z', corners z = corners z' → top z = top z' → z = z'
  exists_of : ∀ g ∈ G, ∀ u : IdemState m k, (∀ a, a ≤ w → (o + a ∈ u.1 ↔ bit g.top a = true)) →
    ∃ z, top z = u ∧ (⟨corners z, bitsAt o w (top z).1, bitsAt o w (bot z).1⟩ : Gen) = g

namespace Frame

variable {G G' G'' : List Gen} {Z Z' Z'' : Type*} (P : Frame m k o w G Z)
  (Q : Frame m k o w G' Z') (R : Frame m k o w G'' Z'')

/-- The generator of the window under a generator. -/
def code (z : Z) : Gen := ⟨P.corners z, bitsAt o w (P.top z).1, bitsAt o w (P.bot z).1⟩

/-- The number of a generator. -/
def num (z : Z) : ℕ := G.idxOf (P.code z)

theorem num_lt (z : Z) : P.num z < G.length := List.idxOf_lt_length_iff.2 (P.code_mem z)

theorem genNum_num (z : Z) : genNum G (P.num z) = P.code z := by
  rw [genNum, List.getD_eq_getElem _ _ (P.num_lt z)]
  exact List.getElem_idxOf _

open Classical in
/-- The value of one term of the window between two generators. -/
noncomputable def termValue (g : Z) (h : Z') (t : ℕ × Data) : Coef m k S₂ S :=
  if Q.num h = t.1 then
    place o w (P.bot g) (Q.bot h) t.2.wt t.2.gens ⊗ₜ[ZMod 2]
      place o w (P.top g).compl (Q.top h).compl t.2.wt' t.2.gens'
  else 0

open Classical in
/-- A matrix of the window in the slice. -/
noncomputable def real (X : Tab) : Matrix Z Z' (Coef m k S₂ S) := fun g h =>
  if SameOutside o w (P.top g).1 (Q.top h).1 then
    ((rowAt X (P.num g)).map (P.termValue Q g h)).sum
  else 0

theorem sameOutside_bot {g : Z} {h : Z'} (hgh : SameOutside o w (P.top g).1 (Q.top h).1) :
    SameOutside o w (P.bot g).1 (Q.bot h).1 := fun a ha =>
  ((P.sameOutside g a ha).trans (hgh a ha)).trans (Q.sameOutside h a ha).symm

theorem sameOutside_compl {x y : IdemState m k} (h : SameOutside o w x.1 y.1) :
    SameOutside o w x.compl.1 y.compl.1 := fun a ha => by
  simp only [IdemState.compl, Finset.mem_sdiff, h a ha]

variable {upA upB : List Bool}

/-- The window sees the upward points of both algebras. -/
structure Sees (o w : ℕ) (S₂ : Finset ℕ) (m : ℕ) (S : Finset ℕ) (upA upB : List Bool) : Prop where
  le : o + w ≤ m
  out : upA = upAt o w S₂
  compl : upB = upAt o w (Finset.Icc 1 m \ S)

variable {P Q R}

/-- A surviving term is pure on both sides. -/
theorem isPure_of_survives (hs : Sees o w S₂ m S upA upB) {g : Z} {h : Z'} {d : Data}
    (hd : survives w upA upB (genNum G (P.num g)) (genNum G' (Q.num h)) d = true) :
    isPure w (upAt o w S₂) (bitsAt o w (P.bot g).1) (bitsAt o w (Q.bot h).1) d.wt d.gens = true ∧
      isPure w (upAt o w (Finset.Icc 1 m \ S)) (bitsAt o w (P.top g).compl.1)
        (bitsAt o w (Q.top h).compl.1) d.wt' d.gens' = true := by
  rw [survives, Bool.and_eq_true, genNum_num, genNum_num, hs.out, hs.compl] at hd
  simp only [code, ← bitsAt_compl hs.le] at hd
  exact hd

/-- The data of a surviving term. -/
theorem isData_of_survives (hs : Sees o w S₂ m S upA upB) {g : Z} {h : Z'}
    (hgh : SameOutside o w (P.top g).1 (Q.top h).1) {d : Data}
    (hd : survives w upA upB (genNum G (P.num g)) (genNum G' (Q.num h)) d = true) :
    IsData S₂ (P.bot g) (Q.bot h) (spreadWt o w d.wt) (spreadGens o w d.gens) ∧
      IsData (Finset.Icc 1 m \ S) (P.top g).compl (Q.top h).compl (spreadWt o w d.wt')
        (spreadGens o w d.gens') :=
  ⟨(place_ne_zero (P.sameOutside_bot Q hgh) hs.le (isPure_of_survives hs hd).1).1,
    (place_ne_zero (sameOutside_compl hgh) hs.le (isPure_of_survives hs hd).2).1⟩

/-- The end of a term at a given generator is unique. -/
theorem existsUnique_end (hs : Sees o w S₂ m S upA upB) (g : Z) {j : ℕ} {d : Data}
    (hj : j < G'.length) (hd : survives w upA upB (genNum G (P.num g)) (genNum G' j) d = true)
    (hnodup : G'.Nodup) :
    ∃! h : Z', Q.num h = j ∧ SameOutside o w (P.top g).1 (Q.top h).1 := by
  have hw := hs.le
  have hcount : count w (bitsAt o w (P.top g).1) 0 = count w (genNum G' j).top 0 := by
    rw [survives, Bool.and_eq_true, P.genNum_num] at hd
    have hc := ((isPure_iff _ _ _ _ _).1 hd.2).1
    have key : ∀ b : List Bool, count w (complBits w b) 0 + count w b 0 = w + 1 := fun b => by
      have := List.length_eq_length_filter_add (l := List.range (w + 1)) (bit b)
      rw [List.length_range] at this
      rw [this, count, count, add_comm]
      congr 2
      refine List.filter_congr fun t ht => ?_
      rw [List.mem_range] at ht
      simp [bit, complBits, List.getD_eq_getElem?_getD, ht]
    have h1 := key (P.code g).top
    have h2 := key (genNum G' j).top
    simp only [code] at hc h1
    omega
  set g' := genNum G' j with hg'
  have hmem : g' ∈ G' := by
    rw [hg', genNum, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  let u : Finset ℕ := (P.top g).1.filter (fun a => a < o ∨ o + w < a) ∪
    (Finset.Icc o (o + w)).filter fun a => bit g'.top (a - o)
  have hbit : ∀ a, a ≤ w → (o + a ∈ u ↔ bit g'.top a = true) := fun a ha => by
    simp only [u, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Nat.add_sub_cancel_left]
    exact ⟨fun e => e.elim (fun e => absurd e.2 (by omega)) (·.2),
      fun e => Or.inr ⟨⟨by omega, by omega⟩, e⟩⟩
  have hso : SameOutside o w (P.top g).1 u := fun a ha => by
    simp only [u, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun e => Or.inl ⟨e, ha⟩, fun e => e.elim (·.1) fun e => absurd e.1 (by omega)⟩
  have hu : u ∈ (Finset.range (m + 1)).powersetCard k := by
    refine Finset.mem_powersetCard.2 ⟨fun a ha => ?_, ?_⟩
    · simp only [u, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_range]
      rcases ha with ⟨h1, -⟩ | ⟨h1, -⟩
      · have := (P.top g).le a h1
        omega
      · omega
    · have h0 : count w (bitsAt o w u) 0 = count w g'.top 0 := by
        unfold count
        refine congrArg List.length (List.filter_congr fun t ht => ?_)
        rw [List.mem_range, Nat.lt_succ_iff] at ht
        rw [bit_bitsAt]
        simp [ht, hbit t ht]
      have split : ∀ v : Finset ℕ, v.card = (v.filter fun a => a < o ∨ o + w < a).card +
          count w (bitsAt o w v) 0 := fun v => by
        rw [count_bitsAt, ← Finset.card_filter_add_card_filter_not (s := v)
          fun a => a < o ∨ o + w < a]
        congr 1
        exact congrArg Finset.card (Finset.filter_congr fun a _ => by omega)
      have h1 := split u
      have h2 := split (P.top g).1
      rw [(P.top g).card] at h2
      rw [h0, ← hcount, show u.filter (fun a => a < o ∨ o + w < a) =
        (P.top g).1.filter (fun a => a < o ∨ o + w < a) from Finset.ext fun a => by
          simp only [Finset.mem_filter]
          exact ⟨fun e => ⟨(hso a e.2).2 e.1, e.2⟩, fun e => ⟨(hso a e.2).1 e.1, e.2⟩⟩] at h1
      omega
  obtain ⟨h, h1, h2⟩ := Q.exists_of g' hmem ⟨u, hu⟩ hbit
  have hnum : Q.num h = j := by
    rw [num, code, h2, hg', genNum, List.getD_eq_getElem _ _ hj]
    exact hnodup.idxOf_getElem _ _
  refine ⟨h, ⟨hnum, h1 ▸ hso⟩, fun h' ⟨e1, e2⟩ => ?_⟩
  have hcode : Q.code h' = Q.code h := by
    rw [← Q.genNum_num h', ← Q.genNum_num h, e1, hnum]
  refine Q.ext h' h (congrArg Gen.corners hcode) (Subtype.ext (Finset.ext fun a => ?_))
  by_cases ha : a < o ∨ o + w < a
  · rw [← e2 a ha, h1]
    exact hso a ha
  · have hb := congrArg (fun c : Gen => bit c.top (a - o)) hcode
    simp only [code, bit_bitsAt, Nat.add_sub_cancel' (show o ≤ a by omega),
      show a - o ≤ w by omega, true_and] at hb
    exact decide_eq_decide.1 hb

variable (P Q R)

/-- The value of a term at its end. -/
noncomputable def value (g : Z) (h : Z') (d : Data) : Coef m k S₂ S :=
  place o w (P.bot g) (Q.bot h) d.wt d.gens ⊗ₜ[ZMod 2]
    place o w (P.top g).compl (Q.top h).compl d.wt' d.gens'

variable {P Q R}

/-- The rows of a matrix of surviving terms. -/
theorem of_isTab {X : Tab} (hX : isTab w upA upB G G' X = true) (g : Z) :
    ∀ t ∈ rowAt X (P.num g), t.1 < G'.length ∧
      survives w upA upB (genNum G (P.num g)) (genNum G' t.1) t.2 = true := by
  simp only [isTab, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hX
  exact fun t ht => hX.2 _ (P.num_lt g) t ht

theorem rowAt_map_range {n i : ℕ} (f : ℕ → List (ℕ × Data)) (hi : i < n) :
    rowAt ((List.range n).map f) i = f i := by
  simp [rowAt, List.getD_eq_getElem?_getD, hi]

open Classical in
/-- A product of two terms. -/
theorem value_mul_value (hs : Sees o w S₂ m S upA upB) {g : Z} {z : Z'} {h : Z''}
    (h1 : SameOutside o w (P.top g).1 (Q.top z).1)
    (h2 : SameOutside o w (Q.top z).1 (R.top h).1) {d e : Data}
    (hd : survives w upA upB (genNum G (P.num g)) (genNum G' (Q.num z)) d = true)
    (he : survives w upA upB (genNum G' (Q.num z)) (genNum G'' (R.num h)) e = true) :
    (P.value Q g z d * Q.value R z h e : Coef m k S₂ S) =
      (((mulData w d e).toList.filter fun f =>
        survives w upA upB (genNum G (P.num g)) (genNum G'' (R.num h)) f).map
          (P.value R g h)).sum := by
  obtain ⟨dA, dB⟩ := isData_of_survives hs h1 hd
  obtain ⟨eA, eB⟩ := isData_of_survives hs h2 he
  rw [value, value, Algebra.TensorProduct.tmul_mul_tmul, place_mul_place dA eA,
    place_mul_place dB eB]
  by_cases hj : disjointGens w d.gens e.gens = true ∧ disjointGens w d.gens' e.gens' = true
  swap
  · rcases not_and_or.1 hj with hj' | hj' <;> simp [mulData, hj']
  have h12 : SameOutside o w (P.top g).1 (R.top h).1 := fun a ha => (h1 a ha).trans (h2 a ha)
  have sA := dA.add eA
  have sB := dB.add eB
  rw [← funext (spreadWt_addWt (o := o) (w := w) d.wt e.wt), ← spreadGens_unionGens] at sA
  rw [← funext (spreadWt_addWt (o := o) (w := w) d.wt' e.wt'), ← spreadGens_unionGens] at sB
  simp only [mulData, hj.1, hj.2, Bool.and_self, if_true, Option.toList_some]
  set f : Data := ⟨addWt w d.wt e.wt, unionGens w d.gens e.gens, addWt w d.wt' e.wt',
    unionGens w d.gens' e.gens'⟩
  by_cases hp : survives w upA upB (genNum G (P.num g)) (genNum G'' (R.num h)) f = true
  · simp [hp, value, f]
  · simp only [List.filter_cons, hp, List.filter_nil]
    rw [survives, Bool.and_eq_true, genNum_num, genNum_num, hs.out, hs.compl] at hp
    simp only [code, ← bitsAt_compl hs.le] at hp
    rcases not_and_or.1 hp with hp | hp
    · rw [place_eq_zero (P.sameOutside_bot R h12) hs.le sA (Bool.eq_false_iff.2 hp),
        TensorProduct.zero_tmul]
      rfl
    · rw [place_eq_zero (sameOutside_compl h12) hs.le sB (Bool.eq_false_iff.2 hp),
        TensorProduct.tmul_zero]
      rfl

open Classical in
/-- Matrices of the window multiply there. -/
theorem real_mul_real [Fintype Z'] (hs : Sees o w S₂ m S upA upB) (hnodup : G'.Nodup) {X Y : Tab}
    (hX : isTab w upA upB G G' X = true) (hY : isTab w upA upB G' G'' Y = true) :
    (P.real Q X * Q.real R Y : Matrix Z Z'' (Coef m k S₂ S)) =
      P.real R (mulTab w upA upB G G'' X Y) := by
  ext g h
  rw [Matrix.mul_apply]
  by_cases hgh : SameOutside o w (P.top g).1 (R.top h).1
  swap
  · rw [real, if_neg hgh]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [real]
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hgh
    all_goals simp
  rw [real, if_pos hgh, mulTab, rowAt_map_range _ (P.num_lt g)]
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  calc ∑ z, P.real Q X g z * Q.real R Y z h
      = ∑ z, ((rowAt X (P.num g)).map fun t =>
          if SameOutside o w (P.top g).1 (Q.top z).1 then P.termValue Q g z t * Q.real R Y z h
          else 0).sum := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [real]
        split_ifs with h1
        · exact (List.sum_map_mul_right _ _ _).symm
        · simp
    _ = ((rowAt X (P.num g)).map fun t => ∑ z,
          if SameOutside o w (P.top g).1 (Q.top z).1 then P.termValue Q g z t * Q.real R Y z h
          else 0).sum := sum_map_finsetSum _ _ _
    _ = _ := by
        refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
        obtain ⟨hlt, hsurv⟩ := of_isTab hX g t ht
        obtain ⟨z, ⟨hz, hso⟩, huniq⟩ := existsUnique_end hs g hlt hsurv hnodup
        rw [Finset.sum_eq_single z (fun z' _ hne => by
          by_cases hn : Q.num z' = t.1
          · rw [if_neg fun e => hne (huniq z' ⟨hn, e⟩)]
          · simp [termValue, hn]) (by simp), if_pos hso, termValue, if_pos hz]
        have hzh : SameOutside o w (Q.top z).1 (R.top h).1 :=
          fun a ha => ((hso a ha).symm).trans (hgh a ha)
        rw [real, if_pos hzh, ← List.sum_map_mul_left, Function.comp_apply, Function.comp_apply,
          List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map, ← hz]
        refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
        rw [Function.comp_apply, Function.comp_apply, List.map_map]
        by_cases hu' : R.num h = u.1
        · rw [termValue, if_pos hu']
          refine (value_mul_value hs hso hzh (hz ▸ hsurv)
            (hu' ▸ (of_isTab hY z u hu).2)).trans (congrArg List.sum ?_)
          rw [hu']
          exact List.map_congr_left fun f _ => by simp [termValue, value, hu']
        · rw [termValue, if_neg hu', mul_zero, eq_comm]
          refine List.sum_eq_zero fun v hv => ?_
          obtain ⟨f, -, rfl⟩ := List.mem_map.1 hv
          simp [termValue, hu']

open Classical in
/-- Sums are taken in the window. -/
theorem real_add_real {n : ℕ} (hn : G.length ≤ n) (X Y : Tab) :
    (P.real Q (addTab n X Y) : Matrix Z Z' (Coef m k S₂ S)) = P.real Q X + P.real Q Y := by
  ext g h
  simp only [Matrix.add_apply, real, addTab, rowAt_map_range _ ((P.num_lt g).trans_le hn),
    List.map_append, List.sum_append]
  split_ifs <;> simp

open Classical in
/-- Toggling does not change a value over the field with two elements. -/
theorem sum_map_toggle {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (f : ℕ × Data → M)
    (t : ℕ × Data) (l : List (ℕ × Data)) :
    ((toggle t l).map f).sum = f t + (l.map f).sum := by
  unfold toggle
  split_ifs with ht
  · rw [((List.perm_cons_erase ht).map f).sum_eq, List.map_cons, List.sum_cons, ← add_assoc,
      ZModModule.add_self, zero_add]
  · simp

/-- A matrix that vanishes modulo two in the window vanishes. -/
theorem real_eq_zero {X : Tab} (hX : isZero X = true) :
    (P.real Q X : Matrix Z Z' (Coef m k S₂ S)) = 0 := by
  ext g h
  rw [Matrix.zero_apply, real]
  split_ifs
  swap
  · rfl
  have key : ∀ l, ((reduceRow l).map (P.termValue Q g h)).sum =
      ((l.map (P.termValue Q g h)).sum : Coef m k S₂ S) := fun l => by
    induction l with
    | nil => rfl
    | cons t l ih => simp only [reduceRow, List.foldr_cons] at ih ⊢; simp [sum_map_toggle, ih]
  rw [← key]
  rcases lt_or_ge (P.num g) X.length with hlt | hge
  · have := List.all_eq_true.1 hX _ (List.getElem_mem hlt)
    rw [rowAt, List.getD_eq_getElem _ _ hlt, List.isEmpty_iff.1 this]
    rfl
  · rw [rowAt, List.getD_eq_default _ _ hge]
    rfl

open Classical in
/-- The differential is taken in the window. -/
theorem map_dTensor_real (hs : Sees o w S₂ m S upA upB) {X : Tab}
    (hX : isTab w upA upB G G' X = true) :
    ((P.real Q X : Matrix Z Z' (Coef m k S₂ S)).map dTensor) =
      P.real Q (diffTab w upA upB G G' X) := by
  ext g h
  rw [Matrix.map_apply, real, real]
  split_ifs with hgh
  swap
  · simp
  rw [map_list_sum, List.map_map, diffTab, rowAt_map_range _ (P.num_lt g), List.flatMap,
    List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨hlt, hsurv⟩ := of_isTab hX g t ht
  simp only [Function.comp_apply]
  by_cases hh : Q.num h = t.1
  swap
  · rw [termValue, if_neg hh, map_zero, eq_comm]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hv
    simp only [List.mem_flatMap, List.mem_map] at hf
    obtain ⟨s, -, d, -, rfl⟩ := hf
    simp [termValue, hh]
  rw [termValue, if_pos hh, dTensor_tmul]
  rw [← hh] at hsurv ⊢
  obtain ⟨dA, dB⟩ := isData_of_survives hs hgh hsurv
  simp only [place]
  rw [dA.differential_elemOf, dB.differential_elemOf, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]
  have hrange : ∀ J : List Bool, spreadGens o w J =
      ((Finset.range w).filter fun s => genAt J (s + 1)).image (o + · + 1) := fun J => by
    ext a
    simp only [mem_spreadGens, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨a - o - 1, ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, by omega, by rwa [show o + s + 1 - o = s + 1 by omega]⟩
  have hoff : ∀ J : List Bool, ∀ s < w,
      spreadGens o w ((List.range w).map fun r => decide (r ≠ s) && genAt J (r + 1)) =
        (spreadGens o w J).erase (o + s + 1) := fun J s hsw => by
    ext a
    simp only [Finset.mem_erase, mem_spreadGens]
    by_cases ha : o < a ∧ a ≤ o + w
    · rw [genAt_map_range _ (by omega) (by omega), Nat.sub_add_cancel (by omega)]
      simp only [ha.1, ha.2, true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact and_congr_left' (by omega)
    · exact ⟨fun e => absurd ⟨e.1, e.2.1⟩ ha, fun e => absurd ⟨e.2.1, e.2.2.1⟩ ha⟩
  have erase : ∀ {S' : Finset ℕ} {k' : ℕ} {x y : IdemState m k'} {T : ℕ → ℕ} {J : Finset ℕ} (j : ℕ),
      IsData S' x y T J → IsData S' x y T (J.erase j) := fun j hd =>
    ⟨fun a => le_trans (by
      gcongr
      split_ifs with e1 e2 <;> first | omega | exact absurd (Finset.mem_of_mem_erase e1) e2)
      (hd.min_le a), hd.parity, hd.support, (Finset.erase_subset _ _).trans hd.gens_subset⟩
  have hsum : ∀ (J : List Bool) (F : ℕ → Coef m k S₂ S), ∑ j ∈ spreadGens o w J, F j =
      ((List.range w).map fun s => if genAt J (s + 1) then F (o + s + 1) else 0).sum :=
    fun J F => by
      rw [hrange J, Finset.sum_image (fun a _ b _ e => by simpa using e), Finset.sum_filter]
      rfl
  rw [hsum, hsum, ← List.sum_map_add, List.flatMap, List.map_flatten, List.sum_flatten,
    List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s hsw => ?_)
  rw [List.mem_range] at hsw
  simp only [Function.comp_apply, List.filter_append, List.map_append, List.sum_append]
  congr 1
  all_goals split_ifs with hgen
  all_goals try rfl
  all_goals
    simp only [List.filter_cons, List.filter_nil]
    split_ifs with hp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termValue,
      if_true, place, hoff _ s hsw]
  · rw [survives, Bool.and_eq_true, genNum_num, genNum_num, hs.out, hs.compl] at hp
    simp only [code, ← bitsAt_compl hs.le] at hp
    have hB : isPure w (upAt o w (Finset.Icc 1 m \ S)) (bitsAt o w (P.top g).compl.1)
        (bitsAt o w (Q.top h).compl.1) t.2.wt' t.2.gens' = true := (isPure_of_survives hs hsurv).2
    have := place_eq_zero (P.sameOutside_bot Q hgh) hs.le
      (J := (List.range w).map fun r => decide (r ≠ s) && genAt t.2.gens (r + 1))
      (T := t.2.wt) ((hoff _ s hsw).symm ▸ erase _ dA)
      (Bool.eq_false_iff.2 fun e => hp ⟨e, hB⟩)
    rw [place, hoff _ s hsw] at this
    simp [this]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termValue,
      if_true, place, hoff _ s hsw]
  · rw [survives, Bool.and_eq_true, genNum_num, genNum_num, hs.out, hs.compl] at hp
    simp only [code, ← bitsAt_compl hs.le] at hp
    have hA : isPure w (upAt o w S₂) (bitsAt o w (P.bot g).1) (bitsAt o w (Q.bot h).1)
        t.2.wt t.2.gens = true := (isPure_of_survives hs hsurv).1
    have := place_eq_zero (sameOutside_compl hgh) hs.le
      (J := (List.range w).map fun r => decide (r ≠ s) && genAt t.2.gens' (r + 1))
      (T := t.2.wt') ((hoff _ s hsw).symm ▸ erase _ dB)
      (Bool.eq_false_iff.2 fun e => hp ⟨hA, e⟩)
    rw [place, hoff _ s hsw] at this
    simp [this]

end Frame

end BorderedKnot.DDWindow

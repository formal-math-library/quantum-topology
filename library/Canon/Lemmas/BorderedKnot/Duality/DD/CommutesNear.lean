/-
The letters next to a window, by computations in the window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.BesideLetters

/-!
# Letters next to a window

At a point next to a window the letter of weight two joins a state to itself and commutes with
every matrix of the window, and the letter of weight one commutes with it when the partners of
its terms pair up.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.Frame.farPart_mul_real_of_commutesNear`: all letters outside commute.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD

variable {m k o w : ℕ} {S S₂ : Finset ℕ} {right : Bool}

namespace Frame

variable {upA upB : List Bool} {G H : List Gen} {Z Z' : Type*} {P : Frame m k o w G Z}
  {Q : Frame m k o w H Z'}

open Classical in
/-- The letter of weight one at a point, between generators with the same corners. -/
noncomputable def shiftLetter (P : Frame m k o w G Z) (t : ℕ) : Matrix Z Z (Coef m k S₂ S) :=
  fun g h => if P.corners g = P.corners h then
    place (t - 1) 1 (P.bot g) (P.bot h) [1] [false] ⊗ₜ[ZMod 2]
      place (t - 1) 1 (P.top g).compl (P.top h).compl [1] [false] else 0

open Classical in
/-- The letter of weight two at a point, between generators with the same corners. -/
noncomputable def doubleLetter (P : Frame m k o w G Z) (t : ℕ) : Matrix Z Z (Coef m k S₂ S) :=
  fun g h => if P.corners g = P.corners h then
    place (t - 1) 1 (P.bot g) (P.bot h) [2] [decide (t ∈ S₂)] ⊗ₜ[ZMod 2]
      place (t - 1) 1 (P.top g).compl (P.top h).compl [2] [decide (t ∉ S₂)] else 0

/-- The letters at a point by weight. -/
theorem pointLetter_eq (t : ℕ) :
    (P.pointLetter t : Matrix Z Z (Coef m k S₂ S)) = P.shiftLetter t + P.doubleLetter t := by
  classical
  funext g h
  simp only [pointLetter, Matrix.add_apply, shiftLetter, doubleLetter, letterTerm]
  split_ifs
  · rfl
  · simp

/-- The letter of weight two joins a generator to itself only. -/
theorem eq_of_doubleLetter_ne_zero {t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) {g z : Z}
    (hne : (P.doubleLetter t g z : Coef m k S₂ S) ≠ 0) : z = g := by
  classical
  simp only [doubleLetter] at hne
  split_ifs at hne with hc
  swap
  · exact absurd rfl hne
  have key : ∀ {l : ℕ} {S' : Finset ℕ} {x y : IdemState m l} {b : Bool},
      (place (t - 1) 1 x y [2] [b] : SliceAlgebra m l S') ≠ 0 → x = y := by
    intro l S' x y b h
    have hso := sameOutside_of_place_ne_zero h
    have hp : isPure 1 (upAt (t - 1) 1 S') (bitsAt (t - 1) 1 x.1) (bitsAt (t - 1) 1 y.1) [2] [b] =
        true := by
      by_contra hp
      refine h (place_eq_zero_of_not_isPure hso (by omega) (fun u => ?_) (Bool.eq_false_iff.2 hp))
      by_cases hu : u ∈ spreadGens (t - 1) 1 [b]
      · rw [if_pos hu, spreadWt_point ht]
        simp [eq_of_mem_spreadGens_point ht hu]
      · simp [hu]
    rw [bitsAt_point _ ht, bitsAt_point _ ht] at hp
    obtain ⟨h1, h2⟩ := bits_of_isPure_double hp
    refine Subtype.ext (Finset.ext fun a => ?_)
    rcases eq_or_ne a (t - 1) with rfl | ha
    · exact (decide_eq_decide.1 h1).symm
    rcases eq_or_ne a t with rfl | ha'
    · exact (decide_eq_decide.1 h2).symm
    · exact hso a (by omega)
  have htop := key (x := (P.top g).compl) (y := (P.top z).compl) (S' := Finset.Icc 1 m \ S)
    (b := decide (t ∉ S₂)) (fun e => hne (by rw [e, TensorProduct.tmul_zero]))
  refine P.ext z g hc.symm (Subtype.ext (Finset.ext fun a => ?_))
  by_cases ha : a ≤ m
  · have := congrArg (fun u : IdemState m (m + 1 - k) => a ∈ u.1) htop
    simpa [IdemState.compl, Nat.lt_succ_iff, ha, not_iff_not, iff_comm] using this
  · exact ⟨fun e => absurd ((P.top z).le a e) ha, fun e => absurd ((P.top g).le a e) ha⟩

open Classical in
/-- The letter of weight two next to the window commutes with a matrix of the window. -/
theorem doubleLetter_mul_real [Fintype Z] [Fintype Z'] (hs : Sees o w S₂ m S upA upB) {X : Tab}
    (hX : isTab w upA upB G H X = true) {t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m)
    (htw : t ≤ o ∨ o + w < t) :
    (P.doubleLetter t : Matrix Z Z (Coef m k S₂ S)) * (P.real Q X : Matrix Z Z' (Coef m k S₂ S)) =
      P.real Q X * Q.doubleLetter t := by
  ext g h
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single g (fun z _ hz => by
      rw [show (P.doubleLetter t g z : Coef m k S₂ S) = 0 from
        by_contra fun e => hz (eq_of_doubleLetter_ne_zero ht htm e), zero_mul]) (by simp),
    Finset.sum_eq_single h (fun z _ hz => by
      rw [show (Q.doubleLetter t z h : Coef m k S₂ S) = 0 from
        by_contra fun e => hz (eq_of_doubleLetter_ne_zero ht htm e).symm, mul_zero]) (by simp)]
  simp only [real, doubleLetter, if_true]
  split_ifs with hgh
  swap
  · simp
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
  simp only [termValue]
  split_ifs with hj
  swap
  · simp
  obtain ⟨-, hsurv⟩ := of_isTab hX g d hd
  rw [← hj] at hsurv
  obtain ⟨dA, dB⟩ := isData_of_survives hs hgh hsurv
  have comm : ∀ {l : ℕ} {S' : Finset ℕ} {x y : IdemState m l} {T : List ℕ} {J : List Bool}
      (c : Bool), IsData S' x y (spreadWt o w T) (spreadGens o w J) →
      (place (t - 1) 1 x x [2] [c] * place o w x y T J : SliceAlgebra m l S') =
        place o w x y T J * place (t - 1) 1 y y [2] [c] := by
    intro l S' x y T J c dd
    have hup : upAt (t - 1) 1 S' = [decide (t ∈ S')] := by simp [upAt, show t - 1 + 1 = t by omega]
    by_cases hc : c = true → t ∈ S'
    · have hd2 : ∀ z : IdemState m l,
          IsData S' z z (spreadWt (t - 1) 1 [2]) (spreadGens (t - 1) 1 [c]) := fun z => by
        refine ((show SameOutside (t - 1) 1 z.1 z.1 from fun _ _ => Iff.rfl).isData_iff
          (by omega) _ _).2 ?_
        rw [bitsAt_point _ ht, hup]
        exact fitsData_double (fun e => decide_eq_true (hc e)) _ _
      have hdis : Disjoint (spreadGens (t - 1) 1 [c]) (spreadGens o w J) :=
        Finset.disjoint_left.2 fun u h1 h2 => by
          have := eq_of_mem_spreadGens_point ht h1
          obtain ⟨e1, e2, -⟩ := mem_spreadGens.1 h2
          omega
      rw [place, place, place, (hd2 x).elemOf_mul dd, dd.elemOf_mul (hd2 y), if_pos hdis,
        if_pos hdis.symm, Finset.union_comm]
      simp only [Nat.add_comm]
    · obtain ⟨rfl, hc'⟩ := Classical.not_imp.1 hc
      have hzero : ∀ z : IdemState m l,
          (place (t - 1) 1 z z [2] [true] : SliceAlgebra m l S') = 0 := fun z => by
        refine place_eq_zero_of_not_isPure (fun _ _ => Iff.rfl) (by omega) (fun u => ?_) ?_
        · by_cases hu : u ∈ spreadGens (t - 1) 1 [true]
          · rw [if_pos hu, spreadWt_point ht]
            simp [eq_of_mem_spreadGens_point ht hu]
          · simp [hu]
        · rw [hup, decide_eq_false hc']
          simp [isPure, genAt, List.range_succ]
      rw [hzero, hzero, zero_mul, mul_zero]
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    comm _ dA, comm _ dB]

/-- A generator with the particle at the edge moved has the code turned over there. -/
theorem code_of_isShift (hok : right = false → 1 ≤ o) {g z : Z}
    (hc : P.corners g = P.corners z)
    (hbot : IsShift (besideInterval right o w) (o + edgeBit right w) (P.bot g).1 (P.bot z).1)
    (htop : IsShift (besideInterval right o w) (o + edgeBit right w) (P.top g).1 (P.top z).1) :
    P.code z = flipGen w (edgeBit right w) (P.code g) := by
  have key : ∀ {x y : Finset ℕ},
      IsShift (besideInterval right o w) (o + edgeBit right w) x y →
        bitsAt o w y = flipBit w (edgeBit right w) (bitsAt o w x) := fun {x y} hs => by
    refine List.map_congr_left fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [bit_bitsAt, show a ≤ w by omega, true_and]
    split_ifs with he
    · subst he
      rw [← decide_not, decide_eq_decide]
      exact hs.inner
    · refine decide_eq_decide.2 (hs.off (o + a) ?_ (by omega)).symm
      cases right
      · have := hok rfl
        simp [besideInterval]
        omega
      · simp [besideInterval]
        omega
  simp only [code, flipGen, hc, key hbot, key htop]

/-- The last bit of a window is in it. -/
theorem edgeBit_le (right : Bool) (w : ℕ) : edgeBit right w ≤ w := by
  cases right <;> simp [edgeBit]

/-- The conditions at the edge for a generator with a partner. -/
theorem edge_of_isShift (hok : right = false → 1 ≤ o) {g z : Z}
    (hbot : IsShift (besideInterval right o w) (o + edgeBit right w) (P.bot g).1 (P.bot z).1)
    (htop : IsShift (besideInterval right o w) (o + edgeBit right w) (P.top g).1 (P.top z).1) :
    bit (P.code g).top (edgeBit right w) = !decide (besideInterval right o w ∈ (P.top g).1) ∧
      bit (P.code g).bot (edgeBit right w) = !decide (besideInterval right o w ∈ (P.top g).1) := by
  have hI : besideInterval right o w < o ∨ o + w < besideInterval right o w := by
    cases right
    · have := hok rfl
      simp [besideInterval]
      omega
    · simp [besideInterval]
  simp only [code, bit_bitsAt, edgeBit_le, true_and, ← decide_not, decide_eq_decide]
  exact ⟨htop.exactly, hbot.exactly.trans (not_congr (P.sameOutside g _ hI))⟩

/-- The partner of a generator with the particle at the edge moved. -/
theorem exists_shift (hok : right = false → 1 ≤ o) (hle : besidePoint right o w ≤ m) (g : Z)
    (hmem : flipGen w (edgeBit right w) (P.code g) ∈ G)
    (ht : bit (P.code g).top (edgeBit right w) = !decide (besideInterval right o w ∈ (P.top g).1))
    (hb : bit (P.code g).bot (edgeBit right w) = !decide (besideInterval right o w ∈ (P.top g).1)) :
    ∃ z, P.code z = flipGen w (edgeBit right w) (P.code g) ∧ P.corners g = P.corners z ∧
      IsShift (besideInterval right o w) (o + edgeBit right w) (P.bot g).1 (P.bot z).1 ∧
      IsShift (besideInterval right o w) (o + edgeBit right w) (P.top g).1 (P.top z).1 := by
  have he := edgeBit_le right w
  set I := besideInterval right o w with hI_def
  set e := edgeBit right w with he_def
  have hI : (I < o ∨ o + w < I) ∧ I ≤ m ∧ o + e ≤ m := by
    cases right
    · have := hok rfl
      simp [hI_def, he_def, besideInterval, edgeBit, besidePoint] at hle ⊢
      omega
    · simp [hI_def, he_def, besideInterval, edgeBit, besidePoint] at hle ⊢
      omega
  simp only [code, bit_bitsAt, he, true_and, ← decide_not, decide_eq_decide] at ht hb
  let u : IdemState m k := ⟨(P.top g).1.image (Equiv.swap I (o + e)),
    Finset.mem_powersetCard.2 ⟨fun a ha => by
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 ha
      have := (P.top g).le b hb'
      rw [Finset.mem_range, Nat.lt_succ_iff, Equiv.swap_apply_def]
      split_ifs <;> omega,
      by rw [Finset.card_image_of_injective _ (Equiv.injective _), (P.top g).card]⟩⟩
  have hu : ∀ a, a ∈ u.1 ↔ Equiv.swap I (o + e) a ∈ (P.top g).1 := fun a => by
    simp only [u, Finset.mem_image]
    refine ⟨?_, fun h => ⟨_, h, Equiv.swap_apply_self _ _ _⟩⟩
    rintro ⟨b, hb', rfl⟩
    rwa [Equiv.swap_apply_self]
  obtain ⟨z, hz, hcode⟩ := P.exists_of _ hmem u fun a ha => by
    rw [flipGen, flipBit, bit, List.getD_eq_getElem _ _ (by simpa [Nat.lt_succ_iff] using ha),
      List.getElem_map, List.getElem_range]
    simp only [code, bit_bitsAt, ha, true_and, hu]
    rcases eq_or_ne a e with rfl | hne
    · rw [if_pos rfl, Equiv.swap_apply_right]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      tauto
    · rw [if_neg hne, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), decide_eq_true_eq]
  have hcode' : P.code z = flipGen w e (P.code g) := hcode
  have htop : IsShift I (o + e) (P.top g).1 (P.top z).1 := by
    rw [hz]
    refine ⟨fun a h1 h2 => ?_, ht, ?_, ?_⟩
    · rw [hu, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rw [hu, Equiv.swap_apply_left, ht]
    · rw [hu, Equiv.swap_apply_right]
      tauto
  refine ⟨z, hcode', (congrArg Gen.corners hcode').symm, ?_, htop⟩
  have hin : ∀ a, a ≤ w →
      (o + a ∈ (P.bot z).1 ↔ if a = e then o + a ∉ (P.bot g).1 else o + a ∈ (P.bot g).1) :=
    fun a ha => by
      have h1 := congrArg (fun c : Gen => bit c.bot a) hcode'
      simp only [code, flipGen, bit_bitsAt, ha, true_and, flipBit] at h1
      rw [bit, List.getD_eq_getElem _ _ (by simpa [Nat.lt_succ_iff] using ha),
        List.getElem_map, List.getElem_range] at h1
      simp only [ha, true_and] at h1
      split_ifs with hae
      · rw [if_pos hae, ← decide_not] at h1
        exact decide_eq_decide.1 h1
      · rw [if_neg hae] at h1
        exact decide_eq_decide.1 h1
  refine ⟨fun a h1 h2 => ?_, hb.trans (not_congr (P.sameOutside g I hI.1).symm), ?_,
    (hin e he).trans (by simp)⟩
  · by_cases ha : a < o ∨ o + w < a
    · exact ((P.sameOutside g a ha).trans (htop.off a h1 h2)).trans (P.sameOutside z a ha).symm
    · obtain ⟨b, rfl⟩ : ∃ b, a = o + b := ⟨a - o, by omega⟩
      rw [hin b (by omega), if_neg (by omega)]
  · exact ((P.sameOutside z I hI.1).trans htop.outer).trans
      (not_congr (P.sameOutside g I hI.1).symm)

/-- The complements of two states that differ by a move do. -/
theorem isShift_compl {I E : ℕ} (hI : I ≤ m) (hE : E ≤ m) {x z : IdemState m k}
    (h : IsShift I E x.1 z.1) : IsShift I E x.compl.1 z.compl.1 := by
  have h1 := h.exactly
  have h2 := h.outer
  have h3 := h.inner
  refine ⟨fun a ha ha' => ?_, ?_, ?_, ?_⟩ <;>
    simp only [IdemState.compl, Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff, hI, hE,
      true_and]
  · rw [h.off a ha ha']
  all_goals tauto

/-- States whose complements differ by a move do. -/
theorem isShift_of_compl {I E : ℕ} (hI : I ≤ m) (hE : E ≤ m) {x z : IdemState m k}
    (h : IsShift I E x.compl.1 z.compl.1) : IsShift I E x.1 z.1 := by
  have h1 := h.exactly
  have h2 := h.outer
  have h3 := h.inner
  simp only [IdemState.compl, Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff, hI, hE,
    true_and] at h1 h2 h3
  refine ⟨fun a ha ha' => ?_, by tauto, by tauto, by tauto⟩
  by_cases ham : a ≤ m
  · simpa [IdemState.compl, Nat.lt_succ_iff, ham, not_iff_not] using h.off a ha ha'
  · exact ⟨fun e => absurd (x.le a e) ham, fun e => absurd (z.le a e) ham⟩

open Classical in
/-- The product of the letter next to the window with a term. -/
noncomputable def besideValue (P : Frame m k o w G Z) (Q : Frame m k o w H Z') (right : Bool)
    (g : Z) (h : Z') (t : ℕ × Data) : Coef m k S₂ S :=
  if Q.num h = t.1 then
    place (besideStart right o) (w + 1) (P.bot g) (Q.bot h) (besideData right w t.2).wt
        (besideData right w t.2).gens ⊗ₜ[ZMod 2]
      place (besideStart right o) (w + 1) (P.top g).compl (Q.top h).compl
        (besideData right w t.2).wt' (besideData right w t.2).gens'
  else 0

/-- The letter and a term multiply to data with the letter. -/
theorem place_mul_place_beside {l : ℕ} {S' : Finset ℕ} (hok : right = false → 1 ≤ o)
    {x z y : IdemState m l} {T : List ℕ} {J : List Bool}
    (h1 : IsData S' x z (spreadWt (besidePoint right o w - 1) 1 [1])
      (spreadGens (besidePoint right o w - 1) 1 [false]))
    (h2 : IsData S' z y (spreadWt o w T) (spreadGens o w J)) :
    (place (besidePoint right o w - 1) 1 x z [1] [false] * place o w z y T J :
        SliceAlgebra m l S') =
      place (besideStart right o) (w + 1) x y ((List.range (w + 1)).map fun s =>
          if s + 1 = edgePoint right w then 1 else wtAt T (s + 1 - if right then 0 else 1))
        ((List.range (w + 1)).map fun s => decide (s + 1 ≠ edgePoint right w) &&
          genAt J (s + 1 - if right then 0 else 1)) := by
  have ht : 1 ≤ besidePoint right o w := by
    cases right
    · exact hok rfl
    · simp [besidePoint]
  rw [place, place, place, h1.elemOf_mul h2, spreadGens_shift,
    if_pos (Finset.disjoint_empty_left _),
    Finset.empty_union, spreadWt_beside hok, spreadGens_beside hok, spreadWt_point ht]

/-- A term and the letter multiply to data with the letter. -/
theorem place_mul_place_beside' {l : ℕ} {S' : Finset ℕ} (hok : right = false → 1 ≤ o)
    {x z y : IdemState m l} {T : List ℕ} {J : List Bool}
    (h2 : IsData S' x z (spreadWt o w T) (spreadGens o w J))
    (h1 : IsData S' z y (spreadWt (besidePoint right o w - 1) 1 [1])
      (spreadGens (besidePoint right o w - 1) 1 [false])) :
    (place o w x z T J * place (besidePoint right o w - 1) 1 z y [1] [false] :
        SliceAlgebra m l S') =
      place (besideStart right o) (w + 1) x y ((List.range (w + 1)).map fun s =>
          if s + 1 = edgePoint right w then 1 else wtAt T (s + 1 - if right then 0 else 1))
        ((List.range (w + 1)).map fun s => decide (s + 1 ≠ edgePoint right w) &&
          genAt J (s + 1 - if right then 0 else 1)) := by
  have ht : 1 ≤ besidePoint right o w := by
    cases right
    · exact hok rfl
    · simp [besidePoint]
  rw [place, place, place, h2.elemOf_mul h1, spreadGens_shift,
    if_pos (Finset.disjoint_empty_right _), Finset.union_empty, spreadWt_beside hok,
    spreadGens_beside hok, spreadWt_point ht]
  simp only [Nat.add_comm]

/-- A product that does not survive beside the window is zero. -/
theorem besideValue_eq_zero (hok : right = false → 1 ≤ o) (hle : besidePoint right o w ≤ m)
    (hs : Sees o w S₂ m S upA upB) {g : Z} {h : Z'}
    (hgh : SameOutside (besideStart right o) (w + 1) (P.top g).1 (Q.top h).1)
    (hopp : besideInterval right o w ∈ (Q.top h).1 ↔ besideInterval right o w ∉ (P.top g).1)
    {d : Data}
    (hA : IsData S₂ (P.bot g) (Q.bot h)
      (spreadWt (besideStart right o) (w + 1) (besideData right w d).wt)
      (spreadGens (besideStart right o) (w + 1) (besideData right w d).gens))
    (hB : IsData (Finset.Icc 1 m \ S) (P.top g).compl (Q.top h).compl
      (spreadWt (besideStart right o) (w + 1) (besideData right w d).wt')
      (spreadGens (besideStart right o) (w + 1) (besideData right w d).gens'))
    (hno : survivesBeside right w upA upB (decide (besideInterval right o w ∈ (P.top g).1))
      (P.code g) (Q.code h) d = false) :
    (P.besideValue Q right g h (Q.num h, d) : Coef m k S₂ S) = 0 := by
  have hstart : besideStart right o + (w + 1) ≤ m := by
    cases right
    · have := hok rfl
      have := hs.le
      simp [besideStart]
      omega
    · simp [besidePoint, besideStart] at hle ⊢
      omega
  have hI : (besideInterval right o w < o ∨ o + w < besideInterval right o w) ∧
      besideInterval right o w ≤ m := by
    cases right
    · have := hok rfl
      have := hs.le
      simp [besideInterval]
      omega
    · simp [besideInterval, besidePoint] at hle ⊢
      omega
  have hbot : SameOutside (besideStart right o) (w + 1) (P.bot g).1 (Q.bot h).1 := fun a ha => by
    have : a < o ∨ o + w < a := by
      cases right
      · have := hok rfl
        simp [besideStart] at ha
        omega
      · simp [besideStart] at ha
        omega
    exact ((P.sameOutside g a this).trans (hgh a ha)).trans (Q.sameOutside h a this).symm
  have hy : decide (besideInterval right o w ∈ (Q.top h).1) =
      !decide (besideInterval right o w ∈ (P.top g).1) := by
    rw [← decide_not, decide_eq_decide]
    exact hopp
  have hcP : decide (besideInterval right o w ∈ (P.top g).compl.1) =
      !decide (besideInterval right o w ∈ (P.top g).1) := by
    simp [IdemState.compl, hI.2]
  have hcQ : decide (besideInterval right o w ∈ (Q.top h).compl.1) =
      !decide (besideInterval right o w ∈ (Q.top h).1) := by
    simp [IdemState.compl, hI.2]
  simp only [survivesBeside, besideData, Bool.and_eq_false_iff] at hno
  simp only [besideData] at hA hB
  rw [besideValue, if_pos rfl]
  simp only [besideData]
  rcases hno with hno | hno
  · rw [place_eq_zero hbot hstart hA, TensorProduct.zero_tmul]
    rw [isPure_beside hok, bitsAt_beside hok, bitsAt_beside hok,
      decide_eq_decide.2 (P.sameOutside g _ hI.1),
      decide_eq_decide.2 (Q.sameOutside h _ hI.1), hy,
      ← hs.out]
    exact hno
  · rw [place_eq_zero (sameOutside_compl hgh) hstart hB, TensorProduct.tmul_zero]
    rw [isPure_beside hok, bitsAt_beside hok, bitsAt_beside hok, hcP, hcQ, hy,
      Bool.not_not, ← hs.compl]
    simp only [IdemState.compl, bitsAt_compl hs.le]
    exact hno

/-- Where a shift letter is not zero. -/
theorem isShift_of_shiftLetter_ne_zero (hok : right = false → 1 ≤ o)
    (hle : besidePoint right o w ≤ m) {g z : Z}
    (hne : (P.shiftLetter (besidePoint right o w) g z : Coef m k S₂ S) ≠ 0) :
    P.corners g = P.corners z ∧
      IsShift (besideInterval right o w) (o + edgeBit right w) (P.bot g).1 (P.bot z).1 ∧
      IsShift (besideInterval right o w) (o + edgeBit right w) (P.top g).1 (P.top z).1 := by
  classical
  simp only [shiftLetter] at hne
  split_ifs at hne with hc
  swap
  · exact absurd rfl hne
  have hIE : besideInterval right o w ≤ m ∧ o + edgeBit right w ≤ m := by
    rcases beside_intervals (w := w) hok with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  exact ⟨hc, isShift_of_place_ne_zero hok hle fun e => hne (by rw [e, TensorProduct.zero_tmul]),
    isShift_of_compl hIE.1 hIE.2
      (isShift_of_place_ne_zero hok hle fun e => hne (by rw [e, TensorProduct.tmul_zero]))⟩

/-- States that agree outside the window after a move. -/
theorem sameOutside_iff_of_isShift (hok : right = false → 1 ≤ o) {x z y : Finset ℕ}
    (h : IsShift (besideInterval right o w) (o + edgeBit right w) x z) :
    SameOutside o w z y ↔ SameOutside (besideStart right o) (w + 1) x y ∧
      (besideInterval right o w ∈ y ↔ besideInterval right o w ∉ x) := by
  have he := edgeBit_le right w
  have key : ∀ a, (a < besideStart right o ∨ besideStart right o + (w + 1) < a) ↔
      ((a < o ∨ o + w < a) ∧ a ≠ besideInterval right o w) := fun a => by
    cases right
    · have := hok rfl
      simp [besideStart, besideInterval]
      omega
    · simp [besideStart, besideInterval]
      omega
  have hI : besideInterval right o w < o ∨ o + w < besideInterval right o w := by
    cases right
    · have := hok rfl
      simp [besideInterval]
      omega
    · simp [besideInterval]
  refine ⟨fun e => ⟨fun a ha => ?_, ((e _ hI).symm.trans h.outer)⟩, fun ⟨e1, e2⟩ a ha => ?_⟩
  · obtain ⟨h1, h2⟩ := (key a).1 ha
    exact (h.off a h2 (by omega)).trans (e a h1)
  · rcases eq_or_ne a (besideInterval right o w) with rfl | hne
    · exact h.outer.trans e2.symm
    · exact ((h.off a hne (by omega)).symm).trans (e1 a ((key a).2 ⟨ha, hne⟩))

open Classical in
/-- The products on the left. -/
theorem shiftLetter_mul_real_apply [Fintype Z] [Fintype Z'] (hok : right = false → 1 ≤ o)
    (hle : besidePoint right o w ≤ m) (hs : Sees o w S₂ m S upA upB) {X : Tab}
    (hX : isTab w upA upB G H X = true) (g : Z) (h : Z') :
    ((P.shiftLetter (besidePoint right o w) : Matrix Z Z (Coef m k S₂ S)) *
        (P.real Q X : Matrix Z Z' (Coef m k S₂ S))) g h =
      if SameOutside (besideStart right o) (w + 1) (P.top g).1 (Q.top h).1 ∧
          (besideInterval right o w ∈ (Q.top h).1 ↔ besideInterval right o w ∉ (P.top g).1) then
        (List.map (P.besideValue Q right g h)
          (if (bit (P.code g).top (edgeBit right w) ==
                !decide (besideInterval right o w ∈ (P.top g).1)) &&
              (bit (P.code g).bot (edgeBit right w) ==
                !decide (besideInterval right o w ∈ (P.top g).1)) &&
              decide (flipGen w (edgeBit right w) (P.code g) ∈ G) then
            (rowAt X (G.idxOf (flipGen w (edgeBit right w) (P.code g)))).filter fun t =>
              survivesBeside right w upA upB (decide (besideInterval right o w ∈ (P.top g).1))
                (P.code g) (genNum H t.1) t.2
          else [])).sum
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hex : ((bit (P.code g).top (edgeBit right w) ==
        !decide (besideInterval right o w ∈ (P.top g).1)) &&
      (bit (P.code g).bot (edgeBit right w) ==
        !decide (besideInterval right o w ∈ (P.top g).1)) &&
      decide (flipGen w (edgeBit right w) (P.code g) ∈ G)) = true
  swap
  · rw [Finset.sum_eq_zero fun z _ => ?_, if_neg hex]
    · simp
    · by_contra e
      obtain ⟨h1, h2, h3⟩ := isShift_of_shiftLetter_ne_zero hok hle (left_ne_zero_of_mul e)
      obtain ⟨k1, k2⟩ := edge_of_isShift hok h2 h3
      refine hex ?_
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨k1, k2⟩, code_of_isShift hok h1 h2 h3 ▸ P.code_mem z⟩
  rw [if_pos hex]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hex
  obtain ⟨z, hz, hc, hzb, hzt⟩ := P.exists_shift hok hle g hex.2 hex.1.1 hex.1.2
  rw [Finset.sum_eq_single z (fun y _ hy => by_contra fun e => hy ?_) (by simp)]
  swap
  · obtain ⟨h1, h2, h3⟩ := isShift_of_shiftLetter_ne_zero hok hle (left_ne_zero_of_mul e)
    refine P.eq_of_num_eq (fun a ha => ?_) ?_
    · have := edgeBit_le right w
      rcases eq_or_ne a (besideInterval right o w) with rfl | hne
      · exact h3.outer.trans hzt.outer.symm
      · exact (h3.off a hne (by omega)).symm.trans (hzt.off a hne (by omega))
    · rw [num, num, code_of_isShift hok h1 h2 h3, hz]
  by_cases hgh : SameOutside (besideStart right o) (w + 1) (P.top g).1 (Q.top h).1 ∧
      (besideInterval right o w ∈ (Q.top h).1 ↔ besideInterval right o w ∉ (P.top g).1)
  swap
  · rw [if_neg hgh, real, if_neg fun e => hgh ((sameOutside_iff_of_isShift hok hzt).1 e),
      mul_zero]
  have hzh := (sameOutside_iff_of_isShift hok hzt).2 hgh
  rw [if_pos hgh, real, if_pos hzh, shiftLetter, if_pos hc,
    show P.num z = G.idxOf (flipGen w (edgeBit right w) (P.code g)) from congrArg (G.idxOf ·) hz,
    ← List.sum_map_mul_left]
  have hIE : besideInterval right o w ≤ m ∧ o + edgeBit right w ≤ m := by
    rcases beside_intervals (w := w) hok with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  have hsub : ∀ t ∈ rowAt X (G.idxOf (flipGen w (edgeBit right w) (P.code g))), Q.num h = t.1 →
      IsData S₂ (P.bot z) (Q.bot h) (spreadWt o w t.2.wt) (spreadGens o w t.2.gens) ∧
        IsData (Finset.Icc 1 m \ S) (P.top z).compl (Q.top h).compl (spreadWt o w t.2.wt')
          (spreadGens o w t.2.gens') := fun t ht e => by
    obtain ⟨-, hsurv⟩ := of_isTab hX z t (by rwa [num, hz])
    exact isData_of_survives hs hzh (e ▸ hsurv)
  have hA := hzb.isData (S' := S₂) hok hle
  have hB := (isShift_compl hIE.1 hIE.2 hzt).isData (S' := Finset.Icc 1 m \ S) hok hle
  generalize rowAt X (G.idxOf (flipGen w (edgeBit right w) (P.code g))) = l at hsub ⊢
  induction l with
  | nil => rfl
  | cons t l ih =>
    have ih' := ih fun s hsm => hsub s (List.mem_cons_of_mem _ hsm)
    rw [List.map_cons, List.sum_cons, ih', List.filter_cons]
    by_cases hj : Q.num h = t.1
    · obtain ⟨dA, dB⟩ := hsub t List.mem_cons_self hj
      have hval : (place (besidePoint right o w - 1) 1 (P.bot g) (P.bot z) [1] [false] ⊗ₜ[ZMod 2]
          place (besidePoint right o w - 1) 1 (P.top g).compl (P.top z).compl [1] [false]) *
            P.termValue Q z h t = (P.besideValue Q right g h t : Coef m k S₂ S) := by
        rw [termValue, if_pos hj, besideValue, if_pos hj, Algebra.TensorProduct.tmul_mul_tmul,
          place_mul_place_beside hok hA dA, place_mul_place_beside hok hB dB]
        rfl
      rw [hval]
      split_ifs with hsv
      · rw [List.map_cons, List.sum_cons]
      · obtain ⟨j, d⟩ := t
        obtain rfl : Q.num h = j := hj
        rw [Bool.not_eq_true] at hsv
        rw [P.besideValue_eq_zero hok hle hs hgh.1 hgh.2 ?_ ?_ (by rwa [Q.genNum_num] at hsv),
          zero_add]
        · have := hA.add dA
          rw [spreadGens_shift, Finset.empty_union, spreadWt_point (by
            cases right
            · exact hok rfl
            · simp [besidePoint])] at this
          rwa [besideData, spreadWt_beside hok, spreadGens_beside hok]
        · have := hB.add dB
          rw [spreadGens_shift, Finset.empty_union, spreadWt_point (by
            cases right
            · exact hok rfl
            · simp [besidePoint])] at this
          rwa [besideData, spreadWt_beside hok, spreadGens_beside hok]
    · rw [termValue, if_neg hj, mul_zero, zero_add]
      split_ifs
      · rw [List.map_cons, List.sum_cons, besideValue, if_neg hj, zero_add]
      · rfl

open Classical in
/-- The products on the right. -/
theorem real_mul_shiftLetter_apply [Fintype Z] [Fintype Z'] (hok : right = false → 1 ≤ o)
    (hle : besidePoint right o w ≤ m) (hs : Sees o w S₂ m S upA upB) {X : Tab}
    (hX : isTab w upA upB G H X = true) (hH : H.Nodup) (g : Z) (h : Z') :
    ((P.real Q X : Matrix Z Z' (Coef m k S₂ S)) *
        (Q.shiftLetter (besidePoint right o w) : Matrix Z' Z' (Coef m k S₂ S))) g h =
      if SameOutside (besideStart right o) (w + 1) (P.top g).1 (Q.top h).1 ∧
          (besideInterval right o w ∈ (Q.top h).1 ↔ besideInterval right o w ∉ (P.top g).1) then
        (List.map (P.besideValue Q right g h)
          ((rowAt X (P.num g)).flatMap fun t =>
            if (bit (genNum H t.1).top (edgeBit right w) ==
                  !decide (besideInterval right o w ∈ (P.top g).1)) &&
                (bit (genNum H t.1).bot (edgeBit right w) ==
                  !decide (besideInterval right o w ∈ (P.top g).1)) &&
                decide (flipGen w (edgeBit right w) (genNum H t.1) ∈ H) &&
                decide (flipGen w (edgeBit right w) (flipGen w (edgeBit right w) (genNum H t.1)) =
                  genNum H t.1) &&
                survivesBeside right w upA upB (decide (besideInterval right o w ∈ (P.top g).1))
                  (P.code g) (flipGen w (edgeBit right w) (genNum H t.1)) t.2 then
              [(H.idxOf (flipGen w (edgeBit right w) (genNum H t.1)), t.2)]
            else [])).sum
      else 0 := by
  have heb := edgeBit_le right w
  have hIE : besideInterval right o w ≤ m ∧ o + edgeBit right w ≤ m := by
    rcases beside_intervals (w := w) hok with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  rw [Matrix.mul_apply]
  have hback : ∀ z, (P.real Q X g z : Coef m k S₂ S) *
      Q.shiftLetter (besidePoint right o w) z h ≠ 0 →
        SameOutside o w (P.top g).1 (Q.top z).1 ∧ Q.corners z = Q.corners h ∧
          IsShift (besideInterval right o w) (o + edgeBit right w) (Q.bot z).1 (Q.bot h).1 ∧
          IsShift (besideInterval right o w) (o + edgeBit right w) (Q.top z).1 (Q.top h).1 :=
    fun z hz => ⟨sameOutside_of_real_ne_zero (left_ne_zero_of_mul hz),
      isShift_of_shiftLetter_ne_zero hok hle (right_ne_zero_of_mul hz)⟩
  have hiff : ∀ {z : Z'},
      IsShift (besideInterval right o w) (o + edgeBit right w) (Q.top z).1 (Q.top h).1 →
      (SameOutside o w (P.top g).1 (Q.top z).1 ↔
        SameOutside (besideStart right o) (w + 1) (P.top g).1 (Q.top h).1 ∧
          (besideInterval right o w ∈ (Q.top h).1 ↔ besideInterval right o w ∉ (P.top g).1)) := by
    intro z hz
    refine Iff.trans ⟨fun e a ha => (e a ha).symm, fun e a ha => (e a ha).symm⟩
      ((sameOutside_iff_of_isShift hok hz.symm).trans
        (and_congr ⟨fun e a ha => (e a ha).symm, fun e a ha => (e a ha).symm⟩ ?_))
    tauto
  by_cases hgh : SameOutside (besideStart right o) (w + 1) (P.top g).1 (Q.top h).1 ∧
      (besideInterval right o w ∈ (Q.top h).1 ↔ besideInterval right o w ∉ (P.top g).1)
  swap
  · rw [if_neg hgh]
    refine Finset.sum_eq_zero fun z _ => by_contra fun e => hgh ?_
    exact (hiff (hback z e).2.2.2).1 (hback z e).1
  rw [if_pos hgh, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  set x := decide (besideInterval right o w ∈ (P.top g).1) with hx_def
  -- a term of the list that counts has the turned code of the end
  have hterm : ∀ t : ℕ × Data,
      ((bit (genNum H t.1).top (edgeBit right w) == !x) &&
        (bit (genNum H t.1).bot (edgeBit right w) == !x) &&
        decide (flipGen w (edgeBit right w) (genNum H t.1) ∈ H) &&
        decide (flipGen w (edgeBit right w) (flipGen w (edgeBit right w) (genNum H t.1)) =
          genNum H t.1)) = true →
      Q.num h = H.idxOf (flipGen w (edgeBit right w) (genNum H t.1)) →
      ∃ z, Q.code z = genNum H t.1 ∧ Q.corners z = Q.corners h ∧
        IsShift (besideInterval right o w) (o + edgeBit right w) (Q.bot z).1 (Q.bot h).1 ∧
        IsShift (besideInterval right o w) (o + edgeBit right w) (Q.top z).1 (Q.top h).1 ∧
        genNum H t.1 ∈ H := by
    intro t hcond hnum
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hct, hcb⟩, hmem⟩, hinv⟩ := hcond
    have hcode : Q.code h = flipGen w (edgeBit right w) (genNum H t.1) :=
      (List.idxOf_inj (Q.code_mem h)).1 hnum
    have hflip : ∀ b : List Bool, bit (flipBit w (edgeBit right w) b) (edgeBit right w) =
        !bit b (edgeBit right w) := fun b => by
      rw [flipBit, bit, List.getD_eq_getElem _ _ (by simpa [Nat.lt_succ_iff] using heb),
        List.getElem_map, List.getElem_range, if_pos rfl]
    have hy : decide (besideInterval right o w ∈ (Q.top h).1) = !x := by
      rw [hx_def, ← decide_not, decide_eq_decide]
      exact hgh.2
    have hmem' : flipGen w (edgeBit right w) (Q.code h) ∈ H := by
      rw [hcode, hinv]
      by_cases hlt : t.1 < H.length
      · rw [genNum, List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      · rw [genNum, List.getD_eq_default _ _ (not_lt.1 hlt)] at hinv
        simp [flipGen, flipBit] at hinv
    obtain ⟨z, hz, hc, hb, ht⟩ := Q.exists_shift hok hle h hmem'
      (by rw [hy, Bool.not_not, hcode, flipGen, hflip, hct, Bool.not_not])
      (by rw [hy, Bool.not_not, hcode, flipGen, hflip, hcb, Bool.not_not])
    exact ⟨z, by rw [hz, hcode, hinv], hc.symm, hb.symm, ht.symm,
      by rw [← show Q.code z = genNum H t.1 by rw [hz, hcode, hinv]]; exact Q.code_mem z⟩
  calc ∑ z, P.real Q X g z * Q.shiftLetter (besidePoint right o w) z h
      = ∑ z, ((rowAt X (P.num g)).map fun t =>
          if SameOutside o w (P.top g).1 (Q.top z).1 then
            P.termValue Q g z t * Q.shiftLetter (besidePoint right o w) z h
          else 0).sum := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [real]
        split_ifs with h1
        · exact (List.sum_map_mul_right _ _ _).symm
        · simp
    _ = ((rowAt X (P.num g)).map fun t => ∑ z,
          if SameOutside o w (P.top g).1 (Q.top z).1 then
            P.termValue Q g z t * Q.shiftLetter (besidePoint right o w) z h
          else 0).sum := sum_map_finsetSum _ _ _
    _ = _ := by
        refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
        obtain ⟨hlt, hsurv⟩ := of_isTab hX g t ht
        simp only [Function.comp_apply]
        by_cases hex : ∃ z, SameOutside o w (P.top g).1 (Q.top z).1 ∧ Q.num z = t.1 ∧
            Q.corners z = Q.corners h ∧
            IsShift (besideInterval right o w) (o + edgeBit right w) (Q.bot z).1 (Q.bot h).1 ∧
            IsShift (besideInterval right o w) (o + edgeBit right w) (Q.top z).1 (Q.top h).1
        · obtain ⟨z, hzo, hzn, hzc, hzb, hzt⟩ := hex
          obtain ⟨_, -, huniq⟩ := existsUnique_end (P := P) (Q := Q) hs g hlt hsurv hH
          have huniq' : ∀ y, Q.num y = t.1 → SameOutside o w (P.top g).1 (Q.top y).1 → y = z :=
            fun y h1 h2 => (huniq y ⟨h1, h2⟩).trans (huniq z ⟨hzn, hzo⟩).symm
          rw [Finset.sum_eq_single z (fun y _ hy => ?_) (by simp)]
          swap
          · split_ifs with h2
            · rw [termValue, if_neg fun e => hy (huniq' y e h2), zero_mul]
            · rfl
          rw [if_pos hzo, termValue, if_pos hzn, shiftLetter, if_pos hzc,
            Algebra.TensorProduct.tmul_mul_tmul]
          have hg' : genNum H t.1 = Q.code z := by rw [← hzn, Q.genNum_num]
          obtain ⟨dA, dB⟩ := isData_of_survives hs hzo (hzn ▸ hsurv)
          have hA := hzb.isData (S' := S₂) hok hle
          have hB := (isShift_compl hIE.1 hIE.2 hzt).isData (S' := Finset.Icc 1 m \ S) hok hle
          have hflip := code_of_isShift hok hzc hzb hzt
          have hflip' := code_of_isShift hok hzc.symm hzb.symm hzt.symm
          obtain ⟨k1, k2⟩ := edge_of_isShift hok hzb hzt
          have hxz : decide (besideInterval right o w ∈ (Q.top z).1) = x := by
            refine decide_eq_decide.2 (hzo _ ?_).symm
            cases right
            · have := hok rfl
              simp [besideInterval]
              omega
            · simp [besideInterval]
          rw [hxz] at k1 k2
          simp only [hg', ← hflip, k1, k2, beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            true_and, ← hflip']
          rw [place_mul_place_beside' hok dA hA, place_mul_place_beside' hok dB hB]
          by_cases hsv : survivesBeside right w upA upB x (P.code g) (Q.code h) t.2 = true
          swap; rw [if_neg (show ¬ ((Q.code h ∈ H ∧ True) ∧ _) from fun e => hsv e.2)]
          swap; rw [if_pos (show (Q.code h ∈ H ∧ True) ∧ _ from ⟨⟨Q.code_mem h, trivial⟩, hsv⟩)]
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              besideValue, num, if_true]
            rfl
          · rw [Bool.not_eq_true] at hsv
            refine Eq.trans ?_ (P.besideValue_eq_zero hok hle hs hgh.1 hgh.2 ?_ ?_ hsv (d := t.2))
            · rw [besideValue, if_pos rfl]
              rfl
            · have := dA.add hA
              rw [spreadGens_shift, Finset.union_empty, spreadWt_point (by
                cases right
                · exact hok rfl
                · simp [besidePoint])] at this
              rw [besideData, spreadWt_beside hok, spreadGens_beside hok]
              simpa only [Nat.add_comm] using this
            · have := dB.add hB
              rw [spreadGens_shift, Finset.union_empty, spreadWt_point (by
                cases right
                · exact hok rfl
                · simp [besidePoint])] at this
              rw [besideData, spreadWt_beside hok, spreadGens_beside hok]
              simpa only [Nat.add_comm] using this
        · rw [Finset.sum_eq_zero fun y _ => ?_]
          · split_ifs with hcond
            swap
            · rfl
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              besideValue]
            rw [if_neg]
            intro hnum
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨z, hz, hc, hb, htp, -⟩ := hterm t (by
              simp only [Bool.and_eq_true]; exact hcond.1)
              hnum
            exact hex ⟨z, (hiff htp).2 hgh, by
              rw [num, hz, genNum, List.getD_eq_getElem _ _ hlt]
              exact hH.idxOf_getElem _ _, hc, hb, htp⟩
          · split_ifs with h2
            swap
            · rfl
            by_contra e
            have e1 : Q.num y = t.1 := by
              by_contra hn
              exact e (by rw [termValue, if_neg hn, zero_mul])
            obtain ⟨h1, h3, h4⟩ := isShift_of_shiftLetter_ne_zero hok hle (right_ne_zero_of_mul e)
            exact hex ⟨y, h2, e1, h1, h3, h4⟩

open Classical in
/-- The letters next to the window commute with a matrix whose products pair up. -/
theorem pointLetter_mul_real_of_commutesNear [Fintype Z] [Fintype Z']
    (hok : right = false → 1 ≤ o) (hle : besidePoint right o w ≤ m)
    (hs : Sees o w S₂ m S upA upB) (hH : H.Nodup) {X : Tab}
    (hX : isTab w upA upB G H X = true) (hc : commutesNear w upA upB G H X = true) :
    (P.pointLetter (besidePoint right o w) : Matrix Z Z (Coef m k S₂ S)) *
        (P.real Q X : Matrix Z Z' (Coef m k S₂ S)) +
      P.real Q X * Q.pointLetter (besidePoint right o w) = 0 := by
  have ht : 1 ≤ besidePoint right o w ∧
      (besidePoint right o w ≤ o ∨ o + w < besidePoint right o w) := by
    cases right
    · exact ⟨hok rfl, Or.inl le_rfl⟩
    · simp [besidePoint]
  rw [pointLetter_eq, pointLetter_eq, Matrix.add_mul, Matrix.mul_add,
    doubleLetter_mul_real hs hX ht.1 hle ht.2, add_add_add_comm, ZModModule.add_self, add_zero]
  ext g h
  rw [Matrix.add_apply, shiftLetter_mul_real_apply hok hle hs hX,
    real_mul_shiftLetter_apply hok hle hs hX hH, Matrix.zero_apply]
  by_cases hgh : SameOutside (besideStart right o) (w + 1) (P.top g).1 (Q.top h).1 ∧
      (besideInterval right o w ∈ (Q.top h).1 ↔ besideInterval right o w ∉ (P.top g).1)
  swap
  · rw [if_neg hgh, if_neg hgh, add_zero]
  rw [if_pos hgh, if_pos hgh]
  rw [← List.sum_append, ← List.map_append]
  have key : ∀ l, ((reduceRow l).map (P.besideValue Q right g h)).sum =
      ((l.map (P.besideValue Q right g h)).sum : Coef m k S₂ S) := fun l => by
    induction l with
    | nil => rfl
    | cons t l ih => simp only [reduceRow, List.foldr_cons] at ih ⊢; simp [sum_map_toggle, ih]
  rw [← key]
  simp only [commutesNear, List.all_eq_true, List.mem_range, List.isEmpty_iff] at hc
  have := hc right (by cases right <;> simp) (P.num g) (P.num_lt g)
    (decide (besideInterval right o w ∈ (P.top g).1))
    (by cases decide (besideInterval right o w ∈ (P.top g).1) <;> simp)
  simp only [nearRow, P.genNum_num] at this
  rw [this]
  rfl

/-- The letters outside the window commute with a matrix whose products pair up next to it. -/
theorem farPart_mul_real_of_commutesNear [Fintype Z] [Fintype Z']
    (hs : Sees o w S₂ m S upA upB) (hH : H.Nodup) {X : Tab}
    (hX : isTab w upA upB G H X = true) (hc : commutesNear w upA upB G H X = true) :
    (P.farPart : Matrix Z Z (Coef m k S₂ S)) * (P.real Q X : Matrix Z Z' (Coef m k S₂ S)) +
      P.real Q X * Q.farPart = 0 :=
  farPart_mul_real_add hs hX
    (fun h1 => pointLetter_mul_real_of_commutesNear (right := false) (fun _ => h1)
      ((Nat.le_add_right o w).trans hs.le) hs hH hX hc)
    fun h1 => pointLetter_mul_real_of_commutesNear (right := true) (fun h => Bool.noConfusion h)
      h1 hs hH hX hc

end Frame

end BorderedKnot.DDWindow

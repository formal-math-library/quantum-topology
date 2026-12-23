/-
Letters outside a window commute with the matrices of the window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Certificate
import Canon.Lemmas.BorderedKnot.Duality.DD.PointLetters

/-!
# Letters outside a window

A letter at a point away from a window commutes with every matrix of the window, so all letters
outside commute with a matrix as soon as those at the two points next to the window do.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.Frame.pointLetter_mul_real`: a letter away from the window.
* `BorderedKnot.DDWindow.Frame.farPart_mul_real_add`: all letters outside the window.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD

variable {m k o w : ℕ} {S S₂ : Finset ℕ}

/-- States that agree outside a window look alike in a window apart from it. -/
theorem SameOutside.bitsAt_eq {o' w' : ℕ} {x y : Finset ℕ} (h : SameOutside o w x y)
    (hsep : o + w < o' ∨ o' + w' < o) : bitsAt o' w' x = bitsAt o' w' y :=
  List.map_congr_left fun a ha => by
    rw [List.mem_range] at ha
    exact decide_eq_decide.2 (h _ (by omega))

/-- States whose complements agree outside a window agree there. -/
theorem sameOutside_of_compl {x y : IdemState m k} (h : SameOutside o w x.compl.1 y.compl.1) :
    SameOutside o w x.1 y.1 := fun a ha => by
  by_cases ham : a ≤ m
  · simpa [IdemState.compl, Nat.lt_succ_iff, ham, not_iff_not] using h a ha
  · exact ⟨fun e => absurd (x.le a e) ham, fun e => absurd (y.le a e) ham⟩

/-- A state that is one given state outside a window and another one inside. -/
theorem exists_glue (u v : IdemState m k)
    (hc : count w (bitsAt o w u.1) 0 = count w (bitsAt o w v.1) 0) :
    ∃ z : IdemState m k, SameOutside o w z.1 u.1 ∧
      ∀ a, a ≤ w → (o + a ∈ z.1 ↔ o + a ∈ v.1) := by
  refine ⟨⟨u.1.filter (fun a => ¬ (o ≤ a ∧ a ≤ o + w)) ∪
    v.1.filter (fun a => o ≤ a ∧ a ≤ o + w),
    Finset.mem_powersetCard.2 ⟨fun a ha => ?_, ?_⟩⟩, fun a ha => ?_, fun a ha => ?_⟩
  · simp only [Finset.mem_union, Finset.mem_filter] at ha
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact ha.elim (fun e => u.le a e.1) fun e => v.le a e.1
  · rw [count_bitsAt, count_bitsAt, Nat.add_zero] at hc
    rw [Finset.card_union_of_disjoint, ← hc, add_comm, Finset.card_filter_add_card_filter_not,
      u.card]
    rw [Finset.disjoint_left]
    simp only [Finset.mem_filter]
    exact fun a h1 h2 => h1.2 h2.2
  · simp only [Finset.mem_union, Finset.mem_filter,
      show ¬ (o ≤ a ∧ a ≤ o + w) by omega, not_false_eq_true, and_true, and_false, or_false]
  · simp [ha]

/-- Elements with data in windows apart from each other commute. -/
theorem place_comm {l o' w' : ℕ} {S' : Finset ℕ} {x z z' y : IdemState m l} (hw : o + w ≤ m)
    (hw' : o' + w' ≤ m) (hsep : o + w < o' ∨ o' + w' < o) (hxz : SameOutside o w x.1 z.1)
    (hzy : SameOutside o' w' z.1 y.1) (hxz' : SameOutside o' w' x.1 z'.1)
    (hz'y : SameOutside o w z'.1 y.1) {T T' : List ℕ} {J J' : List Bool}
    (hJ : ∀ u, (if u ∈ spreadGens o w J then 2 else 0) ≤ spreadWt o w T u)
    (hp : isPure w' (upAt o' w' S') (bitsAt o' w' x.1) (bitsAt o' w' y.1) T' J' = true) :
    (place o w x z T J * place o' w' z y T' J' : SliceAlgebra m l S') =
      place o' w' x z' T' J' * place o w z' y T J := by
  classical
  have h1 := hzy.bitsAt_eq (o' := o) (w' := w) hsep.symm
  have h2 := hxz'.bitsAt_eq (o' := o) (w' := w) hsep.symm
  have h3 := hxz.bitsAt_eq (o' := o') (w' := w') hsep
  have h4 := hz'y.bitsAt_eq (o' := o') (w' := w') hsep
  obtain ⟨d1, -⟩ := place_ne_zero hzy hw' (h3 ▸ hp)
  obtain ⟨d2, -⟩ := place_ne_zero hxz' hw' (h4.symm ▸ hp)
  by_cases hq : isPure w (upAt o w S') (bitsAt o w x.1) (bitsAt o w z.1) T J = true
  · obtain ⟨d3, -⟩ := place_ne_zero hxz hw hq
    obtain ⟨d4, -⟩ := place_ne_zero hz'y hw (by rwa [← h2, ← h1])
    rw [place, place, d3.elemOf_mul d1, place, place, d2.elemOf_mul d4]
    by_cases hd : Disjoint (spreadGens o w J) (spreadGens o' w' J')
    · rw [if_pos hd, if_pos hd.symm, Finset.union_comm]
      simp only [Nat.add_comm]
    · rw [if_neg hd, if_neg fun e => hd e.symm]
  · rw [place_eq_zero_of_not_isPure hxz hw hJ (Bool.eq_false_iff.2 hq),
      place_eq_zero_of_not_isPure hz'y hw hJ (Bool.eq_false_iff.2 (by rwa [← h2, ← h1])),
      zero_mul, mul_zero]

namespace Frame

variable {upA upB : List Bool} {G H : List Gen} {Z Z' : Type*} {P : Frame m k o w G Z}
  {Q : Frame m k o w H Z'}

/-- A generator of a given code over a given state outside the window. -/
theorem exists_code (g : Z) (u : IdemState m k)
    (hc : count w (bitsAt o w u.1) 0 = count w (bitsAt o w (P.top g).1) 0) :
    ∃ z, P.code z = P.code g ∧ SameOutside o w (P.top z).1 u.1 := by
  obtain ⟨v, h1, h2⟩ := exists_glue u (P.top g) hc
  obtain ⟨z, hz, hcode⟩ := P.exists_of (P.code g) (P.code_mem g) v fun a ha => by
    rw [code, bit_bitsAt, h2 a ha]
    simp [ha]
  exact ⟨z, hcode, hz ▸ h1⟩

/-- States below agree where the states above and the codes do. -/
theorem sameOutside_bot_of_code {o' w' : ℕ} {g z : Z} (hcode : P.code g = P.code z)
    (h : SameOutside o' w' (P.top g).1 (P.top z).1) :
    SameOutside o' w' (P.bot g).1 (P.bot z).1 := fun a ha => by
  by_cases hin : a < o ∨ o + w < a
  · exact ((P.sameOutside g a hin).trans (h a ha)).trans (P.sameOutside z a hin).symm
  · have e := congrArg (fun c : Gen => bit c.bot (a - o)) hcode
    simp only [code, bit_bitsAt, Nat.add_sub_cancel' (show o ≤ a by omega),
      show a - o ≤ w by omega, true_and] at e
    exact decide_eq_decide.1 e

/-- States above agree in the window where the codes do. -/
theorem mem_top_of_code {g z : Z} (hcode : P.code g = P.code z) {a : ℕ} (h1 : o ≤ a)
    (h2 : a ≤ o + w) : a ∈ (P.top g).1 ↔ a ∈ (P.top z).1 := by
  have e := congrArg (fun c : Gen => bit c.top (a - o)) hcode
  simp only [code, bit_bitsAt, Nat.add_sub_cancel' h1, show a - o ≤ w by omega, true_and] at e
  exact decide_eq_decide.1 e

variable {t : ℕ}

/-- Generators joined by a letter away from the window look alike in it. -/
theorem code_eq_of_pointLetter_ne_zero (hsep : t < o ∨ o + w + 1 < t) (ht : 1 ≤ t) {g z : Z}
    (hne : (P.pointLetter t g z : Coef m k S₂ S) ≠ 0) :
    P.code g = P.code z ∧ SameOutside (t - 1) 1 (P.top g).1 (P.top z).1 := by
  classical
  simp only [pointLetter] at hne
  split_ifs at hne with hc
  swap
  · exact absurd rfl hne
  have key : SameOutside (t - 1) 1 (P.bot g).1 (P.bot z).1 ∧
      SameOutside (t - 1) 1 (P.top g).compl.1 (P.top z).compl.1 := by
    rw [letterTerm] at hne
    by_contra hcon
    refine hne ?_
    have hz : ∀ v b b', (place (t - 1) 1 (P.bot g) (P.bot z) [v] [b] : SliceAlgebra m k S₂)
        ⊗ₜ[ZMod 2] (place (t - 1) 1 (P.top g).compl (P.top z).compl [v] [b'] :
          SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) = 0 := fun v b b' => by
      rcases not_and_or.1 hcon with h | h
      · rw [show (place (t - 1) 1 (P.bot g) (P.bot z) [v] [b] : SliceAlgebra m k S₂) = 0 from
          by_contra fun e => h (sameOutside_of_place_ne_zero e), TensorProduct.zero_tmul]
      · rw [show (place (t - 1) 1 (P.top g).compl (P.top z).compl [v] [b'] :
            SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) = 0 from
          by_contra fun e => h (sameOutside_of_place_ne_zero e), TensorProduct.tmul_zero]
    rw [hz, hz, add_zero]
  have htop := sameOutside_of_compl key.2
  refine ⟨?_, htop⟩
  simp only [code, hc, htop.bitsAt_eq (o' := o) (w' := w) (by omega),
    key.1.bitsAt_eq (o' := o) (w' := w) (by omega)]

/-- An entry of a matrix of the window joins states that agree outside it. -/
theorem sameOutside_of_real_ne_zero {X : Tab} {g : Z} {h : Z'}
    (hne : (P.real Q X g h : Coef m k S₂ S) ≠ 0) :
    SameOutside o w (P.top g).1 (Q.top h).1 := by
  classical
  simp only [real] at hne
  split_ifs at hne with e
  · exact e
  · exact absurd rfl hne

/-- A letter away from the window commutes with a matrix of the window. -/
theorem pointLetter_mul_real [Fintype Z] [Fintype Z'] (hs : Sees o w S₂ m S upA upB) {X : Tab}
    (hX : isTab w upA upB G H X = true) (ht : 1 ≤ t) (htm : t ≤ m)
    (hsep : t < o ∨ o + w + 1 < t) :
    (P.pointLetter t : Matrix Z Z (Coef m k S₂ S)) *
        (P.real Q X : Matrix Z Z' (Coef m k S₂ S)) =
      P.real Q X * Q.pointLetter t := by
  classical
  ext g h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hl : ∀ z, (P.pointLetter t g z : Coef m k S₂ S) * P.real Q X z h ≠ 0 →
      P.code g = P.code z ∧ SameOutside (t - 1) 1 (P.top g).1 (P.top z).1 ∧
        SameOutside o w (P.top z).1 (Q.top h).1 := fun z hz => by
    obtain ⟨h1, h2⟩ := code_eq_of_pointLetter_ne_zero hsep ht (left_ne_zero_of_mul hz)
    exact ⟨h1, h2, sameOutside_of_real_ne_zero (right_ne_zero_of_mul hz)⟩
  have hr : ∀ z, (P.real Q X g z : Coef m k S₂ S) * Q.pointLetter t z h ≠ 0 →
      Q.code z = Q.code h ∧ SameOutside o w (P.top g).1 (Q.top z).1 ∧
        SameOutside (t - 1) 1 (Q.top z).1 (Q.top h).1 := fun z hz => by
    obtain ⟨h1, h2⟩ := code_eq_of_pointLetter_ne_zero hsep ht (right_ne_zero_of_mul hz)
    exact ⟨h1, sameOutside_of_real_ne_zero (left_ne_zero_of_mul hz), h2⟩
  by_cases hex : ∃ z, P.code g = P.code z ∧ SameOutside (t - 1) 1 (P.top g).1 (P.top z).1 ∧
      SameOutside o w (P.top z).1 (Q.top h).1
  swap
  · rw [Finset.sum_eq_zero fun z _ => by_contra fun e => hex ⟨z, hl z e⟩, eq_comm]
    refine Finset.sum_eq_zero fun z' _ => by_contra fun e => hex ?_
    obtain ⟨e1, e2, e3⟩ := hr z' e
    obtain ⟨z, hz1, hz2⟩ := P.exists_code g (Q.top h) <| by
      rw [show bitsAt o w (Q.top h).1 = bitsAt o w (Q.top z').1 from (congrArg Gen.top e1).symm]
      exact e2.count_zero.symm
    refine ⟨z, hz1.symm, fun a ha => ?_, hz2⟩
    by_cases hin : a < o ∨ o + w < a
    · exact ((e2 a hin).trans (e3 a ha)).trans (hz2 a hin).symm
    · exact mem_top_of_code hz1.symm (by omega) (by omega)
  obtain ⟨z, hz1, hz2, hz3⟩ := hex
  obtain ⟨z', hz'1, hz'2⟩ := Q.exists_code h (P.top g) <| by
    rw [show bitsAt o w (P.top g).1 = bitsAt o w (P.top z).1 from congrArg Gen.top hz1]
    exact hz3.count_zero
  have hz'3 : SameOutside (t - 1) 1 (Q.top z').1 (Q.top h).1 := fun a ha => by
    by_cases hin : a < o ∨ o + w < a
    · exact ((hz'2 a hin).trans (hz2 a ha)).trans (hz3 a hin)
    · exact mem_top_of_code hz'1 (by omega) (by omega)
  have hnum : P.num g = P.num z := congrArg G.idxOf hz1
  have hnum' : Q.num z' = Q.num h := congrArg H.idxOf hz'1
  rw [Finset.sum_eq_single z (fun y _ hy => by_contra fun e => hy ?_) (by simp),
    Finset.sum_eq_single z' (fun y _ hy => by_contra fun e => hy ?_) (by simp)]
  rotate_left
  · obtain ⟨e1, e2, -⟩ := hr y e
    refine Q.eq_of_num_eq (fun a ha => ((e2 a ha).symm.trans (hz'2 a ha).symm)) ?_
    exact (congrArg H.idxOf e1).trans hnum'.symm
  · obtain ⟨e1, -, e3⟩ := hl y e
    exact P.eq_of_num_eq (fun a ha => (e3 a ha).trans (hz3 a ha).symm)
      ((congrArg G.idxOf e1).symm.trans hnum)
  have hgz' : SameOutside o w (P.top g).1 (Q.top z').1 := fun a ha => (hz'2 a ha).symm
  have hc : P.corners g = P.corners z ∧ Q.corners z' = Q.corners h :=
    ⟨congrArg Gen.corners hz1, congrArg Gen.corners hz'1⟩
  simp only [pointLetter, real, hc.1, hc.2, if_pos hgz', if_pos hz3, if_true, ← hnum]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
  simp only [termValue, hnum']
  split_ifs with hj
  swap
  · rw [mul_zero, zero_mul]
  obtain ⟨-, hsurv⟩ := of_isTab hX g d hd
  rw [← hj] at hsurv
  obtain ⟨pA, pB⟩ := isPure_of_survives hs hsurv
  have hsep' : t - 1 + 1 < o ∨ o + w < t - 1 := by omega
  have hJ : ∀ (v : ℕ) (b : Bool), (b = true → 2 ≤ v) → ∀ u,
      (if u ∈ spreadGens (t - 1) 1 [b] then 2 else 0) ≤ spreadWt (t - 1) 1 [v] u := fun v b hv u => by
    by_cases hu : u ∈ spreadGens (t - 1) 1 [b]
    · obtain ⟨e1, e2, e3⟩ := mem_spreadGens.1 hu
      rw [show u - (t - 1) = 1 by omega] at e3
      simp only [genAt, List.getD_eq_getElem?_getD] at e3
      simp [hu, spreadWt, e1, e2, show u - (t - 1) = 1 by omega, wtAt, hv (by simpa using e3)]
    · simp [hu]
  have hbot := fun (v : ℕ) (b : Bool) =>
    place_comm (S' := S₂) (T := [v]) (J := [b]) (T' := d.2.wt) (J' := d.2.gens)
    (show t - 1 + 1 ≤ m by omega) hs.le hsep' (sameOutside_bot_of_code hz1 hz2) (P.sameOutside_bot Q hz3)
    (P.sameOutside_bot Q hgz') (sameOutside_bot_of_code hz'1 hz'3)
  have htop := fun (v : ℕ) (b : Bool) =>
    place_comm (S' := Finset.Icc 1 m \ S) (T := [v]) (J := [b]) (T' := d.2.wt') (J' := d.2.gens')
    (show t - 1 + 1 ≤ m by omega) hs.le hsep' (sameOutside_compl hz2) (sameOutside_compl hz3)
    (sameOutside_compl hgz') (sameOutside_compl hz'3)
  simp only [letterTerm, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hbot _ _ (hJ 1 false (by simp)) pA, hbot _ _ (hJ 2 _ (fun _ => le_rfl)) pA,
    htop _ _ (hJ 1 false (by simp)) pB, htop _ _ (hJ 2 _ (fun _ => le_rfl)) pB]

/-- The letters outside the window commute with a matrix whose two neighbours do. -/
theorem farPart_mul_real_add [Fintype Z] [Fintype Z'] (hs : Sees o w S₂ m S upA upB) {X : Tab}
    (hX : isTab w upA upB G H X = true)
    (hleft : 1 ≤ o → (P.pointLetter o : Matrix Z Z (Coef m k S₂ S)) *
        (P.real Q X : Matrix Z Z' (Coef m k S₂ S)) + P.real Q X * Q.pointLetter o = 0)
    (hright : o + w + 1 ≤ m → (P.pointLetter (o + w + 1) : Matrix Z Z (Coef m k S₂ S)) *
        (P.real Q X : Matrix Z Z' (Coef m k S₂ S)) +
          P.real Q X * Q.pointLetter (o + w + 1) = 0) :
    (P.farPart : Matrix Z Z (Coef m k S₂ S)) * (P.real Q X : Matrix Z Z' (Coef m k S₂ S)) +
      P.real Q X * Q.farPart = 0 := by
  rw [farPart, farPart, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  rcases eq_or_ne t o with rfl | ho
  · exact hleft h1
  rcases eq_or_ne t (o + w + 1) with rfl | ho'
  · exact hright h2
  rw [pointLetter_mul_real hs hX h1 h2 (by omega)]
  exact ZModModule.add_self _

end Frame

end BorderedKnot.DDWindow

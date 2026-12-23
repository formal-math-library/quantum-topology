/-
The matrix of a word of crossings, seen in a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.BoxMatrices
import Canon.Lemmas.BorderedKnot.Duality.DD.Pieces
import Canon.Lemmas.BorderedKnot.Duality.DD.WordDegrees
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWordGradings

/-!
# A word of crossings in a window

A word of crossings between points of a window has a frame there, and its matrix over the tensor
product is that of the letters outside the window and the matrix computed in the window.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.wordMatrix_crossingWord`: the matrix of a word of crossings.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD Duality

variable {m k o w t : ℕ} {S : Finset ℕ}

/-- A place at one point as data. -/
theorem place_point {l : ℕ} {S' : Finset ℕ} (x y : IdemState m l) (ht : 1 ≤ t) (v : ℕ) (b : Bool) :
    (place (t - 1) 1 x y [v] [b] : SliceAlgebra m l S') =
      ofOption (PureElement.ofData x y (Pi.single t (v - if b then 2 else 0))
        (if b then {t} else ∅)) := by
  have h2 : spreadGens (t - 1) 1 [b] = if b then {t} else ∅ := by
    ext u
    rw [mem_spreadGens]
    cases b
    · simp [genAt, List.getD_eq_getElem?_getD]
    · simp only [if_true, Finset.mem_singleton]
      refine ⟨fun h => by omega, fun h => ⟨by omega, by omega, ?_⟩⟩
      subst h
      simp [genAt, show u - (u - 1) = 1 by omega]
  rw [place, elemOf, h2]
  congr 2
  funext u
  by_cases hu : u = t
  · subst hu
    have : u - (u - 1) = 1 := by omega
    cases b <;> simp [spreadWt, this, wtAt, show u - 1 < u ∧ u ≤ u - 1 + 1 by omega]
  · cases b <;> simp [spreadWt, hu, show ¬ (t - 1 < u ∧ u ≤ t - 1 + 1) by omega]

open Classical in
/-- The letters with their partners, point by point. -/
theorem sum_letters (x y : IdemState m k) :
    ∑ a ∈ PureElement.letters.filter (fun a => a.left = x ∧ a.right = y),
        (basisElem a ⊗ₜ[ZMod 2] letterMap a : Coef m k S S) =
      ∑ t ∈ Finset.Icc 1 m, letterTerm t x y x y := by
  have hsplit : ∀ t, (letterTerm t x y x y : Coef m k S S) = ∑ v ∈ ({1, 2} : Finset ℕ),
      (place (t - 1) 1 x y [v] [decide (v = 2) && decide (t ∈ S)] : SliceAlgebra m k S) ⊗ₜ[ZMod 2]
        (place (t - 1) 1 x.compl y.compl [v] [decide (v = 2) && decide (t ∉ S)] :
          SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) := fun t => by
    simp [letterTerm]
  simp only [hsplit]
  rw [← Finset.sum_product']
  symm
  have key : ∀ t ∈ Finset.Icc 1 m, ∀ v ∈ ({1, 2} : Finset ℕ), ∀ a : PureElement m k S,
      PureElement.ofData x y
          (Pi.single t (v - if decide (v = 2) && decide (t ∈ S) then 2 else 0))
          (if decide (v = 2) && decide (t ∈ S) then {t} else ∅) = some a →
        a.IsLetter ∧ a.left = x ∧ a.right = y ∧ a.totalWeight = Pi.single t v ∧
        (letterMap a : SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) =
          place (t - 1) 1 x.compl y.compl [v] [decide (v = 2) && decide (t ∉ S)] := by
    intro t ht v hv a ha
    rw [Finset.mem_Icc] at ht
    obtain ⟨hl, hr, hW, hJ⟩ := PureElement.data_of_ofData ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have htw : a.totalWeight = Pi.single t v := funext fun u => by
      simp only [PureElement.totalWeight, hW, hJ]
      by_cases hu : u = t
      · subst hu
        rcases hv with rfl | rfl <;> by_cases e : u ∈ S <;> simp [e]
      · rcases hv with rfl | rfl <;> by_cases e : t ∈ S <;> simp [e, hu]
    have hlet : a.IsLetter := ⟨t, by rw [htw, Pi.single_eq_same]; exact hv,
      fun u hu => by rw [htw, Pi.single_eq_of_ne hu]⟩
    refine ⟨hlet, hl, hr, htw, ?_⟩
    rw [place_point _ _ ht.1, letterMap]
    refine congrArg ofOption ?_
    unfold PureElement.partner
    rw [if_pos hlet, hl, hr]
    congr 1
    · funext u
      rw [hW, htw]
      by_cases hu : u = t
      · subst hu
        rcases hv with rfl | rfl <;> by_cases e : u ∈ S <;> simp [e]
      · rcases hv with rfl | rfl <;> by_cases e : t ∈ S <;> simp [e, hu]
    · ext u
      rw [hW]
      by_cases hu : u = t
      · subst hu
        rcases hv with rfl | rfl <;> by_cases e : u ∈ S <;> simp [e, ht]
      · rcases hv with rfl | rfl <;> by_cases e : t ∈ S <;> simp [e, hu]
  have hsome : ∀ t ∈ Finset.Icc 1 m, ∀ v,
      (place (t - 1) 1 x y [v] [decide (v = 2) && decide (t ∈ S)] : SliceAlgebra m k S) ≠ 0 →
      ∃ a : PureElement m k S, PureElement.ofData x y
          (Pi.single t (v - if decide (v = 2) && decide (t ∈ S) then 2 else 0))
          (if decide (v = 2) && decide (t ∈ S) then {t} else ∅) = some a := fun t ht v h => by
    rw [place_point _ _ (Finset.mem_Icc.1 ht).1] at h
    exact Option.ne_none_iff_exists'.1 fun e => h (by rw [e]; rfl)
  have hleft : ∀ {q : ℕ × ℕ}, (place (q.1 - 1) 1 x y [q.2] [decide (q.2 = 2) && decide (q.1 ∈ S)] :
      SliceAlgebra m k S) ⊗ₜ[ZMod 2] (place (q.1 - 1) 1 x.compl y.compl [q.2]
        [decide (q.2 = 2) && decide (q.1 ∉ S)] :
          SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) ≠ 0 →
      (place (q.1 - 1) 1 x y [q.2] [decide (q.2 = 2) && decide (q.1 ∈ S)] :
        SliceAlgebra m k S) ≠ 0 := fun h e => h (by rw [e, TensorProduct.zero_tmul])
  refine Finset.sum_bij_ne_zero
    (fun q hq h => (hsome q.1 (Finset.mem_product.1 hq).1 q.2 (hleft h)).choose) ?_ ?_ ?_ ?_
  · intro q hq h
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    obtain ⟨k1, k2, k3, -⟩ := key q.1 h1 q.2 h2 _ (hsome q.1 h1 q.2 (hleft h)).choose_spec
    exact Finset.mem_filter.2 ⟨PureElement.mem_letters.2 k1, k2, k3⟩
  · intro q hq h q' hq' h' e
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    obtain ⟨h1', h2'⟩ := Finset.mem_product.1 hq'
    have e1 := (key q.1 h1 q.2 h2 _ (hsome q.1 h1 q.2 (hleft h)).choose_spec).2.2.2.1
    have e2 := (key q'.1 h1' q'.2 h2' _ (hsome q'.1 h1' q'.2 (hleft h')).choose_spec).2.2.2.1
    rw [← e, e1] at e2
    have hq1 : q.1 = q'.1 := by
      by_contra hne
      have := congrFun e2 q.1
      simp [hne] at this
      simp [this] at h2
    refine Prod.ext hq1 ?_
    have := congrFun e2 q.1
    rwa [← hq1, Pi.single_eq_same, Pi.single_eq_same] at this
  · intro a ha h
    obtain ⟨ha, hl, hr⟩ := Finset.mem_filter.1 ha
    have hlm : (letterMap a : SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) ≠ 0 := fun e =>
      h (by rw [e, TensorProduct.tmul_zero])
    obtain ⟨u, hu⟩ : ∃ u, a.partner = some u := Option.ne_none_iff_exists'.1 fun e =>
      hlm (by rw [letterMap, e]; rfl)
    obtain ⟨-, -, -, -, hJ⟩ := PureElement.data_of_partner hu
    obtain ⟨t, h1, h2, hshape⟩ := (PureElement.mem_letters.1 ha).shape
    obtain ⟨v, hv, hdata⟩ : ∃ v ∈ ({1, 2} : Finset ℕ), a.weight =
        Pi.single t (v - if decide (v = 2) && decide (t ∈ S) then 2 else 0) ∧
          a.gens = if decide (v = 2) && decide (t ∈ S) then {t} else ∅ := by
      rcases hshape with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨1, by simp, by simp [e1, e2]⟩
      · have : t ∉ S := fun hS => by
          have := u.gens_subset (show t ∈ u.gens by simp [hJ, e1, h1, h2])
          simp [hS] at this
        exact ⟨2, by simp, by simp [e1, e2, this]⟩
      · have hS : t ∈ S := (Finset.mem_inter.1 (a.gens_subset (show t ∈ a.gens by simp [e2]))).1
        exact ⟨2, by simp, by simp [e1, e2, hS]⟩
    have hof := PureElement.ofData_eq hl hr hdata.1 hdata.2
    have hmem : (t, v) ∈ Finset.Icc 1 m ×ˢ ({1, 2} : Finset ℕ) :=
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hv⟩
    have hA : (place (t - 1) 1 x y [v] [decide (v = 2) && decide (t ∈ S)] : SliceAlgebra m k S) =
        basisElem a := by
      rw [place_point _ _ h1, hof]
      rfl
    have hne : (place (t - 1) 1 x y [v] [decide (v = 2) && decide (t ∈ S)] :
        SliceAlgebra m k S) ⊗ₜ[ZMod 2] (place (t - 1) 1 x.compl y.compl [v]
          [decide (v = 2) && decide (t ∉ S)] :
            SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) ≠ 0 := by
      rw [hA, ← (key t (Finset.mem_Icc.2 ⟨h1, h2⟩) v hv a hof).2.2.2.2]
      exact h
    refine ⟨(t, v), hmem, hne, ?_⟩
    have := (hsome t (Finset.mem_Icc.2 ⟨h1, h2⟩) v (hleft (q := (t, v)) hne)).choose_spec
    exact Option.some.inj (this.symm.trans hof)
  · intro q hq h
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    have hspec := (hsome q.1 h1 q.2 (hleft h)).choose_spec
    exact congrArg₂ (fun a b => a ⊗ₜ[ZMod 2] b)
      ((place_point _ _ (Finset.mem_Icc.1 h1).1 _ _).trans (congrArg ofOption hspec))
      (key q.1 h1 q.2 h2 _ hspec).2.2.2.2.symm

/-- All lists of bits of a length. -/
theorem mem_allBits : ∀ {n : ℕ} {b : List Bool}, b ∈ allBits n ↔ b.length = n
  | 0, b => by simp [allBits, List.length_eq_zero_iff]
  | n + 1, b => by
    cases b with
    | nil => simp [allBits]
    | cons x b => cases x <;> simp [allBits, mem_allBits]

/-- The straight bimodule in a window. -/
def straightFrame (hw : o + w ≤ m) :
    Frame m k o w (gensOf w []) (straight m k S).Gen where
  bot u := u
  top u := u
  corners _ := []
  code_mem u := List.mem_map.2 ⟨bitsAt o w u.1, mem_allBits.2 (by simp [bitsAt]), rfl⟩
  sameOutside _ := fun _ _ => Iff.rfl
  ext _ _ _ h := h
  exists_of g hg u hu := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg
    have hbu : bitsAt o w u.1 = b := by
      refine List.ext_getElem (by simp [bitsAt, mem_allBits.1 hb]) fun a h1 h2 => ?_
      have ha : a ≤ w := by simpa [bitsAt, Nat.lt_succ_iff] using h1
      rw [Bool.eq_iff_iff]
      simpa [bitsAt, bit, List.getD_eq_getElem?_getD, h2] using hu a ha
    exact ⟨u, rfl, by rw [hbu]⟩

/-- The frame of a word of crossings, with its states and corners. -/
noncomputable def wordFrameAux (hw : o + w ≤ m) :
    (st : List Cross) → (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) →
      { P : Frame m k o w (gensOf w st) (crossingWord m k S (shiftWord o st)).Gen //
        P.bot = (crossingWord m k S (shiftWord o st)).left ∧
          P.top = (crossingWord m k S (shiftWord o st)).right ∧
            P.corners = wordCorners (shiftWord o st) }
  | [], _ => ⟨straightFrame hw, rfl, rfl, rfl⟩
  | x :: st, h =>
    let P := wordFrameAux hw st fun y hy => h y (List.mem_cons_of_mem _ hy)
    ⟨P.1.below P.2.1 (h x List.mem_cons_self).1 (h x List.mem_cons_self).2 hw, rfl,
      funext fun g => congrFun P.2.2.1 g.1.2,
      funext fun g => congrArg (cornerOf x.1 g.1.1 :: ·) (congrFun P.2.2.2 g.1.2)⟩

/-- The frame of a word of crossings. -/
noncomputable def wordFrame (hw : o + w ≤ m) (st : List Cross)
    (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) :
    Frame m k o w (gensOf w st) (crossingWord m k S (shiftWord o st)).Gen :=
  (wordFrameAux hw st hst).1

/-- The states and the corners of the frame of a word. -/
theorem wordFrame_spec (hw : o + w ≤ m) (st : List Cross)
    (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) :
    (wordFrame (k := k) (S := S) hw st hst).bot = (crossingWord m k S (shiftWord o st)).left ∧
      (wordFrame (k := k) (S := S) hw st hst).top = (crossingWord m k S (shiftWord o st)).right ∧
        (wordFrame (k := k) (S := S) hw st hst).corners = wordCorners (shiftWord o st) :=
  (wordFrameAux hw st hst).2

/-- A pushed matrix keeps surviving terms. -/
theorem isTab_push (up : List Bool) (st : List Cross) (x : Cross) (X : Tab) :
    isTab w (upBelowAll w (x :: st) up) (up.map fun b => !b) (gensOf w (x :: st))
      (gensOf w (x :: st)) (push w up st x X) = true := by
  simp only [isTab, push, Bool.and_eq_true, decide_eq_true_eq, List.length_map, le_refl,
    true_and, List.all_eq_true, List.mem_range]
  intro i hi t ht
  rw [rowAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at ht
  obtain ⟨j, hj, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
  have := (List.mem_filter.1 hd).2
  rw [genNum, List.getD_eq_getElem _ _ hi]
  exact ⟨List.mem_range.1 hj, this⟩

/-- The letters of a window are surviving terms. -/
theorem isTab_letterTab (up : List Bool) :
    isTab w up (up.map fun b => !b) (gensOf w []) (gensOf w []) (letterTab w up) = true := by
  simp only [isTab, letterTab, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
    List.length_range, le_refl, true_and, List.all_eq_true, List.mem_range]
  intro i hi t ht
  rw [Frame.rowAt_map_range _ hi] at ht
  obtain ⟨s, -, ht⟩ := List.mem_flatMap.1 ht
  rw [pointTab, rowAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at ht
  obtain ⟨j, hj, ht⟩ := List.mem_flatMap.1 ht
  simp only at ht
  by_cases hc : (genNum (gensOf w []) j).corners = (gensOf w [])[i].corners
  · rw [if_pos hc] at ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    rw [show genNum (gensOf w []) i = (gensOf w [])[i] from List.getD_eq_getElem _ _ hi]
    exact ⟨List.mem_range.1 hj, (List.mem_filter.1 hd).2⟩
  · rw [if_neg hc] at ht
    exact absurd ht List.not_mem_nil

/-- The matrix computed in a window consists of surviving terms. -/
theorem isTab_crossTab (up : List Bool) : ∀ st : List Cross,
    isTab w (upBelowAll w st up) (up.map fun b => !b) (gensOf w st) (gensOf w st)
      (crossTab w up st) = true
  | [] => isTab_letterTab up
  | x :: st => isTab_push up st x (crossTab w up st)

/-- The generators of a word in a window are not repeated. -/
theorem nodup_gensOf : ∀ st : List Cross, (gensOf w st).Nodup
  | [] => by
    refine List.Nodup.map (fun a b h => congrArg Gen.top h) ?_
    have : ∀ n, (allBits n).Nodup := fun n => by
      induction n with
      | zero => simp [allBits]
      | succ n ih =>
        simp only [allBits, List.nodup_flatMap]
        exact ⟨fun b _ => by simp, ih.imp fun hab c h1 h2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2 <;> exact hab h2⟩
    exact this _
  | x :: st => by
    simp only [gensOf, List.nodup_flatMap]
    refine ⟨fun g _ => List.Nodup.map (fun a b h => (List.cons.inj (congrArg Gen.corners h)).1)
      (List.Nodup.filter _ (by decide)), ?_⟩
    refine List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) (fun {a b} ha hb hab c h1 h2 => ?_)
      (nodup_gensOf st)
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨q', -, e⟩ := List.mem_map.1 h2
    obtain ⟨e1, e2⟩ := List.cons.inj (congrArg Gen.corners e)
    exact hab (eq_of_corners_top ha hb e2.symm (congrArg Gen.top e).symm)
where
  eq_of_corners_top {st : List Cross} {a b : Gen} (ha : a ∈ gensOf w st) (hb : b ∈ gensOf w st)
      (h1 : a.corners = b.corners) (h2 : a.top = b.top) : a = b := by
    induction st generalizing a b with
    | nil =>
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
      simp only at h2
      rw [h2]
    | cons x st ih =>
      obtain ⟨a₀, ha₀, ha'⟩ := List.mem_flatMap.1 ha
      obtain ⟨b₀, hb₀, hb'⟩ := List.mem_flatMap.1 hb
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha'
      obtain ⟨q', -, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨e1, e2⟩ := List.cons.inj h1
      subst e1
      rw [ih ha₀ hb₀ e2 h2]

/-- The letters of a window in the straight bimodule. -/
theorem real_letterTab (hw : o + w ≤ m) :
    ((straightFrame (k := k) (S := S) hw).real (straightFrame (S := S) hw)
        (letterTab w (upAt o w S)) : Matrix _ _ (Coef m k S S)) =
      ∑ s ∈ Finset.range w, (straightFrame (k := k) (S := S) hw).pointLetter (o + (s + 1)) := by
  classical
  have hs : Frame.Sees o w S m S (upAt o w S) (upAt o w (Finset.Icc 1 m \ S)) := ⟨hw, rfl, rfl⟩
  rw [← Finset.sum_congr rfl fun s hs' => Frame.real_pointTab hs (Nat.le_add_left 1 s)
    (Finset.mem_range.1 hs')]
  ext g h
  rw [Matrix.sum_apply]
  simp only [Frame.real, letterTab]
  split_ifs with hso
  · rw [Frame.rowAt_map_range _ (Frame.num_lt _ g), List.flatMap, List.map_flatten,
      List.sum_flatten, List.map_map, List.map_map, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range, ← upAt_compl hw]
    rfl
  · simp

/-- The matrix of the straight bimodule in a window. -/
theorem wordMatrix_straight_window (hw : o + w ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    (wordMatrix (straight m k S) N : Matrix _ _ (Coef m k S S)) =
      (straightFrame hw).farPart +
        (straightFrame hw).real (straightFrame hw) (letterTab w (upAt o w S)) := by
  classical
  ext x y
  refine ((wordMatrix_straight hN x y).trans (sum_letters x y)).trans ?_
  rw [Matrix.add_apply, real_letterTab, Frame.farPart_apply, Matrix.sum_apply,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun t => t ≤ o ∨ o + w < t)]
  have hp : ∀ t, letterTerm t x y x y =
      ((straightFrame (k := k) (S := S) hw).pointLetter t x y : Coef m k S S) := fun t =>
    (if_pos rfl).symm
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => hp t) ?_
  refine Finset.sum_bij' (fun t _ => t - o - 1) (fun s _ => o + (s + 1)) ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha
  all_goals simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at ha ⊢
  all_goals try omega
  rw [show o + (a - o - 1 + 1) = a by omega]
  exact hp a

/-- The matrix of a word of crossings is that of the letters outside and the one of the window. -/
theorem wordMatrix_crossingWord (hw : o + w ≤ m) :
    ∀ (st : List Cross) (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) {N : ℕ}, 2 ^ st.length ≤ N →
      (wordMatrix (crossingWord m k S (shiftWord o st)) N :
          Matrix _ _ (Coef m k (upwardBelow (shiftWord o st) S) S)) =
        (wordFrame hw st hst).farPart +
          (wordFrame hw st hst).real (wordFrame hw st hst) (crossTab w (upAt o w S) st)
  | [], _, N, hN => wordMatrix_straight_window hw (by simpa using hN)
  | x :: st, hst, N, hN => by
    classical
    have hst' : ∀ y ∈ st, 1 ≤ y.2 ∧ y.2 + 1 ≤ w := fun y hy => hst y (List.mem_cons_of_mem _ hy)
    obtain ⟨hb, ht, -⟩ := wordFrame_spec (k := k) (S := S) hw st hst'
    have hA := upAt_upwardBelow (o := o) (w := w) (S := S) hst'
    have hX := isTab_crossTab (w := w) (upAt o w S) st
    rw [← hA, ← upAt_compl hw] at hX
    have hN' : 2 * 2 ^ st.length ≤ N := by rw [List.length_cons, pow_succ] at hN; omega
    ext p q
    refine (wordMatrix_box ?_ ?_ ?_ hN' p q).trans ?_
    · exact fun g as g' h => crossingOf_length x.1 g as g' h
    · refine (crossingWord_isDABimodule fun y hy => ?_).incoming
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have := hst' z hz
      dsimp only
      omega
    · intro g as g' h
      refine crossingWord_length (shiftWord o st) g as g' ?_
      simpa [shiftWord] using h
    exact pushMatrix_eq (wordFrame hw st hst') hb (hst x List.mem_cons_self).1
      (hst x List.mem_cons_self).2 hw ht hA hX (nodup_gensOf st)
      (wordMatrix_crossingWord hw st hst' le_rfl) p q

end BorderedKnot.DDWindow

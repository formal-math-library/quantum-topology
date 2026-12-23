/-
Letters with their partners at single points.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.CrossingRules
import Canon.Lemmas.BorderedKnot.Duality.DD.Realise

/-!
# Letters at single points

The letters at a point with their partners, between generators with the same corners, are a
matrix of the window around the point.  A crossing elsewhere passes them on unchanged, and an
element without weight at a crossing is not paired there with any other.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.Frame.real_pointTab`: the letters at a point of the window.
* `BorderedKnot.DDWindow.extend_crossingOf_point`: a crossing passes the letters elsewhere.
* `BorderedKnot.DDWindow.extend_crossingOf_pair_eq_zero`: no pairs without weight at a crossing.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD

variable {m k o w t : ℕ} {S S₂ : Finset ℕ}

/-- Data with all the weight at one point of a window, spread in the slice. -/
theorem spread_single {s : ℕ} (hs : 1 ≤ s) (hsw : s ≤ w) (v : ℕ) (b : Bool) :
    spreadWt o w (single w s v) = spreadWt (o + s - 1) 1 [v] ∧
      spreadGens o w ((List.range w).map fun r => b && decide (r + 1 = s)) =
        spreadGens (o + s - 1) 1 [b] := by
  have h1 : spreadWt o w (single w s v) = spreadWt (o + s - 1) 1 [v] := funext fun u => by
    by_cases h : u = o + s
    · subst h
      simp [spreadWt, single, wtAt_map_range _ hs hsw, show o + s - (o + s - 1) = 1 by omega,
        Nat.sub_add_cancel hs, show o < o + s ∧ o + s ≤ o + w by omega, show o + s - 1 < o + s by omega,
        show o + s ≤ o + s - 1 + 1 by omega]
      rfl
    · by_cases hu : o < u ∧ u ≤ o + w
      · simp [spreadWt, single, hu, wtAt_map_range _ (show 1 ≤ u - o by omega)
          (show u - o ≤ w by omega), show u - o - 1 + 1 ≠ s by omega,
          show ¬ (o + s - 1 < u ∧ u ≤ o + s - 1 + 1) by omega]
      · simp [spreadWt, hu, show ¬ (o + s - 1 < u ∧ u ≤ o + s - 1 + 1) by omega]
  have h2 : spreadGens o w ((List.range w).map fun r => b && decide (r + 1 = s)) =
      spreadGens (o + s - 1) 1 [b] := by
    ext u
    by_cases hu : o < u ∧ u ≤ o + w
    · rw [mem_spreadGens, mem_spreadGens, genAt_map_range _ (by omega) (by omega)]
      by_cases h : u = o + s
      · subst h
        simp [genAt, show o + s - (o + s - 1) = 1 by omega, show s - 1 + 1 = s by omega,
          show o < o + s ∧ o + s ≤ o + w by omega, show o + s - 1 < o + s by omega,
          show o + s ≤ o + s - 1 + 1 by omega]
      · simp [show u - o - 1 + 1 ≠ s by omega]
        omega
    · simp only [mem_spreadGens]
      exact ⟨fun e => absurd ⟨e.1, e.2.1⟩ hu, fun e => absurd ⟨by omega, by omega⟩ hu⟩
  exact ⟨h1, h2⟩

/-- Data with all the weight at one point of a window. -/
theorem place_single {l : ℕ} {S' : Finset ℕ} (x y : IdemState m l) {s : ℕ} (hs : 1 ≤ s)
    (hsw : s ≤ w) (v : ℕ) (b : Bool) :
    (place o w x y (single w s v) ((List.range w).map fun r => b && decide (r + 1 = s)) :
      SliceAlgebra m l S') = place (o + s - 1) 1 x y [v] [b] := by
  rw [place, place, (spread_single hs hsw v b).1, (spread_single hs hsw v b).2]

/-- States joined by data in a window agree outside it. -/
theorem sameOutside_of_place_ne_zero {l : ℕ} {S' : Finset ℕ} {x y : IdemState m l} {T : List ℕ}
    {J : List Bool} (h : (place o w x y T J : SliceAlgebra m l S') ≠ 0) :
    SameOutside o w x.1 y.1 := by
  classical
  rw [place, elemOf, PureElement.ofData] at h
  split_ifs at h with ha
  swap
  · exact absurd rfl h
  have hz : ∀ u, ¬ (o < u ∧ u ≤ o + w) → countFrom x.1 u = countFrom y.1 u := fun u hu => by
    have := ha.1 u
    simp only [spreadWt, if_neg hu, Nat.zero_sub, Nat.cast_zero, abs_nonpos_iff] at this
    omega
  intro a hout
  refine decide_eq_decide.1 (?_ : decide (a ∈ x.1) = decide (a ∈ y.1))
  have h1 := countFrom_eq_succ_add_ind x.1 a
  have h2 := countFrom_eq_succ_add_ind y.1 a
  rw [hz a (by omega), hz (a + 1) (by omega)] at h1
  have : ind x.1 a = ind y.1 a := by omega
  by_cases e1 : a ∈ x.1 <;> by_cases e2 : a ∈ y.1 <;> simp_all [ind]

/-- The letters at a point with their partners, between given states. -/
noncomputable def letterTerm (t : ℕ) (x y : IdemState m k) (x' y' : IdemState m k) :
    Coef m k S₂ S :=
  place (t - 1) 1 x y [1] [false] ⊗ₜ[ZMod 2] place (t - 1) 1 x'.compl y'.compl [1] [false] +
    place (t - 1) 1 x y [2] [decide (t ∈ S₂)] ⊗ₜ[ZMod 2]
      place (t - 1) 1 x'.compl y'.compl [2] [decide (t ∉ S₂)]

namespace Frame

variable {G : List Gen} {Z : Type*} (P : Frame m k o w G Z)

open Classical in
/-- The letters at a point, between generators with the same corners. -/
noncomputable def pointLetter (t : ℕ) : Matrix Z Z (Coef m k S₂ S) := fun g h =>
  if P.corners g = P.corners h then letterTerm t (P.bot g) (P.bot h) (P.top g) (P.top h) else 0

/-- The letters at the points outside the window. -/
noncomputable def farPart : Matrix Z Z (Coef m k S₂ S) :=
  ∑ t ∈ (Finset.Icc 1 m).filter (fun t => t ≤ o ∨ o + w < t), P.pointLetter t

variable {P}

/-- The entries outside the window. -/
theorem farPart_apply (g h : Z) : (P.farPart : Matrix Z Z (Coef m k S₂ S)) g h =
    ∑ t ∈ (Finset.Icc 1 m).filter (fun t => t ≤ o ∨ o + w < t), P.pointLetter t g h := by
  simp [farPart, Matrix.sum_apply]

open Classical in
/-- The letters at a point of the window. -/
theorem real_pointTab {upA upB : List Bool} (hs : Sees o w S₂ m S upA upB) {s : ℕ} (h1 : 1 ≤ s)
    (hsw : s ≤ w) :
    (P.real P (pointTab w upA upB G s) : Matrix Z Z (Coef m k S₂ S)) = P.pointLetter (o + s) := by
  ext g h
  have hno : (noGens w : List Bool) = (List.range w).map fun r => false && decide (r + 1 = s) := by
    simp [noGens]
  have hpt : point w s = (List.range w).map fun r => true && decide (r + 1 = s) := by simp [point]
  by_cases hgh : SameOutside o w (P.top g).1 (P.top h).1
  swap
  · rw [real, if_neg hgh, pointLetter]
    have hz : ∀ (v : ℕ) (b : Bool), (place (o + s - 1) 1 (P.top g).compl (P.top h).compl [v] [b] :
        SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)) = 0 := fun v b => by
      by_contra hne
      refine hgh fun a ha => ?_
      have := sameOutside_of_place_ne_zero hne a (by omega)
      by_cases ham : a ≤ m
      · simpa [IdemState.compl, Nat.lt_succ_iff, ham, not_iff_not] using this
      · exact ⟨fun e => absurd ((P.top g).le a e) ham, fun e => absurd ((P.top h).le a e) ham⟩
    split_ifs <;> simp [letterTerm, hz]
  rw [real, if_pos hgh, pointTab]
  rw [rowAt, List.getD_eq_getElem _ _ (by simpa using P.num_lt g), List.getElem_map,
    show G[P.num g]'(P.num_lt g) = P.code g from
      (List.getD_eq_getElem _ _ (P.num_lt g)).symm.trans (P.genNum_num g)]
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [Finset.sum_eq_single (P.num h) (fun j _ hj => ?_)
    (fun hn => absurd (Finset.mem_range.2 (P.num_lt h)) hn)]
  swap
  · simp only [Function.comp_apply]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
    obtain rfl : q.1 = j := by
      split_ifs at hq
      all_goals
        first
          | (obtain ⟨d, -, rfl⟩ := List.mem_map.1 hq; rfl)
          | exact absurd hq List.not_mem_nil
    simp [termValue, Ne.symm hj]
  simp only [Function.comp_apply, P.genNum_num, pointLetter]
  by_cases hc : P.corners g = P.corners h
  swap
  · rw [if_neg (fun e => hc e.symm), if_neg hc]
    rfl
  rw [if_pos hc, if_pos (show (P.code h).corners = (P.code g).corners from hc.symm), List.map_map]
  have hzero : ∀ d : Data, (∀ u, (if u ∈ spreadGens o w d.gens then 2 else 0) ≤ spreadWt o w d.wt u) →
      (∀ u, (if u ∈ spreadGens o w d.gens' then 2 else 0) ≤ spreadWt o w d.wt' u) →
      survives w upA upB (P.code g) (P.code h) d = false →
        (P.value P g h d : Coef m k S₂ S) = 0 := fun d d1 d2 e => by
    rw [survives, Bool.and_eq_false_iff, hs.out, hs.compl] at e
    simp only [code, ← bitsAt_compl hs.le] at e
    rcases e with e | e
    · rw [value, place_eq_zero_of_not_isPure (P.sameOutside_bot P hgh) hs.le d1 e,
        TensorProduct.zero_tmul]
    · rw [value, place_eq_zero_of_not_isPure (sameOutside_compl hgh) hs.le d2 e,
        TensorProduct.tmul_zero]
  have one : ∀ L : List Data, (∀ d ∈ L,
      (∀ u, (if u ∈ spreadGens o w d.gens then 2 else 0) ≤ spreadWt o w d.wt u) ∧
        ∀ u, (if u ∈ spreadGens o w d.gens' then 2 else 0) ≤ spreadWt o w d.wt' u) →
      ((L.filter fun d => survives w upA upB (P.code g) (P.code h) d).map
          (P.termValue P g h ∘ fun d => (P.num h, d))).sum =
        (L.map (P.value P g h) : List (Coef m k S₂ S)).sum := by
    intro L hL
    induction L with
    | nil => rfl
    | cons d L ih =>
      rw [List.map_cons, List.sum_cons, ← ih fun e he => hL e (List.mem_cons_of_mem _ he)]
      by_cases e : survives w upA upB (P.code g) (P.code h) d = true
      · rw [List.filter_cons_of_pos e, List.map_cons, List.sum_cons]
        simp [termValue, value]
      · rw [List.filter_cons_of_neg e, hzero d (hL d List.mem_cons_self).1
          (hL d List.mem_cons_self).2 (Bool.eq_false_iff.2 e), zero_add]
  have hle : ∀ (v : ℕ) (b : Bool), (b = true → 2 ≤ v) → ∀ u,
      (if u ∈ spreadGens o w ((List.range w).map fun r => b && decide (r + 1 = s)) then 2 else 0) ≤
        spreadWt o w (single w s v) u := fun v b hv u => by
    by_cases hu : u ∈ spreadGens o w ((List.range w).map fun r => b && decide (r + 1 = s))
    · rw [if_pos hu]
      obtain ⟨e1, e2, e3⟩ := mem_spreadGens.1 hu
      rw [genAt_map_range _ (by omega) (by omega), Bool.and_eq_true, decide_eq_true_eq] at e3
      simp [spreadWt, e1, e2, single, wtAt_map_range _ (show 1 ≤ u - o by omega)
        (show u - o ≤ w by omega), e3.2, hv e3.1]
    · simp [hu]
  have hup : genAt upA s = decide (o + s ∈ S₂) := by rw [hs.out, genAt_upAt h1 hsw]
  have hpl := fun (v : ℕ) (b : Bool) =>
    And.intro (place_single (S' := S₂) (o := o) (P.bot g) (P.bot h) h1 hsw v b)
      (place_single (S' := Finset.Icc 1 m \ S) (o := o) (P.top g).compl (P.top h).compl h1 hsw v b)
  rw [one]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, value, letterTerm]
    by_cases e : o + s ∈ S₂ <;>
      simp only [hup, e, not_true, not_false_eq_true, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, hno, hpt, (hpl _ _).1, (hpl _ _).2]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [hno]
      exact ⟨hle 1 false (by simp), hle 1 false (by simp)⟩
    · split_ifs <;> simp only [hno, hpt] <;> exact ⟨hle 2 _ (by simp), hle 2 _ (by simp)⟩

end Frame

/-- Filling the same interval of a window of one point in both states keeps a term pure. -/
theorem isPure_point_mono : ∀ a x₀ x₁ y₀ y₁ b : Bool, ∀ v ∈ [1, 2],
      ∀ d ∈ [(true, false), (false, true), (false, false)],
        (d.1 && (x₀ || y₀)) = false → (d.2 && (x₁ || y₁)) = false →
          isPure 1 [a] [x₀, x₁] [y₀, y₁] [v] [b] = true →
            isPure 1 [a] [x₀ || d.1, x₁ || d.2] [y₀ || d.1, y₁ || d.2] [v] [b] = true := by
  decide +kernel

/-- The bits of a window of one point. -/
theorem bitsAt_point (u : Finset ℕ) (ht : 1 ≤ t) :
    bitsAt (t - 1) 1 u = [decide (t - 1 ∈ u), decide (t ∈ u)] := by
  simp [bitsAt, List.range_succ, Nat.sub_add_cancel ht]

/-- A single output, or zero. -/
theorem outValue_singleton (x y : IdemState m k) (hxy : SameOutside o w x.1 y.1) (hw : o + w ≤ m)
    (S' : Finset ℕ) {T : List ℕ} {J : List Bool}
    (hJ : ∀ u, (if u ∈ spreadGens o w J then 2 else 0) ≤ spreadWt o w T u) :
    outValue (o := o) (w := w) x y S' [(T, J)] = place o w x y T J := by
  rw [outValue]
  by_cases hp : isPure w (upAt o w S') (bitsAt o w x.1) (bitsAt o w y.1) T J = true
  · simp [hp]
  · rw [place_eq_zero_of_not_isPure hxy hw hJ (Bool.eq_false_iff.2 hp)]
    simp [hp]

variable {i : ℕ}

/-- The interval that a corner empties below its crossing. -/
def gain (i : ℕ) (q : Corner) (a : ℕ) : Bool :=
  decide (q = .west) && decide (a + 1 = i) || decide (q = .east) && decide (a = i + 1)

/-- The states above and below a crossing at each interval. -/
theorem mem_lower_iff (hi : 1 ≤ i) (Z : CrossingState m k i) (a : ℕ) :
    (a ∈ Z.lower.1 ↔ if a = i then Z.corner ≠ .south else a ∈ Z.upper.1 ∧ gain i Z.corner a = false) ∧
      (a ∈ Z.upper.1 ↔ if a = i then Z.corner = .north
        else a ∈ Z.lower.1 ∨ gain i Z.corner a = true) := by
  obtain ⟨⟨q, y⟩, -, f⟩ := Z
  cases q <;> simp only [Corner.Fits] at f <;>
    simp only [CrossingState.lower, CrossingState.upper, CrossingState.corner, Corner.lowerState,
      gain, Finset.mem_insert, Finset.mem_erase, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.or_false, Bool.false_or, reduceCtorEq, ne_eq, not_true, not_false_eq_true,
      decide_eq_false_iff_not, decide_eq_true_eq, and_true, or_false]
  all_goals
    by_cases h : a = i
    · subst h
      simp [f]
    · have h3 : a + 1 = i ↔ a = i - 1 := by omega
      simp only [h, false_or, if_false, h3]
      by_cases h1 : a = i - 1 <;> by_cases h2 : a = i + 1 <;> simp_all

/-- A crossing in a window on data without weight at it. -/
theorem oneInput_of_zero {c : ℕ} (hc : 1 ≤ c) (hcw : c + 1 ≤ w) (X Y : Corner) (f : ℕ → ℕ)
    (g : ℕ → Bool) (hf : f (c - 1) = 0 ∧ f c = 0) (hg : g (c - 1) = false ∧ g c = false)
    (hXY : X = .north ↔ Y = .north) :
    oneInput w c X Y ((List.range w).map f) ((List.range w).map g) =
      if X = Y then [((List.range w).map f, (List.range w).map g)] else [] := by
  have hm : ∀ u, 1 ≤ u → u ≤ w → monomial ((List.range w).map f) ((List.range w).map g) u =
      f (u - 1) - if g (u - 1) then 2 else 0 := fun u h1 h2 => by
    rw [monomial, wtAt_map_range _ h1 h2, genAt_map_range _ h1 h2]
  have hout : ∀ q : Corner, output w c q q ((List.range w).map f) ((List.range w).map g) 0 =
      some ((List.range w).map f, (List.range w).map g) := fun q => by
    have hs : ∀ r < w, f (swapAt c (r + 1) - 1) = f r ∧ g (swapAt c (r + 1) - 1) = g r :=
      fun r _ => by
        simp only [swapAt]
        split_ifs with e1 e2
        · rw [show c + 1 - 1 = c by omega, show r = c - 1 by omega]
          exact ⟨hf.2.trans hf.1.symm, hg.2.trans hg.1.symm⟩
        · rw [show r = c by omega]
          exact ⟨hf.1.trans hf.2.symm, hg.1.trans hg.2.symm⟩
        · simp
    have hT : (List.range w).map (fun r => (wtAt ((List.range w).map f) (swapAt c (r + 1)) : ℤ) +
        shiftAt c (r + 1) q q) = (List.range w).map fun r => (f r : ℤ) :=
      List.map_congr_left fun r hr => by
        rw [List.mem_range] at hr
        have hb := swapAt_bounds hc hcw (t := r + 1) (by omega) (by omega)
        rw [wtAt_map_range _ hb.1 hb.2, (hs r hr).1]
        simp [shiftAt]
    simp only [output, hT]
    rw [if_pos (by simp)]
    refine congrArg some (Prod.ext ?_ ?_)
    · simp [List.map_map, Function.comp_def]
    · refine List.map_congr_left fun r hr => ?_
      rw [List.mem_range] at hr
      have hb := swapAt_bounds hc hcw (t := r + 1) (by omega) (by omega)
      rw [genAt_map_range _ hb.1 hb.2, (hs r hr).2]
      simp [show swapAt c (r + 1) ≠ 0 by omega]
  simp only [oneInput, hm c hc (by omega), hm (c + 1) (by omega) hcw,
    genAt_map_range _ hc (show c ≤ w by omega), genAt_map_range _ (show 1 ≤ c + 1 by omega) hcw,
    Nat.add_sub_cancel, hf.1, hf.2, hg.1, hg.2]
  cases X <;> cases Y <;> simp [moves, hout] at hXY ⊢

/-- A crossing passes on a letter at another point between equal corners and to no other. -/
theorem extend_crossingOf_point (p : Bool) (hi : 1 ≤ i) (him : i + 1 ≤ m) (ht : 1 ≤ t)
    (htm : t ≤ m) (hti : t ≠ i ∧ t ≠ i + 1) (X Y : CrossingState m k i) {v : ℕ} {b : Bool}
    (hv : v = 1 ∧ b = false ∨ v = 2) :
    extend (fun a => (crossingOf p m k S i).op (by cases p <;> exact X) [a] (by cases p <;> exact Y))
        (place (t - 1) 1 X.upper Y.upper [v] [b] : SliceAlgebra m k S) =
      if X.corner = Y.corner then place (t - 1) 1 X.lower Y.lower [v] [b] else 0 := by
  classical
  have hup : upAt (t - 1) 1 (S.image (Equiv.swap i (i + 1))) = upAt (t - 1) 1 S := by
    simp only [upAt, List.range_one, List.map_cons, List.map_nil, Nat.add_zero,
      Nat.sub_add_cancel ht, mem_image_swap,
      Equiv.swap_apply_of_ne_of_ne hti.1 hti.2]
  have hJ1 : ∀ u, (if u ∈ spreadGens (t - 1) 1 [b] then 2 else 0) ≤ spreadWt (t - 1) 1 [v] u :=
    fun u => by
      by_cases hu : u ∈ spreadGens (t - 1) 1 [b]
      · obtain ⟨e1, e2, e3⟩ := mem_spreadGens.1 hu
        rw [show u - (t - 1) = 1 by omega] at e3
        simp [hu, spreadWt, e1, e2, show u - (t - 1) = 1 by omega, wtAt]
        rcases hv with ⟨-, rfl⟩ | rfl
        · simp [genAt] at e3
        · omega
      · simp [hu]
  by_cases hso : SameOutside (t - 1) 1 X.upper.1 Y.upper.1
  swap
  · rw [show (place (t - 1) 1 X.upper Y.upper [v] [b] : SliceAlgebra m k S) = 0 from
      by_contra fun e => hso (sameOutside_of_place_ne_zero e), map_zero]
    split_ifs with hq
    · refine (by_contra fun e => hso fun a ha => ?_ : _ = _).symm
      have := sameOutside_of_place_ne_zero e a ha
      rw [(mem_lower_iff hi X a).2, (mem_lower_iff hi Y a).2, hq, this]
    · rfl
  by_cases hp : isPure 1 (upAt (t - 1) 1 S) (bitsAt (t - 1) 1 X.upper.1)
      (bitsAt (t - 1) 1 Y.upper.1) [v] [b] = true
  swap
  · rw [place_eq_zero_of_not_isPure hso (by omega) hJ1 (Bool.eq_false_iff.2 hp), map_zero]
    split_ifs with hq
    · have hsl : SameOutside (t - 1) 1 X.lower.1 Y.lower.1 := fun a ha => by
        rw [(mem_lower_iff hi X a).1, (mem_lower_iff hi Y a).1, hq, hso a ha]
      rw [place_eq_zero_of_not_isPure hsl (by omega) hJ1]
      rw [Bool.eq_false_iff, hup]
      intro hl
      refine hp ?_
      rw [bitsAt_point _ ht, bitsAt_point _ ht] at hl ⊢
      have h0 : t - 1 ≠ i ∧ t ≠ i := by omega
      have e : ∀ (Z : CrossingState m k i) (a : ℕ), a ≠ i → decide (a ∈ Z.upper.1) =
          (decide (a ∈ Z.lower.1) || gain i Z.corner a) ∧
          (gain i Z.corner a && decide (a ∈ Z.lower.1)) = false := fun Z a ha => by
        constructor
        · have h := (mem_lower_iff hi Z a).2
          rw [if_neg ha] at h
          cases hg : gain i Z.corner a <;> simp [h, hg]
        · by_contra e
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at e
          have := (mem_lower_iff hi Z a).1.1 e.2
          rw [if_neg ha, e.1] at this
          exact absurd this.2 (by simp)
      rw [(e X _ h0.1).1, (e X _ h0.2).1, (e Y _ h0.1).1, (e Y _ h0.2).1, ← hq]
      simp only [upAt, List.range_one, List.map_cons, List.map_nil] at hl ⊢
      refine isPure_point_mono _ _ _ _ _ b v (by rcases hv with ⟨rfl, -⟩ | rfl <;> simp)
        (gain i X.corner (t - 1), gain i X.corner t) ?_ ?_ ?_ hl
      · have : ¬(gain i X.corner (t - 1) = true ∧ gain i X.corner t = true) := by
          cases X.corner <;> simp [gain] <;> omega
        revert this
        cases gain i X.corner (t - 1) <;> cases gain i X.corner t <;> simp
      all_goals
        have h1 := (e X _ h0.1).2
        have h2 := (e Y _ h0.1).2
        have h3 := (e X _ h0.2).2
        have h4 := (e Y _ h0.2).2
        rw [← hq] at h2 h4
        simp only [Bool.and_or_distrib_left, h1, h2, h3, h4, Bool.or_false]
    · rfl
  obtain ⟨-, a, ha, hl, hr, hw', hg'⟩ := place_ne_zero hso (by omega) hp
  rw [ha, extend_basisElem]
  obtain ⟨o', w', c, s, hw'm, hc, hcw, hs1, hsw, rfl, rfl⟩ : ∃ o' w' c s, o' + w' ≤ m ∧ 1 ≤ c ∧
      c + 1 ≤ w' ∧ 1 ≤ s ∧ s ≤ w' ∧ i = o' + c ∧ t = o' + s :=
    ⟨min (t - 1) (i - 1), max t (i + 1) - min (t - 1) (i - 1), i - min (t - 1) (i - 1),
      t - min (t - 1) (i - 1), by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  have hbig : ∀ {x y : Finset ℕ}, SameOutside (o' + s - 1) 1 x y → SameOutside o' w' x y :=
    fun h u hu => h u (by omega)
  have hdata : HasData o' w' a (single w' s v)
      ((List.range w').map fun r => b && decide (r + 1 = s)) :=
    ⟨hw'.trans (spread_single hs1 hsw v b).1.symm, hg'.trans (spread_single hs1 hsw v b).2.symm⟩
  have hfit : ∀ Z : CrossingState m k (o' + c), Z.corner = .north ↔ o' + c ∈ Z.upper.1 := fun Z => by
    rw [(mem_lower_iff hi Z (o' + c)).2, if_pos rfl]
  have hn : X.corner = .north ↔ Y.corner = .north := by
    rw [hfit, hfit]
    exact hso _ (by omega)
  rw [crossingOf_op_one S hc hcw hw'm p X Y (hbig hso) hl hr hdata]
  rw [single, oneInput_of_zero hc hcw _ _ _ _
    (by constructor <;> exact if_neg (by omega))
    (by constructor <;> simp <;> intro _ <;> omega) hn,
    oneInput_of_zero hc hcw _ _ _ _ (by constructor <;> exact if_neg (by omega))
      (by constructor <;> simp <;> intro _ <;> omega) hn.symm]
  have hsame : (if p = true then (if X.corner = Y.corner then
        [((List.range w').map fun r => if r + 1 = s then v else 0,
          (List.range w').map fun r => b && decide (r + 1 = s))] else [])
      else if Y.corner = X.corner then
        [((List.range w').map fun r => if r + 1 = s then v else 0,
          (List.range w').map fun r => b && decide (r + 1 = s))] else []) =
      if X.corner = Y.corner then
        [((List.range w').map fun r => if r + 1 = s then v else 0,
          (List.range w').map fun r => b && decide (r + 1 = s))] else [] := by
    cases p <;> simp [eq_comm]
  rw [hsame]
  split_ifs with hq
  · have hsl : SameOutside (o' + s - 1) 1 X.lower.1 Y.lower.1 := fun u hu => by
      rw [(mem_lower_iff hi X u).1, (mem_lower_iff hi Y u).1, hq, hso u hu]
    rw [outValue_singleton _ _ (hbig hsl) hw'm]
    · exact place_single _ _ hs1 hsw v b
    · intro u
      have h := hJ1 u
      rw [← (spread_single hs1 hsw v b).1, ← (spread_single hs1 hsw v b).2] at h
      exact h
  · rfl

/-- Two inputs of a positive crossing of which one has no weight at it give nothing. -/
theorem crossingTwo_eq_zero (X Y : CrossingState m k i) (a b : PureElement m k S)
    (h : a.weight i = 0 ∧ a.weight (i + 1) = 0 ∨ b.weight i = 0 ∧ b.weight (i + 1) = 0) :
    crossingTwo i X a b Y = 0 := by
  classical
  simp only [crossingTwo]
  rw [if_neg]
  rintro ⟨-, -, -, h1, h2⟩
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact h1 (by rw [e1, e2]; exact compare_eq_iff_eq.2 rfl)
  · rw [e1, e2, Nat.add_zero, Nat.add_zero] at h2
    rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2 rfl
    · exact h1 h2

/-- Two inputs of a crossing of which one has no weight at it give nothing. -/
theorem crossingOf_op_two_eq_zero (p : Bool) (X Y : (crossingOf p m k S i).Gen)
    (a b : PureElement m k S)
    (h : a.weight i = 0 ∧ a.weight (i + 1) = 0 ∨ b.weight i = 0 ∧ b.weight (i + 1) = 0) :
    (crossingOf p m k S i).op X [a, b] Y = 0 := by
  classical
  have key : ∀ (X Y : CrossingState m k i) (a b : PureElement m k S),
      a.weight i = 0 ∧ a.weight (i + 1) = 0 ∨ b.weight i = 0 ∧ b.weight (i + 1) = 0 →
        (positiveCrossing m k S i).op X [a, b] Y = 0 := fun X Y a b h => by
    simp only [positiveCrossing]
    split_ifs
    · exact crossingTwo_eq_zero X Y a b h
    · rfl
  cases p
  · exact (congrArg opposite (key Y X b.opposite a.opposite h.symm)).trans (map_zero _)
  · exact key X Y a b h

/-- An element at another point has no weight at a crossing. -/
theorem weight_of_place_point {l : ℕ} {S' : Finset ℕ} {x y : IdemState m l} {v : ℕ} {b : Bool}
    (ht : 1 ≤ t) (hti : t ≠ i ∧ t ≠ i + 1) {a : PureElement m l S'}
    (h : coeff (place (t - 1) 1 x y [v] [b] : SliceAlgebra m l S') a ≠ 0) :
    a.weight i = 0 ∧ a.weight (i + 1) = 0 := by
  classical
  rw [place, elemOf] at h
  obtain ⟨-, h⟩ := coeff_ofOption_eq_one h
  rw [(PureElement.data_of_ofData h).2.2.1]
  constructor
  · simp [spreadWt, show ¬ (t - 1 < i ∧ i ≤ t - 1 + 1) by omega]
  · simp only [spreadWt, if_neg (show ¬ (t - 1 < i + 1 ∧ i + 1 ≤ t - 1 + 1) by omega),
      Nat.zero_sub]

/-- No pairs without weight at a crossing. -/
theorem extend_crossingOf_pair_eq_zero (p : Bool) (ht : 1 ≤ t) (hti : t ≠ i ∧ t ≠ i + 1)
    (X Y : (crossingOf p m k S i).Gen) (x y : IdemState m k) (v : ℕ) (b : Bool)
    (s : SliceAlgebra m k S) :
    extend (fun a => extend fun a' => (crossingOf p m k S i).op X [a, a'] Y)
        (place (t - 1) 1 x y [v] [b]) s = 0 ∧
      extend (fun a => extend fun a' => (crossingOf p m k S i).op X [a, a'] Y) s
        (place (t - 1) 1 x y [v] [b]) = 0 := by
  classical
  rcases hd : PureElement.ofData (S := S) x y
      (fun u => spreadWt (t - 1) 1 [v] u - if u ∈ spreadGens (t - 1) 1 [b] then 2 else 0)
      (spreadGens (t - 1) 1 [b]) with _ | a
  · simp only [place, elemOf, hd, ofOption, map_zero, LinearMap.zero_apply, true_and]
  · have ha : (place (t - 1) 1 x y [v] [b] : SliceAlgebra m k S) = basisElem a := by
      rw [place, elemOf, hd]
      rfl
    have hw := weight_of_place_point (a := a) ht hti (x := x) (y := y) (v := v) (b := b)
      (by rw [ha]; simp [coeff_eq])
    rw [ha, extend_basisElem]
    constructor
    · exact LinearMap.congr_fun (g := 0) (ext_basisElem fun a' => by
        rw [extend_basisElem]
        exact crossingOf_op_two_eq_zero p X Y a a' (Or.inl hw)) s
    · refine LinearMap.congr_fun (f := (extend fun a' =>
        extend fun a'' => (crossingOf p m k S i).op X [a', a''] Y).flip (basisElem a)) (g := 0)
        (ext_basisElem fun a' => ?_) s
      simp only [LinearMap.flip_apply, extend_basisElem, LinearMap.zero_apply]
      exact crossingOf_op_two_eq_zero p X Y a' a (Or.inr hw)

end BorderedKnot.DDWindow

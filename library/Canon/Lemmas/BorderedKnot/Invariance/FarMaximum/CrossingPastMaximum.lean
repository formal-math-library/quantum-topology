/-
A crossing passes a maximum away from it.
-/
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.CrossingTerms

/-!
# A crossing passes a maximum away from it

The products of a maximum and a crossing of points that it does not separate are the same in
both orders, up to the names of generators, for both kinds of crossing.

## Main results

* `BorderedKnot.positiveCrossing_past_maximum`, `BorderedKnot.negativeCrossing_past_maximum`.
-/

namespace BorderedKnot

open SliceState SliceAlgebra CrossingLocal DAOperations

attribute [local instance] Classical.propDecidable

variable {m k i d : ℕ} {S : Finset ℕ} {up : Bool}

/-- A positive crossing has no term with two inputs when one of them weighs its two points
equally. -/
theorem crossing_op_pair_eq_zero {X Y : CrossingState m k i} {a b : PureElement m k S}
    (h : a.weight i = a.weight (i + 1) ∨ b.weight i = b.weight (i + 1)) :
    (positiveCrossing m k S i).op X [a, b] Y = 0 := by
  simp only [positiveCrossing, crossingTwo]
  split_ifs with h₁ h₂
  · refine absurd h₂ fun ⟨_, _, _, hfirst, hboth⟩ => ?_
    rcases h with h | h
    · exact hfirst (Nat.compare_eq_eq.2 h)
    · have e : compare (a.weight i + b.weight i) (a.weight (i + 1) + b.weight (i + 1)) =
          compare (a.weight i) (a.weight (i + 1)) := by
        rw [h]
        rcases lt_trichotomy (a.weight i) (a.weight (i + 1)) with l | l | l
        · rw [Nat.compare_eq_lt.2 l, Nat.compare_eq_lt.2 (by omega)]
        · rw [Nat.compare_eq_eq.2 l, Nat.compare_eq_eq.2 (by omega)]
        · rw [Nat.compare_eq_gt.2 l, Nat.compare_eq_gt.2 (by omega)]
      rcases hboth with ⟨_, h'⟩ | ⟨h', _⟩
      · exact h' e
      · exact hfirst (e.symm.trans h')
  · rfl
  · rfl

/-- The differential of a maximum weighs both points of a crossing away from it by zero. -/
theorem turned_weight_eq_zero (hdi : d ≠ i + 1) {u v : MaxGen m k d}
    {b : PureElement (m + 2) (k + 1) (maximumPoints d up S)} (h : turned S up u v = some b) :
    b.weight (shiftUp d i) = 0 ∧ b.weight (shiftUp d i + 1) = 0 := by
  have h₁ := shiftUp_ne d i
  have h₂ := shiftUp_ne d (i + 1)
  rw [shiftUp_succ hdi] at h₂
  unfold turned at h
  split_ifs at h
  all_goals
    obtain ⟨-, -, e, -⟩ := PureElement.eq_of_ofData h
    rw [e]
    cases up <;> simp [maxEnds, SlicePure.raise, h₁.1, h₁.2, h₂.1]

/-- A term with one input of weight zero at the crossing passes it unchanged. -/
theorem oneTerms_of_zero {T : Finset ℕ} {X Y : CrossingState m k i} {W : ℕ → ℕ} {J : Finset ℕ}
    (hI : gapI (windowAt i X.upper.1) (windowAt i Y.upper.1) = 0)
    (hJ : gapJ (windowAt i X.upper.1) (windowAt i Y.upper.1) = 0)
    (hWi : W i = 0) (hWj : W (i + 1) = 0) (hi : i ∉ J) (hj : i + 1 ∉ J) :
    oneTerms T X Y W J = if X.corner = Y.corner then
      castAlgebra rfl (termOut T i X Y W J) else 0 := by
  have hone : HasOne X Y W ↔ X.corner = Y.corner := by
    have f := fitsWindow_upper Y
    simp only [HasOne, OneInput, f, true_and, hI, hJ, hWi, hWj, Nat.cast_zero]
    cases X.corner <;> cases Y.corner <;> simp [Initial]
  simp only [oneTerms, hone]
  rw [Finset.sum_eq_zero fun b _ => if_neg fun h => ?_, add_zero]
  · rfl
  · cases b
    · exact hj h.1
    · exact hi h.1

/-- An output of a term of weight zero at the crossing between equal corners. -/
theorem termOut_of_zero {T : Finset ℕ} {X Y : CrossingState m k i} {W : ℕ → ℕ} {J : Finset ℕ}
    (hc : X.corner = Y.corner) (hWi : W i = 0) (hWj : W (i + 1) = 0) (hi : i ∉ J)
    (hj : i + 1 ∉ J) :
    termOut T i X Y W J = ofOption (PureElement.ofData X.lower Y.lower W J) := by
  have hW : outWeight i X Y W = W := by
    funext t
    simp only [outWeight, outI, outJ, hc, hWi, hWj]
    split_ifs with h h' <;> simp_all
  have hJ : J.image (Equiv.swap i (i + 1)) = J := by
    rw [Finset.image_congr (g := id) fun t ht => show Equiv.swap i (i + 1) t = t from
      Equiv.swap_apply_of_ne_of_ne (fun e => hi (e ▸ ht)) (fun e => hj (e ▸ ht)), Finset.image_id]
  rw [termOut, hW, hJ]

namespace CapPast

variable {Y Y' : CrossingState (m + 2) (k + 1) (shiftUp d i)} {u u' : MaxGen m k d}
  {X X' : CrossingState m k i} {z z' : MaxGen m k d}

/-- Corresponding generators below equal generators above. -/
theorem eq_iff (h : CapPast Y u X z) (h' : CapPast Y' u' X' z') :
    u = u' ↔ countFrom u.1.1 d = countFrom u'.1.1 d ∧ X.upper = X'.upper :=
  ⟨fun e => ⟨by rw [e], h.above.symm.trans ((congrArg (fun w : MaxGen m k d =>
    aboveMaximum w.1 w.2) e).trans h'.above)⟩,
    fun e => maxGen_ext (h.above.trans (e.2.trans h'.above.symm)) e.1⟩

/-- The terms without inputs. -/
theorem nil_push (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1)))) :
    castAlgebra hS (if u = u' then
        (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [] Y'
      else 0) = pushTo up z z' ((positiveCrossing m k S i).op X [] X') := by
  have hY : Y.upper = Y'.upper ↔ u = u' := by rw [h.upper, h'.upper]; exact Subtype.coe_inj
  rw [op_nil, op_nil]
  by_cases e : countFrom u.1.1 d = countFrom u'.1.1 d
  swap
  · rw [if_neg fun c => e (by rw [c]), map_zero, h.pushTo_eq_zero hdi h' e]
  simp only [hY, h.corner, h'.corner, h.eq_iff h', e, true_and, apply_ite (castAlgebra hS),
    apply_ite (pushTo up z z'), map_zero]
  by_cases hX : X.upper = X'.upper
  · simp only [hX, and_true, if_true]
    refine if_congr Iff.rfl ?_ rfl
    rw [← h.termOut_push hdi h' e hS]
    simp [show spreadAt d (fun _ => 0) = fun _ => 0 from funext fun t => by simp [spreadAt]]
  · simp [hX]

/-- The differential passes the crossing. -/
theorem turned_push (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1)))) :
    castAlgebra hS (extend (fun b =>
        (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [b] Y')
        (ofOption (turned S up u u'))) =
      if X = X' then ofOption (turned (S.image (Equiv.swap i (i + 1))) up z z') else 0 := by
  by_cases ha : aboveMaximum u.1 u.2 = aboveMaximum u'.1 u'.2
  swap
  · rw [turned, if_neg fun e : u = u' => ha (e ▸ rfl), if_neg ha, if_neg fun e => ha (by
      rw [h.above, h'.above, e])]
    simp [ofOption]
  have hX : X.upper = X'.upper := h.above.symm.trans (ha.trans h'.above)
  have hXc : X = X' ↔ X.corner = X'.corner :=
    ⟨fun e => e ▸ rfl, fun e => CrossingState.eq_of_corner e hX⟩
  obtain ⟨g₁, g₂⟩ := gaps_eq hdi h.maxPair h'.maxPair
  rw [hX] at g₁ g₂
  simp only [gapI, gapJ, sub_self] at g₁ g₂
  obtain ⟨hd, hdm⟩ := u.2.1
  have h₁ := shiftUp_ne d i
  have h₂ := shiftUp_ne d (i + 1)
  rw [shiftUp_succ hdi] at h₂
  have key : ∀ (W : ℕ → ℕ) (J : Finset ℕ), Possible (m + 2) u.1.1 u'.1.1 W →
      J ⊆ maximumPoints d up S ∩ Finset.Icc 1 (m + 2) → W (shiftUp d i) = 0 →
      W (shiftUp d i + 1) = 0 → shiftUp d i ∉ J → shiftUp d i + 1 ∉ J →
      castAlgebra hS (extend (fun b =>
        (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [b] Y')
        (ofOption (PureElement.ofData u.1 u'.1 W J))) =
      if X = X' then ofOption (PureElement.ofData z.1 z'.1 W J) else 0 :=
    fun W J hP hJ hWi hWj hi hj => by
      rw [extend_op_single hP hJ, if_pos ⟨h.upper.symm, h'.upper.symm⟩,
        oneTerms_of_zero g₁ g₂ hWi hWj hi hj, apply_ite (castAlgebra hS), map_zero]
      refine ite_congr (propext (by rw [hXc, h.corner, h'.corner])) (fun hc => ?_) fun _ => rfl
      have hc' : Y.corner = Y'.corner := by rw [h.corner, h'.corner, hc]
      rw [termOut_of_zero hc' hWi hWj hi hj, h.lower, h'.lower]
      exact castAlgebra_ofData hS _ _ _ _
  have hz : X = X' → (z = z' ↔ u = u') := fun e => by
    subst e
    rw [h.eq_iff h']
    refine ⟨fun e => ⟨by rw [← h.count hdi, ← h'.count hdi, e], rfl⟩, fun e => ?_⟩
    exact maxGen_ext (h.below.trans h'.below.symm) (by rw [h.count hdi, h'.count hdi, e.1])
  have hb : X = X' → aboveMaximum z.1 z.2 = aboveMaximum z'.1 z'.2 := fun e => by
    rw [h.below, h'.below, e]
  by_cases hu : u = u'
  · subst hu
    rw [turned, if_pos rfl, key _ _ (possible_loop hd hdm u) ?_ ?_ ?_ ?_ ?_]
    · refine ite_congr rfl (fun e => ?_) fun _ => rfl
      rw [turned, if_pos ((hz e).2 rfl)]
    · refine Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨?_, ?_⟩) <;>
        cases up <;> simp [maxEnds, maximumPoints] <;> omega
    all_goals cases up <;> simp [maxEnds, SlicePure.raise, h₁.1, h₁.2, h₂.1]
  · rw [turned, if_neg hu, if_pos ha,
      key _ _ (possible_switch hu ha) (Finset.empty_subset _) ?_ ?_ (by simp) (by simp)]
    · refine ite_congr rfl (fun e => ?_) fun _ => rfl
      rw [turned, if_neg fun c => hu ((hz e).1 c), if_pos (hb e)]
    all_goals simp [h₁.1, h₁.2, h₂.1]

/-- The terms with one input. -/
theorem single_push (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1))))
    (a : PureElement m k S) :
    castAlgebra hS (extend (fun b =>
        (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [b] Y')
        (ofOption (pushed up u a u'))) =
      pushTo up z z' ((positiveCrossing m k S i).op X [a] X') := by
  by_cases e : countFrom u.1.1 d = countFrom u'.1.1 d
  swap
  · rw [pushed, if_neg fun c => e c.1, h.pushTo_eq_zero hdi h' e]
    simp [ofOption]
  obtain ⟨hd, hdm⟩ := u.2.1
  rw [pushed, op_single]
  simp only [e, true_and, h.above, h'.above]
  by_cases hc : a.left = X.upper ∧ a.right = X'.upper
  · have hP : Possible (m + 2) u.1.1 u'.1.1 (spreadAt d a.weight) := by
      have := (maxPair_aboveMaximum u.1 u.2).possible_spreadAt hd hdm
        (maxPair_aboveMaximum u'.1 u'.2) e (W := a.weight)
      rw [h.above, h'.above, ← hc.1, ← hc.2] at this
      exact this (possible_weight a)
    have hJ : a.gens.image (shiftUp d) ⊆ maximumPoints d up S ∩ Finset.Icc 1 (m + 2) := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hsS, hsm⟩ := Finset.mem_inter.1 (a.gens_subset hs)
      exact Finset.mem_inter.2
        ⟨(shiftUp_mem_maximumPoints_iff s).2 hsS, shiftUp_mem_Icc hsm⟩
    rw [if_pos hc, if_pos hc, extend_op_single hP hJ, if_pos ⟨h.upper.symm, h'.upper.symm⟩,
      h.oneTerms_push hdi h' e hS]
  · rw [if_neg hc, if_neg hc]
    simp [ofOption]

/-- The terms with two inputs. -/
theorem pair_push (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1))))
    (a b : PureElement m k S) :
    castAlgebra hS (∑ v : MaxGen m k d, extend (fun p => extend (fun q =>
        (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [p, q] Y')
        (ofOption (pushed up v b u'))) (ofOption (pushed up u a v))) =
      pushTo up z z' ((positiveCrossing m k S i).op X [a, b] X') := by
  by_cases e : countFrom u.1.1 d = countFrom u'.1.1 d
  swap
  · rw [h.pushTo_eq_zero hdi h' e, Finset.sum_eq_zero fun v _ => ?_, map_zero]
    unfold pushed
    split_ifs with c₁ c₂ <;> simp [ofOption]
    exact absurd (c₂.1.trans c₁.1) e
  obtain ⟨hd, hdm⟩ := u.2.1
  rw [op_pair]
  by_cases hc : a.left = X.upper ∧ b.left = a.right ∧ b.right = X'.upper
  swap
  · rw [if_neg hc, map_zero, Finset.sum_eq_zero fun v _ => ?_, map_zero]
    unfold pushed
    split_ifs with c₁ c₂ <;> simp [ofOption]
    exact absurd ⟨c₂.2.1.trans h.above, c₁.2.1.trans c₂.2.2.symm, c₁.2.2.trans h'.above⟩ hc
  rw [if_pos hc]
  obtain ⟨hl, hmid, hr⟩ := hc
  by_cases hn : countFrom a.right.1 d + 1 ≤ countFrom u.1.1 d ∧
      countFrom u.1.1 d ≤ countFrom a.right.1 (d - 1) + 1
  · obtain ⟨v, hv, hvn⟩ := exists_maxGen a.right hd hdm hn.1 hn.2
    rw [Finset.sum_eq_single v]
    · have hpa : pushed up u a v = PureElement.ofData u.1 v.1 (spreadAt d a.weight)
          (a.gens.image (shiftUp d)) := if_pos ⟨hvn.symm, hl.trans h.above.symm, hv.symm⟩
      have hpb : pushed up v b u' = PureElement.ofData v.1 u'.1 (spreadAt d b.weight)
          (b.gens.image (shiftUp d)) :=
        if_pos ⟨hvn.trans e, hmid.trans hv.symm, hr.trans h'.above.symm⟩
      have hvp : MaxPair d v.1.1 a.right.1 := hv ▸ maxPair_aboveMaximum v.1 v.2
      have hP : Possible (m + 2) u.1.1 v.1.1 (spreadAt d a.weight) := by
        have := (maxPair_aboveMaximum u.1 u.2).possible_spreadAt hd hdm hvp hvn.symm
          (W := a.weight)
        rw [h.above, ← hl] at this
        exact this (possible_weight a)
      have hP' : Possible (m + 2) v.1.1 u'.1.1 (spreadAt d b.weight) := by
        have := hvp.possible_spreadAt hd hdm (maxPair_aboveMaximum u'.1 u'.2) (hvn.trans e)
          (W := b.weight)
        rw [h'.above, ← hr, ← hmid] at this
        exact this (possible_weight b)
      have hJ : ∀ p : PureElement m k S,
          p.gens.image (shiftUp d) ⊆ maximumPoints d up S ∩ Finset.Icc 1 (m + 2) := fun p t ht => by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨hsS, hsm⟩ := Finset.mem_inter.1 (p.gens_subset hs)
        exact Finset.mem_inter.2
          ⟨(shiftUp_mem_maximumPoints_iff s).2 hsS, shiftUp_mem_Icc hsm⟩
      rw [hpa, hpb]
      rcases ofData_cases (S := maximumPoints d up S) hP (hJ a) with ⟨hvan, he⟩ | ⟨p, he, p₁, p₂,
        p₃, p₄⟩
      · rw [he, ofOption, map_zero, ← h.twoTerms_push hdi h' e hS hvp,
          twoTerms_eq_zero (by rw [h.upper]; exact hP) (by rw [h'.upper]; exact hP')
            (Or.inl (by rw [h.upper]; exact hvan)), map_zero]
      · rw [he, ofOption, extend_basisElem, extend_op_second hP' (hJ b) p,
          if_pos ⟨p₁.trans h.upper.symm, p₂.symm, h'.upper.symm⟩, p₂, p₃, p₄,
          h.twoTerms_push hdi h' e hS hvp]
    · intro v' _ hne
      rw [pushed, pushed, if_neg (fun c : countFrom u.1.1 d = _ ∧ _ => hne
        (maxGen_ext (c.2.2.symm.trans hv.symm) (c.1.symm.trans hvn.symm)))]
      simp [ofOption]
    · simp
  · rw [Finset.sum_eq_zero fun v _ => ?_, map_zero]
    · simp only [twoTerms, apply_ite (pushTo up z z'), map_zero]
      split_ifs with c
      · have hP : Possible m X.upper.1 a.right.1 a.weight := hl ▸ possible_weight a
        have hP' : Possible m a.right.1 X'.upper.1 b.weight := hmid ▸ hr ▸ possible_weight b
        have hv := h.vanishes_detour hdi h' e hP hP'
          (hl ▸ not_not.1 fun hne => a.not_vanishes (Or.inl hne))
          (hmid ▸ hr ▸ not_not.1 fun hne => b.not_vanishes (Or.inl hne)) c.1 hn
        rw [termOut, pushTo_ofData, if_pos ⟨by rw [h.count hdi, h'.count hdi, e], h.below.symm,
          h'.below.symm⟩, PureElement.ofData, dif_neg fun ha => ha.2.2.2.2 hv]
        rfl
      · rfl
    · rw [pushed, pushed]
      split_ifs with c₁ c₂ <;> simp [ofOption]
      refine absurd ?_ hn
      have := count_mem_range v
      rwa [← c₂.2.2, ← c₂.1] at this

end CapPast

/-- The gradings of a corner are those of the corner moved by a maximum away from it. -/
theorem corner_gradings (hdi : d ≠ i + 1) (q : Corner) (T : Finset ℕ) :
    q.maslov (maximumPoints d up T) (shiftUp d i) = q.maslov T i ∧
      q.alexander (maximumPoints d up T) (shiftUp d i) = q.alexander T i := by
  have h₁ := shiftUp_mem_maximumPoints_iff (c := d) (up := up) (S := T) i
  have h₂ := shiftUp_mem_maximumPoints_iff (c := d) (up := up) (S := T) (i + 1)
  rw [shiftUp_succ hdi] at h₂
  simp only [Corner.maslov, Corner.alexander, Corner.betweenOutgoing, Corner.positiveSign]
  by_cases hi : i ∈ T <;> by_cases hj : i + 1 ∈ T <;> simp [h₁, h₂, hi, hj]

/-- The terms of the two products agree on corresponding generators. -/
theorem CapPast.terms_push {Y Y' : CrossingState (m + 2) (k + 1) (shiftUp d i)}
    {u u' : MaxGen m k d} {X X' : CrossingState m k i} {z z' : MaxGen m k d}
    (hdi : d ≠ i + 1)
    (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1))))
    (as : List (PureElement m k S)) :
    (if as = [] ∧ X = X' then (maximum m k (S.image (Equiv.swap i (i + 1))) d up).op z [] z'
        else 0) +
      extend (fun b => (maximum m k (S.image (Equiv.swap i (i + 1))) d up).op z [b] z')
        ((positiveCrossing m k S i).op X as X') =
    castAlgebra hS ((if as = [] ∧ @Eq (maximum m k S d up).Gen u u' then
          (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [] Y'
        else 0) +
        extend (fun b =>
            (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [b] Y')
          ((maximum m k S d up).op u as u') +
      Coefficients.splitSum (fun p q => ∑ v : MaxGen m k d, extend (fun b => extend (fun b' =>
          (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [b, b'] Y')
          ((maximum m k S d up).op v q u')) ((maximum m k S d up).op u p v)) as) := by
  rw [extend_maximum_op]
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp only [Coefficients.splitSum, true_and, map_add, maximum_op_nil,
      apply_ite (castAlgebra hS), map_zero]
    rw [← h.nil_push hdi h' hS, ← h.turned_push hdi h' hS, apply_ite (castAlgebra hS), map_zero,
      Finset.sum_eq_zero fun v _ => ?_]
    · simp only [map_zero, add_zero]
      convert add_comm (G := SliceAlgebra (m + 2) (k + 1) _) _ _ using 2
      exact if_congr Iff.rfl rfl rfl
    cases e : turned S up u v with
    | none => simp [ofOption]
    | some w =>
      simp only [ofOption, extend_basisElem]
      refine LinearMap.congr_fun (g := 0) (ext_basisElem fun w' => ?_) _
      simp only [extend_basisElem, LinearMap.zero_apply]
      exact crossing_op_pair_eq_zero (Or.inl (by
        obtain ⟨e₁, e₂⟩ := turned_weight_eq_zero hdi e
        rw [e₁, e₂]))
  · simp only [Coefficients.splitSum, reduceCtorEq, false_and, if_false, zero_add, map_add,
      maximum_op_nil, maximum_op_single]
    rw [← h.single_push hdi h' hS, Finset.sum_eq_zero fun v _ => ?_,
      Finset.sum_eq_zero fun v _ => ?_]
    · simp
    · cases e : turned S up v u' with
      | none =>
        simp only [ofOption, map_zero]
        exact LinearMap.congr_fun (g := 0) (ext_basisElem fun w => by simp) _
      | some w =>
        simp only [ofOption, extend_basisElem]
        refine LinearMap.congr_fun (g := 0) (ext_basisElem fun w' => ?_) _
        simp only [extend_basisElem, LinearMap.zero_apply]
        exact crossing_op_pair_eq_zero (Or.inr (by
          obtain ⟨e₁, e₂⟩ := turned_weight_eq_zero hdi e
          rw [e₁, e₂]))
    · cases e : turned S up u v with
      | none => simp [ofOption]
      | some w =>
        simp only [ofOption, extend_basisElem]
        refine LinearMap.congr_fun (g := 0) (ext_basisElem fun w' => ?_) _
        simp only [extend_basisElem, LinearMap.zero_apply]
        exact crossing_op_pair_eq_zero (Or.inl (by
          obtain ⟨e₁, e₂⟩ := turned_weight_eq_zero hdi e
          rw [e₁, e₂]))
  · simp only [Coefficients.splitSum, reduceCtorEq, false_and, if_false, zero_add, map_add,
      maximum_op_long _ _ [a, b] le_rfl, map_zero, maximum_op_single]
    rw [← h.pair_push hdi h' hS]
    simp
  · have hlong : ∀ p p' : MaxGen m k d, (maximum m k S d up).op p (a :: b :: c :: r) p' = 0 :=
      fun p p' => maximum_op_long p p' _ (by simp)
    have hsum : ∀ (j : ℕ) (v : MaxGen m k d), extend (fun p => extend (fun p' =>
        (positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).op Y [p, p'] Y')
        ((maximum m k S d up).op v ((a :: b :: c :: r).drop j) u'))
        ((maximum m k S d up).op u ((a :: b :: c :: r).take j) v) = 0 := fun j v => by
      by_cases hu : 1 < ((a :: b :: c :: r).take j).length
      · rw [maximum_op_long u v _ hu, map_zero]
      · rw [maximum_op_long v u' ((a :: b :: c :: r).drop j) (by
          simp only [List.length_take, List.length_drop, List.length_cons] at *
          omega)]
        simp
    rw [Coefficients.splitSum_eq_sum,
      op_long X X' (a :: b :: c :: r) (by simp), hlong u u']
    simp [hsum]

/-- The operations of the two products agree on corresponding generators. -/
theorem crossing_box_maximum_op (hdi : d ≠ i + 1)
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1))))
    (p p' : ((positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).box
      (maximum m k S d up)).Gen)
    (q q' : ((maximum m k (S.image (Equiv.swap i (i + 1))) d up).box
      (positiveCrossing m k S i)).Gen)
    (h : CapPast p.1.1 p.1.2 q.1.2 q.1.1) (h' : CapPast p'.1.1 p'.1.2 q'.1.2 q'.1.1)
    (as : List (PureElement m k S)) :
    ((maximum m k (S.image (Equiv.swap i (i + 1))) d up).box (positiveCrossing m k S i)).op q as
        q' =
      castAlgebra hS (((positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).box
        (maximum m k S d up)).op p as p') := by
  obtain ⟨⟨Y, u⟩, hp⟩ := p
  obtain ⟨⟨Y', u'⟩, hp'⟩ := p'
  obtain ⟨⟨z, X⟩, hq⟩ := q
  obtain ⟨⟨z', X'⟩, hq'⟩ := q'
  dsimp only at h h'
  refine (box_op_of_length_one (fun g as g' h => maximum_op_long g g' as h) _ _ as).trans
    (Eq.trans ?_ (congrArg (castAlgebra hS)
      (box_op_of_length_two (crossingOf_length true) _ _ as)).symm)
  exact CapPast.terms_push hdi h h' hS as

/-- A positive crossing passes a maximum away from it. -/
theorem positiveCrossing_past_maximum (hi : 1 ≤ i) (him : i + 1 ≤ m) (hdi : d ≠ i + 1) :
    (((positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).box
        (maximum m k S d up)).retarget (maximumPoints_image_swap hdi S up)).IsRelabelledTo
      ((maximum m k (S.image (Equiv.swap i (i + 1))) d up).box (positiveCrossing m k S i)) := by
  let P := ((positiveCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).box
    (maximum m k S d up)).Gen
  let Q := ((maximum m k (S.image (Equiv.swap i (i + 1))) d up).box
    (positiveCrossing m k S i)).Gen
  have hex : ∀ p : P, ∃ q : Q, CapPast p.1.1 p.1.2 q.1.2 q.1.1 := fun p => by
    obtain ⟨X, z, h⟩ := exists_capPast_above hi him hdi p.1.1 p.1.2 p.2
    exact ⟨⟨(z, X), h.below⟩, h⟩
  choose f hf using hex
  have hbij : Function.Bijective f := by
    refine ⟨fun p p' e => ?_, fun q => ?_⟩
    · have h := hf p
      have h' := hf p'
      rw [← e] at h'
      have eu : p.1.2 = p'.1.2 :=
        maxGen_ext (h.above.trans h'.above.symm) ((h.count hdi).symm.trans (h'.count hdi))
      refine Subtype.ext (Prod.ext (CrossingState.eq_of_corner (h.corner.trans h'.corner.symm) ?_)
        eu)
      rw [h.upper, h'.upper, eu]
    · obtain ⟨Y, u, h⟩ := exists_capPast_below hi him hdi q.1.2 q.1.1 q.2
      refine ⟨⟨(Y, u), h.upper⟩, ?_⟩
      have h' := hf ⟨(Y, u), h.upper⟩
      refine Subtype.ext (Prod.ext (maxGen_ext ?_ ((h'.count hdi).trans (h.count hdi).symm))
        (CrossingState.eq_of_corner (h'.corner.symm.trans h.corner) (h'.above.symm.trans h.above)))
      refine h'.below.trans ((congrArg CrossingState.lower ?_).trans h.below.symm)
      exact CrossingState.eq_of_corner (h'.corner.symm.trans h.corner) (h'.above.symm.trans h.above)
  refine isRelabelledTo_retarget _ (Equiv.ofBijective f hbij) (fun p => (hf p).lower.symm)
    (fun p => (hf p).above.symm) (fun p => ?_) (fun p => ?_)
    fun p as p' => crossing_box_maximum_op hdi _ p p' (f p) (f p') (hf p) (hf p') as
  · show (0 : ℤ) + (f p).1.2.corner.maslov _ i = p.1.1.corner.maslov _ _ + 0
    rw [zero_add, add_zero, (hf p).corner, maximumPoints_image_swap hdi,
      (corner_gradings hdi _ _).1]
  · show (0 : ℚ) + (f p).1.2.corner.alexander _ i = p.1.1.corner.alexander _ _ + 0
    rw [zero_add, add_zero, (hf p).corner, maximumPoints_image_swap hdi,
      (corner_gradings hdi _ _).2]

/-- A negative crossing passes a maximum away from it. -/
theorem negativeCrossing_past_maximum (hi : 1 ≤ i) (him : i + 1 ≤ m) (hdi : d ≠ i + 1) :
    (((negativeCrossing (m + 2) (k + 1) (maximumPoints d up S) (shiftUp d i)).box
        (maximum m k S d up)).retarget (maximumPoints_image_swap hdi S up)).IsRelabelledTo
      ((maximum m k (S.image (Equiv.swap i (i + 1))) d up).box (negativeCrossing m k S i)) := by
  rw [negativeCrossing_eq_turnedRound, negativeCrossing_eq_turnedRound]
  refine IsRelabelledTo.trans_retarget ?_ (positiveCrossing_past_maximum hi him hdi).turnedRound ?_
  · exact (maximum_turnedRound.symm.box_inner_short fun g as g' h =>
      (congrArg opposite (op_long g' g _ (by simp; omega))).trans
        (map_zero _)).trans (box_turnedRound (crossingOf_length true))
  · exact (box_turnedRound fun g as g' h => maximum_op_long g g' as (by omega)).symm.trans
      (maximum_turnedRound.box_outer _)

end BorderedKnot

/-
The operations with one input of the zigzag of a leftmost minimum.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstSteps

/-!
# One input to the zigzag of a leftmost minimum

An input with at most half a turn at the first point and no exterior generator there is returned.
So is one with a full turn there when the interval `0` is free, or when the first point is
downward, and so is one with the exterior generator there when the interval `0` is free.  In each
case one sequence of steps of the maximum contributes.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.zigzagFirst_single`: the operations in these cases.
-/

namespace BorderedKnot

open SliceState SliceAlgebra MinimumQuotient DAOperations MinimumVertex ZigzagKind

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} {u : Bool}

/-- States below with equal counts at the two new points are close when those above are. -/
theorem maxGen_close (y z : MaxGen m k 2)
    (h : Close (aboveMaximum y.1 y.2).1 (aboveMaximum z.1 z.2).1)
    (e : countFrom y.1.1 2 = countFrom z.1.1 2 ∨ aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2) :
    Close y.1.1 z.1.1 := by
  have hy := maxPair_aboveMaximum y.1 y.2
  have hz := maxPair_aboveMaximum z.1 z.2
  have := count_mem_range y
  have := count_mem_range z
  have := hy.countFrom_succ
  have := hy.countFrom_c
  have := hz.countFrom_succ
  have := hz.countFrom_c
  intro a
  have h0 := h 0
  have h1 := h 1
  have hy1 := hy.countFrom_low (show 1 < 2 by omega)
  have hz1 := hz.countFrom_low (show 1 < 2 by omega)
  have hy4 := hy.countFrom_high (le_refl 2)
  have hz4 := hz.countFrom_high (le_refl 2)
  have hy0 := hy.countFrom_low (show 0 < 2 by omega)
  have hz0 := hz.countFrom_low (show 0 < 2 by omega)
  have := countFrom_eq_succ_add_ind (aboveMaximum y.1 y.2).1 1
  have := countFrom_eq_succ_add_ind (aboveMaximum z.1 z.2).1 1
  have hb : ∀ (s : Finset ℕ) (a : ℕ), 0 ≤ ind s a ∧ ind s a ≤ 1 := fun s a => by
    unfold ind; split <;> norm_num
  have := hb (aboveMaximum y.1 y.2).1 1
  have := hb (aboveMaximum z.1 z.2).1 1
  have heq : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2 →
      countFrom (aboveMaximum y.1 y.2).1 2 = countFrom (aboveMaximum z.1 z.2).1 2 ∧
        countFrom (aboveMaximum y.1 y.2).1 1 = countFrom (aboveMaximum z.1 z.2).1 1 :=
    fun hh => by rw [hh]; exact ⟨rfl, rfl⟩
  rcases lt_or_ge a 4 with ha | ha
  · interval_cases a <;> simp only [Nat.reduceAdd, Nat.reduceSub] at * <;>
      rcases e with e | e <;> first | omega | (have := heq e; omega)
  · obtain ⟨s, rfl⟩ : ∃ s, a = s + 2 := ⟨a - 2, by omega⟩
    have h2 := h s
    rw [show s + 2 + 1 = s + 1 + 2 by omega, hy.countFrom_high (show 2 ≤ s + 1 by omega),
      hz.countFrom_high (show 2 ≤ s + 1 by omega), hy.countFrom_high (show 2 ≤ s by omega),
      hz.countFrom_high (show 2 ≤ s by omega)]
    exact h2

/-- An element that is pure or zero is not zero when it is allowed. -/
theorem exists_coeff_ofOption {n l : ℕ} {T : Finset ℕ} {o : Option (PureElement n l T)}
    (h : o ≠ none) : ∃ b, coeff (ofOption o) b ≠ 0 := by
  obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 h
  refine ⟨b, ?_⟩
  rw [ofOption, coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_same]
  exact one_ne_zero

/-- Pushing an input between two states below. -/
theorem exists_push (y z : MaxGen m k 2) (a : PureElement m k S)
    (hl : a.left = aboveMaximum y.1 y.2) (hr : a.right = aboveMaximum z.1 z.2)
    (e : countFrom y.1.1 2 = countFrom z.1.1 2)
    (hlow : a.weight 1 < 2 ∨ 0 ∈ a.left.1 ∩ a.right.1 ∨ 1 ∈ y.1.1 ∩ z.1.1)
    (hhigh : 1 ∈ a.left.1 ∩ a.right.1 → 3 ∈ y.1.1 ∩ z.1.1 ∨
      countFrom a.left.1 2 ≠ countFrom a.right.1 2 ∨
        (0 ∉ a.left.1 ∩ a.right.1 ∧ 2 ≤ a.weight 1)) :
    ∃ b, coeff ((maximum m k S 2 u).op y [a] z) b ≠ 0 := by
  rw [maximum_op_single]
  refine exists_coeff_ofOption fun hn => ?_
  have hy := maxPair_aboveMaximum y.1 y.2
  have hz := maxPair_aboveMaximum z.1 z.2
  have hmap := map_pushed (up := u) y a z
  rw [hn, if_pos ⟨e, hl, hr⟩, SlicePure.spreadMax, SlicePure.keep] at hmap
  split_ifs at hmap with hv
  swap
  · exact absurd hmap (Option.some_ne_none _).symm
  rw [← hl] at hy
  rw [← hr] at hz
  rcases hv with hv | ⟨i, j, hij, hjm, hi, hj, hW⟩
  · refine hv (maxGen_close y z ?_ (Or.inl e))
    rw [← hl, ← hr]
    exact Classical.not_not.1 fun h => a.not_vanishes (Or.inl h)
  have hj2 : j ≤ 1 ∨ 3 ≤ i := by
    by_contra hh
    have := (hW (max (i + 1) 2) (by omega) (by omega)).2
    simp only [PureElement.toPure, spreadAt] at this
    split_ifs at this <;> omega
  rcases hj2 with hj1 | hi3
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    obtain ⟨-, hw⟩ := hW 1 (by omega) le_rfl
    simp only [PureElement.toPure, spreadAt, show (1 : ℕ) < 2 by omega, if_true] at hw
    rcases hlow with h | h | h
    · omega
    · simp only [Finset.mem_inter] at h hi
      exact hi ⟨(hy.low 0 (by omega)).1 h.1, (hz.low 0 (by omega)).1 h.2⟩
    · exact hj h
  obtain ⟨i, rfl⟩ : ∃ s, i = s + 2 := ⟨i - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ s, j = s + 2 := ⟨j - 2, by omega⟩
  have hW' : ∀ t, i < t → t ≤ j →
      countFrom a.left.1 t = countFrom a.right.1 t ∧ 2 ≤ a.weight t := fun t h1 h2 => by
    have hh := hW (t + 2) (by omega) (by omega)
    simp only [PureElement.toPure, spreadAt, show ¬ t + 2 < 2 by omega,
      show ¬ t + 2 ≤ 2 + 1 by omega, if_false, Nat.add_sub_cancel] at hh
    rw [hy.countFrom_high (show 2 ≤ t by omega), hz.countFrom_high (show 2 ≤ t by omega)] at hh
    exact hh
  have hj' : j ∉ a.left.1 ∩ a.right.1 := by
    simp only [Finset.mem_inter, hy.high j (by omega), hz.high j (by omega)]
    simpa [PureElement.toPure] using hj
  by_cases hi' : i ∈ a.left.1 ∩ a.right.1
  swap
  · exact a.not_vanishes (Or.inr ⟨i, j, by omega, by omega, hi', hj', hW'⟩)
  have hi1 : i = 1 := by
    by_contra hne
    refine hi ?_
    simp only [Finset.mem_inter] at hi' ⊢
    exact ⟨(hy.high i (by omega)).1 hi'.1, (hz.high i (by omega)).1 hi'.2⟩
  subst hi1
  obtain ⟨hc2, -⟩ := hW' 2 (by omega) (by omega)
  rcases hhigh hi' with h | h | ⟨h0, h1⟩
  · exact hi h
  · exact h hc2
  refine a.not_vanishes (Or.inr ⟨0, j, by omega, by omega, h0, hj', fun t ht1 ht2 => ?_⟩)
  rcases Nat.eq_or_lt_of_le ht1 with rfl | ht
  · refine ⟨?_, h1⟩
    have e1 := countFrom_eq_succ_add_ind a.left.1 1
    have e2 := countFrom_eq_succ_add_ind a.right.1 1
    rw [show ind a.left.1 1 = 1 from if_pos (Finset.mem_inter.1 hi').1] at e1
    rw [show ind a.right.1 1 = 1 from if_pos (Finset.mem_inter.1 hi').2] at e2
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd] at e1 e2 ⊢
    omega
  · exact hW' t ht ht2

/-- The loop at a state below. -/
theorem exists_loop (y : MaxGen m k 2) :
    ∃ b, coeff ((maximum m k S 2 u).op y [] y) b ≠ 0 := by
  rw [maximum_op_nil]
  refine exists_coeff_ofOption fun hn => ?_
  have hmap := map_turned (S := S) (up := u) y y
  rw [hn, if_pos rfl, SlicePure.maxLoop, SlicePure.keep] at hmap
  split_ifs at hmap with hv
  swap
  · exact absurd hmap (Option.some_ne_none _).symm
  rcases hv with hv | ⟨i, j, hij, hjm, hi, hj, hW⟩
  · exact hv (Close.refl _)
  have h2 : 2 ∈ y.1.1 := y.2.2.1
  have e : ∀ t, i < t → t ≤ j → t = (maxEnds 2 u).2 := fun t h1 h2 => by
    have := (hW t h1 h2).2
    simp only [SlicePure.raise] at this
    split_ifs at this with h
    · exact h
    · omega
  have e1 := e (i + 1) (by omega) (by omega)
  have e2 := e j hij le_rfl
  simp only [Finset.inter_self] at hi hj
  cases u <;> simp [maxEnds] at e1 e2
  · exact hj (e2 ▸ h2)
  · exact hi (e1 ▸ h2)

/-- The switch between two states below over one. -/
theorem exists_switch (y z : MaxGen m k 2) (hne : y ≠ z)
    (he : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2) :
    ∃ b, coeff ((maximum m k S 2 u).op y [] z) b ≠ 0 := by
  rw [maximum_op_nil]
  refine exists_coeff_ofOption fun hn => ?_
  have hmap := map_turned (S := S) (up := u) y z
  rw [hn, if_neg hne, if_pos he, SlicePure.maxSwitch, SlicePure.keep] at hmap
  split_ifs at hmap with hv
  swap
  · exact absurd hmap (Option.some_ne_none _).symm
  rcases hv with hv | ⟨i, j, hij, -, -, -, hW⟩
  · exact hv (maxGen_close y z (he ▸ Close.refl _) (Or.inr he))
  · have := (hW j hij le_rfl).2
    simp only at this
    split_ifs at this <;> omega

/-- One more step in front of steps. -/
theorem pathCoeff_cons_ne_zero {y z w : MaxGen m k 2} {as : List (PureElement m k S)}
    {b : PureElement (m + 2) (k + 1) (maximumPoints 2 u S)}
    {r : List (maximum m k S 2 u).Step} (hb : coeff ((maximum m k S 2 u).op y as z) b ≠ 0)
    (hr : (maximum m k S 2 u).pathCoeff z r w ≠ 0) :
    (maximum m k S 2 u).pathCoeff y ((as, b, z) :: r) w ≠ 0 :=
  mul_ne_zero hb hr

/-- No steps lead from a generator to itself. -/
theorem pathCoeff_nil_ne_zero (z : MaxGen m k 2) :
    (maximum m k S 2 u).pathCoeff z [] z ≠ 0 := by
  simp [DAOperations.pathCoeff]
  rfl

/-- The vertex at which the minimum starts reading the steps from a generator. -/
theorem ofState_zigzagFirst (p : (zigzagFirst m k S u).Gen) :
    ofState u p.1.1.1.1 =
      if decide (0 ∈ ((zigzagFirst m k S u).right p).1) = u then boundaryLC else boundaryR := by
  obtain ⟨he, -, -⟩ := zigzagFirst_gen_mem p
  have h := (maxPair_aboveMaximum p.1.2.1 p.1.2.2).low 0 (by omega)
  rw [← he, ofState]
  refine if_congr ?_ rfl rfl
  exact Eq.congr (decide_eq_decide.2 h.symm) rfl

/-- Kinds that spell a path, read by the steps. -/
theorem isPath_of_reads (hu : u = true ↔ 1 ∉ S) (a : PureElement m k S) :
    ∀ (l : List (maximum m k S 2 u).Step) (y z : MaxGen m k 2) (v : MinimumVertex) (done : Bool),
      (maximum m k S 2 u).pathCoeff y l z ≠ 0 → (∀ s ∈ l, s.1 = [] ∨ s.1 = [a]) →
        Reads u (a.weight 1) (decide (1 ∈ a.gens)) v done (l.map ofStep) →
          ∃ v', IsPath u v ((maximum m k S 2 u).outputsOf l) v'
  | [], _, _, _, _, _, _, h => h.elim
  | (as, b, w) :: r, y, z, v, done, hp, hin, h => by
    simp only [pathCoeff] at hp
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hp
    have he := edgeOf_step hu hb (hin _ (List.mem_cons_self ..)) v
    rcases r with _ | ⟨s, r⟩
    · obtain ⟨⟨v', hv, hvb⟩, -⟩ := h
      exact ⟨v', he.trans hv, hvb⟩
    · obtain ⟨x, hx, hxb, -, hrest⟩ := h
      obtain ⟨v', hv'⟩ := isPath_of_reads hu a (s :: r) w z x _ hr
        (fun t ht => hin t (List.mem_cons_of_mem _ ht)) hrest
      exact ⟨v', x, he.trans hx, hxb, hv'⟩

/-- The lists of kinds that read one input along at most the given number of edges, if none is
longer. -/
def paths (u : Bool) (w : ℕ) (c : Bool) :
    ℕ → MinimumVertex → Bool → Option (List (List ZigzagKind))
  | 0, _, _ => none
  | n + 1, v, done =>
    let branch := fun κ : ZigzagKind =>
      if κ = .input ∧ done = true then some [] else
        match next u w c κ v with
        | none => some []
        | some v' =>
          if v' = boundaryR ∨ v' = boundaryLC then
            some (if done = true ∨ κ = .input then [[κ]] else [])
          else (paths u w c n v' (done || decide (κ = .input))).map (List.map (κ :: ·))
    (branch .loop).bind fun l₁ =>
      (branch .switch).bind fun l₂ => (branch .input).map fun l₃ => l₁ ++ l₂ ++ l₃

/-- The lists of kinds found are all there are. -/
theorem mem_paths {w : ℕ} {c : Bool} : ∀ (n : ℕ) (v : MinimumVertex) (done : Bool)
    (L : List (List ZigzagKind)) (κs : List ZigzagKind), paths u w c n v done = some L →
      Reads u w c v done κs → κs ∈ L
  | 0, _, _, _, _, h, _ => by cases h
  | _ + 1, _, _, _, [], _, h => h.elim
  | n + 1, v, done, L, κ :: r, hL, h => by
    simp only [paths, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
    obtain ⟨l₁, h1, l₂, h2, l₃, h3, rfl⟩ := hL
    obtain ⟨l, hl, hmem⟩ : ∃ l,
        (if κ = .input ∧ done = true then some [] else
          match next u w c κ v with
          | none => some []
          | some v' =>
            if v' = boundaryR ∨ v' = boundaryLC then
              some (if done = true ∨ κ = .input then [[κ]] else [])
            else (paths u w c n v' (done || decide (κ = .input))).map (List.map (κ :: ·))) =
          some l ∧ ∀ x ∈ l, x ∈ l₁ ++ l₂ ++ l₃ := by
      cases κ
      exacts [⟨l₁, by simpa using h1, by simp +contextual⟩,
        ⟨l₂, by simpa using h2, by simp +contextual⟩,
        ⟨l₃, by simpa using h3, by simp +contextual⟩]
    refine hmem _ ?_
    have hb : ∀ v' : MinimumVertex, v'.IsBoundary ↔ v' = boundaryR ∨ v' = boundaryLC :=
      fun v' => by cases v' <;> simp [MinimumVertex.IsBoundary]
    rcases r with _ | ⟨κ', r⟩
    · obtain ⟨⟨v', hv', hvb⟩, hd⟩ := h
      rw [if_neg fun hh => by simp [hd.2 hh.1] at hh, hv'] at hl
      simp only [(hb v').1 hvb, if_true, Option.some.injEq] at hl
      subst hl
      cases done <;> simp at hd ⊢
      exact hd
    · obtain ⟨v', hv', hvb, hd, hrest⟩ := h
      rw [if_neg fun hh => by simp [hd hh.1] at hh, hv'] at hl
      simp only [mt (hb v').2 hvb, if_false, Option.map_eq_some_iff] at hl
      obtain ⟨L', hL', rfl⟩ := hl
      exact List.mem_map_of_mem (mem_paths n v' _ L' _ hL' hrest)

/-- No path reads an input without weight or exterior generator at the first point. -/
theorem reads_zero {v : MinimumVertex} (hv : v.IsBoundary) {κs : List ZigzagKind}
    (h : Reads u 0 false v false κs) : False := by
  have e : paths u 0 false 4 v false = some [] := by
    cases v <;> first | exact hv.elim | (cases u <;> decide)
  simpa using mem_paths 4 v false _ κs e h

/-- The path that reads half a turn: the input first exactly when the interval `0` is occupied. -/
theorem reads_half {c : Bool} {κs : List ZigzagKind}
    (h : Reads u 1 false (if c = u then boundaryLC else boundaryR) false κs) :
    κs = if c then [ZigzagKind.input, .switch] else [.switch, .input] := by
  have e : paths u 1 false 4 (if c = u then boundaryLC else boundaryR) false =
      some [if c then [ZigzagKind.input, .switch] else [.switch, .input]] := by
    cases u <;> cases c <;> decide
  simpa using mem_paths 4 _ false _ κs e h

/-- The paths that read a full turn. -/
theorem reads_full {c : Bool} {κs : List ZigzagKind} (hc : c = false ∨ u = true)
    (h : Reads u 2 false (if c = u then boundaryLC else boundaryR) false κs) :
    κs = if c then [ZigzagKind.input, .loop] else [.switch, .input, .switch] := by
  have e : paths u 2 false 5 (if c = u then boundaryLC else boundaryR) false =
      some [if c then [ZigzagKind.input, .loop] else [.switch, .input, .switch]] := by
    cases u <;> cases c <;> simp at hc <;> decide
  simpa using mem_paths 5 _ false _ κs e h

/-- The path that reads an exterior generator at the first point. -/
theorem reads_generator {κs : List ZigzagKind}
    (h : Reads false 0 true boundaryLC false κs) : κs = [ZigzagKind.loop, .input] := by
  simpa using mem_paths 4 _ false [[ZigzagKind.loop, .input]] κs (by decide) h

/-- An operation with one input is that input when exactly one sequence of kinds is read, some
steps have these kinds and their weights give back those of the input. -/
theorem zigzagFirst_single_of_steps (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m)
    (hu : u = true ↔ 1 ∉ S) (p q : (zigzagFirst m k S u).Gen) (a : PureElement m k S)
    (l₀ : List (maximum m k S 2 u).Step)
    (hp : (maximum m k S 2 u).pathCoeff p.1.2 l₀ q.1.2 ≠ 0)
    (hf : (l₀.map fun s => s.1).flatten = [a])
    (hspell : Spells u (ofState u p.1.1.1.1) ((maximum m k S 2 u).outputsOf l₀))
    (hpair : ((maximum m k S 2 u).outputsOf l₀).Pairwise
      fun (x y : PureElement (m + 2) (k + 1) (maximumPoints 2 u S)) =>
        ∀ j ∈ x.gens, 2 < j → j ∉ y.gens)
    (hw : ∀ t, 1 ≤ t →
      (((maximum m k S 2 u).outputsOf l₀).map fun b => b.weight (t + 2)).sum = a.weight t)
    (huniq : ∀ κs, Reads u (a.weight 1) (decide (1 ∈ a.gens)) (ofState u p.1.1.1.1) false κs ∨
      (κs = [ZigzagKind.input] ∧ a.weight 1 = 0 ∧ 1 ∉ a.gens) → κs = l₀.map ofStep) :
    (zigzagFirst m k S u).op p [a] q = basisElem a := by
  set M := firstMinimum (m + 2) (k + 1) S (maximumPoints 2 u S) with hM
  have hset := settled_zigzagFirst (k := k) hS hm hu
  have hsingle : (zigzagFirst m k S u).op p [a] q =
      boxTerm M (maximum m k S 2 u) p.1 [a] q.1 l₀ := by
    refine box_op_eq_boxTerm M l₀ fun l hl => ?_
    by_contra hne
    rw [boxTerm] at hne
    split_ifs at hne with hfl
    · obtain ⟨hp', hx⟩ := smul_ne_zero_iff.1 hne
      obtain ⟨c, hc⟩ := exists_coeff_ne_zero hx
      refine hl (steps_eq l l₀ _ _ _ hp' hp (huniq _ ?_) (hfl.trans hf.symm))
      obtain ⟨b, r, hbr⟩ : ∃ b r, (maximum m k S 2 u).outputsOf l = b :: r := by
        rcases h : (maximum m k S 2 u).outputsOf l with _ | ⟨b, r⟩
        · refine absurd ?_ hx
          show M.op p.1.1 ((maximum m k S 2 u).outputsOf l) q.1.1 = 0
          rw [h]
          exact firstMinimum_op_nil _ _
        · exact ⟨b, r, rfl⟩
      refine reads_of_spells hu a l _ _ _ hp' hfl ?_
      change coeff (M.op p.1.1 ((maximum m k S 2 u).outputsOf l) q.1.1) c ≠ 0 at hc
      rw [hbr, show M.op p.1.1 (b :: r) q.1.1 = _ from firstMinimum_op_cons _ _ b r] at hc
      rw [decide_two_mem] at hc
      split_ifs at hc with hh
      · exact hbr ▸ hh.2.2
      · exact absurd rfl hc
    · exact absurd rfl hne
  have hbox : boxTerm M (maximum m k S 2 u) p.1 [a] q.1 l₀ =
      M.op p.1.1 ((maximum m k S 2 u).outputsOf l₀) q.1.1 := by
    rw [boxTerm, if_pos hf, show (maximum m k S 2 u).pathCoeff p.1.2 l₀ q.1.2 = 1 from
      (show ∀ c : ZMod 2, c ≠ 0 → c = 1 by decide) _ hp, one_smul]
    rfl
  have hcomp : Composable p.1.1.1 ((maximum m k S 2 u).outputsOf l₀) q.1.1.1 := by
    have h := path_induction (fun x _ l y => Composable ((maximum m k S 2 u).left x) l
      ((maximum m k S 2 u).left y)) (fun _ => rfl) (fun x as c z v l y hb hv => by
        obtain ⟨e1, e2⟩ := (maximum_isDABimodule (up := u) hS (show 1 ≤ 2 by omega)
          (show 2 ≤ m + 1 by omega)).outgoing x as z c hb
        exact ⟨e1, e2 ▸ hv⟩) l₀ _ _ hp
    rw [show p.1.1.1 = (maximum m k S 2 u).left p.1.2 from p.2,
      show q.1.1.1 = (maximum m k S 2 u).left q.1.2 from q.2]
    exact h
  obtain ⟨b, r, hbr⟩ : ∃ b r, (maximum m k S 2 u).outputsOf l₀ = b :: r := by
    rcases h : (maximum m k S 2 u).outputsOf l₀ with _ | ⟨b, r⟩
    · rw [h] at hspell
      obtain ⟨w, ⟨⟨c, hc, -⟩, -⟩ | hpath⟩ := hspell
      · cases hc
      · exact hpath.elim
    · exact ⟨b, r, rfl⟩
  rw [hbr] at hcomp hspell hpair hbox hw
  obtain ⟨hlast, hy⟩ := (composable_iff r b _ _).1 hcomp
  have hval : M.op p.1.1 (b :: r) q.1.1 = ofOption (PureElement.ofData
      (belowMinimum p.1.1.1 p.1.1.2) (belowMinimum q.1.1.1 q.1.1.2)
      (outWeight (b :: r)) (outGens (b :: r))) := by
    refine (firstMinimum_op_cons _ _ b r).trans (if_pos ⟨⟨hlast, hpair, by simp⟩, hy, ?_⟩)
    rwa [decide_two_mem]
  have hc := (zigzagFirst_isDABimodule (k := k) hS hm hu).incoming p [a] q
  obtain ⟨o1, o2, o3, o4⟩ := out_data (S₂ := S) hcomp
    (minimumPoints_maximumPoints_two hS hu).symm
  have hl : a.left = (zigzagFirst m k S u).left p ∧ a.right = (zigzagFirst m k S u).left q := by
    rw [zigzagFirst_left_eq_right, zigzagFirst_left_eq_right]
    have h := path_induction (fun x as _ y => Composable ((maximum m k S 2 u).right x) as
      ((maximum m k S 2 u).right y)) (fun _ => rfl) (fun x as c z v _ y hb hv =>
        composable_append ((maximum_isDABimodule (up := u) hS (show 1 ≤ 2 by omega) (show 2 ≤ m + 1 by omega)).incoming x as z
          fun h0 => hb (by rw [h0]; rfl)) hv) l₀ _ _ hp
    rw [hf] at h
    exact ⟨h.1, h.2⟩
  have hW : outWeight (b :: r) = a.weight := funext fun t => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [outWeight, a.support 0 (Or.inl rfl)]
    · rw [outWeight, if_neg (by omega), hw t ht]
  have hsome : PureElement.ofData (S := S) (belowMinimum p.1.1.1 p.1.1.2)
      (belowMinimum q.1.1.1 q.1.1.2) (outWeight (b :: r)) (outGens (b :: r)) ≠ none := by
    rw [PureElement.ofData, dif_pos]
    · exact Option.some_ne_none _
    refine ⟨o1, o2, o3, o4, ?_⟩
    rw [hW]
    have hnv := a.not_vanishes
    rw [hl.1, hl.2] at hnv
    exact hnv
  obtain ⟨c, hcs⟩ := Option.ne_none_iff_exists'.1 hsome
  rw [hcs] at hval
  have htot : (zigzagFirst m k S u).op p [a] q = basisElem c :=
    hsingle.trans (hbox.trans hval)
  rw [htot, zigzagFirst_single_eq hS hm hu (p := p) (q := q) (a := a) (b := c)]
  rw [htot, coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_same]
  exact one_ne_zero

/-- An operation with one input returns it in the cases listed. -/
theorem zigzagFirst_single (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S)
    (p q : (zigzagFirst m k S u).Gen) (a : PureElement m k S)
    (hl : a.left = (zigzagFirst m k S u).left p) (hr : a.right = (zigzagFirst m k S u).left q)
    (h : (a.weight 1 ≤ 1 ∧ 1 ∉ a.gens) ∨
      (a.weight 1 = 2 ∧ 1 ∉ a.gens ∧ (0 ∉ a.left.1 ∨ u = true)) ∨
        (a.weight 1 = 0 ∧ 1 ∈ a.gens ∧ 0 ∉ a.left.1)) :
    (zigzagFirst m k S u).op p [a] q = basisElem a := by
  rw [zigzagFirst_left_eq_right] at hl hr
  obtain ⟨-, hy2, hy1⟩ := zigzagFirst_gen_mem p
  obtain ⟨-, hz2, hz1⟩ := zigzagFirst_gen_mem q
  have hY := maxPair_aboveMaximum p.1.2.1 p.1.2.2
  have hZ := maxPair_aboveMaximum q.1.2.1 q.1.2.2
  change a.left = aboveMaximum p.1.2.1 p.1.2.2 at hl
  change a.right = aboveMaximum q.1.2.1 q.1.2.2 at hr
  rw [← hl] at hY
  rw [← hr] at hZ
  have cy : countFrom p.1.2.1.1 2 = countFrom a.left.1 1 + 1 := by
    rw [hl]; exact zigzagFirst_count p
  have cz : countFrom q.1.2.1.1 2 = countFrom a.right.1 1 + 1 := by
    rw [hr]; exact zigzagFirst_count q
  have h3y : 1 ∈ a.left.1 → 3 ∈ p.1.2.1.1 := fun h => (hY.mid.1 h).resolve_left hy1
  have h3z : 1 ∈ a.right.1 → 3 ∈ q.1.2.1.1 := fun h => (hZ.mid.1 h).resolve_left hz1
  have hv : ofState u p.1.1.1.1 =
      if decide (0 ∈ a.left.1) = u then boundaryLC else boundaryR := by
    rw [hl]; exact ofState_zigzagFirst p
  have k0 : ∀ x : IdemState m k, countFrom x.1 1 = k - ind x.1 0 := fun x => by
    have := countFrom_eq_succ_add_ind x.1 0
    simp only [countFrom_zero, x.card, zero_add] at this
    omega
  have hb0 : ∀ (x : IdemState m k) (t : ℕ), 0 ≤ ind x.1 t ∧ ind x.1 t ≤ 1 := fun x t => by
    unfold ind; split <;> norm_num
  have g := abs_le.1 (a.min_le 1)
  have par := a.parity 1
  rw [Int.even_iff] at par
  rw [k0, k0] at g par
  have hclose : Close a.left.1 a.right.1 :=
    Classical.not_not.1 fun h => a.not_vanishes (Or.inl h)
  have eL := countFrom_eq_succ_add_ind a.left.1 1
  have eR := countFrom_eq_succ_add_ind a.right.1 1
  have kL := k0 a.left
  have kR := k0 a.right
  have := hb0 a.left 0
  have := hb0 a.right 0
  have := hb0 a.left 1
  have := hb0 a.right 1
  have hc1 := hclose 1
  simp only [Nat.reduceAdd] at hc1 eL eR
  rw [k0] at eL eR
  rw [k0, k0] at hc1
  -- the other state below over a state with the interval `1`
  have hB : ∀ x : IdemState m k, ind x.1 1 = 1 → ∃ y : MaxGen m k 2,
      aboveMaximum y.1 y.2 = x ∧ countFrom y.1.1 2 = countFrom x.1 2 + 1 ∧ 1 ∈ y.1.1 ∧
        3 ∉ y.1.1 := fun x hx => by
    have e := countFrom_eq_succ_add_ind x.1 1
    obtain ⟨y, hy, hn⟩ := exists_maxGen x (c := 2) (by omega) (by omega)
      (n := countFrom x.1 2 + 1) le_rfl (by
        simp only [Nat.reduceAdd, show (2 : ℕ) - 1 = 1 from rfl] at e ⊢; omega)
    have hY' := maxPair_aboveMaximum y.1 y.2
    rw [hy] at hY'
    have h3 : 3 ∉ y.1.1 := fun h => by
      have e' := hY'.countFrom_c
      rw [hn, show ind y.1.1 (2 + 1) = 1 from if_pos h] at e'
      omega
    have h1x : 1 ∈ x.1 := by
      by_contra h
      simp [ind, h] at hx
    exact ⟨y, hy, hn, (hY'.mid.1 h1x).resolve_right h3, h3⟩
  have i1 : ∀ (x : IdemState m k) (t : ℕ), t ∈ x.1 → ind x.1 t = 1 := fun x t h => if_pos h
  have i0 : ∀ (x : IdemState m k) (t : ℕ), t ∉ x.1 → ind x.1 t = 0 := fun x t h => if_neg h
  have m1 : ∀ (x : IdemState m k) (t : ℕ), ind x.1 t = 1 → t ∈ x.1 := fun x t h => by
    by_contra h'; rw [i0 x t h'] at h; omega
  rcases h with ⟨hw, hg⟩ | ⟨hw, hg, hu0⟩ | ⟨hw, hg, h0⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with hw | hw
    · -- the input alone
      obtain ⟨b, hb⟩ := exists_push (u := u) p.1.2 q.1.2 a hl hr (by omega) (Or.inl (by omega))
        fun h => Or.inl (Finset.mem_inter.2
          ⟨h3y (Finset.mem_inter.1 h).1, h3z (Finset.mem_inter.1 h).2⟩)
      obtain ⟨-, -, hd⟩ := step_data hb
      obtain ⟨a', hk, e, -, -, -, hbw, hbg⟩ := (hd.resolve_left (by simp)).resolve_left (by simp)
      obtain rfl : a = a' := by simpa using e
      refine zigzagFirst_single_of_steps hS hm hu p q a [([a], b, q.1.2)]
        (pathCoeff_cons_ne_zero hb (pathCoeff_nil_ne_zero _)) rfl ?_ (by simp [outputsOf]) ?_ ?_
      · refine ⟨_, Or.inl ⟨⟨b, rfl, rfl, by simpa [hbw, spreadAt] using hw,
          by simp [hbw, spreadAt], ?_⟩, (values_ofState _ p.1.1.1).2⟩⟩
        cases u <;> simp [hbg, shiftUp] <;> intro x hx <;> split_ifs <;>
          first | omega | (rintro rfl; exact hg hx)
      · intro t ht
        rcases Nat.eq_or_lt_of_le ht with rfl | ht2
        · simp [outputsOf, hbw, spreadAt, hw]
        · simp [outputsOf, hbw, spreadAt]
          omega
      · rintro κs (hrd | ⟨rfl, -⟩)
        swap
        · simp [hk]
        rw [hv, hw, decide_eq_false hg] at hrd
        exact (reads_zero (by split <;> trivial) hrd).elim
    · -- half a turn
      by_cases h0 : 0 ∈ a.left.1
      · have j0 := i1 a.left 0 h0
        obtain ⟨y, hy, hn, hy1', -⟩ := hB a.right (by omega)
        obtain ⟨b, hb⟩ := exists_push (u := u) p.1.2 y a hl hy.symm (by omega)
          (Or.inl (by omega)) fun h => Or.inr (Or.inl (by
            have := i1 _ _ (Finset.mem_inter.1 h).1
            have := i1 _ _ (Finset.mem_inter.1 h).2
            omega))
        obtain ⟨b', hb'⟩ := exists_switch (u := u) (S := S) y q.1.2
          (fun e => hz1 (e ▸ hy1')) (hy.trans hr)
        obtain ⟨-, -, hd⟩ := step_data hb
        obtain ⟨a', hk, e, -, -, -, hbw, hbg⟩ :=
          (hd.resolve_left (by simp)).resolve_left (by simp)
        obtain rfl : a = a' := by simpa using e
        obtain ⟨hk', -, -, -, hbw', hbg'⟩ : ofStep (([] : List (PureElement m k S)), b', q.1.2) =
            ZigzagKind.switch ∧ _ := by
          rcases (step_data hb').2.2 with ⟨-, -, e, -⟩ | h | ⟨_, -, e, -⟩
          · exact absurd (e ▸ hy1') hz1
          · exact h
          · simp at e
        refine zigzagFirst_single_of_steps hS hm hu p q a [([a], b, y), ([], b', q.1.2)]
          (pathCoeff_cons_ne_zero hb (pathCoeff_cons_ne_zero hb' (pathCoeff_nil_ne_zero _))) rfl
          ?_ (by simp [outputsOf, hbg']) ?_ ?_
        · obtain ⟨v', hv'⟩ := isPath_of_reads hu a [([a], b, y), ([], b', q.1.2)] p.1.2 q.1.2
            (ofState u p.1.1.1.1) false
            (pathCoeff_cons_ne_zero hb (pathCoeff_cons_ne_zero hb' (pathCoeff_nil_ne_zero _)))
            (by simp) (by
              rw [hv]
              cases u <;> simp [Reads, hk, hk', next, label, edge, h0, hw, hg,
                MinimumVertex.IsBoundary])
          exact ⟨v', Or.inr hv'⟩
        · intro t ht
          rcases Nat.eq_or_lt_of_le ht with rfl | ht2
          · simp [outputsOf, hbw, hbw', spreadAt, hw]
          · simp [outputsOf, hbw, hbw', spreadAt]
            split_ifs <;> omega
        · rintro κs (hrd | ⟨-, h, -⟩)
          · rw [hv, hw, decide_eq_false hg] at hrd
            simpa [h0, hk, hk'] using reads_half hrd
          · omega
      · have j0 := i0 a.left 0 h0
        obtain ⟨y, hy, hn, hy1', -⟩ := hB a.left (by omega)
        obtain ⟨b, hb⟩ := exists_push (u := u) y q.1.2 a hy.symm hr (by omega)
          (Or.inl (by omega)) fun h => Or.inr (Or.inl (by
            have := i1 _ _ (Finset.mem_inter.1 h).1
            have := i1 _ _ (Finset.mem_inter.1 h).2
            omega))
        obtain ⟨b', hb'⟩ := exists_switch (u := u) (S := S) p.1.2 y
          (fun e => hy1 (e ▸ hy1')) (hl.symm.trans hy.symm)
        obtain ⟨-, -, hd⟩ := step_data hb
        obtain ⟨a', hk, e, -, -, -, hbw, hbg⟩ :=
          (hd.resolve_left (by simp)).resolve_left (by simp)
        obtain rfl : a = a' := by simpa using e
        obtain ⟨hk', -, -, -, hbw', hbg'⟩ : ofStep (([] : List (PureElement m k S)), b', y) =
            ZigzagKind.switch ∧ _ := by
          rcases (step_data hb').2.2 with ⟨-, -, e, -⟩ | h | ⟨_, -, e, -⟩
          · exact absurd (e ▸ hy1') hy1
          · exact h
          · simp at e
        refine zigzagFirst_single_of_steps hS hm hu p q a [([], b', y), ([a], b, q.1.2)]
          (pathCoeff_cons_ne_zero hb' (pathCoeff_cons_ne_zero hb (pathCoeff_nil_ne_zero _))) rfl
          ?_ (by simp [outputsOf, hbg']) ?_ ?_
        · obtain ⟨v', hv'⟩ := isPath_of_reads hu a [([], b', y), ([a], b, q.1.2)] p.1.2 q.1.2
            (ofState u p.1.1.1.1) false
            (pathCoeff_cons_ne_zero hb' (pathCoeff_cons_ne_zero hb (pathCoeff_nil_ne_zero _)))
            (by simp) (by
              rw [hv]
              cases u <;> simp [Reads, hk, hk', next, label, edge, h0, hw, hg,
                MinimumVertex.IsBoundary])
          exact ⟨v', Or.inr hv'⟩
        · intro t ht
          rcases Nat.eq_or_lt_of_le ht with rfl | ht2
          · simp [outputsOf, hbw, hbw', spreadAt, hw]
          · simp [outputsOf, hbw, hbw', spreadAt]
            split_ifs <;> omega
        · rintro κs (hrd | ⟨-, h, -⟩)
          · rw [hv, hw, decide_eq_false hg] at hrd
            simpa [h0, hk, hk'] using reads_half hrd
          · omega
  · -- a full turn
    have hgap : ind a.left.1 0 = ind a.right.1 0 := by omega
    by_cases h0 : 0 ∈ a.left.1
    · obtain rfl : u = true := hu0.resolve_left fun h => h h0
      have j0 := i1 a.left 0 h0
      obtain ⟨b, hb⟩ := exists_push (u := true) p.1.2 q.1.2 a hl hr (by omega)
        (Or.inr (Or.inl (Finset.mem_inter.2 ⟨h0, m1 _ _ (by omega)⟩)))
        fun h => Or.inl (Finset.mem_inter.2
          ⟨h3y (Finset.mem_inter.1 h).1, h3z (Finset.mem_inter.1 h).2⟩)
      obtain ⟨b', hb'⟩ := exists_loop (u := true) (S := S) q.1.2
      obtain ⟨-, -, hd⟩ := step_data hb
      obtain ⟨a', hk, e, -, -, -, hbw, hbg⟩ :=
        (hd.resolve_left (by simp)).resolve_left (by simp)
      obtain rfl : a = a' := by simpa using e
      obtain ⟨hk', -, -, hbw', hbg'⟩ : ofStep (([] : List (PureElement m k S)), b', q.1.2) =
          ZigzagKind.loop ∧ _ := by
        rcases (step_data hb').2.2 with h | ⟨-, -, e, -⟩ | ⟨_, -, e, -⟩
        · exact h
        · exact absurd rfl e
        · simp at e
      refine zigzagFirst_single_of_steps hS hm hu p q a [([a], b, q.1.2), ([], b', q.1.2)]
        (pathCoeff_cons_ne_zero hb (pathCoeff_cons_ne_zero hb' (pathCoeff_nil_ne_zero _))) rfl
        ?_ ?_ ?_ ?_
      · obtain ⟨v', hv'⟩ := isPath_of_reads hu a [([a], b, q.1.2), ([], b', q.1.2)] p.1.2 q.1.2
          (ofState true p.1.1.1.1) false
          (pathCoeff_cons_ne_zero hb (pathCoeff_cons_ne_zero hb' (pathCoeff_nil_ne_zero _)))
          (by simp) (by
            rw [hv]
            simp [Reads, hk, hk', next, label, edge, h0, hw, MinimumVertex.IsBoundary])
        exact ⟨v', Or.inr hv'⟩
      · simp [outputsOf, hbg', maxEnds]
        intros
        omega
      · intro t ht
        rcases Nat.eq_or_lt_of_le ht with rfl | ht2
        · simp [outputsOf, hbw, hbw', spreadAt, hw, maxEnds, SlicePure.raise]
        · simp [outputsOf, hbw, hbw', spreadAt, maxEnds, SlicePure.raise]
          split_ifs <;> omega
      · rintro κs (hrd | ⟨-, h, -⟩)
        · rw [hv, hw, decide_eq_false hg] at hrd
          simpa [h0, hk, hk'] using reads_full (Or.inr rfl) hrd
        · omega
    · have j0 := i0 a.left 0 h0
      have hboth : 1 ∈ a.left.1 ∩ a.right.1 := by
        by_contra hh
        refine a.not_vanishes (Or.inr ⟨0, 1, one_pos, hm, fun h => h0 (Finset.mem_inter.1 h).1,
          hh, fun t t1 t2 => ?_⟩)
        obtain rfl : t = 1 := by omega
        exact ⟨by omega, by omega⟩
      have := i1 _ _ (Finset.mem_inter.1 hboth).1
      have := i1 _ _ (Finset.mem_inter.1 hboth).2
      obtain ⟨y, hy, hn, hy1', -⟩ := hB a.left (by omega)
      obtain ⟨z, hz, hn', hz1', -⟩ := hB a.right (by omega)
      obtain ⟨b, hb⟩ := exists_push (u := u) y z a hy.symm hz.symm (by omega)
        (Or.inr (Or.inr (Finset.mem_inter.2 ⟨hy1', hz1'⟩)))
        fun _ => Or.inr (Or.inr ⟨fun h => h0 (Finset.mem_inter.1 h).1, by omega⟩)
      obtain ⟨b', hb'⟩ := exists_switch (u := u) (S := S) p.1.2 y
        (fun e => hy1 (e ▸ hy1')) (hl.symm.trans hy.symm)
      obtain ⟨c, hc⟩ := exists_switch (u := u) (S := S) z q.1.2
        (fun e => hz1 (e ▸ hz1')) (hz.trans hr)
      obtain ⟨-, -, hd⟩ := step_data hb
      obtain ⟨a', hk, e, -, -, -, hbw, hbg⟩ :=
        (hd.resolve_left (by simp)).resolve_left (by simp)
      obtain rfl : a = a' := by simpa using e
      obtain ⟨hk', -, -, -, hbw', hbg'⟩ : ofStep (([] : List (PureElement m k S)), b', y) =
          ZigzagKind.switch ∧ _ := by
        rcases (step_data hb').2.2 with ⟨-, -, e, -⟩ | h | ⟨_, -, e, -⟩
        · exact absurd (e ▸ hy1') hy1
        · exact h
        · simp at e
      obtain ⟨hkc, -, -, -, hcw, hcg⟩ : ofStep (([] : List (PureElement m k S)), c, q.1.2) =
          ZigzagKind.switch ∧ _ := by
        rcases (step_data hc).2.2 with ⟨-, -, e, -⟩ | h | ⟨_, -, e, -⟩
        · exact absurd (e ▸ hz1') hz1
        · exact h
        · simp at e
      refine zigzagFirst_single_of_steps hS hm hu p q a
        [([], b', y), ([a], b, z), ([], c, q.1.2)]
        (pathCoeff_cons_ne_zero hb' (pathCoeff_cons_ne_zero hb
          (pathCoeff_cons_ne_zero hc (pathCoeff_nil_ne_zero _)))) rfl ?_ ?_ ?_ ?_
      · obtain ⟨v', hv'⟩ := isPath_of_reads hu a [([], b', y), ([a], b, z), ([], c, q.1.2)]
          p.1.2 q.1.2 (ofState u p.1.1.1.1) false
          (pathCoeff_cons_ne_zero hb' (pathCoeff_cons_ne_zero hb
            (pathCoeff_cons_ne_zero hc (pathCoeff_nil_ne_zero _)))) (by simp) (by
            rw [hv]
            cases u <;> simp [Reads, hk, hk', hkc, next, label, edge, h0, hw, hg,
              MinimumVertex.IsBoundary])
        exact ⟨v', Or.inr hv'⟩
      · simp [outputsOf, hbg', hcg]
      · intro t ht
        rcases Nat.eq_or_lt_of_le ht with rfl | ht2
        · simp [outputsOf, hbw, hbw', hcw, spreadAt, hw]
        · simp [outputsOf, hbw, hbw', hcw, spreadAt]
          split_ifs <;> omega
      · rintro κs (hrd | ⟨-, h, -⟩)
        · rw [hv, hw, decide_eq_false hg] at hrd
          simpa [h0, hk, hk', hkc] using reads_full (Or.inl (by simpa using h0)) hrd
        · omega
  · -- the exterior generator
    obtain rfl : u = false := by
      cases u
      · rfl
      · exact absurd (Finset.mem_inter.1 (a.gens_subset hg)).1 (hu.1 rfl)
    obtain ⟨b, hb⟩ := exists_push (u := false) p.1.2 q.1.2 a hl hr (by omega)
      (Or.inl (by omega)) fun h => Or.inl (Finset.mem_inter.2
        ⟨h3y (Finset.mem_inter.1 h).1, h3z (Finset.mem_inter.1 h).2⟩)
    obtain ⟨b', hb'⟩ := exists_loop (u := false) (S := S) p.1.2
    obtain ⟨-, -, hd⟩ := step_data hb
    obtain ⟨a', hk, e, -, -, -, hbw, hbg⟩ :=
      (hd.resolve_left (by simp)).resolve_left (by simp)
    obtain rfl : a = a' := by simpa using e
    obtain ⟨hk', -, -, hbw', hbg'⟩ : ofStep (([] : List (PureElement m k S)), b', p.1.2) =
        ZigzagKind.loop ∧ _ := by
      rcases (step_data hb').2.2 with h | ⟨-, -, e, -⟩ | ⟨_, -, e, -⟩
      · exact h
      · exact absurd rfl e
      · simp at e
    refine zigzagFirst_single_of_steps hS hm hu p q a [([], b', p.1.2), ([a], b, q.1.2)]
      (pathCoeff_cons_ne_zero hb' (pathCoeff_cons_ne_zero hb (pathCoeff_nil_ne_zero _))) rfl
      ?_ ?_ ?_ ?_
    · obtain ⟨v', hv'⟩ := isPath_of_reads hu a [([], b', p.1.2), ([a], b, q.1.2)] p.1.2 q.1.2
        (ofState false p.1.1.1.1) false
        (pathCoeff_cons_ne_zero hb' (pathCoeff_cons_ne_zero hb (pathCoeff_nil_ne_zero _)))
        (by simp) (by
          rw [hv]
          simp [Reads, hk, hk', next, label, edge, h0, hw, hg, MinimumVertex.IsBoundary])
      exact ⟨v', Or.inr hv'⟩
    · simp [outputsOf, hbg', hbg, maxEnds, shiftUp]
      intro x _
      split_ifs <;> omega
    · intro t ht
      rcases Nat.eq_or_lt_of_le ht with rfl | ht2
      · simp [outputsOf, hbw, hbw', spreadAt, hw, maxEnds, SlicePure.raise]
      · simp [outputsOf, hbw, hbw', spreadAt, maxEnds, SlicePure.raise]
        split_ifs <;> omega
    · rintro κs (hrd | ⟨-, -, h⟩)
      · rw [hv, hw, decide_eq_true hg, decide_eq_false h0] at hrd
        simpa [hk, hk'] using reads_generator hrd
      · exact absurd hg h

end BorderedKnot

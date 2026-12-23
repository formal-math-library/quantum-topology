/-
The parameter of a point of the middle square.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleChart
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereTame
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Stack

/-!
# Parameters along the loop around a line

Cut at a point of its first side, the loop around the middle square has a continuous inverse.
The surfaces of the picture of a word are met at the parameters of its positions, and on a
straight piece between them the orientation test of two points is the difference of parameters.

## Main definitions and results

* `DefectTQFT.loopParam`: the parameter after a cut.
* `DefectTQFT.continuousOn_loopParam`
* `DefectTQFT.circleMark_slot`
* `DefectTQFT.markVolume_straight`
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u} {src tgt : L 2 → L 3} {a : L 3} {l : List (L 2 × ℤˣ)}

/-- The parameter in the period from `c` of a point of the middle square. -/
def loopParam (c : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  Function.invFunOn squareLoop (Ico c (c + 4)) q

theorem squareLoop_mem_middleSquare {s : ℝ} (h : 0 ≤ s) (h' : s < 5) :
    squareLoop s ∈ middleSquare := by
  rcases lt_or_ge s 4 with h4 | h4
  · exact (image_squareLoop le_rfl one_pos).subset ⟨s, ⟨h, by simpa using h4⟩, rfl⟩
  · rw [show s = s - 4 + 4 by ring, squareLoop_add_four (by linarith) (by linarith)]
    exact (image_squareLoop le_rfl one_pos).subset ⟨s - 4, ⟨by linarith, by linarith⟩, rfl⟩

theorem loopParam_mem {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) {q : Fin 3 → ℝ} (hq : q ∈ middleSquare) :
    loopParam c q ∈ Ico c (c + 4) ∧ squareLoop (loopParam c q) = q := by
  have h : ∃ s ∈ Ico c (c + 4), squareLoop s = q := (image_squareLoop hc hc').symm.subset hq
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem loopParam_squareLoop {c s : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hs : s ∈ Ico c (c + 4)) :
    loopParam c (squareLoop s) = s :=
  (squareLoop_injOn hc hc').leftInvOn_invFunOn hs

theorem loopParam_mem_Ioo {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) {q : Fin 3 → ℝ}
    (hq : q ∈ middleSquare) (hne : q ≠ squareLoop c) : loopParam c q ∈ Ioo c (c + 4) :=
  ⟨(loopParam_mem hc hc' hq).1.1.lt_of_ne fun e => hne
      ((loopParam_mem hc hc' hq).2.symm.trans (congrArg squareLoop e.symm)),
    (loopParam_mem hc hc' hq).1.2⟩

/-- Away from the cut the parameter is continuous. -/
theorem continuousOn_loopParam {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ContinuousOn (loopParam c) (middleSquare \ {squareLoop c}) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨squareLoop '' (t ∩ Icc c (c + 4)),
    ((isCompact_Icc.inter_left ht).image continuous_squareLoop).isClosed, ?_⟩
  ext q
  simp only [mem_inter_iff, mem_preimage, mem_image]
  refine ⟨fun ⟨hqt, hq⟩ => ⟨⟨_, ⟨hqt, Ico_subset_Icc_self (loopParam_mem hc hc' hq.1).1⟩,
    (loopParam_mem hc hc' hq.1).2⟩, hq⟩, ?_⟩
  rintro ⟨⟨s, ⟨hst, hs⟩, rfl⟩, hq⟩
  refine ⟨?_, hq⟩
  have hs4 : s < c + 4 := hs.2.lt_of_ne fun e => hq.2 (by
    subst e
    exact squareLoop_add_four hc hc'.le)
  rwa [loopParam_squareLoop hc hc' ⟨hs.1, hs4⟩]

/-- The positions of the surfaces lie inside the first side. -/
theorem slot_mem {N k : ℕ} (h : k < N) : slot N k ∈ Ioo (0 : ℝ) 1 := by
  rw [slot_eq_spot]
  exact spot_natCast_mem h

/-- A lower place in the list is higher on the line. -/
theorem slot_lt_slot {N i j : ℕ} (h : i < j) : slot N j < slot N i := by
  simp only [slot_eq_spot]
  exact spot_lt_spot N (by exact_mod_cast h)

/-- At a position there is the surface of the letter. -/
theorem circleMark_slot {k : ℕ} (hk : k < l.length) :
    circleMark src tgt a l (squareLoop (slot l.length k)) = .surface l[k] := by
  rw [squareLoop_side (b := 0) (by norm_num) (by simpa using (slot_mem hk).1.le)
    (by simpa using (slot_mem hk).2.le)]
  simp [circleMark, stackMark_evenlySpaced_slot hk]

/-- Every point on a surface is at the position of a letter. -/
theorem exists_slot_of_surface {q : Fin 3 → ℝ} (hq : q ∈ middleSquare)
    (h : (circleMark src tgt a l q).stratum.1 = 2) :
    ∃ k < l.length, q = squareLoop (slot l.length k) := by
  unfold circleMark at h
  dsimp only at h
  split_ifs at h with h1
  · rcases stackMark_cases (s := src) (t := tgt) (bulkAfter src tgt a l l.length)
      (evenlySpaced l) (q 0) with ⟨p, hp, hp0, -⟩ | ⟨u, e⟩
    · obtain ⟨k, hk, rfl⟩ := mem_evenlySpaced hp
      refine ⟨k, hk, ?_⟩
      rw [squareLoop_side (b := 0) (by norm_num) (by simpa using (slot_mem hk).1.le)
        (by simpa using (slot_mem hk).2.le)]
      funext i
      fin_cases i <;> simp [h1, hq.1, ← hp0]
    · rw [e] at h
      exact absurd h (by decide : (3 : Fin 4) ≠ 2)
  · exact absurd h (by decide : (3 : Fin 4) ≠ 2)

/-- Without letters there is the bulk alone. -/
theorem circleMark_nil (q : Fin 3 → ℝ) : circleMark src tgt a [] q = .bulk a := by
  simp [circleMark, stackMark, evenlySpaced, bulkAfter]

/-- The test of two points of one straight piece of the loop in a region is the difference of
their parameters, unless it vanishes. -/
theorem markVolume_straight {b : ℕ} (hb : b < 5) {s : Fin 2 → ℝ} {u : L 3}
    (hs : ∀ i, s i ∈ Ioo (b : ℝ) (b + 1))
    (hu : (circleMark src tgt a l (squareLoop ((s 0 + s 1) / 2))).stratum = ⟨3, u⟩) :
    markVolume (circleMark src tgt a l) (fun q => [cubeOutward q, Pi.single 2 1]) 2
      (fun i => squareLoop (s i)) ∈ ({s 1 - s 0, 0} : Set ℝ) := by
  obtain ⟨a0, b0⟩ := hs 0
  obtain ⟨a1, b1⟩ := hs 1
  have hmid : ∑ i : Fin 2, (((1 : ℕ) : ℝ) + 1)⁻¹ • squareLoop (s i) =
      squareLoop ((s 0 + s 1) / 2) := by
    rw [Fin.sum_univ_two, squareLoop_eq_lineMap hb a0.le b0.le,
      squareLoop_eq_lineMap hb a1.le b1.le,
      squareLoop_eq_lineMap hb (by linarith : (b : ℝ) ≤ (s 0 + s 1) / 2) (by linarith)]
    funext i
    simp [AffineMap.lineMap_apply_module]
    ring
  have hdiff : squareLoop (s 1) - squareLoop (s 0) =
      (s 1 - s 0) • (squareLoop (b + 1) - squareLoop b) := by
    rw [squareLoop_eq_lineMap hb a0.le b0.le, squareLoop_eq_lineMap hb a1.le b1.le]
    funext i
    simp [AffineMap.lineMap_apply_module]
    ring
  obtain ⟨u', hu'⟩ : ∃ u', circleMark src tgt a l (squareLoop ((s 0 + s 1) / 2)) = .bulk u' := by
    cases hm : circleMark src tgt a l (squareLoop ((s 0 + s 1) / 2)) with
    | bulk u' => exact ⟨u', rfl⟩
    | surface x | crease x | line x y | point x y =>
      rw [hm] at hu
      exact absurd (congrArg Sigma.fst hu) (by simp [Mark.stratum])
  simp only [markVolume, hmid, hu', List.ofFn_succ, List.ofFn_zero, List.cons_append,
    List.nil_append, Mark.orientValue, Fin.succ_zero_eq_one, hdiff]
  exact Or.inl (StratifiedComplex.CyclicOrder.det_squareLoop_side hb (by linarith) (by linarith))

end DefectTQFT

end

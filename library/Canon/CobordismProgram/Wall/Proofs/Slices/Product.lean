import Canon.CobordismGeneral.Slices.Proofs.Straighten
import Canon.CobordismProgram.Wall.Proofs.Slices.Condition

/-!
# Products and slices of bordisms with walls

The product with the interval of a sliced bordism with walls has no critical point of the last
time on it or on its wall, and slices of such bordisms are sliced bordisms with walls. Straightening
keeps the condition at the wall.

## Main results

* `CobordismProgram.Walls.isWallFamily_suspFamily`: products.
* `CobordismProgram.Walls.isSliceInward_slice`, `isTransverse_slice`: slices.
* `CobordismProgram.Walls.isWallFamily_straighten`: straightened families.
-/

open CategoryTheory Opposite Set HigherCat Canon Canon.Bordism Matrix
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Slices (IsRegular middle levelPoint levelVector sliceFamily mem_total_sliceFamily
  verticalTangent_sliceFamily)
open CobordismGeneral.Slices

noncomputable section

namespace CobordismProgram.Walls

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

section Product

variable (σ : StructuredFamily (fieldStructure (slicedType n)) m (fun j : Fin n ↦ k j.castSucc) a)

/-- **Products of sliced bordisms with walls.** -/
theorem isWallFamily_suspFamily (ht : IsTransverse σ.family) (hi : IsSliceInward σ) :
    IsWallFamily (suspFamily σ : StructuredFamily (framingStructure (n + 1)) m k a) := by
  set S : StructuredFamily (framingStructure (n + 1)) m k a := suspFamily σ
  have htot : ∀ p : Point (n + 1) a.len, p ∈ S.family.total → p ∈ suspPart σ.family.total :=
    fun p hp ↦ (total_suspBordism σ.family).le hp
  have hR : IsWallRegular S := fun q hq ↦ by
    set x := Opens.value σ (suspBase σ.family q)
    have hvec : (S.str : Framing S.family.total).vec q = suspFrame x := rfl
    have hb : lastTimes (suspFrame x) = x.2.1 := funext (suspFrame_last x)
    have hd : wallDiff (suspFrame x) = wallDiff x.1 := rfl
    rw [hvec, hb, hd]
    refine isRegularPair_of_dotProduct_eq_zero x.2.2 (hi _ hq) ?_
    rw [dotProduct_comm, ← wallCoord_sum,
      ((σ.str : TangentField _ σ.family.total).isAdmissible (suspBase σ.family q)).2.1]
    rfl
  refine ⟨isRegular_suspFamily σ, fun p hp h0 ↦ ?_, hR⟩
  have hp' := htot p hp
  have hspan := (S.str : Framing S.family.total).span_eq ⟨p, hp⟩
  obtain ⟨e, he, hel, hec⟩ := (hR ⟨p, hp⟩ h0).exists_level
  rw [hspan] at he
  refine ⟨⟨e, he, hec.ne'⟩, fun i ↦ Fin.lastCases (fun _ _ ↦ ⟨e, he, hec.ne', fun i' hi' ↦ ?_⟩)
    (fun i' j hij ↦ ?_) i⟩
  · obtain rfl : i' = Fin.last n := le_antisymm (Fin.le_last i') hi'
    exact hel
  · have hij' : p.1.2 i'.castSucc ∈ Icc ((σ.family.intervals i').lo j p.2)
        ((σ.family.intervals i').hi j p.2) := by
      revert j
      change ∀ j, p.1.2 i'.castSucc ∈ Icc ((suspGrid (k := k) σ.family.intervals
          i'.castSucc).lo j _)
        ((suspGrid (k := k) σ.family.intervals i'.castSucc).hi j _) → _
      rw [suspGrid_castSucc]
      exact fun j h ↦ h
    obtain ⟨c, hc, hc0, hct⟩ := (ht (dropPoint p) hp'.2 h0).2 i' j hij'
    refine ⟨upVec c 0, ?_, hc0, Fin.lastCases (fun _ ↦ upVec_last _ _) fun t htl ↦ ?_⟩
    · change upVec c 0 ∈ verticalTangent (suspBordism σ.family :
        BordismFamily (n + 1) m k a.len).total p
      rw [total_suspBordism, verticalTangent_suspPart σ.family.isBordismFamily_total hp',
        Submodule.mem_comap, dropVec_upVec]
      exact hc
    · exact (upVec_castSucc _ _ t).trans (hct t (Fin.castSucc_le_castSucc_iff.1 htl))

/-- Products keep conditions on the first coordinate and the last times. -/
theorem hasTimeCondition_suspFamily {K : ℝ → (Fin (n + 1) → ℝ) → Prop}
    (hK : ∀ q, K (wallCoord q.1.1) (Opens.value σ q).2.1) :
    HasTimeCondition K (suspFamily σ : StructuredFamily (framingStructure (n + 1)) m k a) :=
  fun q ↦ by
    change K _ (lastTimes (suspFrame (Opens.value σ (suspBase σ.family q))))
    rw [show lastTimes (suspFrame _) = _ from funext (suspFrame_last _)]
    exact hK (suspBase σ.family q)

end Product

variable {σ : StructuredFamily (framingStructure (n + 1)) m k a}

/-- Slices are positive along the wall. -/
theorem isSliceInward_slice (h : IsWallFamily σ) :
    IsSliceInward (slice σ h.regular) := by
  intro q hq
  set w := (σ.str : Framing σ.family.total).vec (levelBase h.regular q)
  obtain ⟨-, hc⟩ := h.wallRegular (levelBase h.regular q) hq
  change 0 < wallDiff (fun i ↦ dropVec (levelPart w i)) (Fin.last n)
  have hB : 0 < lastTimes w ⬝ᵥ lastTimes w := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun e ↦
      lastTimes_ne_zero h.regular σ.str _ (dotProduct_self_eq_zero.1 e.symm)
  have hval : wallDiff (fun i ↦ dropVec (levelPart w i)) (Fin.last n) = wallDiff w (Fin.last n) -
      lastTimes w (Fin.last n) / (lastTimes w ⬝ᵥ lastTimes w) * (lastTimes w ⬝ᵥ wallDiff w) := by
    rw [← wallCoord_sum]
    rfl
  rw [dotProduct_comm (wallDiff w)] at hc
  rw [hval, div_mul_eq_mul_div, sub_pos, div_lt_iff₀ hB]
  linarith [mul_comm (lastTimes w (Fin.last n)) (lastTimes w ⬝ᵥ wallDiff w)]

/-- Slices cross the wall transversally. -/
theorem isTransverse_slice (h : IsWallFamily σ) :
    IsTransverse (slice σ h.regular).family := by
  intro p hp h0
  have hp' := (mem_total_sliceFamily σ.family (h := h.regular)).1 hp
  have htan := verticalTangent_sliceFamily σ.family (h := h.regular) hp
  have hlev : ∀ e ∈ verticalTangent σ.family.total (levelPoint (middle σ.family.intervals) p),
      e.2 (Fin.last n) = 0 → dropVec e ∈ verticalTangent (slice σ h.regular).family.total p :=
    fun e he hel ↦ by
      change dropVec e ∈ verticalTangent (sliceFamily σ.family h.regular).total p
      rw [htan, Submodule.mem_comap, levelVector_dropVec hel]
      exact he
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · obtain ⟨e, he, hel, hec⟩ := (h.wallRegular ⟨_, hp'⟩ h0).exists_level
    rw [(σ.str : Framing σ.family.total).span_eq] at he
    exact ⟨dropVec e, hlev e he hel, hec.ne'⟩
  · obtain ⟨e, he, hec, het⟩ := (h.transverse _ hp' h0).2 i.castSucc j (by
      have he : (levelPoint (middle σ.family.intervals) p).1.2 i.castSucc = p.1.2 i :=
        Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i
      rw [he]
      exact hij)
    exact ⟨dropVec e, hlev e he (het _ (Fin.le_last _)), hec,
      fun t ht ↦ het t.castSucc (Fin.castSucc_le_castSucc_iff.2 ht)⟩

/-- The rate of straightening lies in the unit interval. -/
theorem rate_mem_Icc {l : ℕ} (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval)) (s : Canon.TopologicalSimplex l) :
    rate I u s ∈ Icc (0 : ℝ) 1 := by
  have hw := width_pos I u s
  have hl := bottom_lt_top I s
  obtain ⟨h₀, h₁⟩ := (u s).2
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hw.le, ?_⟩
  rw [rate, div_le_one hw]
  linarith

/-- The last times and first coordinates of a straightened frame. -/
theorem upperFrame_straightTime_pair (I : IntervalGrid k a.len)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) {v : Fin (n + 1) → Ambient (n + 1)}
    (hv : lastTimes v ≠ 0)
    (hs : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) (Fin.last n))
    (x : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex a.len) :
    lastTimes (upperFrame (straightTime I u) (Fin.last n) v x) = lastTimes v ∧
      wallDiff (upperFrame (straightTime I u) (Fin.last n) v x) = wallDiff v +
        ((rate I u x.2 - 1) * (lastTimes v ⬝ᵥ wallDiff v) / (lastTimes v ⬝ᵥ lastTimes v)) •
          lastTimes v := by
  have hup : ∀ i, upperFrame (straightTime I u) (Fin.last n) v x i =
      v i + timeMask (Fin.last n) (timesLift (Fin.last n) v
        (fibreDeriv (straightTime I u) x (v i).2 - (v i).2)) := fun i ↦ rfl
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · change (upperFrame (straightTime I u) (Fin.last n) v x i).2 (Fin.last n) = _
    rw [hup, Prod.snd_add, Pi.add_apply]
    simp [timeMask, mulVec_diagonal, lastTimes]
  · change wallCoord (upperFrame (straightTime I u) (Fin.last n) v x i) = _
    have hm : ∀ e : Ambient (n + 1), wallCoord (timeMask (Fin.last n) e) = wallCoord e :=
      fun _ ↦ rfl
    have hadd : ∀ e e' : Ambient (n + 1), wallCoord (e + e') = wallCoord e + wallCoord e' :=
      fun _ _ ↦ rfl
    have hsmul : ∀ (r : ℝ) (e : Ambient (n + 1)), wallCoord (r • e) = r * wallCoord e :=
      fun _ _ ↦ rfl
    rw [hup, hadd, hm, timesLift_last_eq v hv hs, hsmul, wallCoord_sum, fibreDeriv_straightTime]
    simp only [wallDiff, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_true, lastTimes]
    ring

/-- The condition at the wall is kept when the part of the first coordinates along the last times
shrinks. -/
theorem IsRegularPair.shrink {b d : Fin (n + 1) → ℝ} (h : IsRegularPair b d) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    IsRegularPair b (d + ((r - 1) * (b ⬝ᵥ d) / (b ⬝ᵥ b)) • b) := by
  have hb := h.ne_zero
  obtain ⟨hd, hp⟩ := h
  have hB : 0 < b ⬝ᵥ b := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    fun e ↦ hb (dotProduct_self_eq_zero.1 e.symm)
  rw [dotProduct_comm d] at hp
  set c := (r - 1) * (b ⬝ᵥ d) / (b ⬝ᵥ b)
  have hc : c * (b ⬝ᵥ b) = (r - 1) * (b ⬝ᵥ d) := div_mul_cancel₀ _ hB.ne'
  refine ⟨?_, ?_⟩
  · have key : (d (Fin.last n) + c * b (Fin.last n)) * (b ⬝ᵥ b) =
        r * (d (Fin.last n) * (b ⬝ᵥ b)) +
          (1 - r) * ((b ⬝ᵥ b) * d (Fin.last n) - (b ⬝ᵥ d) * b (Fin.last n)) := by
      linear_combination b (Fin.last n) * hc
    have hpos : 0 < (d (Fin.last n) + c * b (Fin.last n)) * (b ⬝ᵥ b) := by
      rw [key]
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 (mul_pos hd hB))
          (mul_nonneg (by linarith [hr.2]) (by linarith))
    simpa using (pos_iff_pos_of_mul_pos hpos).2 hB
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
      dotProduct_comm d b]
    linarith

variable (σ) in
/-- **Straightening keeps bordisms with walls without critical points of the last time.** -/
theorem isWallFamily_straighten (h : IsWallFamily σ)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    IsWallFamily (straighten σ h.regular u) := by
  set T := straighten σ h.regular u
  have hu := isUpperTimeChange_straight σ h.regular u
  have hmem : ∀ {p : Point (n + 1) a.len}, p ∈ T.family.total →
      timePoint (straightTime σ.family.intervals u) p ∈ σ.family.total := fun hp ↦
    StructuredFamily.timePoint_mem_total hu.isTimeChange hp
  have hR : IsWallRegular T := fun q hq ↦ by
    have hq' := hmem q.2
    set v := (σ.str : Framing σ.family.total).vec ⟨_, hq'⟩ with hv
    have hs : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) (Fin.last n) := by
      rw [hv, (σ.str : Framing σ.family.total).span_eq]
      exact h.regular _ hq'
    obtain ⟨hb, hd⟩ := upperFrame_straightTime_pair σ.family.intervals u
      (lastTimes_ne_zero h.regular σ.str ⟨_, hq'⟩) hs (timeParam q.1)
    have hvec : (T.str : Framing T.family.total).vec q =
        upperFrame (straightTime σ.family.intervals u) (Fin.last n) v (timeParam q.1) :=
      StructuredFamily.vec_upperPullback hu q.2
    rw [hvec, hb, hd]
    exact (h.wallRegular ⟨_, hq'⟩ hq).shrink (rate_mem_Icc _ u _)
  refine ⟨isRegular_straighten σ h.regular u, fun p hp h0 ↦ ?_, hR⟩
  obtain ⟨e, he, hel, hec⟩ := (hR ⟨p, hp⟩ h0).exists_level
  rw [(T.str : Framing T.family.total).span_eq] at he
  refine ⟨⟨e, he, hec.ne'⟩, fun i ↦ Fin.lastCases (fun _ _ ↦ ⟨e, he, hec.ne', fun i' hi' ↦ ?_⟩)
    (fun i' j hij ↦ ?_) i⟩
  · obtain rfl : i' = Fin.last n := le_antisymm (Fin.le_last i') hi'
    exact hel
  · have hij' : (timePoint (straightTime σ.family.intervals u) p).1.2 i'.castSucc ∈
        Icc ((σ.family.intervals i'.castSucc).lo j p.2)
          ((σ.family.intervals i'.castSucc).hi j p.2) := by
      have hij₀ : p.1.2 i'.castSucc ∈ Icc ((straightGrid σ.family.intervals u i'.castSucc).lo j p.2)
          ((straightGrid σ.family.intervals u i'.castSucc).hi j p.2) := hij
      rw [straightGrid_castSucc] at hij₀
      change straightTime σ.family.intervals u (timeParam p) i'.castSucc ∈ _
      rw [straightTime_castSucc]
      exact hij₀
    obtain ⟨c, hc, hcw, hct⟩ := (h.transverse _ (hmem hp) h0).2 i'.castSucc j hij'
    refine ⟨c, ?_, hcw, hct⟩
    rw [show T.family.total = _ from StructuredFamily.total_upperPullback hu,
      σ.family.isBordismFamily_total.verticalTangent_timePullback hu.isTimeChange
        ((StructuredFamily.total_upperPullback hu).le hp)]
    change (c.1, fibreDeriv (straightTime σ.family.intervals u) (timeParam p) c.2) ∈
      verticalTangent σ.family.total (timePoint (straightTime σ.family.intervals u) p)
    convert hc using 1
    refine Prod.ext rfl (funext fun t ↦ ?_)
    rw [fibreDeriv_straightTime]
    by_cases ht : t = Fin.last n
    · simp [ht, hct _ (Fin.le_last _)]
    · simp [ht]

variable (σ) in
/-- Straightening keeps conditions on the first coordinate and the last times. -/
theorem hasTimeCondition_straighten {K : ℝ → (Fin (n + 1) → ℝ) → Prop}
    (hr : IsRegular σ.family) (hK : HasTimeCondition K σ)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    HasTimeCondition K (straighten σ hr u) := fun q ↦ by
  have hu := isUpperTimeChange_straight σ hr u
  have hq' : timePoint (straightTime σ.family.intervals u) q.1 ∈ σ.family.total :=
    StructuredFamily.timePoint_mem_total hu.isTimeChange q.2
  set v := (σ.str : Framing σ.family.total).vec ⟨_, hq'⟩ with hv
  have hs : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) (Fin.last n) := by
    rw [hv, (σ.str : Framing σ.family.total).span_eq]
    exact hr _ hq'
  have hvec : ((straighten σ hr u).str : Framing _).vec q =
      upperFrame (straightTime σ.family.intervals u) (Fin.last n) v (timeParam q.1) :=
    StructuredFamily.vec_upperPullback hu q.2
  rw [hvec, (upperFrame_straightTime_pair σ.family.intervals u
    (lastTimes_ne_zero hr σ.str ⟨_, hq'⟩) hs (timeParam q.1)).1]
  exact hK ⟨_, hq'⟩

end CobordismProgram.Walls

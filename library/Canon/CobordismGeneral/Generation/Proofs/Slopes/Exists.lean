import Canon.CobordismGeneral.Generation.Proofs.Slopes.Conditions

/-!
# Slopes which follow the framing

The differential whose rows are the framing rows meets the slope condition of the step of Morse
points, and with the last row replaced by a multiple of the kernel vector, rising as the cubic
term does, that of the step of births.  Both conditions can be met at every point of their steps:
away from the new points they ask nothing.

## Main definitions

* `CobordismGeneral.Generation.rowSlope R`: the differential with given rows and other times zero.

## Main results

* `CobordismGeneral.Generation.isMorseSlope_rowSlope`, `exists_isMorseSlope`.
* `CobordismGeneral.Generation.isBirthSlope_rowSlope`, `exists_isBirthSlope`.
-/

open Matrix Set

noncomputable section

namespace CobordismGeneral.Generation

open CriticalData

variable {n j k : ℕ}

/-- The product with a vector, as a linear form. -/
def dotForm (a : Coord n) : Coord n →L[ℝ] ℝ :=
  ∑ i, a i • (ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)

/-- The linear form of a vector gives the products with it. -/
theorem dotForm_apply (a u : Coord n) : dotForm a u = a ⬝ᵥ u := by
  simp [dotForm, dotProduct]

/-- The differential of times whose rows at a step of index `k` are given, the other times being
zero. -/
def rowSlope (R : Fin k → Coord (n + 1)) : Coord (n + 1) →L[ℝ] Coord (n + 1) :=
  ∑ i : Fin k, if k ≤ n + i then
    (dotForm (R i)).smulRight (Pi.single (rowDir i) (1 : ℝ)) else 0

/-- The rows of `rowSlope R` are the products with `R`. -/
theorem rowSlope_apply_rowDir (R : Fin k → Coord (n + 1)) {i : Fin k} (h : k ≤ n + i)
    (u : Coord (n + 1)) : rowSlope R u (rowDir i) = R i ⬝ᵥ u := by
  simp only [rowSlope, _root_.sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single i (fun l _ hl ↦ ?_) (fun h' ↦ absurd (Finset.mem_univ i) h'), if_pos h]
  · simp [dotForm_apply]
  · split_ifs with hl'
    · simp [Ne.symm (mt (rowDir_inj hl' h).1 hl)]
    · simp

variable {H M : Matrix (Fin n) (Fin n) ℝ}

/-- A vector orthogonal to a basis of the range of an orthogonal projection is killed by it. -/
theorem mulVec_eq_zero_of_orthogonal (hM : IsNegativeProjection H k M) {B : Fin k → Coord n}
    (hB : LinearIndependent ℝ B) (hfix : ∀ i, M *ᵥ B i = B i) {u : Coord n}
    (hu : ∀ i, B i ⬝ᵥ u = 0) : M *ᵥ u = 0 := by
  have hspan : Submodule.span ℝ (range B) = LinearMap.range (Matrix.toLin' M) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 fun i ↦
      ⟨B i, by rw [Matrix.toLin'_apply, hfix]⟩)) ?_
    have h := trace_eq_finrank_range (P := Matrix.toLin' M) fun x ↦ by simp [hM.mul_self]
    rw [LinearMap.toMatrix'_toLin', hM.trace_eq] at h
    rw [finrank_span_eq_card hB, Fintype.card_fin]
    exact_mod_cast h
  have hmem : M *ᵥ u ∈ Submodule.span ℝ (range B) :=
    hspan ▸ ⟨u, Matrix.toLin'_apply M u⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine dotProduct_self_eq_zero.1 ?_
  rw [hM.dotProduct_comm_mulVec, mulVec_mulVec, hM.mul_self, dotProduct_comm, ← hc, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_dotProduct, hu, smul_zero]

variable {J : CriticalData (n + 1)}

/-- A point of the middle of the step with a negative projection of its rank is a Morse point of
its index. -/
theorem isMorse_of_isBeforeBirths (hJ : J.IsRegular) (hb : J.IsBeforeBirths k)
    {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hP : IsNegativeProjection J.hessianMatrix k P) :
    J.IsMorse k := by
  rcases hb with ⟨i, hi, hm⟩ | ⟨i, hi, hb⟩
  · obtain ⟨_, Q, hQ, -, hpos, -⟩ := (isMorse_iff hJ).1 hm
    exact le_antisymm hi (hQ.rank_le_of_isPositiveOff hP hpos) ▸ hm
  · obtain ⟨_, _, Q, _, -, -, hQ, hpos, -⟩ := (isBirth_iff hJ).1 hb
    exact absurd (hQ.rank_le_of_isPositiveOff hP hpos) (by omega)

/-- **The framing rows meet the slope condition** at every point of the middle of the step. -/
theorem isMorseSlope_rowSlope (hJ : J.IsRegular) (hb : J.IsBeforeBirths k) :
    IsMorseSlope { J with slope := rowSlope (J.framingRows k) } k := by
  intro hk P hP u hu hneg
  have hneg : J.hessian u u ≤ 0 := hneg
  have hP : IsNegativeProjection J.hessianMatrix k P := hP
  obtain ⟨hkn, M, hM, -, hpos, hlin⟩ := (isMorse_iff hJ).1 (isMorse_of_isBeforeBirths hJ hb hP)
  obtain rfl := hM.eq_of_isPositiveOff hP hpos
  rw [hJ.hessian_eq] at hneg
  have hrow : ∀ i : Fin k, rowSlope (J.framingRows k) u (rowDir i) =
      P *ᵥ J.label (i.castLE hkn) ⬝ᵥ u := fun i ↦ by
    rw [rowSlope_apply_rowDir _ (hk.trans (Nat.le_add_right _ _)), framingRows_eq hkn,
      framingProjection_eq hP (Or.inr hpos)]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ ?_) fun h0 ↦ ?_
  · change 0 ≤ rowSlope (J.framingRows k) u (rowDir i) * _
    rw [hrow]
    exact mul_self_nonneg _
  refine IsNegativeProjection.mulVec_ne_zero hpos hu hneg
    (mulVec_eq_zero_of_orthogonal hP hlin (fun i ↦ by rw [mulVec_mulVec, hP.mul_self]) fun i ↦ ?_)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ?_).1 h0.symm i (Finset.mem_univ i)
  · simp only [hrow] at h1
    exact mul_self_eq_zero.1 h1
  · change 0 ≤ rowSlope (J.framingRows k) u (rowDir i) * _
    rw [hrow]
    exact mul_self_nonneg _

/-- The Morse slope condition can be met at every point of the middle of its step. -/
theorem exists_isMorseSlope (hJ : J.IsRegular) (hb : J.IsBeforeBirths k) :
    ∃ T : Coord (n + 1) →L[ℝ] Coord (n + 1), IsMorseSlope { J with slope := T } k :=
  ⟨_, isMorseSlope_rowSlope hJ hb⟩

/-- A point of the step of births with a negative projection of the upper rank which fixes a
kernel vector is a birth: there that projection is the lower one with the kernel line, and the
cubic term does not vanish on the kernel. -/
theorem exists_birth_splitting (hJ : J.IsRegular) (hb : J.IsAllowed (j + 1))
    {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {v : Coord (n + 1)}
    (hP : IsNegativeProjection J.hessianMatrix (j + 1) P) (hPv : P *ᵥ v = v)
    (hv : v ⬝ᵥ v = 1) (hker : ∀ w, J.hessian v w = 0) :
    J.IsBirth j ∧ IsPositiveOff J.hessianMatrix P ∧ J.cubic v ≠ 0 ∧
      ∃ (hj : j ≤ n) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
        IsNegativeProjection J.hessianMatrix j M ∧ IsNegativeOn J.hessianMatrix M ∧ M * P = M ∧
          M *ᵥ v = 0 ∧ (∀ w, P *ᵥ w = M *ᵥ w + (v ⬝ᵥ w) • v) ∧
            LinearIndependent ℝ fun i : Fin j ↦ M *ᵥ J.label (i.castLE (hj.trans n.le_succ)) := by
  have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hv
  rcases hb with ⟨i, hi, hm⟩ | ⟨i, hi, hb⟩
  · obtain ⟨_, Q, hQ, hneg, hpos, -⟩ := (isMorse_iff hJ).1 hm
    obtain rfl := le_antisymm hi (hQ.rank_le_of_isPositiveOff hP hpos)
    obtain rfl := hQ.eq_of_isPositiveOff hP hpos
    exact absurd (hJ.hessian_eq v v ▸ hker v) (hneg v hPv hv0).ne
  · obtain ⟨hlt, M, Q, z, hM, hneg, hQ, hpos, hlin, hz, -, -, hcub⟩ := (isBirth_iff hJ).1 hb
    obtain rfl : i = j := by
      have := hQ.rank_le_of_isPositiveOff hP hpos
      omega
    obtain rfl := hQ.eq_of_isPositiveOff hP hpos
    have hMP : M * P = M := by
      simpa [transpose_mul, hM.transpose_eq, hP.transpose_eq] using
        congrArg transpose (hP.mul_eq_of_isPositiveOff hM hpos)
    have hPM : P * M = M := hP.mul_eq_of_isPositiveOff hM hpos
    have hHv : J.hessianMatrix *ᵥ v = 0 := funext fun l ↦ by
      have := (hJ.symm (Pi.single l 1) v).trans (hker _)
      simpa [hJ.hessian_eq, single_dotProduct] using this
    have hMv : M *ᵥ v = 0 := by
      by_contra h
      refine (hneg _ (by rw [mulVec_mulVec, hM.mul_self]) h).ne ?_
      rw [mulVec_mulVec _ J.hessianMatrix, hM.commute, ← mulVec_mulVec, hHv, mulVec_zero,
        dotProduct_zero]
    have hE : ∀ w, (P - M) *ᵥ w = (v ⬝ᵥ w) • v := fun w ↦ by
      rw [eq_lineProjection (E := P - M) (by rw [transpose_sub, hP.transpose_eq, hM.transpose_eq])
        (by simp [Matrix.mul_sub, Matrix.sub_mul, hP.mul_self, hM.mul_self, hPM, hMP])
        (by rw [trace_sub, hP.trace_eq, hM.trace_eq]; push_cast; ring) hv0
        (by rw [sub_mulVec, hPv, hMv, sub_zero]), lineProjection_mulVec, hv, inv_one, one_mul]
    refine ⟨hb, hpos, fun h ↦ ?_, Nat.lt_succ_iff.1 hlt, M, hM, hneg, hMP, hMv,
      fun w ↦ by rw [← hE, sub_mulVec, add_sub_cancel], hlin⟩
    rw [show z - M *ᵥ z = (P - M) *ᵥ z by rw [sub_mulVec, hz], hE, hJ.cubic_smul, h,
      mul_zero] at hcub
    exact lt_irrefl _ hcub

/-- **Rows following the framing meet the slope condition of births**: the framing rows of the
lower index and a multiple of the kernel vector on which the cubic term is positive. -/
theorem isBirthSlope_rowSlope (hJ : J.IsRegular) (hb : J.IsAllowed (j + 1))
    {R : Fin (j + 1) → Coord (n + 1)}
    (hR : ∀ (hj : j ≤ n) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Coord (n + 1)),
      IsNegativeProjection J.hessianMatrix (j + 1) P → P *ᵥ v = v → v ⬝ᵥ v = 1 →
        (∀ w, J.hessian v w = 0) →
          (∀ i : Fin j, R i.castSucc = P *ᵥ J.label (i.castLE (hj.trans n.le_succ))) ∧
            ∃ c, R (Fin.last j) = c • v ∧ 0 < c * J.cubic v) :
    IsBirthSlope { J with slope := rowSlope R } j := by
  intro hj hn P v hP hPv hv hker
  have hP : IsNegativeProjection J.hessianMatrix (j + 1) P := hP
  obtain ⟨hrows, c, hlast, hc⟩ := hR hj P v hP hPv hv hker
  obtain ⟨-, hpos, -, _, M, -, -, hMP, hMv, -, hlin⟩ :=
    exists_birth_splitting hJ hb hP hPv hv hker
  have hrow : ∀ u, rowSlope R u (rowDir (Fin.last j)) = c * (v ⬝ᵥ u) := fun u ↦ by
    rw [rowSlope_apply_rowDir _ (by simp only [Fin.val_last]; omega), hlast, smul_dotProduct,
      smul_eq_mul]
  refine ⟨fun u hu hneg ht ↦ ?_, ?_⟩
  swap
  · change 0 < rowSlope R v (rowDir (Fin.last j)) * J.cubic v
    rwa [hrow, hv, mul_one]
  have hneg : u ⬝ᵥ J.hessianMatrix *ᵥ u ≤ 0 := hJ.hessian_eq u u ▸ hneg
  set B : Fin (j + 1) → Coord (n + 1) :=
    Fin.snoc (fun i : Fin j ↦ P *ᵥ J.label (i.castLE (hj.trans n.le_succ))) v with hB
  have hterm : ∀ i : Fin j, rowSlope R u (rowDir i.castSucc) *
      (P *ᵥ J.label (i.castLE (hj.trans n.le_succ)) ⬝ᵥ u) = (B i.castSucc ⬝ᵥ u) ^ 2 := fun i ↦ by
    simp only [hB, Fin.snoc_castSucc]
    by_cases hi : j + 1 ≤ n + i
    · rw [rowSlope_apply_rowDir _ (by simpa using hi), hrows, sq]
    · have h0 : P *ᵥ J.label (i.castLE (hj.trans n.le_succ)) ⬝ᵥ u = 0 := by
        simpa using ht i.castSucc (by simpa using not_le.1 hi)
      rw [h0, mul_zero, sq, mul_zero]
  have heq : birthPairing { J with slope := rowSlope R } hj P v u =
      ∑ i : Fin j, (B i.castSucc ⬝ᵥ u) ^ 2 + c * J.cubic v * (v ⬝ᵥ u) ^ 2 := by
    simp only [birthPairing]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ hterm i) ?_
    rw [hrow]
    ring
  rw [heq]
  by_contra hle
  have hsum : (0 : ℝ) ≤ ∑ i : Fin j, (B i.castSucc ⬝ᵥ u) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsq : 0 ≤ c * J.cubic v * (v ⬝ᵥ u) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hzero : ∀ i, B i ⬝ᵥ u = 0 := fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      have : c * J.cubic v * (v ⬝ᵥ u) ^ 2 = 0 := by linarith [not_lt.1 hle]
      simpa [hB] using (mul_eq_zero.1 this).resolve_left hc.ne'
    | cast i =>
      have h0 : ∑ i : Fin j, (B i.castSucc ⬝ᵥ u) ^ 2 = 0 := by linarith [not_lt.1 hle]
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h0 i
        (Finset.mem_univ i)
  refine IsNegativeProjection.mulVec_ne_zero hpos hu hneg
    (mulVec_eq_zero_of_orthogonal hP ?_ (fun i ↦ ?_) hzero)
  · refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    have hMB : ∀ i : Fin j, M *ᵥ B i.castSucc =
        M *ᵥ J.label (i.castLE (hj.trans n.le_succ)) := fun i ↦ by
      simp [hB, mulVec_mulVec, hMP]
    have h0 : ∑ i : Fin j, g i.castSucc • M *ᵥ J.label (i.castLE (hj.trans n.le_succ)) = 0 := by
      have h : M *ᵥ ∑ i, g i • B i = 0 := by rw [hg, mulVec_zero]
      simp only [Fin.sum_univ_castSucc, mulVec_add, mulVec_sum, mulVec_smul, hMB] at h
      simpa [hB, hMv] using h
    have hg' := Fintype.linearIndependent_iff.1 hlin _ h0
    refine Fin.lastCases ?_ hg'
    rw [Fin.sum_univ_castSucc] at hg
    simp only [hg', zero_smul, Finset.sum_const_zero, zero_add] at hg
    refine (smul_eq_zero.1 hg).resolve_right fun h ↦ ?_
    simp only [hB, Fin.snoc_last] at h
    simp [h] at hv
  · induction i using Fin.lastCases with
    | last => simpa [hB] using hPv
    | cast i => simp [hB, mulVec_mulVec, hP.mul_self]

/-- The birth slope condition can be met at every point of its step. -/
theorem exists_isBirthSlope (hJ : J.IsRegular) (hb : J.IsAllowed (j + 1)) :
    ∃ T : Coord (n + 1) →L[ℝ] Coord (n + 1), IsBirthSlope { J with slope := T } j := by
  classical
  by_cases h : ∃ P v, IsNegativeProjection J.hessianMatrix (j + 1) P ∧ P *ᵥ v = v ∧ v ⬝ᵥ v = 1 ∧
      ∀ w, J.hessian v w = 0
  swap
  · exact ⟨0, fun _ _ P v hP hPv hv hker ↦ absurd ⟨P, v, hP, hPv, hv, hker⟩ h⟩
  obtain ⟨P₀, v₀, hP₀, hPv₀, hv₀, hker₀⟩ := h
  obtain ⟨-, hpos, -, hj, M, hM, -, -, hMv₀, -⟩ :=
    exists_birth_splitting hJ hb hP₀ hPv₀ hv₀ hker₀
  refine ⟨rowSlope (Fin.snoc (fun i : Fin j ↦ P₀ *ᵥ J.label (i.castLE (hj.trans n.le_succ)))
    (J.cubic v₀ • v₀)), isBirthSlope_rowSlope hJ hb fun _ P v hP hPv hv hker ↦ ?_⟩
  obtain rfl := hP₀.eq_of_isPositiveOff hP hpos
  obtain ⟨-, -, hcub, -, M', hM', hneg', -, -, hline, -⟩ :=
    exists_birth_splitting hJ hb hP hPv hv hker
  obtain rfl := hM'.eq_of_isNegativeOn hM hneg'
  set t := v ⬝ᵥ v₀ with ht
  have he : v₀ = t • v := by
    have := hline v₀
    rwa [hPv₀, hMv₀, zero_add] at this
  have ht0 : t ≠ 0 := fun e ↦ by simp [he, e] at hv₀
  refine ⟨fun i ↦ by simp, J.cubic v₀ * t, ?_, ?_⟩
  · rw [Fin.snoc_last, ← smul_smul, ← he]
  · rw [he, hJ.cubic_smul]
    have : t ^ 3 * J.cubic v * t * J.cubic v = (t ^ 2 * J.cubic v) ^ 2 := by ring
    rw [this]
    positivity

end CobordismGeneral.Generation

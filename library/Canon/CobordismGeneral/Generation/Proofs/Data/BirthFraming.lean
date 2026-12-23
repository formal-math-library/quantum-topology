import Canon.CobordismGeneral.Generation.Proofs.Data.AxisShape
import Canon.CobordismGeneral.Generation.Proofs.Models.FrameProjection
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Open
import Canon.CobordismGeneral.Generation.Proofs.Steps.Reading

/-!
# The framing of a birth with a slope

At a birth of the indices `j` and `j + 1` with a slope the framing is that of the first `j` labels
on the negative directions and, last, the projection to the kernel of the row of the time before
the last: it needs no choice of a sign, its last vector is orthogonal to the others, and it can be
read at points of families.  With the slope along the axis the data of the birth have the shape of
an axis for this framing.

## Main definitions

* `CobordismGeneral.CriticalData.birthFraming J j`: the framing.

## Main results

* `CobordismGeneral.Generation.isReadable_birthFraming`, `linearIndependent_birthFraming`: the
  framing as parameters of the step.
* `CobordismGeneral.Generation.isAxisShape_birthFraming`: births with the slope along the axis
  have the shape of an axis for it.
-/

open Set Matrix Filter
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.CriticalData

open Generation (Coord rowDir)

variable {n : ℕ}

/-- The framing of a birth of indices `j` and `j + 1`: the first `j` framing rows and the
projection to the kernel of the row of the time before the last. -/
def birthFraming (J : CriticalData (n + 1)) (j : ℕ) : Fin (j + 1) → Coord (n + 1) :=
  Fin.snoc (J.framingRows j) ((J.framingProjection (j + 1) - J.framingProjection j) *ᵥ
    fun l ↦ J.slope (Pi.single l 1) (rowDir (Fin.last j)))

end CobordismGeneral.CriticalData

namespace CobordismGeneral.Generation

open CriticalData
open CobordismGeneral.Shear (lowerTimes)

variable {n j : ℕ}

/-- The kernel of a birth: a unit vector, fixed by the projection of the upper rank, with the
chosen projections of both ranks. -/
theorem exists_birth_kernel {J : CriticalData (n + 1)} (hJ : J.IsRegular) (hb : J.IsBirth j) :
    ∃ v : Coord (n + 1), v ⬝ᵥ v = 1 ∧ (∀ w, J.hessian v w = 0) ∧
      IsNegativeProjection J.hessianMatrix (j + 1) (J.framingProjection (j + 1)) ∧
      IsPositiveOff J.hessianMatrix (J.framingProjection (j + 1)) ∧
      IsNegativeProjection J.hessianMatrix j (J.framingProjection j) ∧
      IsNegativeOn J.hessianMatrix (J.framingProjection j) ∧
      J.framingProjection (j + 1) *ᵥ v = v ∧ J.framingProjection j *ᵥ v = 0 ∧
      (∀ w, J.framingProjection (j + 1) *ᵥ w = J.framingProjection j *ᵥ w + (v ⬝ᵥ w) • v) ∧
      LinearIndependent ℝ (J.framingRows j) := by
  obtain ⟨-, M, Q, -, hM, hneg, hQ, hpos, -⟩ := (isBirth_iff hJ).1 hb
  rw [framingProjection_eq hQ (Or.inr hpos), framingProjection_eq hM (Or.inl hneg)]
  obtain ⟨hlt, P, v₀, -, hP, -, hv₀, hker₀, -⟩ := id hb
  obtain ⟨s, hs, hsv⟩ := exists_smul_mem_unitVectors hv₀
  refine ⟨s • v₀, hsv, ?_⟩
  have hsymm : ∀ x y : Coord (n + 1), x ⬝ᵥ J.hessianMatrix *ᵥ y = J.hessian x y :=
    fun x y ↦ (hJ.hessian_eq x y).symm
  have hker : ∀ w, J.hessian (s • v₀) w = 0 := fun w ↦ by
    rw [hJ.hessian_eq, smul_dotProduct, hsymm, hker₀, smul_zero]
  have hHv : J.hessianMatrix *ᵥ (s • v₀) = 0 := funext fun l ↦ by
    have := (hJ.symm (Pi.single l 1) (s • v₀)).trans (hker _)
    simpa [hJ.hessian_eq, single_dotProduct] using this
  have hfix : Q *ᵥ (s • v₀) = s • v₀ := by
    refine (sub_eq_zero.1 ?_).symm
    by_contra h0
    refine (hpos _ (by rw [mulVec_sub, mulVec_mulVec, hQ.mul_self, sub_self]) h0).ne' ?_
    rw [mulVec_sub, mulVec_mulVec _ J.hessianMatrix Q, hQ.commute, ← mulVec_mulVec _ Q, hHv,
      mulVec_zero, sub_zero, dotProduct_zero]
  obtain ⟨-, -, -, hj, M', hM', -, -, hMv, hline, hlin⟩ :=
    exists_birth_splitting hJ (Or.inr ⟨j, j.lt_succ_self, hb⟩) hQ hfix hsv hker
  obtain rfl := hM.eq_of_isNegativeOn hM' hneg
  refine ⟨hker, hQ, hpos, hM, hneg, hfix, hMv, hline, ?_⟩
  have e : J.framingRows j = fun i : Fin j ↦ M' *ᵥ J.label (i.castLE (hj.trans n.le_succ)) :=
    funext fun i ↦ by
      rw [framingRows_eq (hj.trans n.le_succ), framingProjection_eq hM (Or.inl hneg)]
  rw [e]
  exact hlin

/-- The last vector of the framing is the row of the time before the last on the unit kernel
vector, times that vector. -/
theorem birthFraming_last {z : CriticalJet (n + 1)} {v : Coord (n + 1)}
    (hline : ∀ w, (ofJet z).framingProjection (j + 1) *ᵥ w =
      (ofJet z).framingProjection j *ᵥ w + (v ⬝ᵥ w) • v) :
    (ofJet z).birthFraming j (Fin.last j) =
      z.2.2.1 v (rowDir (Fin.last j)) • v := by
  rw [birthFraming, Fin.snoc_last, sub_mulVec, hline, add_sub_cancel_left]
  congr 1
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, ofJet]

/-- **The framing of a birth with slope is a framing**, and its last vector is orthogonal to the
others. -/
theorem linearIndependent_birthFraming (hn : 0 < n) (z : SymmetricJet (n + 1))
    (hb : (ofJet z.1).IsBirth j) (hs : (ofJet z.1).IsAxisSlope j) :
    LinearIndependent ℝ ((ofJet z.1).birthFraming j) ∧
      ∀ i : Fin j, (ofJet z.1).birthFraming j i.castSucc ⬝ᵥ
        (ofJet z.1).birthFraming j (Fin.last j) = 0 := by
  obtain ⟨v, hv, hker, hQ, -, hM, -, hQv, hMv, hline, hlin⟩ :=
    exists_birth_kernel (isRegular_ofJet z) hb
  have hj : j ≤ n := Nat.lt_succ_iff.1 hb.1
  have hrise : z.1.2.2.1 v (rowDir (Fin.last j)) ≠ 0 :=
    left_ne_zero_of_mul (hs.rising hj hn hQ hQv hv hker).ne'
  have hfix : ∀ i : Fin j, (ofJet z.1).framingRows j i ⬝ᵥ v = 0 := fun i ↦ by
    rw [framingRows_eq (hj.trans n.le_succ), hM.dotProduct_comm_mulVec, hMv, dotProduct_zero]
  refine ⟨?_, fun i ↦ by
    rw [birthFraming_last hline, dotProduct_smul, birthFraming, Fin.snoc_castSucc, hfix,
      smul_zero]⟩
  rw [birthFraming, linearIndependent_finSnoc]
  refine ⟨hlin, fun hmem ↦ ?_⟩
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have h₀ := congrArg (fun x : Coord (n + 1) ↦ x ⬝ᵥ v) hg
  have hlast : ((ofJet z.1).framingProjection (j + 1) - (ofJet z.1).framingProjection j) *ᵥ
      (fun l ↦ (ofJet z.1).slope (Pi.single l 1) (rowDir (Fin.last j))) =
        z.1.2.2.1 v (rowDir (Fin.last j)) • v := by
    rw [← birthFraming_last hline, birthFraming, Fin.snoc_last]
  simp only [sum_dotProduct, smul_dotProduct, hfix, Finset.sum_const_zero, hlast, hv,
    smul_eq_mul, mul_zero, mul_one] at h₀
  exact hrise h₀.symm

/-- **The framing of births with slope can be read.** -/
theorem isReadable_birthFraming (j : ℕ) :
    IsReadable (fun J : CriticalData (n + 1) ↦ J.IsBirth j ∧ J.IsAxisSlope j)
      fun J ↦ J.birthFraming j where
  isKernelDetermined := by
    refine IsKernelDetermined.and (fun z z' _ h₂ h₃ h₄ h ↦ ?_) (isKernelDetermined_isAxisSlope j)
    obtain ⟨hh, hl, hc⟩ := ofJet_agree h₂ h₃ h₄
    exact h.congr hh hl hc
  isKernelDetermined_value y z z' _ h₂ h₃ h₄ hy := by
    obtain ⟨hh, hl, -⟩ := ofJet_agree h₂ h₃ h₄
    have hs : (ofJet z').slope = (ofJet z).slope := by
      funext v
      simp only [ofJet, h₃]
    rw [← hy]
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [birthFraming, Fin.snoc_last, framingProjection, hessianMatrix, hh, hs]
    | cast i =>
      simp only [birthFraming, Fin.snoc_castSucc, CriticalData.framingRows, framingProjection,
        hessianMatrix, hh, hl]
  continuousOn := by
    refine continuousOn_pi.2 fun i ↦ ?_
    induction i using Fin.lastCases with
    | cast i =>
      simp only [birthFraming, Fin.snoc_castSucc]
      exact (isContinuousFamily_ofJet.continuousOn_framingRows i).mono
        fun _ h ↦ Or.inr (Or.inl h.1)
    | last =>
      simp only [birthFraming, Fin.snoc_last]
      refine (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
        (((isContinuousFamily_ofJet.continuousOn_framingProjection fun z hz ↦ ?_).sub
          (isContinuousFamily_ofJet.continuousOn_framingProjection fun z hz ↦ ?_)).prodMk
            (Continuous.continuousOn ?_))
      · obtain ⟨_, _, Q, _, -, -, hQ, hpos, -⟩ := (isBirth_iff (isRegular_ofJet z)).1 hz.1
        exact ⟨Q, hQ, Or.inr hpos⟩
      · obtain ⟨_, M, _, _, hM, hneg, -⟩ := (isBirth_iff (isRegular_ofJet z)).1 hz.1
        exact ⟨M, hM, Or.inl hneg⟩
      · simp only [ofJet]
        fun_prop

/-- The lower rows of a jet. -/
def lowerRows (z : CriticalJet (n + 1)) : Coord (n + 1) →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i.castSucc).comp z.2.2.1

/-- The lower rows are the lower times of the slope. -/
theorem lowerRows_apply (z : CriticalJet (n + 1)) (u : Coord (n + 1)) (i : Fin n) :
    lowerRows z u i = z.2.2.1 u i.castSucc :=
  rfl

/-- Above dimension one the rows of the lower rows are the rows. -/
theorem lowerTimes_lowerRows (hn : 0 < n) (z : CriticalJet (n + 1)) (u : Coord (n + 1))
    {k : ℕ} (i : Fin k) :
    lowerTimes (lowerRows z u) (rowDir i) = z.2.2.1 u (rowDir i) := by
  obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.2 (rowDir_ne_last_of_pos hn i)
  simp [← hr, lowerRows_apply]

/-- The earlier vectors of the framing of a birth are the labels projected to the negative
directions. -/
theorem birthFraming_castSucc {J : CriticalData (n + 1)} (hj : j ≤ n + 1) (i : Fin j) :
    J.birthFraming j i.castSucc = J.framingProjection j *ᵥ J.label (i.castLE hj) := by
  rw [birthFraming, Fin.snoc_castSucc, framingRows_eq hj]

/-- The projections to the framing of a birth and to its earlier vectors are those of the
Hessian. -/
theorem frameProjection_birthFraming (hn : 0 < n) (z : SymmetricJet (n + 1))
    (hb : (ofJet z.1).IsBirth j) (hs : (ofJet z.1).IsAxisSlope j) :
    let B : FramingSpace (j + 1) (n + 1) := ⟨_, (linearIndependent_birthFraming hn z hb hs).1⟩
    (∀ u, frameProjection (initVectors B) u = (ofJet z.1).framingProjection j *ᵥ u) ∧
      ∀ u, frameProjection B.1 u = (ofJet z.1).framingProjection (j + 1) *ᵥ u := by
  intro B
  set J := ofJet z.1
  obtain ⟨v, -, -, hQ, -, hM, -, hQv, hMv, hline, -⟩ :=
    exists_birth_kernel (isRegular_ofJet z) hb
  have hinit : ∀ i : Fin j, B.1 i.castSucc = J.framingProjection j *ᵥ J.label (i.castLE _) :=
    birthFraming_castSucc ((Nat.lt_succ_iff.1 hb.1).trans n.le_succ)
  refine ⟨frameProjection_eq_mulVec hM (linearIndependent_initVectors B) fun i ↦ ?_,
    frameProjection_eq_mulVec hQ B.2 fun i ↦ ?_⟩
  · change J.framingProjection j *ᵥ B.1 i.castSucc = B.1 i.castSucc
    rw [hinit, mulVec_mulVec, hM.mul_self]
  · induction i using Fin.lastCases with
    | last =>
      rw [show B.1 (Fin.last j) = _ from birthFraming_last hline, mulVec_smul, hQv]
    | cast i =>
      rw [hline, hinit, mulVec_mulVec, hM.mul_self, ← hM.dotProduct_comm_mulVec v, hMv,
        zero_dotProduct, zero_smul, add_zero]

/-- The Hessian and the labels of a birth with the slope along the axis split along its
framing. -/
theorem isBirthSplitting_birthFraming (hn : 0 < n) (z : SymmetricJet (n + 1))
    (hb : (ofJet z.1).IsBirth j) (hs : (ofJet z.1).IsAxisSlope j) :
    IsBirthSplitting ⟨_, (linearIndependent_birthFraming hn z hb hs).1⟩ z.1.1 z.1.2.2.2 := by
  set J := ofJet z.1
  have hJ : J.IsRegular := isRegular_ofJet z
  obtain ⟨hP, hP'⟩ := frameProjection_birthFraming hn z hb hs
  obtain ⟨v, -, hker, -, hpos, hM, hneg, -, -, hline, -⟩ := exists_birth_kernel hJ hb
  refine ⟨(linearIndependent_birthFraming hn z hb hs).2, z.2, fun w ↦ ?_, fun u w ↦ ?_,
    fun u hu ↦ ?_, fun u hu hu0 ↦ ?_, fun i ↦ ?_⟩
  · change z.1.1 (J.birthFraming j (Fin.last j)) w = 0
    rw [show J.birthFraming j (Fin.last j) = _ from birthFraming_last hline, map_smul]
    exact (congrArg (z.1.2.2.1 v (rowDir (Fin.last j)) • ·) (hker w)).trans (smul_zero _)
  · rw [hP, hP]
    refine (hJ.hessian_eq _ _).trans ?_
    rw [hM.dotProduct_comm_mulVec, mulVec_mulVec _ (J.framingProjection j), ← hM.commute,
      ← mulVec_mulVec, mulVec_sub (J.framingProjection j), mulVec_mulVec, hM.mul_self,
      sub_self, mulVec_zero, dotProduct_zero]
  · rw [hP] at hu ⊢
    exact (hJ.hessian_eq _ _).trans_lt (hneg _ (by rw [mulVec_mulVec, hM.mul_self]) hu)
  · exact (hpos u (by rw [← hP', frameProjection_eq_zero_of_rows hu]) hu0).trans_eq
      (hJ.hessian_eq u u).symm
  · rw [hP]
    exact (birthFraming_castSucc ((Nat.lt_succ_iff.1 hb.1).trans n.le_succ) i).symm

/-- A birth with the slope along the axis has a vector in the span of its framing which the last
vector and the label of the axis see positively and the earlier labels do not see. -/
theorem exists_orientation_birthFraming (hn : 0 < n) (z : SymmetricJet (n + 1))
    (hb : (ofJet z.1).IsBirth j) (hs : (ofJet z.1).IsAxisSlope j) :
    let B : FramingSpace (j + 1) (n + 1) := ⟨_, (linearIndependent_birthFraming hn z hb hs).1⟩
    ∃ x, frameProjection B.1 x = x ∧
      (∀ i : Fin j, z.1.2.2.2 (labelIndex B i.castSucc) ⬝ᵥ x = 0) ∧
        0 < B.1 (Fin.last j) ⬝ᵥ x ∧ 0 < z.1.2.2.2 (labelIndex B (Fin.last j)) ⬝ᵥ x := by
  intro B
  set J := ofJet z.1
  have hJ : J.IsRegular := isRegular_ofJet z
  obtain ⟨-, hP'⟩ := frameProjection_birthFraming hn z hb hs
  obtain ⟨v, hv, hker, hQ, -, -, -, hQv, -, hline, -⟩ := exists_birth_kernel hJ hb
  set a := z.1.2.2.1 v (rowDir (Fin.last j))
  have hrise : 0 < a * J.cubic v := hs.rising (Nat.lt_succ_iff.1 hb.1) hn hQ hQv hv hker
  obtain ⟨_, M', Q', x, hM', hneg', hQ', hpos', -, hx, hzero, hone, hcub⟩ :=
    (isBirth_iff hJ).1 hb
  rw [← framingProjection_eq hQ' (Or.inr hpos'), hline] at hx
  rw [← framingProjection_eq hM' (Or.inl hneg')] at hcub
  have hxv : x - J.framingProjection j *ᵥ x = (v ⬝ᵥ x) • v := by
    nth_rw 1 [← hx]
    exact add_sub_cancel_left _ _
  rw [hxv, hJ.cubic_smul] at hcub
  refine ⟨x, ?_, hzero, ?_, hone ▸ one_pos⟩
  · rw [hP', hline, hx]
  · rw [show B.1 (Fin.last j) = a • v from birthFraming_last hline, smul_dotProduct, smul_eq_mul]
    have e : (a * (v ⬝ᵥ x)) * ((v ⬝ᵥ x) * J.cubic v) ^ 2 =
        (v ⬝ᵥ x) ^ 3 * J.cubic v * (a * J.cubic v) := by ring
    have hp : 0 < (v ⬝ᵥ x) ^ 3 * J.cubic v * (a * J.cubic v) := mul_pos hcub hrise
    rw [← e] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg _)

/-- The rows weighed by the cubic coefficient pair positively on the vectors of the axis in the
cone. -/
theorem timedRow_cubicRows_pos (hn : 0 < n) (z : SymmetricJet (n + 1))
    {B : FramingSpace (j + 1) (n + 1)} (hj : j ≤ n) (hs : (ofJet z.1).IsAxisSlope j)
    {v : Coord (n + 1)}
    (hQ : IsNegativeProjection (ofJet z.1).hessianMatrix (j + 1)
      ((ofJet z.1).framingProjection (j + 1)))
    (hQv : (ofJet z.1).framingProjection (j + 1) *ᵥ v = v) (hv : v ⬝ᵥ v = 1)
    (hker : ∀ w, (ofJet z.1).hessian v w = 0)
    (hlast : B.1 (Fin.last j) = z.1.2.2.1 v (rowDir (Fin.last j)) • v)
    (ha0 : z.1.2.2.1 v (rowDir (Fin.last j)) ≠ 0)
    (hP' : ∀ u, frameProjection B.1 u = (ofJet z.1).framingProjection (j + 1) *ᵥ u)
    {u : Coord (n + 1)} (hu : u ≠ 0) (hH : z.1.1 u u ≤ 0)
    (ht : ∀ i : Fin (j + 1), n + i < j + 1 →
      cubicRows B z.1.2.2.2 ((ofJet z.1).cubic v / z.1.2.2.1 v (rowDir (Fin.last j)) ^ 3) i ⬝ᵥ
        u = 0)
    (hor : (∀ r : Fin n, (r : ℕ) + 1 = n → lowerRows z.1 u r = 0) ∨
      frameProjection B.1 u = u ∧
        ∀ i : Fin j, alignedRows B z.1.2.2.2 i.castSucc ⬝ᵥ u = 0) :
    0 < lowerRows z.1 u ⬝ᵥ timedRow
      (cubicRows B z.1.2.2.2 ((ofJet z.1).cubic v / z.1.2.2.1 v (rowDir (Fin.last j)) ^ 3)) u := by
  set J := ofJet z.1
  set a := z.1.2.2.1 v (rowDir (Fin.last j)) with ha
  have haxis : ∀ u, birthAxis (lowerRows z.1) u = z.1.2.2.1 u (rowDir (Fin.last j)) := fun u ↦ by
    rw [birthAxis_eq_rowDir, lowerTimes_lowerRows hn]
  have hlastC : cubicRows B z.1.2.2.2 (J.cubic v / a ^ 3) (Fin.last j) = J.cubic v • v := by
    rw [cubicRows, Fin.snoc_last, hlast, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul,
      smul_eq_mul, mul_one, smul_smul]
    congr 1
    field_simp
  have hrowC : ∀ i : Fin j, cubicRows B z.1.2.2.2 (J.cubic v / a ^ 3) i.castSucc =
      J.framingProjection (j + 1) *ᵥ J.label (i.castLE (hj.trans n.le_succ)) := fun i ↦ by
    rw [cubicRows, Fin.snoc_castSucc, hP']
    rfl
  have htimed : J.IsTimed hj (J.framingProjection (j + 1)) u := by
    intro i hi
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last j by
      rintro rfl
      simp only [Fin.val_last] at hi
      omega)
    have e := ht i.castSucc hi
    rw [hrowC] at e
    exact e
  have hpair : 0 < J.birthPairing hj (J.framingProjection (j + 1)) v u := by
    refine (hs hj hn _ v hQ hQv hv hker).1 u hu hH htimed
      (hor.imp (fun h0 ↦ ?_) fun h0 ↦ ?_)
    · have e := haxis u
      rw [birthAxis_apply (lowerRows z.1) u (r := ⟨n - 1, by omega⟩) (by simp only; omega),
        h0 _ (by simp only; omega)] at e
      exact e.symm
    · exact ⟨(hP' u).symm.trans h0.1, fun i ↦ by
        have e := h0.2 i
        rw [alignedRows_castSucc, hP'] at e
        exact e⟩
  refine hpair.trans_eq ?_
  rw [dotProduct_timedRow hn _ _ u ht, Fin.sum_univ_castSucc, birthPairing]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · rw [hrowC, lowerTimes_lowerRows hn]
    rfl
  · rw [hlastC, lowerTimes_lowerRows hn, smul_dotProduct, smul_eq_mul]
    change z.1.2.2.1 u _ * _ = _
    ring

/-- The data of a birth with the slope along the axis split along their framing, and the rows
weighed by the cubic coefficient of their cubic term on the kernel pair positively on the vectors
of the axis in the cone. -/
theorem exists_isBirthSplitting (hn : 0 < n) (z : SymmetricJet (n + 1))
    (hb : (ofJet z.1).IsBirth j) (hs : (ofJet z.1).IsAxisSlope j) :
    let B : FramingSpace (j + 1) (n + 1) := ⟨_, (linearIndependent_birthFraming hn z hb hs).1⟩
    ∃ d, 0 < d ∧ IsBirthSplitting B z.1.1 z.1.2.2.2 ∧
      (∃ x, frameProjection B.1 x = x ∧
        (∀ i : Fin j, z.1.2.2.2 (labelIndex B i.castSucc) ⬝ᵥ x = 0) ∧
          0 < B.1 (Fin.last j) ⬝ᵥ x ∧ 0 < z.1.2.2.2 (labelIndex B (Fin.last j)) ⬝ᵥ x) ∧
      (∀ r : Fin n, (r : ℕ) + 1 = n →
        lowerRows z.1 (B.1 (Fin.last j)) r = B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j)) ∧
      ∀ u, u ≠ 0 → z.1.1 u u ≤ 0 →
        (∀ i : Fin (j + 1), n + i < j + 1 → cubicRows B z.1.2.2.2 d i ⬝ᵥ u = 0) →
        ((∀ r : Fin n, (r : ℕ) + 1 = n → lowerRows z.1 u r = 0) ∨
          frameProjection B.1 u = u ∧
            ∀ i : Fin j, alignedRows B z.1.2.2.2 i.castSucc ⬝ᵥ u = 0) →
          0 < lowerRows z.1 u ⬝ᵥ timedRow (cubicRows B z.1.2.2.2 d) u := by
  intro B
  set J := ofJet z.1
  have hJ : J.IsRegular := isRegular_ofJet z
  obtain ⟨v, hv, hker, hQ, -, -, -, hQv, -, hline, -⟩ := exists_birth_kernel hJ hb
  have hj : j ≤ n := Nat.lt_succ_iff.1 hb.1
  set a := z.1.2.2.1 v (rowDir (Fin.last j)) with ha
  have hlast : B.1 (Fin.last j) = a • v := birthFraming_last hline
  have hrise : 0 < a * J.cubic v := hs.rising hj hn hQ hQv hv hker
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hrise.ne'
  have hd : 0 < J.cubic v / a ^ 3 := by
    have h4 : 0 < a ^ 4 := by positivity
    have e : a * J.cubic v / a ^ 4 = J.cubic v / a ^ 3 := by field_simp
    exact e ▸ div_pos hrise h4
  obtain ⟨-, hP'⟩ := frameProjection_birthFraming hn z hb hs
  have haxis : ∀ u, birthAxis (lowerRows z.1) u = z.1.2.2.1 u (rowDir (Fin.last j)) := fun u ↦ by
    rw [birthAxis_eq_rowDir, lowerTimes_lowerRows hn]
  refine ⟨J.cubic v / a ^ 3, hd, isBirthSplitting_birthFraming hn z hb hs,
    exists_orientation_birthFraming hn z hb hs,
    fun r hr ↦ ?_, fun u hu hH ht hor ↦ ?_⟩
  · have e : birthAxis (lowerRows z.1) (B.1 (Fin.last j)) = lowerRows z.1 (B.1 (Fin.last j)) r :=
      birthAxis_apply _ _ hr
    rw [← e, haxis, hlast, map_smul, Pi.smul_apply, smul_eq_mul, smul_dotProduct,
      dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]
  · exact timedRow_cubicRows_pos hn z hj hs hQ hQv hv hker hlast ha0 hP' hu hH ht hor

/-- **Births with the slope along the axis have the shape of an axis**, for their framing. -/
theorem isAxisShape_birthFraming (hn : 0 < n) (z : SymmetricJet (n + 1))
    (hb : (ofJet z.1).IsBirth j) (hs : (ofJet z.1).IsAxisSlope j) :
    IsAxisShape ⟨_, (linearIndependent_birthFraming hn z hb hs).1⟩ (lowerRows z.1) z.1.1
      z.1.2.2.2 := by
  obtain ⟨_, hd, hsplit, horient, hlast, hslope⟩ := exists_isBirthSplitting hn z hb hs
  exact hsplit.isAxisShape hd horient hlast hslope

end CobordismGeneral.Generation

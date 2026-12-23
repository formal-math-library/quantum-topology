/-
The quadratic functional that a constant makes of the interaction of a weighted algebra.
-/
import Canon.Lemmas.FieldTheory.BV.ProperSupport
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Support
import Canon.Lemmas.FieldTheory.WeightedAlgebra.ScaleOperator

/-!
# The bracket with a constant as a quadratic functional

## Main results

* `BVTheory.WeightedAlgebra.TranslationGhosts.ghostTerm_insertField`: the quadratic functional of a
  constant is the pairing with the bracket with it.
-/

open scoped Manifold ContDiff Matrix Topology
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables
open MeasureTheory Set

noncomputable section

namespace BVTheory.WeightedAlgebra.TranslationGhosts

variable {n : ℕ} {A : WeightedAlgebra (n + 1)} (G : A.TranslationGhosts) (i : Fin (n + 1))

/-- The product with a constant and the pairing. -/
theorem pairing_mul_ghostMatrix (b c : Fin A.size) :
    (Matrix.of A.pairingConst * G.ghostMatrix i) b c = ∑ e, G.ghost i e * A.tripleForm e b c := by
  simp only [Matrix.mul_apply, ghostMatrix, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : G.ghost i e = 0
  · simp [he]
  · have h := A.tripleCounit_swap_left e b c
    rw [G.degree_ghost i e he, zero_mul, zpow_zero, _root_.one_mul, tripleCounit_eq] at h
    simp only [tripleForm, pairingConst, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_mul .. |>.trans <|
      Finset.sum_congr rfl fun a _ => by ring

/-- The product with a constant is its own transpose. -/
theorem transpose_ghostMatrix_mul_pairing :
    (G.ghostMatrix i)ᵀ * .of A.pairingConst = .of A.pairingConst * G.ghostMatrix i := by
  ext b c
  rw [pairing_mul_ghostMatrix]
  simp only [← sum_pairingConst_mul, Matrix.mul_apply, ghostMatrix, Matrix.transpose_apply,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases he : G.ghost i e = 0
  · simp [he]
  · rw [WeightedAlgebra.parity, G.degree_ghost i e he]
    ring

/-- The product with a constant may be moved from one side of the pairing to the other. -/
theorem pairingForm_ghostMatrix (v w : Fin A.size → ℝ) :
    A.pairingForm (G.ghostMatrix i *ᵥ v) w = A.pairingForm v (G.ghostMatrix i *ᵥ w) := by
  have e : ∀ v w, A.pairingForm v w = v ⬝ᵥ Matrix.of A.pairingConst *ᵥ w := fun v w =>
    Matrix.toLinearMap₂'_apply' _ _ _
  rw [e, e, Matrix.mulVec_mulVec, ← transpose_ghostMatrix_mul_pairing, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]

/-- **Integration by parts** for the bracket with a constant. -/
theorem integral_pairingForm_ghostOp {u v : Rn (n + 1) → Fin A.size → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) :
    ∫ x, A.pairingForm (G.ghostOp i u x) (v x) = -∫ x, A.pairingForm (u x) (G.ghostOp i v x) := by
  let L := (G.ghostMatrix i).mulVecLin.toContinuousLinearMap
  have h := integral_firstOrder A.pairingForm (Pi.single 0 (-L)) hu huc hv
  have e : ∀ x, firstOrder (Pi.single 0 (-L)) (.id ℝ _) u x = G.ghostOp i u x := fun x =>
    (Finset.sum_eq_single 0 (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_apply])
      (by simp)).trans (by rw [Pi.single_eq_same]; rfl)
  simp only [e] at h
  rw [h]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))
  refine (Finset.sum_eq_single 0 (fun l _ hl => ?_) (by simp)).trans ?_
  · rw [Pi.single_eq_of_ne hl, zero_apply, map_zero, zero_apply]
  · rw [Pi.single_eq_same]
    show A.pairingForm (-(G.ghostMatrix i *ᵥ u x)) _ = A.pairingForm _ (-(G.ghostMatrix i *ᵥ _))
    rw [map_neg, map_neg, neg_apply, pairingForm_ghostMatrix]

/-- The derivative in the first place of a product of two fields. -/
theorem slotDeriv_parity_insertField {u : Rn (n + 1) → Fin A.size → ℝ} (hu : ContDiff ℝ ∞ u)
    {v : Kernel A.fields 1} (hv : IsSmoothKernel v) (e x : Rn (n + 1)) (c d : Fin A.size) :
    slotDeriv 0 e (BVTheory.parity (insertField u v)) (fun _ => x) ![c, d] =
      (-1) ^ (A.degree c + A.degree d) * (fderiv ℝ u x e c * v (fun _ => x) fun _ => d) := by
  have hw : IsSmoothKernel (BVTheory.parity (insertField u v)) :=
    (isSmoothKernel_insertField (contMDiff_iff_contDiff.2 hu) hv).parity
  have hw' := isSmoothKernel_iff_contDiff.1 hw
  rw [slotDeriv_apply _ _ hw', ← DifferentiableAt.lineDeriv_eq_fderiv
    ((contDiff_pi.1 hw' _).differentiable (by simp) _), lineDeriv]
  have hd : A.fields.wordDegree ![c, d] = A.degree c + A.degree d - 2 := by
    show ∑ j, (A.degree (![c, d] j) - 1) = _
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have he : ∀ t : ℝ, BVTheory.parity (insertField u v)
      ((fun _ => x) + t • (Pi.single 0 e : Fin (1 + 1) → Rn (n + 1))) ![c, d] =
        ((-1) ^ (A.degree c + A.degree d) * v (fun _ => x) fun _ => d) * u (x + t • e) c :=
      fun t => by
    have e1 : ((fun _ => x) + t • (Pi.single 0 e : Fin (1 + 1) → Rn (n + 1))) ∘ Fin.natAdd 1 =
        fun _ : Fin 1 => x := funext fun j => by simp [Subsingleton.elim j 0]
    have e2 : (![c, d] : Fin (1 + 1) → Fin A.size) ∘ Fin.natAdd 1 = fun _ : Fin 1 => d :=
      funext fun j => by rw [Subsingleton.elim j 0]; rfl
    show (-1) ^ A.fields.wordDegree ![c, d] * (u _ _ * v _ _) = _
    rw [e1, e2, hd, zpow_sub₀ (by norm_num)]
    simp
    ring
  have hl : deriv (fun t : ℝ => u (x + t • e) c) 0 = fderiv ℝ u x e c :=
    ((hasFDerivAt_pi'.1 (hu.differentiable (by simp) x).hasFDerivAt c).hasLineDerivAt e).deriv
  simp only [he]
  rw [deriv_const_mul_field, hl]
  ring

/-- The pairing with the bracket with a constant in terms of the products of three elements. -/
theorem pairingForm_ghostOp (u : Rn (n + 1) → Fin A.size → ℝ) (x : Rn (n + 1))
    (w : Fin A.size → ℝ) : A.pairingForm (G.ghostOp i u x) w =
      -∑ c, ∑ d, (∑ b, G.ghost i b * A.tripleForm b c d) * (partialDeriv 0 u x c * w d) := by
  show A.pairingForm (-(G.ghostMatrix i *ᵥ partialDeriv 0 u x)) w = _
  rw [map_neg, neg_apply, pairingForm_ghostMatrix, neg_inj]
  refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
  rw [Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, pairing_mul_ghostMatrix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- **The quadratic functional of a constant** is minus the pairing with the bracket with it, on
products of two fields of which one has compact support. -/
theorem ghostTerm_insertField {u : Rn (n + 1) → Fin A.size → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {v : Kernel A.fields 1} (hv : IsSmoothKernel v) :
    G.ghostTerm i 2 (insertField u v) =
      -∫ x, A.pairingForm (u x) (G.ghostOp i (fun y c => v (fun _ => y) fun _ => c) x) := by
  have hw : IsSmoothKernel (insertField u v) :=
    isSmoothKernel_insertField (contMDiff_iff_contDiff.2 hu) hv
  let g : Fin A.size → ℝ := fun a => -G.ghost i a
  let w := BVTheory.parity (insertField u v)
  have hw' : IsSmoothKernel w := hw.parity
  have hs : IsSmoothKernel (insertField (fun _ => g) w) :=
    isSmoothKernel_insertField contMDiff_const hw'
  let F : Functional A.fields 3 := interaction A.theory 3
  have hF : IsDistribution F := isDistribution_interaction A.theory 3
  have hloc := isLocalFunctional_interaction A.theory 3
  have hsu : ∀ x ∈ tsupport (insertField (fun _ => g) w), x 1 ∈ tsupport u := fun x hx =>
    (tsupport_insertField_subset _ _ (tsupport_parity_subset _
      (tsupport_insertField_subset _ _ hx).2)).1
  have hadm : IsAdmissible F (insertField (fun _ => g) w) :=
    (hasProperSupport_iff_isAdmissible hF).1 (hasProperSupport_of_isLocalFunctional hloc) 1 _ hs
      ⟨_, huc, hsu⟩
  obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff (n := n + 1) huc
  have ht := hs.isTestKernel_mul_fun (contMDiff_powerCutoff hχ 3)
    (isCompact_tsupport_powerCutoff hχc 3)
  have e1 : G.ghostTerm i 2 (insertField u v) =
      actionTerm A.theory 2 (powerCutoff χ 3 • insertField (fun _ => g) w) := by
    refine (onSmooth_apply _ hw).trans ((hF.apply_mul_fun_of_isAdmissible hadm
      (contMDiff_powerCutoff hχ 3) fun x hx => ?_).symm.trans (interaction_apply _ le_rfl ht))
    refine powerCutoff_eventuallyEq_one fun j => ?_
    rw [eq_of_isLocalFunctional hloc hx.2 j 1]
    exact h1 _ (hsu x hx.1)
  have e2 : ∀ (j : Fin 3) (e x : Rn (n + 1)),
      slotDeriv j e (powerCutoff χ 3 • insertField (fun _ => g) w) (fun _ => x) =
        slotDeriv j e (insertField (fun _ => g) w) (fun _ => x) := fun j e x => by
    have he : powerCutoff χ 3 • insertField (fun _ => g) w =ᶠ[𝓝 fun _ => x]
        insertField (fun _ => g) w := by
      by_cases hx : x ∈ tsupport u
      · have hx1 : powerCutoff χ 3 =ᶠ[𝓝 fun _ => x] 1 :=
          powerCutoff_eventuallyEq_one fun _ => h1 x hx
        filter_upwards [hx1] with y hy
        simp [hy]
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsu _ h)] with y hy
        simp [hy]
    rw [slotDeriv, slotDeriv, he.fderiv_eq]
  rw [e1, ← G.integral_pairingForm_ghostOp i hu huc
    (contMDiff_iff_contDiff.1 hv.contMDiff_const_slot)]
  refine (congrArg Neg.neg (A.pairingFunctional_two ht)).trans ?_
  simp only [e2]
  have hv' := contMDiff_iff_contDiff.1 hv.contMDiff_const_slot
  have hi : ∀ c d, Integrable fun x => partialDeriv 0 u x c * v (fun _ => x) fun _ => d :=
    fun c d => (((contDiff_pi.1 (contDiff_partialDeriv hu 0) c).continuous.mul
      (contDiff_pi.1 hv' d).continuous).integrable_of_hasCompactSupport
        ((huc.fderiv_apply ℝ _).comp_left (g := fun y : Fin A.size → ℝ => y c) rfl).mul_right)
  have e3 := slotDeriv_insertField g (firstVector n) (isSmoothKernel_iff_contDiff.1 hw')
  have e4 : ∀ x b c d, slotDeriv (E := A.fields) (0 : Fin 3) (firstVector n)
      (insertField (fun _ => g) w) (fun _ => x) ![b, c, d] = 0 := fun x b c d =>
    congrFun (congrFun e3.1 _) _
  have e5 : ∀ x b c d, slotDeriv (E := A.fields) (1 : Fin 3) (firstVector n)
      (insertField (fun _ => g) w) (fun _ => x) ![b, c, d] = -G.ghost i b *
        ((-1) ^ (A.degree c + A.degree d) * (partialDeriv 0 u x c * v (fun _ => x) fun _ => d)) :=
    fun x b c d => by
    have hα : (![b, c, d] : Fin (1 + 2) → Fin A.size) ∘ Fin.natAdd 1 = ![c, d] :=
      funext fun j => by fin_cases j <;> rfl
    refine (congrFun (congrFun (e3.2 0) _) _).trans (congrArg (-G.ghost i b * ·) ?_)
    rw [hα]
    exact slotDeriv_parity_insertField hu hv _ _ _ _
  simp only [e4, e5, integral_zero, mul_zero, zero_sub, integral_const_mul, pairingForm_ghostOp,
    integral_neg, neg_inj]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (hi c d).const_mul _]
  simp only [integral_finsetSum _ fun d _ => (hi _ d).const_mul _, integral_const_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ => ?_))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  set I := ∫ x, partialDeriv 0 u x c * v (fun _ => x) fun _ => d
  by_cases hb : G.ghost i b * A.tripleForm b c d = 0
  · linear_combination (A.weight b * (-1) ^ (A.degree c + A.degree d) * I - I) * hb
  · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (right_ne_zero_of_mul (right_ne_zero_of_mul hb))
    have h0 := left_ne_zero_of_mul hb
    have h2 := not_not.1 fun h => right_ne_zero_of_mul ha (A.counit_mul_eq_zero h)
    have h3 := A.degree_mul b c a (left_ne_zero_of_mul ha)
    rw [G.degree_ghost i b h0, zero_add] at h3
    rw [G.weight_ghost i b h0, h3, h2]
    norm_num
    ring

end BVTheory.WeightedAlgebra.TranslationGhosts

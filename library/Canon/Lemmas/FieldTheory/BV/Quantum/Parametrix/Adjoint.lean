/-
The Laplacian of a gauge fixing, its transpose and the pairing.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LinearTranspose
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.OperatorForm
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.PairingMap

/-!
# The Laplacian and the pairing

The differential is skew and the gauge fixing operator self adjoint for the pairing, so their
commutator `D` is self adjoint.  Hence the fibre maps given by the pairing and by the coevaluation
exchange `D` and its transpose `D'`: `D' Ω = Ω D` and `D C = C D'`.

## Main definitions and results

* `BVTheory.coevaluationMap`: the fibre map of the coevaluation.
* `BVTheory.GaugeFixing.pairing_laplacian`: self adjointness.
* `BVTheory.GaugeFixing.transpose_laplacian_pairingMap`,
  `BVTheory.GaugeFixing.laplacian_coevaluationMap`: the exchange.
* `BVTheory.IsExchanging`: maps exchanging the degrees `p` and `1 - p`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

section Exchanging

variable {E : FieldBundle n M} {A B C : FieldOp E}

/-- A map **exchanges the degrees** `p` and `1 - p`: a component of a value depends only on the
components of the complementary degree. -/
def IsExchanging (A : FieldOp E) : Prop :=
  ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ a x,
    (∀ y c, E.degree c + E.degree a = 1 → u y c = 0) → A u x a = 0

/-- A map of degree zero before an exchanging one. -/
theorem IsExchanging.comp_homogeneous (hA : IsExchanging A) (hB : IsHomogeneousFieldMap 0 B)
    (hB' : IsProperFieldMap B) : IsExchanging (A ∘ B : FieldOp E) := fun u hu a x h =>
  hA _ (hB'.contMDiff_apply hu) a x fun y c hc =>
    hB u hu c y fun z b hb => h z b (by omega)

/-- A map of degree zero after an exchanging one. -/
theorem IsExchanging.homogeneous_comp (hA : IsExchanging A) (hB : IsHomogeneousFieldMap 0 B)
    (hA' : IsProperFieldMap A) : IsExchanging (B ∘ A : FieldOp E) := fun u hu a x h =>
  hB _ (hA'.contMDiff_apply hu) a x fun y c hc =>
    hA u hu c y fun z b hb => h z b (by omega)

/-- Three exchanging maps exchange. -/
theorem IsExchanging.comp_comp (hA : IsExchanging A) (hB : IsExchanging B) (hC : IsExchanging C)
    (hB' : IsProperFieldMap B) (hC' : IsProperFieldMap C) :
    IsExchanging (A ∘ B ∘ C : FieldOp E) := fun u hu a x h =>
  hA _ (hB'.contMDiff_apply (hC'.contMDiff_apply hu)) a x fun y c hc =>
    hB _ (hC'.contMDiff_apply hu) c y fun z b hb => hC u hu b z fun w e he => h w e (by omega)

/-- Sums of exchanging maps. -/
theorem IsExchanging.add (hA : IsExchanging A) (hB : IsExchanging B) : IsExchanging (A + B) :=
  fun u hu a x h => by simp [hA u hu a x h, hB u hu a x h]

/-- Multiples of exchanging maps. -/
theorem IsExchanging.const_smul (hA : IsExchanging A) (c : ℝ) : IsExchanging (c • A) :=
  fun u hu a x h => by simp [hA u hu a x h]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The transpose of an exchanging map exchanges. -/
theorem IsExchanging.transpose (hA : IsExchanging A) (hμ : IsSmoothPositiveDensity n μ)
    (h : IsTransposePair μ A B) : IsExchanging B := by
  classical
  intro v hv a x hvz
  have hsingle : ∀ {u : M → Fin E.size → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun x b => if b = a then u x b else 0 := fun hu =>
    contMDiff_pi_space.2 fun b => by
      by_cases hb : b = a
      · simp only [if_pos hb]
        exact contMDiff_pi_space.1 hu b
      · simp only [if_neg hb]
        exact contMDiff_const
  have h0 : (fun x b => if b = a then B v x b else 0) = (0 : M → Fin E.size → ℝ) := by
    refine eq_of_forall_test_integral_eq hμ (hsingle (h.right.contMDiff_apply hv)) contMDiff_const
      fun u hu huc => ?_
    have huc' : HasCompactSupport fun x b => if b = a then u x b else 0 :=
      huc.mono fun y hy h0 => hy (funext fun b => by simp [h0])
    have he := h.exists_integral_eq huc' (fun x b => if b = a then u x b else 0) v (hsingle hu)
      subset_rfl hv
    refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
      (he.symm.trans (integral_congr_ae (.of_forall fun y => ?_)))
    · exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    · refine (Finset.sum_eq_zero fun b _ => ?_).trans
        (Finset.sum_eq_zero fun b _ => by simp).symm
      by_cases hb : E.degree b + E.degree a = 1
      · rw [hvz y b hb, mul_zero]
      · rw [hA _ (hsingle hu) b y fun z c hc => if_neg fun hca => hb (by subst hca; omega),
          zero_mul]
  simpa using congrFun (congrFun h0 x) a

end Exchanging

variable [MeasurableSpace M]

/-- The map of the fibres given by the coevaluation. -/
def coevaluationMap (T : ClassicalTheory n M) : FieldOp T.bundle :=
  fun w x a => ∑ b, T.coevaluation x a b * w x b

variable {T : ClassicalTheory n M}

/-- The fibre map of the coevaluation is symmetric. -/
theorem sum_coevaluationMap_mul (u v : M → Fin T.bundle.size → ℝ) (x : M) :
    ∑ a, coevaluationMap T u x a * v x a = ∑ a, u x a * coevaluationMap T v x a := by
  simp only [coevaluationMap, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [T.toPairedBundle.coevaluation_swap x a b]
  ring

/-- The coevaluation followed by the pairing is the projection to the fields. -/
theorem coevaluationMap_pairingMap (w : M → Fin T.bundle.size → ℝ) :
    coevaluationMap T (pairingMap T w) = T.bundle.projectField w :=
  funext fun x => funext fun a => sum_coevaluation_pairingMap w x a

/-- The pairing followed by the coevaluation is the projection to the fields. -/
theorem pairingMap_coevaluationMap (w : M → Fin T.bundle.size → ℝ) :
    pairingMap T (coevaluationMap T w) = T.bundle.projectField w := by
  classical
  funext x a
  let z : M → Fin T.bundle.size → ℝ := fun _ b => if b = a then 1 else 0
  have h : ∑ b, pairingMap T (coevaluationMap T w) x b * z x b =
      ∑ b, T.bundle.projectField w x b * z x b := by
    rw [sum_pairingMap_mul, sum_coevaluationMap_mul, coevaluationMap_pairingMap,
      T.bundle.sum_projectField_mul]
  simpa [z] using h

/-- The coevaluation exchanges the degrees. -/
theorem isExchanging_coevaluationMap : IsExchanging (coevaluationMap T) := fun u _ a x h => by
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : T.bundle.degree b + T.bundle.degree a = 1
  · rw [h x b hb, mul_zero]
  · rw [T.toPairedBundle.coevaluation_eq_zero x (by omega), zero_mul]

/-- The pairing exchanges the degrees. -/
theorem isExchanging_pairingMap : IsExchanging (pairingMap T) := fun u _ a x h => by
  show -(-1 : ℝ) ^ T.bundle.degree a * ∑ b, T.pairing x a b * u x b = 0
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
  by_cases hb : T.bundle.degree b + T.bundle.degree a = 1
  · simp [h x b hb]
  · simp [T.pairing_eq_zero x a b (by omega)]

/-- The fibre map of the coevaluation is proper. -/
theorem isProperFieldMap_coevaluationMap : IsProperFieldMap (coevaluationMap T) := by
  refine ⟨fun u v _ _ => ?_, fun c u _ => ?_, fun m V hV => ?_, fun u _ => ?_, fun u _ => ?_,
    fun C hC => ⟨C, hC, fun u _ h0 x hx => ?_⟩, fun C hC => ⟨C, hC, fun u _ hsub x hx => ?_⟩⟩
  · funext x a
    simp [coevaluationMap, mul_add, Finset.sum_add_distrib]
  · funext x a
    simp [coevaluationMap, Finset.mul_sum, mul_left_comm]
  · exact contMDiff_pi_space.2 fun a => contMDiff_finsetSum fun b _ =>
      ((T.contMDiff_coevaluation a b).comp contMDiff_snd).mul (contMDiff_pi_space.1 hV b)
  · have h : ∀ x, T.coevaluation x * T.bundle.proj x = T.coevaluation x := fun x => by
      conv_lhs => rw [← T.coevaluation_eq x, Matrix.mul_assoc, T.bundle.proj_mul_proj,
        T.coevaluation_eq x]
    funext x a
    show (T.coevaluation x).mulVec ((T.bundle.proj x).mulVec (u x)) a =
      (T.coevaluation x).mulVec (u x) a
    rw [Matrix.mulVec_mulVec, h]
  · have h : ∀ x, T.bundle.proj x * T.coevaluation x = T.coevaluation x := fun x => by
      conv_lhs => rw [← T.coevaluation_eq x, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        T.bundle.proj_mul_proj, T.coevaluation_eq x]
    funext x a
    show (T.bundle.proj x).mulVec ((T.coevaluation x).mulVec (u x)) a =
      (T.coevaluation x).mulVec (u x) a
    rw [Matrix.mulVec_mulVec, h]
  · funext a
    simp [coevaluationMap, (h0 x hx).eq_of_nhds]
  · funext a
    simp [coevaluationMap, image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)]

/-- The fibre map of the coevaluation is its own transpose. -/
theorem isTransposePair_coevaluationMap :
    IsTransposePair T.density (coevaluationMap T) (coevaluationMap T) :=
  ⟨isProperFieldMap_coevaluationMap, isProperFieldMap_coevaluationMap, fun u v _ _ _ _ =>
    integral_congr_ae (.of_forall fun x => sum_coevaluationMap_mul u v x)⟩

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [BorelSpace M]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [BorelSpace M] in
/-- The fibre map of the pairing is its own transpose. -/
theorem isTransposePair_pairingMap :
    IsTransposePair T.density (pairingMap T) (pairingMap T) :=
  ⟨isProperFieldMap_pairingMap, isProperFieldMap_pairingMap, fun u v _ _ _ _ =>
    integral_congr_ae (.of_forall fun x => sum_pairingMap_mul u v x)⟩

/-- The kernel of the identity is the form of the coevaluation. -/
theorem diagonalIntegral_eq_opForm {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    diagonalIntegral T.density T.coevaluation t = opForm T.density (coevaluationMap T) t := by
  have hμ := T.isSmoothPositiveDensity
  refine (isTestFunctional_diagonalIntegral hμ T.contMDiff_coevaluation
    T.coevaluation_eq).eq_of_forall_pairKernel (isTestFunctional_opForm hμ
      isProperFieldMap_coevaluationMap) (fun u v _ _ hv _ => ?_) ht
  rw [opForm_pairKernel isProperFieldMap_coevaluationMap u hv]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => ?_)
  simp [coevaluationMap, pairKernel, Finset.mul_sum, mul_left_comm]

variable (G : GaugeFixing T)

/-- **The Laplacian of a gauge fixing is self adjoint for the pairing.** -/
theorem GaugeFixing.pairing_laplacian {u v : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u) (huc : HasCompactSupport u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v) (hvc : HasCompactSupport v) :
    pairingIntegral T.density T.pairing (G.laplacian u) v =
      pairingIntegral T.density T.pairing u (G.laplacian v) := by
  classical
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  have hQ := T.isEllipticComplex.isFieldOperator
  obtain ⟨rQ, hrQ⟩ := hQ.isDiffOp
  obtain ⟨rG, hrG⟩ := G.isFieldOperator.isDiffOp
  obtain ⟨rD, hrD⟩ := G.isFieldOperator_laplacian.1.isDiffOp
  have hc : ∀ {r : ℕ} {A : FieldOp T.bundle}, IsDiffOpOfOrder (𝓡 n) r A →
      ∀ {w : M → Fin T.bundle.size → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w →
        HasCompactSupport w → HasCompactSupport (A w) := fun hA _ hw hwc =>
    hwc.of_isClosed_subset (isClosed_tsupport _) (hA.tsupport_apply_subset hw)
  have hint : ∀ {p q : M → Fin T.bundle.size → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ p → HasCompactSupport p →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ q →
        Integrable (fun x => ∑ a, ∑ b, p x a * T.pairing x a b * q x b) T.density :=
    fun hp hpc hq => (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (((continuous_apply a).comp hp.continuous).mul (T.contMDiff_pairing a b).continuous).mul
        ((continuous_apply b).comp hq.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hpc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have addL : ∀ {p p' q : M → Fin T.bundle.size → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ p → HasCompactSupport p →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ p' → HasCompactSupport p' →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ q →
        pairingIntegral T.density T.pairing (p + p') q =
          pairingIntegral T.density T.pairing p q + pairingIntegral T.density T.pairing p' q :=
    fun hp hpc hp' hpc' hq => by
      simp only [pairingIntegral]
      rw [← integral_add (hint hp hpc hq) (hint hp' hpc' hq)]
      exact integral_congr_ae (.of_forall fun x => by simp [add_mul, Finset.sum_add_distrib])
  have addR : ∀ {p q q' : M → Fin T.bundle.size → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ p → HasCompactSupport p →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ q →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ q' →
        pairingIntegral T.density T.pairing p (q + q') =
          pairingIntegral T.density T.pairing p q + pairingIntegral T.density T.pairing p q' :=
    fun hp hpc hq hq' => by
      simp only [pairingIntegral]
      rw [← integral_add (hint hp hpc hq) (hint hp hpc hq')]
      exact integral_congr_ae (.of_forall fun x => by simp [mul_add, Finset.sum_add_distrib])
  -- one component at a time
  let w : Fin T.bundle.size → M → Fin T.bundle.size → ℝ :=
    fun c x a => if a = c then u x a else 0
  have hw : ∀ c, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (w c) := fun c =>
    contMDiff_pi_space.2 fun a => by
      by_cases ha : a = c
      · simp only [w, if_pos ha]
        exact contMDiff_pi_space.1 hu a
      · simp only [w, if_neg ha]
        exact contMDiff_const
  have hwc : ∀ c, HasCompactSupport (w c) := fun c =>
    huc.mono fun x hx h0 => hx (funext fun a => by simp [w, h0])
  have hhom : ∀ c, pairingIntegral T.density T.pairing (G.laplacian (w c)) v =
      pairingIntegral T.density T.pairing (w c) (G.laplacian v) := fun c => by
    set p := T.bundle.degree c
    have h0 : ∀ x a, T.bundle.degree a ≠ p → w c x a = 0 := fun x a ha =>
      if_neg fun hac => ha (by rw [hac])
    have hG1 : ∀ x a, T.bundle.degree a ≠ p - 1 → G.op (w c) x a = 0 := fun x a ha =>
      G.isFieldOperator.apply_eq_zero _ (hw c) a x fun y b hb => h0 y b (by omega)
    have hQ1 : ∀ x a, T.bundle.degree a ≠ p + 1 → T.differential (w c) x a = 0 := fun x a ha =>
      hQ.apply_eq_zero _ (hw c) a x fun y b hb => h0 y b (by omega)
    have hGv := hrG.contMDiff_apply v hv
    have hQv := hrQ.contMDiff_apply v hv
    have hGw := hrG.contMDiff_apply _ (hw c)
    have hQw := hrQ.contMDiff_apply _ (hw c)
    have hGwc := hc hrG (hw c) (hwc c)
    have hQwc := hc hrQ (hw c) (hwc c)
    show pairingIntegral _ _ (T.differential (G.op (w c)) + G.op (T.differential (w c))) v =
      pairingIntegral _ _ (w c) (T.differential (G.op v) + G.op (T.differential v))
    rw [addL (hrQ.contMDiff_apply _ hGw) (hc hrQ hGw hGwc) (hrG.contMDiff_apply _ hQw)
        (hc hrG hQw hQwc) hv,
      addR (hw c) (hwc c) (hrQ.contMDiff_apply _ hGv) (hrG.contMDiff_apply _ hQv),
      T.pairing_differential (p - 1) _ v hGw hGwc hv hvc hG1,
      G.pairing_op p (w c) _ (hw c) (hwc c) hQv (hc hrQ hv hvc) h0,
      G.pairing_op (p + 1) _ v hQw hQwc hv hvc hQ1,
      T.pairing_differential p (w c) _ (hw c) (hwc c) hGv (hc hrG hv hvc) h0]
    have e1 : (-1 : ℝ) ^ (p - 1) = -(-1 : ℝ) ^ p := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      norm_num [div_neg]
    have e2 : (-1 : ℝ) ^ (p + 1) = -(-1 : ℝ) ^ p := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      norm_num
    have e3 : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, (even_two_mul _).neg_one_zpow]
    rw [e1, e2]
    linear_combination (pairingIntegral T.density T.pairing (w c) (G.op (T.differential v)) +
      pairingIntegral T.density T.pairing (w c) (T.differential (G.op v))) * e3
  have hu1 : u = ∑ c, w c := funext fun x => funext fun a => by simp [w, Finset.sum_apply]
  have hu2 : G.laplacian u = ∑ c, G.laplacian (w c) := by
    conv_lhs => rw [hu1]
    exact hrD.map_sum _ fun c _ => hw c
  have hsum : ∀ (p : Fin T.bundle.size → M → Fin T.bundle.size → ℝ)
      (q : M → Fin T.bundle.size → ℝ),
      (∀ c, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (p c)) →
      (∀ c, HasCompactSupport (p c)) → ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ q →
        pairingIntegral T.density T.pairing (∑ c, p c) q =
          ∑ c, pairingIntegral T.density T.pairing (p c) q := fun p q hp hpc hq => by
    simp only [pairingIntegral]
    rw [← integral_finsetSum _ fun c _ => hint (hp c) (hpc c) hq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  rw [hu2, hsum _ v (fun c => hrD.contMDiff_apply _ (hw c))
      (fun c => hc hrD (hw c) (hwc c)) hv]
  conv_rhs => rw [hu1, hsum _ _ hw hwc (hrD.contMDiff_apply v hv)]
  exact Finset.sum_congr rfl fun c _ => hhom c

/-- **The pairing exchanges the Laplacian and its transpose.** -/
theorem GaugeFixing.transpose_laplacian_pairingMap {u : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u) :
    BVTheory.transpose T.density G.laplacian (pairingMap T u) =
      pairingMap T (G.laplacian u) := by
  have hμ := T.isSmoothPositiveDensity
  have hDf := G.isFieldOperator_laplacian.1
  have hD := hDf.isTransposePair_transpose hμ
  have hX := hD.symm.comp (isTransposePair_pairingMap (T := T))
  obtain ⟨rD, hrD⟩ := hDf.isDiffOp
  -- on test maps
  have key : ∀ {p : M → Fin T.bundle.size → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ p → HasCompactSupport p →
        BVTheory.transpose T.density G.laplacian (pairingMap T p) =
          pairingMap T (G.laplacian p) := fun {p} hp hpc => by
    have hΩ := isProperFieldMap_pairingMap (T := T)
    refine eq_of_forall_test_integral_eq hμ (hX.left.contMDiff_apply hp)
      (hX.right.contMDiff_apply hp) fun v hv hvc => ?_
    have hDvc : HasCompactSupport (G.laplacian v) :=
      hvc.of_isClosed_subset (isClosed_tsupport _) (hrD.tsupport_apply_subset hv)
    have hJ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞
        fun y a => (-1 : ℝ) ^ T.bundle.degree a * v y a :=
      contMDiff_pi_space.2 fun a => contMDiff_const.mul (contMDiff_pi_space.1 hv a)
    have hJc : HasCompactSupport fun y a => (-1 : ℝ) ^ T.bundle.degree a * v y a :=
      hvc.mono fun y hy h0 => hy (funext fun a => by simp [h0])
    have e : ∀ q r : M → Fin T.bundle.size → ℝ, ∫ y, ∑ a, q y a * pairingMap T r y a ∂T.density =
        -pairingIntegral T.density T.pairing
          (fun y a => (-1 : ℝ) ^ T.bundle.degree a * q y a) r := fun q r => by
      simp only [pairingIntegral]
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp [pairingMap, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_neg_distrib,
        mul_left_comm, mul_assoc]
    have hswap : (fun y a => (-1 : ℝ) ^ T.bundle.degree a * G.laplacian v y a) =
        G.laplacian fun y a => (-1 : ℝ) ^ T.bundle.degree a * v y a :=
      funext fun y => funext fun a => (hDf.isHomogeneousFieldMap.apply_scale hD.left hv
        (fun c => (-1 : ℝ) ^ T.bundle.degree c) _ a
        (fun c hc => by rw [show T.bundle.degree c = T.bundle.degree a by omega]) y).symm
    rw [e v (G.laplacian p), ← G.pairing_laplacian hJ hJc hp hpc, ← hswap, ← e,
      ← hD.exists_integral_eq hvc v _ hv subset_rfl (hΩ.contMDiff_apply hp)]
  -- and on all maps, as each side is the transpose of the other
  refine eq_of_forall_test_integral_eq hμ (hX.left.contMDiff_apply hu)
    (hX.right.contMDiff_apply hu) fun v hv hvc => ?_
  refine Eq.trans ((hX.symm.exists_integral_eq hvc v u hv subset_rfl hu).symm) ?_
  refine Eq.trans ?_ (hX.exists_integral_eq hvc v u hv subset_rfl hu)
  simp only [comp_apply]
  rw [key hv hvc]

/-- **The coevaluation exchanges the Laplacian and its transpose.** -/
theorem GaugeFixing.laplacian_coevaluationMap {u : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u) :
    G.laplacian (coevaluationMap T u) =
      coevaluationMap T (BVTheory.transpose T.density G.laplacian u) := by
  have hD := G.isFieldOperator_laplacian
  have hC := isProperFieldMap_coevaluationMap (T := T)
  have hCu := hC.contMDiff_apply hu
  rw [← hD.1.projectField_apply _ hCu, ← coevaluationMap_pairingMap,
    ← G.transpose_laplacian_pairingMap hCu, pairingMap_coevaluationMap,
    hD.2.apply_projectField u hu]

end BVTheory

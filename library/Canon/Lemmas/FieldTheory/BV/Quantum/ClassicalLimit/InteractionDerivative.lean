/-
The first derivative of the classical interaction from the interactions at small scales.
-/
import Canon.Lemmas.FieldTheory.BV.Coevaluation
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Limit
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking

/-!
# The derivative of the classical interaction

Along parametrices that tend to zero interactions that tend to the classical one are met with
regularised kernels.  These turn the derivatives of the cut-off interactions into fields that
converge to the inverse pairing applied to a smooth first derivative of the cut-off classical
interaction.

## Main definitions and results

* `BVTheory.tendstoSmoothly_insertField`: fields in the first place.
* `BVTheory.IsInteractionSequence`: interactions along a sequence of parametrices.
* `BVTheory.TendsToZero.exists_limitDerivative`: the derivative of the cut-off interaction.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k : ℕ}

/-- **A smoothly convergent field in the first place** of a smooth array gives smoothly convergent
arrays. -/
theorem tendstoSmoothly_insertField {u : ℕ → M → Fin E.size → ℝ} {u₀ : M → Fin E.size → ℝ}
    (h : TendstoSmoothly (𝓡 n) u u₀) {w : Kernel E k} (hw : IsSmoothKernel w) :
    TendstoSmoothly (powModel n (1 + k)) (fun j => insertField (u j) w) (insertField u₀ w) := by
  have := boundaryless_powModel n (1 + k)
  let B : ((Fin (1 + k) → M) → Fin E.size → ℝ) → Kernel E (1 + k) := fun v y α =>
    v y (α (Fin.castAdd k 0)) * w (y ∘ Fin.natAdd 1) (α ∘ Fin.natAdd 1)
  refine (h.comp (exists_coordinates n) (contMDiff_pow_apply (Fin.castAdd k 0))).diffOp_apply
    (r := 0) (B := B) ⟨fun v hv => ?_, fun v v' _ _ => ?_, fun c v _ => ?_, fun fs hlen _ v _ => ?_⟩
  · exact contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hv _).mul
      ((contMDiff_pi_space.1 hw _).comp (contMDiff_pow_comp _))
  · funext y α
    simp [B, add_mul]
  · funext y α
    simp [B, mul_assoc]
  · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hlen
    funext y α
    simp [B, iteratedCommutator, commutator, mul_assoc]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The projection of an array with a field in the first place. -/
theorem projectKernel_insertField (u : M → Fin E.size → ℝ) (w : Kernel E k) :
    E.projectKernel (insertField u w) = insertField (E.projectField u) (E.projectKernel w) := by
  funext y α
  simp only [FieldBundle.projectKernel, FieldBundle.projectField, Matrix.mulVec, dotProduct,
    insertField, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [← (Fin.appendEquiv 1 k).sum_comp, Fintype.sum_prod_type,
    ← (Equiv.funUnique (Fin 1) (Fin E.size)).symm.sum_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, Fin.prod_univ_one, Function.comp_def, Equiv.funUnique_symm_apply,
    uniqueElim_const]
  ring

variable [MeasurableSpace M]

omit [IsManifold (𝓡 n) ∞ M] in
/-- Integrals against a test map of pointwise smoothly convergent maps converge. -/
theorem tendsto_integral_sum_mul [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {N : ℕ} {g : M → Fin N → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    {f : ℕ → M → Fin N → ℝ} {f₀ : M → Fin N → ℝ}
    (h : ∀ c, TendstoSmoothly (𝓡 n) (fun j x => f j x c) fun x => f₀ x c) :
    Tendsto (fun j => ∫ x, ∑ c, g x c * f j x c ∂μ) atTop
      (𝓝 (∫ x, ∑ c, g x c * f₀ x c ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ∑ c, |g x c| * (|f₀ x c| + 1)) (Eventually.of_forall fun j => ?_) ?_ ?_
    (.of_forall fun x => tendsto_finsetSum _ fun c _ =>
      ((h c).tendsto_clm_apply (ContinuousLinearMap.id ℝ ℝ) x).const_mul _)
  · exact (integrable_sum_mul hg hgc
      (continuous_pi fun c => ((h c).1 j).continuous)).aestronglyMeasurable
  · filter_upwards [eventually_all.2 fun c => Metric.tendstoUniformlyOn_iff.1
      ((h c).tendstoUniformlyOn_clm_apply (ContinuousLinearMap.id ℝ ℝ) hgc) 1 one_pos] with j hj
    refine .of_forall fun x => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul]
    by_cases hx : x ∈ tsupport g
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := hj c x hx
      simp only [ContinuousLinearMap.coe_id', id_eq, Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub (f j x c) (f₀ x c)
      rw [abs_sub_comm] at h2
      linarith
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · refine Continuous.integrable_of_hasCompactSupport (continuous_finsetSum _ fun c _ =>
      ((continuous_apply c).comp hg).abs.mul ((h c).2.1.continuous.abs.add continuous_const))
      (HasCompactSupport.intro hgc fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]

variable [SecondCountableTopology M] [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **Interactions along a sequence of parametrices**: the flows of the first one whose parts of
order zero have smooth first derivatives and tend to the classical interaction `S₀`. -/
structure IsInteractionSequence (S₀ : Jet T.bundle) (Φ : ℕ → Parametrix G)
    (J : ℕ → Series T.bundle) : Prop where
  /-- They are the flows of the first. -/
  isRGFlow : ∀ j P, IsPropagatorDifference (Φ 0) (Φ j) P → IsRGFlow P (J 0) (J j)
  /-- They have smooth first derivatives. -/
  hasSmoothFirstDerivative : ∀ j, HasSmoothFirstDerivative T.density (J j 0)
  /-- They tend to the classical interaction. -/
  tendsto_interaction : ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
    Tendsto (fun j => J j 0 k w) atTop (𝓝 (S₀ k w))

variable {S₀ : Jet T.bundle} {Φ : ℕ → Parametrix G} {J : ℕ → Series T.bundle}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- The interactions of a quantisation at parametrices that tend to zero. -/
theorem QuantisationOf.isInteractionSequence (I : QuantisationOf G S₀) (h : TendsToZero Φ)
    (hp : PropagatorsTendToZero Φ) : IsInteractionSequence S₀ Φ fun j => I.interaction (Φ j) :=
  ⟨fun j => I.isRGFlow _ (Φ j), fun j => I.exists_firstDerivative (Φ j) 0,
    I.tendsto_interaction Φ h hp⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- The same for a quantisation of a theory. -/
theorem Quantisation.isInteractionSequence (I : Quantisation G) (h : TendsToZero Φ)
    (hp : PropagatorsTendToZero Φ) :
    IsInteractionSequence T.interaction Φ fun j => I.interaction (Φ j) :=
  I.toQuantisationOf.isInteractionSequence h hp

/-- Their members are interactions. -/
theorem IsInteractionSequence.isInteraction (hJ : IsInteractionSequence S₀ Φ J) (j : ℕ) :
    IsInteraction (J j) :=
  have ⟨P, hP⟩ := exists_isPropagatorDifference (Φ 0) (Φ j)
  have ⟨_, _, h1, hγ, _⟩ := hJ.isRGFlow j P hP
  h1 ▸ hγ 1

namespace TendsToZero

variable {K : ℕ → Kernel T.bundle 2} {ψ : M → ℝ}

/-- **The derivative of the cut-off classical interaction** is what the regularised kernels make
of the derivatives of the cut-off interactions in the limit. -/
theorem exists_limitDerivative (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ)
    (hJ : IsInteractionSequence S₀ Φ J) (hS : ∀ k, IsDistribution (S₀ k))
    (hK : ∀ j, IsRegularisedKernel (Φ j) (K j))
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) (k : ℕ) :
    ∃ δ, IsFirstDerivative T.density (cutJet ψ S₀ (1 + k)) δ ∧ ∀ c',
      (IsConvergentFamily fun j z =>
          fieldDerivative (kernelRow (K j) z c') (cutJet ψ (J j 0)) k) ∧
        ∀ z v, IsSmoothKernel v → Tendsto
          (fun j => fieldDerivative (kernelRow (K j) z c') (cutJet ψ (J j 0)) k v)
          atTop (𝓝 (∑ b, T.coevaluation z c' b * δ z b v)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨S, P, γ, hfam, -, hγ⟩ := h.exists_convergentFlowFamily hp hJ.isRGFlow
  have hconv : ∀ c', IsConvergentFamily fun j z =>
      fieldDerivative (kernelRow (K j) z c') (cutJet ψ (J j 0)) k := fun c' => by
    simpa only [hγ] using hfam.isConvergentFamily_fieldDerivative
      (hJ.hasSmoothFirstDerivative 0)
      (isConvergentFieldFamily_kernelRow (μ := T.density) (fun j => (hK j).1)
        (fun j x α => (hK j).apply_of_wordDegree_ne x) (fun j => (hK j).projectKernel_eq)
        (fun j => (hK j).reindex_eq)
        (fun g hg hgc => ⟨_, hp.tendstoSmoothly_kernelOperator_regularised hK hg hgc⟩) c')
      hψ hψc 1 k
  choose C L hC hd hLd hl using hconv
  set X : Functional T.bundle (1 + k) := cutJet ψ S₀ (1 + k)
  set Xj : ℕ → Functional T.bundle (1 + k) := fun j => cutJet ψ (J j 0) (1 + k)
  have hsupp : IsCompact (univ.pi fun _ : Fin (1 + k) => tsupport ψ) :=
    isCompact_univ_pi fun _ => hψc
  have hXsub := distSupport_cutJet_subset hS hψ hψc (1 + k)
  have hX : IsDistribution X ∧ _ := (hS (1 + k)).cutoff_spec
    (contMDiff_powerCutoff hψ (1 + k)) (isCompact_tsupport_powerCutoff hψc (1 + k))
  have hXc : IsCompact (distSupport X) := hsupp.of_isClosed_subset (isClosed_distSupport _) hXsub
  have hXj := fun j => ((hJ.isInteraction j).isDistribution 0 (1 + k)).cutoff_spec
    (contMDiff_powerCutoff hψ (1 + k)) (isCompact_tsupport_powerCutoff hψc (1 + k))
  have hXlim : ∀ s, IsSmoothKernel s → Tendsto (fun j => Xj j s) atTop (𝓝 (X s)) := fun s hs => by
    simp only [Xj, X, cutJet, mulFunctional_apply hs]
    exact hJ.tendsto_interaction _ _ (hs.isTestKernel_mul_fun (contMDiff_powerCutoff hψ _)
      (isCompact_tsupport_powerCutoff hψc _))
  -- pairing the limit with a test field
  have hpair : ∀ g : M → Fin T.bundle.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g →
      HasCompactSupport g → ∀ v, IsSmoothKernel v →
        ∫ z, ∑ c', g z c' * L c' z v ∂T.density =
          X (insertField (fun z a => ∑ b, T.coevaluation z a b * g z b) v) := by
    intro g hg hgc v hv
    refine tendsto_nhds_unique (tendsto_integral_sum_mul hg.continuous hgc fun c' => hl c' v hv) ?_
    refine (tendsto_apply_of_tendstoSmoothly (fun j => (hXj j).1) hX.1 hsupp
      (fun j => distSupport_cutJet_subset ((hJ.isInteraction j).isDistribution 0) hψ hψc _)
      hXsub hXlim (tendstoSmoothly_insertField
        (hp.tendstoSmoothly_kernelOperator_regularised hK hg hgc) hv)).congr fun j => ?_
    obtain ⟨δ, hδ⟩ := hJ.hasSmoothFirstDerivative j k
    set Gf : M → Fin T.bundle.size → ℝ := fun x c => ψ x * δ x c (powerCutoff ψ k • v)
    have hGf : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ Gf := contMDiff_pi_space.2 fun c =>
      hψ.mul (hδ.contMDiff_apply c _ (hv.isTestKernel_mul_fun (contMDiff_powerCutoff hψ k)
        (isCompact_tsupport_powerCutoff hψc k)))
    have hop := contMDiff_kernelOperator hμ (hK j).1 hg hgc
    have e := fieldDerivative_cutJet_eq_integral (A := J j 0) hψ hψc hop hδ hv
    rw [fieldDerivative, onSmooth_apply _ hv] at e
    show Xj j (insertField _ v) = _
    rw [show Xj j (insertField (kernelOperator T.density (K j) g) v) = _ from e]
    calc ∫ x, ∑ c, kernelOperator T.density (K j) g x c * Gf x c ∂T.density
        = ∫ x, ∑ c, Gf x c * kernelOperator T.density (K j) g x c ∂T.density :=
          integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => mul_comm _ _)
      _ = ∫ z, ∑ c', g z c' * kernelOperator T.density (K j) Gf z c' ∂T.density :=
          integral_mul_kernelOperator_comm hμ (hK j).1 (hK j).isProper
            ((hK j).reindex_eq _) (fun x α => (hK j).apply_of_wordDegree_ne x) hGf hg (.inr hgc)
      _ = _ := integral_congr_ae (.of_forall fun z => Finset.sum_congr rfl fun c' _ =>
          congrArg (g z c' * ·) (fieldDerivative_cutJet_eq_integral (A := J j 0)
            hψ hψc (contMDiff_kernelRow (hK j).1 z c') hδ hv).symm)
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff (n := n) hψc
  let a : M → Fin T.bundle.size → Fin T.bundle.size → ℝ := fun x c b =>
    χ x * ((-1 : ℝ) ^ T.bundle.degree c * T.pairing x b c)
  let δ : M → Fin T.bundle.size → Functional T.bundle k := fun x c =>
    ∑ b, mulFunctional (fun _ => a x c b) (L b x)
  have hC' : IsCompact ((⋃ b, C b) ∪ tsupport χ ∪ tsupport ψ) :=
    ((isCompact_iUnion hC).union hχc).union hψc
  have hLc : ∀ b x, IsCompact (distSupport (L b x)) := fun b x =>
    (isCompact_univ_pi fun _ => hC b).of_isClosed_subset (isClosed_distSupport _) (hLd b x).2
  have hterm : ∀ x c b, IsDistribution (mulFunctional (fun _ => a x c b) (L b x)) ∧
      distSupport (mulFunctional (fun _ => a x c b) (L b x)) ⊆ distSupport (L b x) := fun x c b =>
    ((hLd b x).1.mulFunctional_spec (hLc b x) contMDiff_const).imp id
      fun hs => hs.trans inter_subset_left
  have hsum := fun x c => exists_isDistribution_sum (G := fun b => mulFunctional (fun _ => a x c b)
    (L b x)) Finset.univ (fun b _ => (hterm x c b).1) fun b _ =>
      (hLc b x).of_isClosed_subset (isClosed_distSupport _) (hterm x c b).2
  have hval : ∀ x c v, IsSmoothKernel v → δ x c v = ∑ b, a x c b * L b x v := fun x c v hv => by
    simp only [δ, Finset.sum_apply, mulFunctional_apply hv]
    exact Finset.sum_congr rfl fun b _ =>
      (hLd b x).1.map_smul _ _ ((isAdmissible_iff (hLc b x)).2 hv)
  have hfamily : IsSmoothFamily ((⋃ b, C b) ∪ tsupport χ ∪ tsupport ψ) δ := by
    refine ⟨fun x c => (hsum x c).1, fun c w hw => ?_, fun x c => ?_, fun x hx c => ?_⟩
    · refine ContMDiff.congr ?_ fun x => hval x c w hw.1
      exact contMDiff_finsetSum fun b _ => ((hχ.mul (contMDiff_const.mul
        (T.contMDiff_pairing b c))).mul (hl b w hw.1).2.1)
    · exact (hsum x c).2.trans (iUnion₂_subset fun b _ => (hterm x c b).2.trans
        ((hLd b x).2.trans (pi_mono fun _ _ => (subset_iUnion C b).trans
          (subset_union_left.trans subset_union_left))))
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (.inl (.inr h'))
      funext v
      by_cases hv : IsSmoothKernel v
      · simp [hval x c v hv, a, h0]
      · simp [δ, Finset.sum_apply, mulFunctional, hv]
  have hXC : distSupport X ⊆ univ.pi fun _ => (⋃ b, C b) ∪ tsupport χ ∪ tsupport ψ :=
    hXsub.trans (pi_mono fun _ _ => subset_union_right)
  have hδ : IsFirstDerivative T.density X δ := by
    refine hfamily.isFirstDerivative hC' hμ hX.1 hXC fun f c w hf hfc hw => ?_
    let g : M → Fin T.bundle.size → ℝ := fun x b => f x * a x c b
    have hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g := contMDiff_pi_space.2 fun b =>
      hf.mul (hχ.mul (contMDiff_const.mul (T.contMDiff_pairing b c)))
    have hgc : HasCompactSupport g := hfc.mono fun x hx h0 => hx (funext fun b => by simp [g, h0])
    have e : (∫ x, f x * δ x c w ∂T.density) = ∫ x, ∑ b, g x b * L b x w ∂T.density := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hval x c w hw.1, Finset.mul_sum, g, mul_assoc]
    rw [e, hpair g hg hgc w hw.1]
    -- the inverse pairing of the field is a column of the projector
    let u₁ : M → Fin T.bundle.size → ℝ := fun x b => if b = c then (f x * χ x) else 0
    have hcol : (fun x b => ∑ b', T.coevaluation x b b' * g x b') =
        fun x b => f x * χ x * T.bundle.proj x b c := by
      funext x b
      rw [← T.coevaluation_pairing x b c]
      simp only [g, a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      by_cases hb : T.bundle.degree b + T.bundle.degree b' = 1 ∧
          T.bundle.degree b' + T.bundle.degree c = 1
      · rw [show T.bundle.degree c = T.bundle.degree b by omega]
        ring
      · rcases not_and_or.1 hb with h' | h'
        · simp [T.coevaluation_eq_zero x h']
        · simp [T.pairing_eq_zero x b' c h']
    have hu₁ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u₁ := contMDiff_pi_space.2 fun b => by
      by_cases hb : b = c
      · simpa [u₁, hb, Pi.mul_def] using hf.mul hχ
      · simpa [u₁, hb] using contMDiff_const
    have hins : firstTensor (fun x => f x * χ x) c w = insertField u₁ w := by
      funext y α
      simp only [firstTensor, insertField, u₁]
      split_ifs <;> simp
    have hproj : T.bundle.projectField u₁ = fun x b => f x * χ x * T.bundle.proj x b c := by
      funext x b
      simp [FieldBundle.projectField, Matrix.mulVec, dotProduct, u₁, mul_comm]
    have hproj' : T.bundle.projectField (T.bundle.projectField u₁) = T.bundle.projectField u₁ := by
      funext x b
      show (T.bundle.proj x).mulVec ((T.bundle.proj x).mulVec (u₁ x)) b = _
      rw [Matrix.mulVec_mulVec, T.bundle.proj_mul_proj]
      rfl
    have hchi : firstTensor (fun x => f x * χ x) c w =
        (fun y : Fin (1 + k) → M => χ (y (Fin.castAdd k 0))) • firstTensor f c w := by
      funext y α
      simp only [firstTensor, Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hadm : ∀ {s : Kernel T.bundle (1 + k)}, IsSmoothKernel s → IsAdmissible X s :=
      fun hs => (isAdmissible_iff hXc).2 hs
    have hcol' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞
        (fun x b => f x * χ x * T.bundle.proj x b c) :=
      contMDiff_pi_space.2 fun b => (hf.mul hχ).mul (T.bundle.contMDiff_proj b c)
    rw [hcol, ← hX.1.apply_projectKernel _ (hadm (isSmoothKernel_insertField hcol' hw.1)),
      projectKernel_insertField, ← hproj, hproj', ← projectKernel_insertField, ← hins,
      hX.1.apply_projectKernel _ (hadm (isSmoothKernel_firstTensor (f := fun x => f x * χ x)
        (hf.mul hχ) c hw.1)), hchi]
    exact (hX.1.apply_mul_fun hXc (hχ.comp (contMDiff_pow_apply _)) (fun y hy =>
      ((continuous_apply (Fin.castAdd k 0)).tendsto y).eventually (hχ1 _ (hXsub hy _ trivial)))
      (isSmoothKernel_firstTensor hf c hw.1)).symm
  refine ⟨δ, hδ, fun c' => ⟨⟨C c', L c', hC c', hd c', hLd c', hl c'⟩, fun z v hv => ?_⟩⟩
  have hlimsm : ∀ b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => δ x b v := fun b =>
    hfamily.contMDiff_apply_isSmoothKernel hC' b hv
  have heq : (fun (x : M) (c : Fin T.bundle.size) => L c x v) =
      fun x c => ∑ b, T.coevaluation x c b * δ x b v := by
    refine eq_of_forall_test_integral_eq hμ (contMDiff_pi_space.2 fun c => (hl c v hv).2.1)
      (contMDiff_pi_space.2 fun c => contMDiff_finsetSum fun b _ =>
        (T.contMDiff_coevaluation c b).mul (hlimsm b)) fun g hg hgc => ?_
    have hcg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞
        fun x c => ∑ b, T.coevaluation x c b * g x b := contMDiff_pi_space.2 fun c =>
      contMDiff_finsetSum fun b _ => (T.contMDiff_coevaluation c b).mul (contMDiff_pi_space.1 hg b)
    rw [hpair g hg hgc v hv, hδ.apply_eq_of_isSmoothKernel hC' hXC hμ hX.1
      (isSmoothKernel_insertField hcg hv)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hsl : ∀ b,
        sliceFirst x b (insertField (fun x c => ∑ b', T.coevaluation x c b' * g x b') v) =
          (∑ b', T.coevaluation x b b' * g x b') • v := fun b => by
      funext z β
      simp [sliceFirst, insertField, Function.comp_def]
    simp only [hsl, (hfamily.isDistribution x _).map_smul _ _
      ((isAdmissible_iff (hfamily.isCompact_distSupport hC' x _)).2 hv), Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [T.coevaluation_swap x b b']
    ring
  have hz := (hl c' v hv).tendsto_clm_apply (ContinuousLinearMap.id ℝ ℝ) z
  have hz' : L c' z v = ∑ b, T.coevaluation z c' b * δ z b v := congrFun (congrFun heq z) c'
  rw [← hz']
  exact hz

end TendsToZero

end BVTheory

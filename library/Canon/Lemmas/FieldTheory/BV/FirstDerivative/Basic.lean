/-
First derivatives of functionals with compact support: uniqueness, supports, symmetry, degree.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density
import Canon.Lemmas.FieldTheory.BV.Koszul

/-!
# First derivatives of functionals

The first derivative of a functional with compact support is determined by the functional: its
values are again functionals with compact support, zero off the support in the first place,
symmetric if the functional is, of the degree shifted by that of the index, and they see only the
projection in the index.

## Main results

* `BVTheory.IsFirstDerivative.unique`: uniqueness.
* `BVTheory.IsFirstDerivative.firstDerivative_eq`: the chosen derivative.
* `BVTheory.IsFirstDerivative.mem_observableTerms`: the values as coefficients.
* `BVTheory.IsFirstDerivative.apply_eq_of_isSmoothKernel`: the representation on smooth arrays.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

open scoped Classical in
/-- The array that is a function of the first point, in one index, times an array of the others. -/
def firstTensor (f : M → ℝ) (c : Fin E.size) (w : Kernel E k) : Kernel E (1 + k) :=
  fun y α => if α (Fin.castAdd k 0) = c then
    f (y (Fin.castAdd k 0)) * w (y ∘ Fin.natAdd 1) (α ∘ Fin.natAdd 1) else 0

/-- The slices of such an array. -/
theorem sliceFirst_firstTensor (f : M → ℝ) (c a : Fin E.size) (w : Kernel E k) (x : M) :
    sliceFirst x a (firstTensor f c w) = (if a = c then f x else 0) • w := by
  funext z β
  by_cases ha : a = c <;> simp [sliceFirst, firstTensor, ha, Function.comp_def]

/-- A slice of a smooth array is smooth. -/
theorem IsSmoothKernel.sliceFirst {s : Kernel E (1 + k)} (hs : IsSmoothKernel s) (x : M)
    (c : Fin E.size) : IsSmoothKernel (BVTheory.sliceFirst x c s) :=
  contMDiff_pi_space.2 fun _ => (contMDiff_pi_space.1 hs _).comp
    (contMDiff_append.comp (contMDiff_const.prodMk contMDiff_id))

/-- The array of a smooth function and a smooth array is smooth. -/
theorem isSmoothKernel_firstTensor {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin E.size)
    {w : Kernel E k} (hw : IsSmoothKernel w) : IsSmoothKernel (firstTensor f c w) := by
  classical
  refine contMDiff_pi_space.2 fun α => ?_
  by_cases h : α (Fin.castAdd k 0) = c
  · simp only [firstTensor, if_pos h]
    exact (hf.comp (contMDiff_pow_apply _)).mul
      ((contMDiff_pi_space.1 hw _).comp (contMDiff_pow_comp _))
  · simp only [firstTensor, if_neg h]
    exact contMDiff_const

/-- The points whose first one lies in `A` and the others in `B`. -/
theorem tsupport_firstTensor_subset (f : M → ℝ) (c : Fin E.size) (w : Kernel E k) :
    tsupport (firstTensor f c w) ⊆
      {y | y (Fin.castAdd k 0) ∈ tsupport f ∧ y ∘ Fin.natAdd 1 ∈ tsupport w} := by
  refine closure_minimal (fun y hy => ⟨subset_tsupport _ fun h => hy (funext fun α => ?_),
    subset_tsupport _ fun h => hy (funext fun α => ?_)⟩) ?_
  · simp [firstTensor, h]
  · simp [firstTensor, h]
  · exact ((isClosed_tsupport f).preimage (continuous_apply (Fin.castAdd k 0))).inter
      ((isClosed_tsupport w).preimage
        (continuous_pi fun i => continuous_apply (A := fun _ => M) (Fin.natAdd 1 i)))

/-- A permutation of the places behind the first one. -/
theorem firstTensor_reindex (f : M → ℝ) (c : Fin E.size) (π : Equiv.Perm (Fin k)) (w : Kernel E k) :
    firstTensor f c (reindex π w) = reindex (blockPerm 1 π) (firstTensor f c w) := by
  funext y α
  have hy := Fin.append_castAdd_natAdd (f := y)
  have hα := Fin.append_castAdd_natAdd (f := α)
  simp only [reindex, firstTensor]
  conv_rhs => rw [← hy, ← hα, koszulSign_blockPerm, append_comp_blockPerm, append_comp_blockPerm]
  simp only [koszulSign_one, one_mul, Fin.append_left, Fin.append_right, Function.comp_def,
    Equiv.Perm.coe_one, id_eq]
  split_ifs <;> ring

/-- A function with compact support and a test kernel give a test kernel. -/
theorem isTestKernel_firstTensor {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f) (c : Fin E.size) {w : Kernel E k} (hw : IsTestKernel w) :
    IsTestKernel (firstTensor f c w) := by
  refine ⟨isSmoothKernel_firstTensor hf c hw.1,
    (((isCompact_univ_pi fun _ : Fin 1 => hfc).prod hw.2).image
      (contMDiff_append (n := n)).continuous).of_isClosed_subset (isClosed_tsupport _)
      fun y hy => ⟨(y ∘ Fin.castAdd k, y ∘ Fin.natAdd 1), ⟨fun i _ => ?_, ?_⟩,
        Fin.append_castAdd_natAdd⟩⟩
  · show y (Fin.castAdd k i) ∈ tsupport f
    rw [Subsingleton.elim i 0]
    exact (tsupport_firstTensor_subset f c w hy).1
  · exact (tsupport_firstTensor_subset f c w hy).2

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- A smooth function whose integrals against test functions supported in an open set vanish is
zero there. -/
theorem eq_zero_of_forall_integral_mul_eq_zero (hμ : IsSmoothPositiveDensity n μ) {g : M → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) {O : Set M} (hO : IsOpen O)
    (h : ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ O →
      ∫ x, f x * g x ∂μ = 0) {x : M} (hx : x ∈ O) : g x = 0 := by
  have := hμ.isLocallyFiniteMeasure
  have := hμ.isOpenPosMeasure
  obtain ⟨χ, hχ, hc, hsub, h1⟩ :=
    exists_bump_eq_one (n := n) hO (finite_singleton x) (singleton_subset_iff.2 hx)
  by_contra hne
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => χ y * χ y * g y := (hχ.mul hχ).mul hg
  have hfs : tsupport (fun y => χ y * χ y * g y) ⊆ tsupport χ :=
    tsupport_mul_subset_left.trans tsupport_mul_subset_left
  have hfc : HasCompactSupport fun y => χ y * χ y * g y :=
    hc.of_isClosed_subset (isClosed_tsupport _) hfs
  refine ((hf.continuous.mul hg.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := μ) hfc.mul_right (fun y => ?_) (x := x) ?_).ne' (h _ hf hfc (hfs.trans hsub))
  · show 0 ≤ χ y * χ y * g y * g y
    nlinarith [mul_self_nonneg (χ y * g y)]
  · simp [(h1 x rfl).self_of_nhds, hne]

namespace IsFirstDerivative

variable {F G : Functional E (1 + k)} {δ δ' η : M → Fin E.size → Functional E k} {C : Set M}

omit [BorelSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The representation on a function of the first point times a test kernel. -/
theorem apply_firstTensor (h : IsFirstDerivative μ F δ) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) (c : Fin E.size)
    {w : Kernel E k} (hw : IsTestKernel w) :
    F (firstTensor f c w) = ∫ x, f x * δ x c w ∂μ := by
  rw [h.apply_eq _ (isTestKernel_firstTensor hf hfc c hw)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [sliceFirst_firstTensor, (h.isDistribution x _).map_smul _ _ (hw.isAdmissible _)]
  simp

/-- Two first derivatives of one functional agree on test kernels. -/
theorem apply_eq_apply (hμ : IsSmoothPositiveDensity n μ) (h : IsFirstDerivative μ F δ)
    (h' : IsFirstDerivative μ F δ') (x : M) (c : Fin E.size) {w : Kernel E k}
    (hw : IsTestKernel w) : δ x c w = δ' x c w := by
  have := hμ.isLocallyFiniteMeasure
  refine sub_eq_zero.1 (eq_zero_of_forall_integral_mul_eq_zero hμ
    ((h.contMDiff_apply c w hw).sub (h'.contMDiff_apply c w hw)) isOpen_univ
    (fun f hf hfc _ => ?_) (x := x) trivial)
  have hi : ∀ {η : M → Fin E.size → Functional E k}, IsFirstDerivative μ F η →
      Integrable (fun y => f y * η y c w) μ := fun hη =>
    (hf.continuous.mul (hη.contMDiff_apply c w hw).continuous).integrable_of_hasCompactSupport
      hfc.mul_right
  simp only [mul_sub]
  rw [integral_sub (hi h) (hi h'), ← h.apply_firstTensor hf hfc c hw,
    ← h'.apply_firstTensor hf hfc c hw, sub_self]

variable (hC : IsCompact C) (hFC : distSupport F ⊆ univ.pi fun _ => C)
include hC hFC

/-- Where the point is off the support or the test kernel is off it, the derivative vanishes. -/
theorem apply_eq_zero (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (h : IsFirstDerivative μ F δ) (x : M) (c : Fin E.size) {w : Kernel E k} (hw : IsTestKernel w)
    (hd : x ∉ C ∨ Disjoint (tsupport w) (univ.pi fun _ => C)) : δ x c w = 0 := by
  obtain ⟨O, hO, hxO, hOd⟩ : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∀ y : Fin (1 + k) → M,
      y (Fin.castAdd k 0) ∈ O → y ∘ Fin.natAdd 1 ∈ tsupport w → y ∉ univ.pi fun _ => C := by
    rcases hd with hx | hw'
    · exact ⟨Cᶜ, hC.isClosed.isOpen_compl, hx, fun y hy _ hyC => hy (hyC _ trivial)⟩
    · exact ⟨univ, isOpen_univ, trivial, fun y _ hy hyC =>
        disjoint_left.1 hw' hy fun i _ => hyC _ trivial⟩
  refine eq_zero_of_forall_integral_mul_eq_zero hμ (h.contMDiff_apply c w hw) hO
    (fun f hf hfc hfO => ?_) hxO
  rw [← h.apply_firstTensor hf hfc c hw]
  refine hF.apply_of_disjoint _ ((isTestKernel_firstTensor hf hfc c hw).isAdmissible F)
    (disjoint_left.2 fun y hy hyF => ?_)
  exact hOd y (hfO (tsupport_firstTensor_subset f c w hy).1)
    (tsupport_firstTensor_subset f c w hy).2 (hFC hyF)

/-- The values have support in the power of the support. -/
theorem distSupport_subset (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (h : IsFirstDerivative μ F δ) (x : M) (c : Fin E.size) :
    distSupport (δ x c) ⊆ univ.pi fun _ => C := fun z hz => by
  by_contra hzC
  exact notMem_distSupport (isCompact_univ_pi fun _ : Fin k => hC).isClosed.isOpen_compl hzC
    (fun w hw hws => h.apply_eq_zero hC hFC hμ hF x c hw
      (.inr (disjoint_left.2 fun y hy hy' => hws hy hy'))) hz

/-- The values have compact support. -/
theorem isCompact_distSupport (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (h : IsFirstDerivative μ F δ) (x : M) (c : Fin E.size) : IsCompact (distSupport (δ x c)) :=
  (isCompact_univ_pi fun _ : Fin k => hC).of_isClosed_subset (isClosed_distSupport _)
    (h.distSupport_subset hC hFC hμ hF x c)

/-- Off the support in the first place the derivative is zero. -/
theorem eq_zero_of_notMem (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (h : IsFirstDerivative μ F δ) {x : M} (hx : x ∉ C) (c : Fin E.size) : δ x c = 0 :=
  (h.isDistribution x c).ext_testKernel (observableTerms E k univ 0).zero_mem.1
    (h.isCompact_distSupport hC hFC hμ hF x c) (by simp [distSupport_zero])
    fun _ hw => h.apply_eq_zero hC hFC hμ hF x c hw (.inl hx)

/-- **The first derivative is unique.** -/
theorem unique (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (h : IsFirstDerivative μ F δ) (h' : IsFirstDerivative μ F δ') : δ = δ' :=
  funext fun x => funext fun c => (h.isDistribution x c).ext_testKernel (h'.isDistribution x c)
    (h.isCompact_distSupport hC hFC hμ hF x c) (h'.isCompact_distSupport hC hFC hμ hF x c)
    fun _ hw => h.apply_eq_apply hμ h' x c hw

/-- **The chosen first derivative** is any one of them. -/
theorem firstDerivative_eq (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (h : IsFirstDerivative μ F δ) : firstDerivative μ F = δ :=
  IsFirstDerivative.unique hC hFC hμ hF (Classical.epsilon_spec ⟨δ, h⟩) h

/-- The representation holds on all smooth arrays. -/
theorem apply_eq_of_isSmoothKernel (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (h : IsFirstDerivative μ F δ) {s : Kernel E (1 + k)} (hs : IsSmoothKernel s) :
    F s = ∫ x, ∑ c, δ x c (BVTheory.sliceFirst x c s) ∂μ := by
  have hK : IsCompact (univ.pi fun _ : Fin (1 + k) => C) := isCompact_univ_pi fun _ => hC
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hK isOpen_univ (subset_univ _)
  rw [← hF.apply_mul_fun (hK.of_isClosed_subset (isClosed_distSupport _) hFC) hχ
    (fun z hz => h1 z (hFC hz)) hs, h.apply_eq _ (hs.isTestKernel_mul_fun hχ hc)]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
  by_cases hx : x ∈ C
  · refine (h.isDistribution x c).apply_congr (h.isCompact_distSupport hC hFC hμ hF x c)
      ((hs.mul_fun hχ).sliceFirst x c) (hs.sliceFirst x c) fun z hz => ?_
    have hz' : Fin.append ![x] z ∈ univ.pi fun _ : Fin (1 + k) => C := fun i _ =>
      Fin.addCases (motive := fun i => Fin.append ![x] z i ∈ C)
        (fun j => by rw [Fin.append_left, Subsingleton.elim j 0]; simpa using hx)
        (fun j => by
          rw [Fin.append_right]
          exact h.distSupport_subset hC hFC hμ hF x c hz j trivial) i
    have ht : Filter.Tendsto (fun w : Fin k → M => Fin.append ![x] w) (𝓝 z)
        (𝓝 (Fin.append ![x] z)) :=
      ((contMDiff_append (n := n)).continuous.comp
        (continuous_const.prodMk continuous_id)).tendsto z
    filter_upwards [ht.eventually (h1 _ hz')] with w hw
    funext β
    simp [BVTheory.sliceFirst, hw]
  · simp [h.eq_zero_of_notMem hC hFC hμ hF hx c]

/-- The representation on a function of the first point times a smooth array. -/
theorem apply_firstTensor_of_isSmoothKernel (hμ : IsSmoothPositiveDensity n μ)
    (hF : IsDistribution F) (h : IsFirstDerivative μ F δ) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin E.size) {w : Kernel E k} (hw : IsSmoothKernel w) :
    F (firstTensor f c w) = ∫ x, f x * δ x c w ∂μ := by
  rw [h.apply_eq_of_isSmoothKernel hC hFC hμ hF (isSmoothKernel_firstTensor hf c hw)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [sliceFirst_firstTensor, (h.isDistribution x _).map_smul _ _
    ((isAdmissible_iff (h.isCompact_distSupport hC hFC hμ hF x _)).2 hw)]
  simp

/-- The values see only the projection in the index. -/
theorem apply_proj (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (h : IsFirstDerivative μ F δ) (x : M) (c : Fin E.size) {w : Kernel E k}
    (hw : IsTestKernel w) : ∑ a, E.proj x a c * δ x a w = δ x c w := by
  have := hμ.isLocallyFiniteMeasure
  have hsm : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => E.proj y a c * δ y a w :=
    fun a => (E.contMDiff_proj a c).mul (h.contMDiff_apply a w hw)
  have hsum : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => ∑ a, E.proj y a c * δ y a w :=
    contMDiff_finsetSum fun a _ => hsm a
  refine sub_eq_zero.1 (eq_zero_of_forall_integral_mul_eq_zero hμ
    (hsum.sub (h.contMDiff_apply c w hw)) isOpen_univ (fun f hf hfc _ => ?_) (x := x) trivial)
  have ht : ∀ a, IsTestKernel (firstTensor (fun y => f y * E.proj y a c) a (E.projectKernel w)) :=
    fun a => isTestKernel_firstTensor (hf.mul (E.contMDiff_proj a c)) hfc.mul_right a
      ⟨hw.1.projectKernel, hw.2.mono fun y hy h0 => hy (funext fun α => by
        simp [FieldBundle.projectKernel, h0])⟩
  have e : E.projectKernel (firstTensor f c w) =
      ∑ a, firstTensor (fun y => f y * E.proj y a c) a (E.projectKernel w) := by
    funext y α
    simp only [Finset.sum_apply, firstTensor, FieldBundle.projectKernel,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← (Fin.appendEquiv 1 k).sum_comp, Fintype.sum_prod_type, Finset.mul_sum,
      Fintype.sum_eq_single (fun _ : Fin 1 => c) (fun β hβ => ?_)]
    · refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
        Fin.append_right, Fin.prod_univ_one, if_true, Function.comp_def]
      ring
    · refine Finset.sum_eq_zero fun β' _ => ?_
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left]
      rw [if_neg fun h0 => hβ (funext fun i => by rw [Subsingleton.elim i 0]; exact h0), mul_zero]
  have hFc : IsCompact (distSupport F) :=
    (isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport _) hFC
  have hint : ∀ a, Integrable (fun y => f y * E.proj y a c * δ y a w) μ := fun a =>
    ((hf.continuous.mul (E.contMDiff_proj a c).continuous).mul
      (h.contMDiff_apply a w hw).continuous).integrable_of_hasCompactSupport hfc.mul_right.mul_right
  have key : ∫ y, f y * δ y c w ∂μ = ∫ y, ∑ a, f y * E.proj y a c * δ y a w ∂μ := by
    rw [← h.apply_firstTensor hf hfc c hw,
      ← hF.apply_projectKernel _ ((isTestKernel_firstTensor hf hfc c hw).isAdmissible F), e,
      hF.map_sum hFc _ fun a _ => (ht a).1, integral_finsetSum _ fun a _ => hint a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h.apply_firstTensor (f := fun y => f y * E.proj y a c) (hf.mul (E.contMDiff_proj a c))
      hfc.mul_right a ⟨hw.1.projectKernel, hw.2.mono fun y hy h0 => hy (funext fun α => by
        simp [FieldBundle.projectKernel, h0])⟩]
    exact integral_congr_ae (.of_forall fun y => by
      simp [(h.isDistribution y a).apply_projectKernel w (hw.isAdmissible _)])
  show ∫ y, f y * ((∑ a, E.proj y a c * δ y a w) - δ y c w) ∂μ = 0
  have hi : Integrable (fun y => f y * δ y c w) μ :=
    (hf.continuous.mul (h.contMDiff_apply c w hw).continuous).integrable_of_hasCompactSupport
      hfc.mul_right
  simp only [mul_sub, Finset.mul_sum, ← mul_assoc]
  rw [integral_sub (integrable_finsetSum _ fun a _ => hint a) hi, key, sub_self]

omit hC hFC

/-- **The values of the first derivative of a coefficient are coefficients**, of the degree
shifted by that of the index. -/
theorem mem_observableTerms {U : Set M} {d : ℤ} (hμ : IsSmoothPositiveDensity n μ)
    (hF : F ∈ observableTerms E (1 + k) U d) (h : IsFirstDerivative μ F δ) (x : M)
    (c : Fin E.size) : δ x c ∈ observableTerms E k U (d + E.degree c) := by
  obtain ⟨hF, ⟨C, hCU, hC, hFC⟩, hFs, hFd⟩ := hF
  have hFc : IsCompact (distSupport F) :=
    (isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport _) hFC
  have := hμ.isLocallyFiniteMeasure
  refine ⟨h.isDistribution x c, ⟨C, hCU, hC, h.distSupport_subset hC hFC hμ hF x c⟩,
    fun π w hw => ?_, fun w hw h0 => ?_⟩
  · have hw' : IsTestKernel (reindex π w) := by
      refine ⟨hw.1.reindex π, (hw.2.image (contMDiff_pow_comp (n := n) (r := ∞)
        (π⁻¹ : Equiv.Perm (Fin k))).continuous).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun z hz => ⟨z ∘ π, subset_tsupport _ fun h0 => hz (funext fun α => by
          simp [reindex, h0]), by ext i; simp⟩) ?_)⟩
      exact (hw.2.image (contMDiff_pow_comp (n := n) (r := ∞)
        (π⁻¹ : Equiv.Perm (Fin k))).continuous).isClosed
    refine sub_eq_zero.1 (eq_zero_of_forall_integral_mul_eq_zero hμ
      ((h.contMDiff_apply c _ hw').sub (h.contMDiff_apply c w hw)) isOpen_univ
      (fun f hf hfc _ => ?_) (x := x) trivial)
    have hi : ∀ {v : Kernel E k}, IsTestKernel v → Integrable (fun y => f y * δ y c v) μ :=
      fun hv => (hf.continuous.mul (h.contMDiff_apply c _ hv).continuous
        ).integrable_of_hasCompactSupport hfc.mul_right
    simp only [mul_sub]
    rw [integral_sub (hi hw') (hi hw), ← h.apply_firstTensor hf hfc c hw',
      ← h.apply_firstTensor hf hfc c hw, firstTensor_reindex,
      hFs.apply_reindex hF hFc _ (isSmoothKernel_firstTensor hf c hw.1), sub_self]
  · refine eq_zero_of_forall_integral_mul_eq_zero hμ (h.contMDiff_apply c w hw) isOpen_univ
      (fun f hf hfc _ => ?_) (x := x) trivial
    rw [← h.apply_firstTensor hf hfc c hw]
    refine hFd _ (isTestKernel_firstTensor hf hfc c hw) fun y α hα => ?_
    simp only [firstTensor]
    split_ifs with hc
    · rw [h0 _ _ ?_, mul_zero]
      simp only [FieldBundle.wordDegree, Fin.sum_univ_add, Fin.sum_univ_one, hc] at hα
      simp only [FieldBundle.wordDegree, Function.comp_apply]
      omega
    · rfl

end IsFirstDerivative

end BVTheory

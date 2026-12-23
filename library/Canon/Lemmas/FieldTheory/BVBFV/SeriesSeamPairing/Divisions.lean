/-
The pairing of two states along a seam is the sum over divisions of the variables.
-/
import Canon.Lemmas.FieldTheory.BVBFV.OrientationReversal
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Unique

/-!
# The pairing along a seam as a sum over divisions

The kernels of a functional of fields on the seam, with a real and an imaginary part, are complex
forms.  So the Gaussian integral over the fields on the seam is the contraction of two functionals
that can be contracted, and the pairing along the seam is the sum over all divisions of the
variables between the two pieces.

## Main results

* `BVBFV.isSeamIntegral_of_isCompositeSeamContraction`
* `BVBFV.isSeriesSeamPairing_iff`
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Kernels

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {k : ℕ}

/-- The complex form `(-1) ^ k (a + i b)` of a kernel with the real part `a` and the imaginary
part `b`. -/
def ofKernel (κ : SeamKernel G k) : SeamForm G k :=
  ⟨κ.1, fun y => ((-1 : ℝ) ^ k) • (Complex.ofRealCLM.compContinuousAlternatingMap (κ.2.1 y) +
    Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap (κ.2.2 y))⟩

theorem parts_ofKernel (κ : SeamKernel G k) :
    (ofKernel κ).parts =
      ⟨κ.1, (fun y => (-1 : ℝ) ^ k • κ.2.1 y), fun y => (-1 : ℝ) ^ k • κ.2.2 y⟩ := by
  refine congrArg (Sigma.mk κ.1) (Prod.ext (funext fun y => ?_) (funext fun y => ?_)) <;>
    refine ContinuousAlternatingMap.ext fun w => ?_
  · show ((-1 : ℝ) ^ k • ((κ.2.1 y w : ℂ) + Complex.I • (κ.2.2 y w : ℂ))).re = _
    simp [-Complex.real_smul, Complex.smul_re]
    rfl
  · show ((-1 : ℝ) ^ k • ((κ.2.1 y w : ℂ) + Complex.I • (κ.2.2 y w : ℂ))).im = _
    simp [-Complex.real_smul, Complex.smul_im]
    rfl

theorem kernelIntegrand_ofKernel (fs : (Fin k → G.S) → List (HomForm (PowerVector n k)))
    (κ : SeamKernel G k) : kernelIntegrand G fs (ofKernel κ).parts =
      fun x y w => (-1 : ℂ) ^ k * kernelIntegrand G fs κ x y w := by
  funext x y w
  rw [parts_ofKernel]
  simp only [kernelIntegrand]
  rw [wedgeValue_smul, wedgeValue_smul]
  push_cast
  ring

theorem kernelProduct_ofKernel (κ κ' : SeamKernel G k) :
    kernelProduct G (ofKernel κ).parts (ofKernel κ').parts = kernelProduct G κ κ' := by
  have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2 : ∀ {d d' : ℕ} (a : PowerVector n k [⋀^Fin d]→L[ℝ] ℝ)
      (b : PowerVector n k [⋀^Fin d']→L[ℝ] ℝ) (w : Fin (0 * (n + 1) + k * n) → PowerVector n k),
      wedgeValue [⟨d, (-1 : ℝ) ^ k • a⟩, ⟨d', (-1 : ℝ) ^ k • b⟩] w =
        wedgeValue [⟨d, a⟩, ⟨d', b⟩] w :=
    fun a b w => by
      refine (wedgeValue_smul [] [⟨_, (-1 : ℝ) ^ k • b⟩] ((-1 : ℝ) ^ k) a w).trans ?_
      refine (congrArg _ (wedgeValue_smul [⟨_, a⟩] [] ((-1 : ℝ) ^ k) b w)).trans ?_
      rw [← mul_assoc, h1, one_mul]
      rfl
  funext x y w
  rw [parts_ofKernel, parts_ofKernel]
  simp only [kernelProduct, kernelIntegrand, List.cons_append, List.nil_append, h2]

/-- The sign is that of the weights, of the contraction and of the products of integrals. -/
theorem wickSign_eq (q : Fin k → Fin (n + 1)) (e : ℤ) :
    (((wickSign n q e : ℤˣ) : ℤ) : ℂ) =
      ((-1) ^ n) ^ k * (contractionSign n q e * interleavingSign n q) := by
  have h : ((-1 : ℂ) ^ n) ^ k = ((((∑ _r : Fin k, (n : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_mul,
      mul_comm, ← Nat.cast_mul, Int.negOnePow_def, zpow_natCast]
    simp
  have h2 : ∀ r : Fin k, Finset.univ.filter (fun s => r < s) = Finset.Ioi r := fun r => by
    ext s
    simp
  have h3 : ∀ r, ((n + 1 + (q r : ℕ) : ℕ) : ℤ) = 1 + n + (q r : ℕ) := fun r => by
    push_cast
    ring
  rw [contractionSign, interleavingSign, h, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, wickSign]
  congr 4
  simp only [h2, h3, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.sum_add_distrib]
  ring
/-- The homogeneity of a kernel gives that of its complex form. -/
theorem ofKernel_smul {κ : SeamKernel G k} {p : Fin k → ℕ} (h : IsBlockHomogeneous G κ p)
    (y : Fin k → G.S) (c : Fin k → ℝ) (w : Fin κ.1 → PowerVector n k) :
    (ofKernel κ).2 y (fun b r => c r • w b r) = (∏ r, c r ^ p r) • (ofKernel κ).2 y w := by
  obtain ⟨h1, h2⟩ := h y c w
  refine (congrArg₂ (fun a b : ℝ => (-1 : ℝ) ^ k • ((a : ℂ) + Complex.I • (b : ℂ))) h1 h2).trans ?_
  show _ = (∏ r, c r ^ p r) • ((-1 : ℝ) ^ k • ((κ.2.1 y w : ℂ) + Complex.I • (κ.2.2 y w : ℂ)))
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

variable {ι ρ : Type} {deg : ρ → ℕ} {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
  {f : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
  {a : List (compositeSpace n P.N ι ρ P.aPart deg).Point}

variable (G j inA f a) in
/-- The form `κ` is a kernel at one order and for one choice of components and degrees. -/
def IsKernelAt (i : Fin k → ι) (p : Fin k → Fin (n + 1)) (K : ℕ) (e : ℤ) (κ : SeamForm G k) :
    Prop :=
  (∀ y (c : Fin k → ℝ) w, κ.2 y (fun b r => c r • w b r) =
      (∏ r, c r ^ (n - (p r : ℕ))) • κ.2 y w) ∧
    ∀ β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (p r),
      (∀ r, ∀ z ∉ Set.range j, (β r).1 z = 0) →
        let F := seamIntegrand G fun y => κ.value (List.ofFn fun r => ⟨p r,
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin (p r)]→L[ℝ] ℝ from
            Manifold.pullback (𝓡 n) (𝓡 n) j (β r).1 (y r)).compContinuousLinearMap
              (ContinuousLinearMap.proj r)⟩) y
        IsConfigurationIntegrable M.orientation (-G.seamOrientation) F ∧
        (PowerSeries.coeff K (f (List.ofFn (fun r =>
          ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, p r), β r⟩) ++ a))).coeff e =
            configurationIntegral M.orientation (-G.seamOrientation) F

theorem isKernelAt_ofKernel {i : Fin k → ι} {p : Fin k → Fin (n + 1)} {K : ℕ} {e : ℤ}
    {κ : SeamKernel G k} (hκ : IsBlockHomogeneous G κ fun r => n - (p r : ℕ))
    (h : ∀ β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (p r),
      (∀ r, ∀ z ∉ Set.range j, (β r).1 z = 0) →
        let F := kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) j (β r).1) r y) κ
        IsConfigurationIntegrable M.orientation G.seamOrientation F ∧
        (PowerSeries.coeff K (f (List.ofFn (fun r =>
          ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, p r), β r⟩) ++ a))).coeff e =
            configurationIntegral M.orientation G.seamOrientation F) :
    IsKernelAt G j inA f a i p K e (ofKernel κ) := by
  refine ⟨ofKernel_smul hκ, fun β hβ => ?_⟩
  obtain ⟨h1, h2⟩ := h β hβ
  have h3 := seamIntegrand_value (ofKernel κ) fun y => List.ofFn fun r =>
    seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) j (β r).1) r y
  rw [kernelIntegrand_ofKernel] at h3
  have h4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  refine ⟨isConfigurationIntegrable_neg.2 ?_, h2.trans ?_⟩
  · exact h3 ▸ h1.mul_left _
  · refine (Eq.trans (configurationIntegral_neg ..) ?_).symm
    refine (congrArg ((-1 : ℂ) ^ k * configurationIntegral M.orientation G.seamOrientation ·)
      h3).trans ?_
    rw [configurationIntegral_mul_left, ← mul_assoc, h4, one_mul]

end Kernels

section Contraction

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {k : ℕ}
  {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
  {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
  {a : List (c₂.gaugeData.variables ι).Point} {c : List (c₁.gaugeData.variables ι).Point}

theorem isKernelAt_of_isSeamKernelB {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {K : ℕ} {e : ℤ}
    {κ : SeamKernel G k} (h : IsSeamKernelB G f₂ a i q K e κ) :
    IsKernelAt (deg := c₂.gaugeData.deg) G G.seam₁ false f₂ a i q K e (ofKernel κ) :=
  isKernelAt_ofKernel h.1 fun β hβ => h.2 fun r => ⟨(β r).1, (β r).2.1, hβ r⟩

theorem isKernelAt_of_isSeamKernelA {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {K : ℕ} {e : ℤ}
    {κ : SeamKernel G k} (h : IsSeamKernelA G f₁ c i q K e κ) :
    IsKernelAt (deg := c₁.gaugeData.deg) G G.seam₂ true f₁ c i (fun r => (q r).rev) K e
      (ofKernel κ) := by
  have hrev : ∀ r, n - (q r : ℕ) = ((q r).rev : ℕ) := fun r => by rw [Fin.val_rev]; omega
  refine isKernelAt_ofKernel ?_ ?_
  · simpa only [← hrev, Nat.sub_sub_self (Nat.lt_succ_iff.1 (q _).isLt)] using h.1
  have key : ∀ d : Fin k → ℕ, (fun r => n - (q r : ℕ)) = d →
      ∀ β : ∀ r, sideForms n M₁.N M₁.aPart (d r),
      (∀ r, ∀ z ∉ Set.range G.seam₂, (β r).1 z = 0) →
        let F := kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (β r).1) r y) κ
        IsConfigurationIntegrable M.orientation G.seamOrientation F ∧
        (PowerSeries.coeff K (f₁ (List.ofFn (fun r =>
          (⟨Sum.inr (true, ⟨[i r], List.cons_ne_nil _ _⟩, d r), β r⟩ :
            (c₁.gaugeData.variables ι).Point)) ++ c))).coeff e =
            configurationIntegral M.orientation G.seamOrientation F := by
    rintro _ rfl β hβ
    exact h.2 fun r => ⟨(β r).1, (β r).2.1, hβ r⟩
  exact key _ (funext hrev)

/-- A kernel of a vanishing dependence can be taken to be zero. -/
theorem exists_isSeamKernelB_zero (h : SeamContractible G f₂ f₁) (i : Fin k → ι)
    (q : Fin k → Fin (n + 1)) (K : ℕ) (e : ℤ) : ∃ κ, IsSeamKernelB G f₂ a i q K e κ ∧
      ((∀ β : ∀ r, formsOn M₂ (Set.range G.seam₁) (q r : ℕ), (PowerSeries.coeff K
        (f₂ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e = 0) →
          κ.2 = 0) := by
  obtain ⟨κ, hκ⟩ := h.kernelB a i q K e
  by_cases h0 : ∀ β : ∀ r, formsOn M₂ (Set.range G.seam₁) (q r : ℕ), (PowerSeries.coeff K
    (f₂ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e = 0
  · have hz : ∀ fs : (Fin k → G.S) → List (HomForm (PowerVector n k)),
        kernelIntegrand G fs (⟨0, 0⟩ : SeamKernel G k) =
          fun x y w => (0 : ℂ) * kernelIntegrand G fs κ x y w := by
      intro fs
      funext x y w
      refine Eq.trans ?_ (zero_mul _).symm
      simp only [kernelIntegrand, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
      rw [wedgeValue_eq_zero_of_mem (q := 0) (by simp)]
      simp
    refine ⟨⟨0, 0⟩, ⟨fun y c w => by simp, fun β => ?_⟩, fun _ => rfl⟩
    obtain ⟨h1, _⟩ := hκ.2 β
    rw [hz, h0 β]
    refine ⟨h1.mul_left _, ?_⟩
    rw [configurationIntegral_mul_left, zero_mul]
  · exact ⟨κ, hκ, fun h1 => absurd h1 h0⟩

theorem contractionIntegrand_ofKernel (κ μ : (Fin k → Fin (n + 1)) → SeamKernel G k) (d : ℤ) :
    contractionIntegrand G (fun q => ofKernel (κ q)) (fun q => ofKernel (μ fun r => (q r).rev)) d =
      fun x y w => ((-1) ^ n) ^ k * signedKernelSum G d κ μ x y w := by
  funext x y w
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 := congrFun (congrFun (congrFun (kernelProduct_ofKernel (κ q) (μ q)) x) y) w
  simp only [Fin.rev_rev]
  rw [← h1]
  refine (Units.smul_def _ _).trans ((zsmul_eq_mul _ _).trans ?_)
  rw [wickSign_eq, mul_assoc]
  rfl

variable [Fintype ι]

/-- **The Gaussian integral is the contraction along the seam** of two functionals that can be
contracted. -/
theorem isSeamIntegral_of_isCompositeSeamContraction (h : SeamContractible G f₂ f₁) {w : StateRing}
    (hw : IsCompositeSeamContraction G f₂ f₁ a c w) :
    IsSeamIntegral (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G f₂ f₁ a c w := by
  classical
  choose κ hκ hκ0 using fun k (i : Fin k → ι) q K e =>
    exists_isSeamKernelB_zero (a := a) h i q K e
  choose μ hμ using fun k (i : Fin k → ι) q K e => h.kernelA c i q K e
  refine ⟨fun k i q K e => ofKernel (κ k i q K e),
    fun k i q K e => ofKernel (μ k i (fun r => (q r).rev) K e),
    fun k i q K e => isKernelAt_of_isSeamKernelB (hκ k i q K e), fun k i q K e => ?_, ?_, ?_⟩
  · have h1 := isKernelAt_of_isSeamKernelA (hμ k i (fun r => (q r).rev) K e)
    rwa [show (fun r => ((q r).rev).rev) = q from funext fun r => Fin.rev_rev _] at h1
  · intro k i K₂ e₂ K₁ e₁
    refine isConfigurationIntegrable_neg.2 ((congrArg _
      (contractionIntegrand_ofKernel (fun q => κ k i q K₂ e₂) (fun q => μ k i q K₁ e₁) _)).mpr ?_)
    exact (h.integrable a c i K₂ K₁ e₂ e₁ _ _ (fun q => hκ k i q K₂ e₂)
      fun q => hμ k i q K₁ e₁).mul_left _
  · intro K
    obtain ⟨m₀, hm₀⟩ := h.vanish a K
    choose S hS using fun k (i : Fin k → ι) K => h.finiteB a i K
    set m := max m₀ ((Finset.range (m₀ + 1)).sup fun k => Finset.univ.sup fun i : Fin k → ι =>
      (Finset.range (K + 1)).sup fun K' => (S k i K').sup Int.natAbs) with hm
    have h0 : ∀ k (i : Fin k → ι) (q : Fin k → Fin (n + 1)), ∀ K' ≤ K, ∀ e : ℤ, m < k ∨ m < |e| →
        ∀ β : ∀ r, formsOn M₂ (Set.range G.seam₁) (q r : ℕ), (PowerSeries.coeff K'
          (f₂ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e = 0 := by
      intro k i q K' hK' e he β
      by_cases hk : m₀ < k
      · rw [hm₀ k hk K' hK' i q β]
        rfl
      · refine hS k i K' e (fun hes => ?_) q β
        have h1 : e.natAbs ≤ m := le_trans (le_trans (le_trans (le_trans
          (Finset.le_sup (f := Int.natAbs) hes)
          (Finset.le_sup (f := fun K' => (S k i K').sup Int.natAbs)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hK'))))
          (Finset.le_sup (f := fun i : Fin k → ι => (Finset.range (K + 1)).sup fun K' =>
            (S k i K').sup Int.natAbs) (Finset.mem_univ i)))
          (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin k → ι =>
            (Finset.range (K + 1)).sup fun K' => (S k i K').sup Int.natAbs)
            (Finset.mem_range.2 (by omega)))) (le_max_right _ _)
        have h2 : m₀ ≤ m := le_max_left _ _
        rw [Int.abs_eq_natAbs] at he
        omega
    refine ⟨m, fun k i q K' hK' e he => ?_, fun e => ?_⟩
    · have h1 := hκ0 k i q K' e (h0 k i q K' hK' e he)
      refine funext fun y => ContinuousAlternatingMap.ext fun w => ?_
      show (-1 : ℝ) ^ k • (((κ k i q K' e).2.1 y w : ℂ) +
        Complex.I • ((κ k i q K' e).2.2 y w : ℂ)) = 0
      rw [show (κ k i q K' e).2.1 y w = 0 from congrArg (fun p => p.1 y w) h1,
        show (κ k i q K' e).2.2 y w = 0 from congrArg (fun p => p.2 y w) h1]
      simp
    · refine (coeff_eq_contractionCoeff h hw (m := m)
        (VanishesBeyond.mono hm₀ (le_max_left _ _)) e).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K₂ hK₂ => ?_
      have hterm : ∀ e₂ : ℤ, configurationIntegral M.orientation (-G.seamOrientation)
          (contractionIntegrand G (fun q => ofKernel (κ k i q K₂ e₂))
            (fun q => ofKernel (μ k i (fun r => (q r).rev) (K - K₂) (e - e₂ - k)))
              ((c₂.gaugeData.variables ι).listDegree a)) =
          ((-1) ^ n) ^ k * ((-1) ^ k *
            seamTerm G f₂ f₁ a c i K₂ (K - K₂) e₂ (e - e₂ - k)) := fun e₂ => by
        rw [configurationIntegral_neg,
          seamTerm_eq (fun q => hκ k i q K₂ e₂) fun q => hμ k i q (K - K₂) (e - e₂ - k)]
        refine (congrArg (fun F => (-1 : ℂ) ^ k * configurationIntegral M.orientation
          G.seamOrientation F) (contractionIntegrand_ofKernel (fun q => κ k i q K₂ e₂)
            (fun q => μ k i q (K - K₂) (e - e₂ - k)) _)).trans ?_
        rw [configurationIntegral_mul_left, mul_left_comm]
      rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (-m : ℤ) m)]
      · refine Eq.trans ?_ (congrArg (_ * ·) (Finset.sum_congr rfl fun e₂ _ => hterm e₂)).symm
        rw [← Finset.mul_sum, ← Finset.mul_sum, pow_succ, ← mul_assoc, mul_pow, mul_pow]
        ring
      · intro e₂ he₂
        by_contra hn
        refine he₂ (seamTerm_eq_zero_left h fun q β => h0 k i q K₂
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK₂)) e₂ (Or.inr ?_) β)
        rw [Finset.coe_Icc, Set.mem_Icc, ← abs_le] at hn
        exact not_le.1 hn

end Contraction

section Divisions

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ρ₁ ρ₂ : Type}
  {deg₂ : ρ₂ → ℕ} {deg₁ : ρ₁ → ℕ} {ι : Type}

variable (G deg₂ deg₁ ι) in
/-- The part of a variable of `M` on `M₂`. -/
abbrev variableOnFirst : GradedMap
    (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁))
    (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂) 0 :=
  restrictVariableLeft G deg₂ deg₁ ι G.outer_aPart_left G.outer_bPart_left

variable (G deg₂ deg₁ ι) in
/-- The part of a variable of `M` on `M₁`. -/
abbrev variableOnSecond : GradedMap
    (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁))
    (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁) 0 :=
  restrictVariableRight G deg₂ deg₁ ι G.outer_aPart_right G.outer_bPart_right

/-- On a variable of the piece `M₂` the restriction to `M₂` is that variable, and the one to `M₁`
is zero. -/
theorem apply_of_inl
    {x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point}
    {v : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    (h : IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G x (Sum.inl v)) :
    (variableOnFirst G deg₂ deg₁ ι).apply x = [v] ∧
      ∀ y ∈ (variableOnSecond G deg₂ deg₁ ι).apply x, y.2 = 0 := by
  obtain ⟨⟨inA, i, r⟩ | ⟨inA, I, q⟩, t⟩ := v
  · obtain rfl := h
    exact ⟨rfl, fun y hy => absurd hy (List.not_mem_nil)⟩
  · obtain ⟨h0, γ, rfl, hγ⟩ := h
    cases inA
    · obtain ⟨h1, h2⟩ := G.restrict_unique G.outer_bPart_left G.outer_bPart_right γ t 0
        (fun s => ⟨h0 s, rfl⟩) hγ
      refine ⟨congrArg (fun α => [(⟨Sum.inr (false, I, q), α⟩ :
        (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point)]) h1.symm, fun y hy => ?_⟩
      rw [List.mem_singleton.1 hy]
      exact h2.symm
    · obtain ⟨h1, h2⟩ := G.restrict_unique G.outer_aPart_left G.outer_aPart_right γ t 0
        (fun s => ⟨h0 s, rfl⟩) hγ
      refine ⟨congrArg (fun α => [(⟨Sum.inr (true, I, q), α⟩ :
        (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point)]) h1.symm, fun y hy => ?_⟩
      rw [List.mem_singleton.1 hy]
      exact h2.symm

/-- The same with the pieces exchanged. -/
theorem apply_of_inr
    {x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point}
    {v : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point}
    (h : IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G x (Sum.inr v)) :
    (∀ y ∈ (variableOnFirst G deg₂ deg₁ ι).apply x, y.2 = 0) ∧
      (variableOnSecond G deg₂ deg₁ ι).apply x = [v] := by
  obtain ⟨⟨inA, i, r⟩ | ⟨inA, I, q⟩, t⟩ := v
  · obtain rfl := h
    exact ⟨fun y hy => absurd hy (List.not_mem_nil), rfl⟩
  · obtain ⟨h0, γ, rfl, hγ⟩ := h
    cases inA
    · obtain ⟨h1, h2⟩ := G.restrict_unique G.outer_bPart_left G.outer_bPart_right γ 0 t
        (fun s => ⟨rfl, h0 s⟩) hγ
      refine ⟨fun y hy => ?_, congrArg (fun α => [(⟨Sum.inr (false, I, q), α⟩ :
        (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point)]) h2.symm⟩
      rw [List.mem_singleton.1 hy]
      exact h1.symm
    · obtain ⟨h1, h2⟩ := G.restrict_unique G.outer_aPart_left G.outer_aPart_right γ 0 t
        (fun s => ⟨rfl, h0 s⟩) hγ
      refine ⟨fun y hy => ?_, congrArg (fun α => [(⟨Sum.inr (true, I, q), α⟩ :
        (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point)]) h2.symm⟩
      rw [List.mem_singleton.1 hy]
      exact h1.symm

/-- A formal functional vanishes on a list that starts with a zero vector. -/
theorem formal_zero {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]
    {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) {x : W.Point} (hx : x.2 = 0)
    (l : List W.Point) : f (x :: l) = 0 := by
  have h := hf.2.1 [] l x.1 0 x.2
  rw [zero_smul, zero_smul, ← hx] at h
  exact h

/-- **The sum over the divisions has one term on variables of the pieces.** -/
theorem pairSum_of_isOuterVariable
    {w : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point →
      List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing} (hw : IsBiformal w)
    {l : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point}
    {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point}
    (h : List.Forall₂ (IsOuterVariable G) l (a.map Sum.inl ++ c.map Sum.inr)) :
    pairSum (variableOnFirst G deg₂ deg₁ ι) (variableOnSecond G deg₂ deg₁ ι) w l =
      w a c := by
  have h0 : ∀ l : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point,
      pairSum (variableOnFirst G deg₂ deg₁ ι) (variableOnSecond G deg₂ deg₁ ι)
        (fun _ _ => (0 : StateRing)) l = 0 := fun l => by
      have := pairSum_mul_left (variableOnFirst G deg₂ deg₁ ι)
        (variableOnSecond G deg₂ deg₁ ι) 0 w l
      simpa using this
  induction a generalizing l w with
  | cons v a ih =>
    obtain ⟨x, l, hx, hl, rfl⟩ := List.forall₂_cons_right_iff.1 h
    obtain ⟨h1, h2⟩ := apply_of_inl hx
    rw [pairSum_cons, h1, List.map_singleton, List.sum_singleton, ih (hw.insertLeft v) hl]
    refine (congrArg _ (List.sum_eq_zero fun z hz => ?_)).trans (add_zero _)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    refine Eq.trans (congrArg (pairSum _ _ · l) (funext fun a => funext fun c => ?_)) (h0 l)
    rw [formal_zero (hw.2 a) (h2 y hy), mul_zero]
  | nil =>
    induction c generalizing l w with
    | nil =>
      obtain rfl := List.forall₂_nil_right_iff.1 h
      simp [pairSum, splits, comap, GradedMap.choices]
    | cons v c ih =>
      obtain ⟨x, l, hx, hl, rfl⟩ := List.forall₂_cons_right_iff.1 h
      obtain ⟨h1, h2⟩ := apply_of_inr hx
      rw [pairSum_cons, h2, List.map_singleton, List.sum_singleton,
        ih (hw.insertRight _ v) hl]
      refine (congrArg (· + _) (List.sum_eq_zero fun z hz => ?_)).trans ((zero_add _).trans ?_)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        refine Eq.trans (congrArg (pairSum _ _ · l) (funext fun a => funext fun c => ?_)) (h0 l)
        exact formal_zero (hw.1 c) (h1 y hy) a
      · simp [GradedSpace.listDegree, koszulSign]

/-- A functional that follows the real combinations of a formal functional is formal. -/
theorem mem_formalFunctionals_of_combination {W : GradedSpace} {f g : List W.Point → StateRing}
    (hf : f ∈ formalFunctionals W StateRing)
    (h : ∀ {l l₁ l₂ : List W.Point} (r₁ r₂ : ℝ), W.listDegree l₁ = W.listDegree l →
      W.listDegree l₂ = W.listDegree l →
      (∀ pre, f (pre ++ l) = r₁ • f (pre ++ l₁) + r₂ • f (pre ++ l₂)) →
        g l = r₁ • g l₁ + r₂ • g l₂) : g ∈ formalFunctionals W StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩
  · have := h (l := pre ++ ⟨i, v + v'⟩ :: post) (l₁ := pre ++ ⟨i, v⟩ :: post)
      (l₂ := pre ++ ⟨i, v'⟩ :: post) 1 1 (by simp [GradedSpace.listDegree])
      (by simp [GradedSpace.listDegree]) fun l => by
        simp only [one_smul, ← List.append_assoc]
        exact hf.1 _ _ _ _ _
    simpa using this
  · have := h (l := pre ++ ⟨i, r • v⟩ :: post) (l₁ := pre ++ ⟨i, v⟩ :: post)
      (l₂ := pre ++ ⟨i, v⟩ :: post) r 0 (by simp [GradedSpace.listDegree])
      (by simp [GradedSpace.listDegree]) fun l => by
        simp only [zero_smul, add_zero, ← List.append_assoc]
        exact hf.2.1 _ _ _ _ _
    simpa using this
  · have := h (l := pre ++ x :: y :: post) (l₁ := pre ++ y :: x :: post)
      (l₂ := pre ++ y :: x :: post)
      ((((W.degree x.1 * W.degree y.1).negOnePow : ℤˣ) : ℤ) : ℝ) 0
      (by simp [GradedSpace.listDegree]; ring) (by simp [GradedSpace.listDegree]; ring) fun l => by
        rw [zero_smul, add_zero, ← koszulSign_mul_eq_smul, ← List.append_assoc, ← List.append_assoc]
        exact hf.2.2 _ _ _ _
    rwa [zero_smul, add_zero, ← koszulSign_mul_eq_smul] at this

variable [Fintype ι] {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂} {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
  {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}

/-- **The Gaussian integral is formal in the variables of either piece.** -/
theorem isBiformal_of_contractible (h : SeamContractible G f₂ f₁)
    (hf₂ : f₂ ∈ formalFunctionals (c₂.gaugeData.variables ι) StateRing)
    (hf₁ : f₁ ∈ formalFunctionals (c₁.gaugeData.variables ι) StateRing)
    {w : List (c₂.gaugeData.variables ι).Point → List (c₁.gaugeData.variables ι).Point → StateRing}
    (hw : ∀ a c, IsCompositeSeamContraction G f₂ f₁ a c (w a c)) : IsBiformal w :=
  ⟨fun c => mem_formalFunctionals_of_combination hf₂ fun _ _ hd hd' hf =>
      contraction_combination_left h (hw _ c) (hw _ c) (hw _ c) hd hd' hf,
    fun a => mem_formalFunctionals_of_combination hf₁ fun _ _ _ _ hf =>
      contraction_combination_right h (hw a _) (hw a _) (hw a _) hf⟩

/-- **The pairing of two functionals with kernels is the one defined with divisions of lists.** -/
theorem isSeriesSeamPairing_iff (h : SeamContractible G f₂ f₁)
    (hf₂ : f₂ ∈ formalFunctionals (c₂.gaugeData.variables ι) StateRing)
    (hf₁ : f₁ ∈ formalFunctionals (c₁.gaugeData.variables ι) StateRing)
    {F : List (gluedVariables c₂ c₁ G ι).Point → StateRing} :
    IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G f₂ f₁ F ↔
      IsCompositeSeamPairing G f₂ f₁ F := by
  classical
  choose w hw using exists_isCompositeSeamContraction h
  have hb := isBiformal_of_contractible h hf₂ hf₁ hw
  have hnew : IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G f₂ f₁
      (pairSum (leftVariable G c₂ c₁ ι) (rightVariable G c₂ c₁ ι) w) :=
    ⟨pairSum_mem hb, fun l a c hl => by
      have e : pairSum (leftVariable G c₂ c₁ ι) (rightVariable G c₂ c₁ ι) w l = w a c :=
        pairSum_of_isOuterVariable hb hl
      rw [e]
      exact isSeamIntegral_of_isCompositeSeamContraction h (hw a c)⟩
  have hold : IsCompositeSeamPairing G f₂ f₁
      (pairSum (leftVariable G c₂ c₁ ι) (rightVariable G c₂ c₁ ι) w) := by
    have hl := comap_eq_ite_filterMap (R := StateRing) (leftVariable G c₂ c₁ ι) _
      fun x => (apply_toList G x).1
    have hr := comap_eq_ite_filterMap (R := StateRing) (rightVariable G c₂ c₁ ι) _
      fun x => (apply_toList G x).2
    refine ⟨pairSum_mem hb, _, _, isVariableRestriction_variables G, fun l => ⟨fun s t => comap
      (leftVariable G c₂ c₁ ι) (fun a => comap (rightVariable G c₂ c₁ ι) (w a) t) s,
      fun s _ h => ?_, fun s _ h => ?_, rfl⟩⟩
    · dsimp only
      rw [hl, if_pos h.1, hr, if_pos h.2]
      exact hw _ _
    · dsimp only
      rw [hl]
      split_ifs with h₁
      · rw [hr, if_neg fun h₂ => h ⟨h₁, h₂⟩]
      · rfl
  exact ⟨fun hF => hF.eq hnew ▸ hold, fun hF => hF.eq hold ▸ hnew⟩

end Divisions

end BVBFV

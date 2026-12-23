/-
Kernels of the dependence on seam fields are unique up to null sets.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamForms
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelNull

/-!
# Uniqueness of seam kernels

Two kernels of the same dependence on seam fields have almost everywhere in coordinates the same
product with any other kernel, so the integral of the signed sum of products over the degrees does
not depend on the choice; if the dependence is zero, this integral is zero.

## Main results

* `BVBFV.configurationIntegral_signedKernelSum_eq`
* `BVBFV.configurationIntegral_signedKernelSum_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} {deg : Fin k → ℕ}

/-- A block homogeneous kernel is one in the total degree. -/
theorem IsBlockHomogeneous.exists_parts {κ : SeamKernel G k} (hκ : IsBlockHomogeneous G κ deg) :
    ∃ a b : (Fin k → G.S) → PowerVector n k [⋀^Fin (∑ r, deg r)]→L[ℝ] ℝ,
      IsBlockHomogeneous G (⟨∑ r, deg r, a, b⟩ : SeamKernel G k) deg ∧
      ∀ (y : Fin k → G.S) (pre post : List (HomForm (PowerVector n k))) (N : ℕ)
        (w : Fin N → PowerVector n k),
        wedgeValue (pre ++ ⟨κ.1, κ.2.1 y⟩ :: post) w =
            wedgeValue (pre ++ ⟨∑ r, deg r, a y⟩ :: post) w ∧
          wedgeValue (pre ++ ⟨κ.1, κ.2.2 y⟩ :: post) w =
            wedgeValue (pre ++ ⟨∑ r, deg r, b y⟩ :: post) w := by
  obtain ⟨d, a, b⟩ := κ
  by_cases hd : d = ∑ r, deg r
  · subst hd
    exact ⟨a, b, hκ, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hzero : ∀ δ : (Fin k → G.S) → PowerVector n k [⋀^Fin d]→L[ℝ] ℝ,
      (∀ (y : Fin k → G.S) (c : Fin k → ℝ) (w : Fin d → PowerVector n k),
        δ y (fun i r => c r • w i r) = (∏ r, c r ^ deg r) * δ y w) → ∀ y, δ y = 0 := by
    refine fun δ hδ y => ContinuousAlternatingMap.ext fun w => ?_
    have h := hδ y (fun _ => 2) w
    rw [Finset.prod_pow_eq_pow_sum, show δ y (fun i r => (2 : ℝ) • w i r) =
      (∏ _i : Fin d, (2 : ℝ)) * δ y w from (δ y).toMultilinearMap.map_smul_univ (fun _ => 2) w,
      Finset.prod_const, Finset.card_fin] at h
    rcases mul_eq_mul_right_iff.1 h with h | h
    · exact absurd (Nat.pow_right_injective le_rfl (by exact_mod_cast h)) hd
    · exact h
  refine ⟨0, 0, fun y c w => ⟨?_, ?_⟩, fun y pre post N w => ⟨?_, ?_⟩⟩
  · simp
  · simp
  all_goals
    dsimp only
    first
      | rw [show a y = 0 from hzero a (fun y c w => (hκ y c w).1) y]
      | rw [show b y = 0 from hzero b (fun y c w => (hκ y c w).2) y]
    rw [Pi.zero_apply, wedgeValue_eq_zero_of_mem (q := d) (by simp),
      wedgeValue_eq_zero_of_mem (q := ∑ r, deg r) (by simp)]

/-- **Kernels with equal integrals against all fields** give equal products almost everywhere. -/
theorem ae_wedgeValue_eq_of_integral_eq {q : Fin k → ℕ} (hq : ∀ r, q r + deg r = n)
    {κ κ' : SeamKernel G k} (hκ : IsBlockHomogeneous G κ deg)
    (hκ' : IsBlockHomogeneous G κ' deg)
    (h : ∀ θ : ∀ r, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (q r)]→L[ℝ] ℝ,
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) →
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ) ∧
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ') ∧
          configurationIntegral P.orientation G.seamOrientation
              (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ) =
            configurationIntegral P.orientation G.seamOrientation
              (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ'))
    (c : Fin 0 → P.M) (e : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e)),
      ∀ (pre post : List (HomForm (PowerVector n k))) (N : ℕ) (w : Fin N → PowerVector n k),
        wedgeValue (pre ++ ⟨κ.1, κ.2.1 (configurationBoundaryPoint e u)⟩ :: post) w =
            wedgeValue (pre ++ ⟨κ'.1, κ'.2.1 (configurationBoundaryPoint e u)⟩ :: post) w ∧
          wedgeValue (pre ++ ⟨κ.1, κ.2.2 (configurationBoundaryPoint e u)⟩ :: post) w =
            wedgeValue (pre ++ ⟨κ'.1, κ'.2.2 (configurationBoundaryPoint e u)⟩ :: post) w := by
  obtain ⟨a, b, hab, hw⟩ := hκ.exists_parts
  obtain ⟨a', b', hab', hw'⟩ := hκ'.exists_parts
  have hdiff := G.ae_eq_zero_of_forall_integral_kernelIntegrand hq (fun y => a y - a' y)
    (fun y => b y - b' y) (deg := deg)
    (fun y t w => ⟨by
      show a y _ - a' y _ = _ * (a y w - a' y w)
      rw [(hab y t w).1, (hab' y t w).1, mul_sub], by
      show b y _ - b' y _ = _ * (b y w - b' y w)
      rw [(hab y t w).2, (hab' y t w).2, mul_sub]⟩) (fun θ hθ => ?_) c e
  · filter_upwards [hdiff] with u hu pre post N w
    rw [(hw _ pre post N w).1, (hw' _ pre post N w).1, (hw _ pre post N w).2,
      (hw' _ pre post N w).2, sub_eq_zero.1 hu.1, sub_eq_zero.1 hu.2]
    exact ⟨rfl, rfl⟩
  obtain ⟨hi, hi', heq⟩ := h θ hθ
  set fs : (Fin k → G.S) → List (HomForm (PowerVector n k)) :=
    fun y => List.ofFn fun r => seamFactor G (θ r) r y
  set δ : SeamKernel G k := ⟨_, (fun y => a y - a' y), fun y => b y - b' y⟩
  have hsum : kernelIntegrand G fs κ = fun x y w =>
      kernelIntegrand G fs δ x y w + kernelIntegrand G fs κ' x y w := by
    funext x y w
    show (wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ) =
      ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ)) +
        ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ))
    rw [(hw y (fs y) [] _ _).1, (hw y (fs y) [] _ _).2, (hw' y (fs y) [] _ _).1,
      (hw' y (fs y) [] _ _).2, ← sub_add_cancel (a y) (a' y), ← sub_add_cancel (b y) (b' y),
      wedgeValue_add, wedgeValue_add]
    push_cast
    simp only [δ]
    ring
  have hδ : IsConfigurationIntegrable P.orientation G.seamOrientation
      (kernelIntegrand G fs δ) :=
    (Supplements.isConfigurationIntegrable_add_iff hi').1 (hsum ▸ hi)
  refine ⟨hδ, ?_⟩
  have h2 := (configurationIntegral_finsetSum (oM := P.orientation) (oN := G.seamOrientation)
    (Finset.univ : Finset (Fin 2)) ![kernelIntegrand G fs δ, kernelIntegrand G fs κ']
    fun j _ => by fin_cases j <;> assumption).2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← hsum, heq] at h2
  simpa using h2

/-- Integrals of forms which agree almost everywhere in coordinates. -/
theorem configurationIntegral_congr_ae
    {F F' : (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ}
    (hF : IsTopForm (n := n) F) (hF' : IsTopForm (n := n) F')
    (h : ∀ c e, ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e)), ∀ w,
      F (configurationBulkPoint c u) (configurationBoundaryPoint e u) w =
        F' (configurationBulkPoint c u) (configurationBoundaryPoint e u) w) :
    configurationIntegral P.orientation G.seamOrientation F =
      configurationIntegral P.orientation G.seamOrientation F' :=
  (Supplements.configurationIntegral_congr_integrand
    (iff_of_true hF.isConfigurationForm hF'.isConfigurationForm) fun c e => by
      filter_upwards [h c e] with u hu
      exact congrArg (_ * ·) (hu _)).2

/-- The product of two kernels is a form of top degree. -/
theorem isTopForm_kernelProduct (κ κ' : SeamKernel G k) :
    IsTopForm (n := n) (kernelProduct G κ κ') :=
  Supplements.isTopForm_add (G.isTopForm_kernelIntegrand _ κ')
    (Supplements.isTopForm_mul (fun _ _ => Complex.I) (G.isTopForm_kernelIntegrand _ κ'))

/-- The signed sum of products of kernels is a form of top degree. -/
theorem isTopForm_signedKernelSum (d : ℤ) (κ κ' : (Fin k → Fin (n + 1)) → SeamKernel G k) :
    IsTopForm (n := n) (signedKernelSum G d κ κ') :=
  Supplements.isTopForm_sum _ fun q _ =>
    Supplements.isTopForm_mul (fun _ _ => contractionSign n q d * interleavingSign n q)
      (isTopForm_kernelProduct (κ q) (κ' q))

section B

variable {f : List (c₁.gaugeData.variables ι).Point → StateRing}
  {a : List (c₁.gaugeData.variables ι).Point} {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
  {K : ℕ} {e : ℤ} {κ κ' : SeamKernel G k}

/-- **The product with a kernel of a `𝔹`-dependence does not depend on the kernel.** -/
theorem IsSeamKernelB.ae_kernelProduct_eq
    (hκ : IsSeamKernelB G f a i q K e κ) (hκ' : IsSeamKernelB G f a i q K e κ')
    (κ₂ : SeamKernel G k) (c : Fin 0 → P.M) (e' : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e')), ∀ w,
      kernelProduct G κ κ₂ (configurationBulkPoint c u) (configurationBoundaryPoint e' u) w =
        kernelProduct G κ' κ₂ (configurationBulkPoint c u) (configurationBoundaryPoint e' u) w := by
  filter_upwards [ae_wedgeValue_eq_of_integral_eq (q := fun r => (q r : ℕ))
    (fun r => Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (q r).isLt)) hκ.1 hκ'.1
    (fun θ hθ => by
      choose β hβ using fun r => G.exists_formsOn_seam₁ (hθ r)
      have h1 := hκ.2 β
      have h2 := hκ'.2 β
      simp only [hβ] at h1 h2
      exact ⟨h1.1, h2.1, h1.2.symm.trans h2.2⟩) c e'] with u hu w
  show (_ + Complex.I * _ : ℂ) + Complex.I * (_ + Complex.I * _ : ℂ) =
    (_ + Complex.I * _ : ℂ) + Complex.I * (_ + Complex.I * _ : ℂ)
  have hu' := fun post N w => hu [] post N w
  simp only [List.cons_append, List.nil_append] at hu' ⊢
  rw [(hu' _ _ _).1, (hu' _ _ _).1, (hu' _ _ _).2, (hu' _ _ _).2]

/-- **The product with a kernel of a vanishing `𝔹`-dependence is zero.** -/
theorem IsSeamKernelB.ae_kernelProduct_eq_zero
    (hκ : IsSeamKernelB G f a i q K e κ)
    (hf : ∀ β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ),
      PowerSeries.coeff K (f (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) = 0)
    (κ₂ : SeamKernel G k) (c : Fin 0 → P.M) (e' : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e')), ∀ w,
      kernelProduct G κ κ₂ (configurationBulkPoint c u) (configurationBoundaryPoint e' u) w = 0 := by
  have hz : ∀ (fs : (Fin k → G.S) → List (HomForm (PowerVector n k))),
      kernelIntegrand G fs (⟨∑ r, (n - (q r : ℕ)), 0, 0⟩ : SeamKernel G k) = fun _ _ _ => 0 := by
    intro fs
    funext x y w
    simp only [kernelIntegrand, Pi.zero_apply]
    rw [wedgeValue_eq_zero_of_mem (q := ∑ r, (n - (q r : ℕ))) (by simp)]
    simp
  have hzero : IsSeamKernelB G f a i q K e
      (⟨∑ r, (n - (q r : ℕ)), 0, 0⟩ : SeamKernel G k) := by
    refine ⟨fun y c w => by simp, fun β => ⟨?_, ?_⟩⟩
    · rw [hz]
      exact Supplements.isConfigurationIntegrable_zero
    · rw [hf β, hz, Supplements.configurationIntegral_zero]
      rfl
  filter_upwards [hκ.ae_kernelProduct_eq hzero κ₂ c e'] with u hu w
  rw [hu w]
  simp only [kernelProduct, kernelIntegrand, Pi.zero_apply, List.cons_append, List.nil_append]
  rw [wedgeValue_eq_zero_of_mem (q := ∑ r, (n - (q r : ℕ))) (by simp),
    wedgeValue_eq_zero_of_mem (q := ∑ r, (n - (q r : ℕ))) (by simp)]
  simp

end B

/-- **The product with a kernel of an `𝔸`-dependence does not depend on the kernel.** -/
theorem IsSeamKernelA.ae_kernelProduct_eq
    {f : List (c₂.gaugeData.variables ι).Point → StateRing}
    {a : List (c₂.gaugeData.variables ι).Point} {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
    {K : ℕ} {e : ℤ} {κ κ' : SeamKernel G k}
    (hκ : IsSeamKernelA G f a i q K e κ) (hκ' : IsSeamKernelA G f a i q K e κ')
    (κ₁ : SeamKernel G k) (c : Fin 0 → P.M) (e' : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e')), ∀ w,
      kernelProduct G κ₁ κ (configurationBulkPoint c u) (configurationBoundaryPoint e' u) w =
        kernelProduct G κ₁ κ' (configurationBulkPoint c u) (configurationBoundaryPoint e' u) w := by
  filter_upwards [ae_wedgeValue_eq_of_integral_eq (q := fun r => n - (q r : ℕ))
    (fun r => Nat.sub_add_cancel (Nat.lt_succ_iff.1 (q r).isLt)) hκ.1 hκ'.1
    (fun θ hθ => by
      choose β hβ using fun r => G.exists_formsOn_seam₂ (hθ r)
      have h1 := hκ.2 β
      have h2 := hκ'.2 β
      simp only [hβ] at h1 h2
      exact ⟨h1.1, h2.1, h1.2.symm.trans h2.2⟩) c e'] with u hu w
  show (_ + Complex.I * _ : ℂ) + Complex.I * (_ + Complex.I * _ : ℂ) =
    (_ + Complex.I * _ : ℂ) + Complex.I * (_ + Complex.I * _ : ℂ)
  rw [(hu _ [] _ _).1, (hu _ [] _ _).1, (hu _ [] _ _).2, (hu _ [] _ _).2]

variable {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
  {a₁ : List (c₁.gaugeData.variables ι).Point} {a₂ : List (c₂.gaugeData.variables ι).Point}
  {i : Fin k → ι} {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}
  {κ κ' μ μ' : (Fin k → Fin (n + 1)) → SeamKernel G k}

/-- **The integral of the signed sum does not depend on the kernels.** -/
theorem configurationIntegral_signedKernelSum_eq (d : ℤ)
    (hκ : ∀ q, IsSeamKernelB G f₁ a₁ i q K₁ e₁ (κ q))
    (hκ' : ∀ q, IsSeamKernelB G f₁ a₁ i q K₁ e₁ (κ' q))
    (hμ : ∀ q, IsSeamKernelA G f₂ a₂ i q K₂ e₂ (μ q))
    (hμ' : ∀ q, IsSeamKernelA G f₂ a₂ i q K₂ e₂ (μ' q)) :
    configurationIntegral P.orientation G.seamOrientation (signedKernelSum G d κ μ) =
      configurationIntegral P.orientation G.seamOrientation (signedKernelSum G d κ' μ') := by
  refine configurationIntegral_congr_ae (isTopForm_signedKernelSum _ _ _)
    (isTopForm_signedKernelSum _ _ _) fun c e' => ?_
  filter_upwards [eventually_all.2 fun q => (hκ q).ae_kernelProduct_eq (hκ' q) (μ q) c e',
    eventually_all.2 fun q => (hμ q).ae_kernelProduct_eq (hμ' q) (κ' q) c e'] with u h h' w
  exact Finset.sum_congr rfl fun q _ => congrArg (_ * ·) ((h q w).trans (h' q w))

/-- **The signed sum with kernels of a vanishing `𝔹`-dependence integrates to zero.** -/
theorem configurationIntegral_signedKernelSum_eq_zero (d : ℤ)
    (hκ : ∀ q, IsSeamKernelB G f₁ a₁ i q K₁ e₁ (κ q))
    (hf : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
      PowerSeries.coeff K₁ (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a₁)) = 0) :
    configurationIntegral P.orientation G.seamOrientation (signedKernelSum G d κ μ) = 0 := by
  refine (configurationIntegral_congr_ae (isTopForm_signedKernelSum _ _ _)
    Supplements.isTopForm_zero fun c e' => ?_).trans Supplements.configurationIntegral_zero
  filter_upwards [eventually_all.2 fun q => (hκ q).ae_kernelProduct_eq_zero (hf q) (μ q) c e']
    with u h w
  exact Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ (h q w)

end BVBFV

/-
Taylor coefficients cut off by a function of one point in every place.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Derivative
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible

/-!
# Cut-off jets

A function of one point with compact support, taken in every place, turns coefficients with any
supports into coefficients with compact support.  A derivative in the direction of a field passes
the cut-off at the price of multiplying the field by the function, and for coefficients with a
smooth first derivative it is an integral against that derivative.

## Main definitions and results

* `BVTheory.powerCutoff`, `BVTheory.cutJet`.
* `BVTheory.isClassicalObservable_cutJet`: the cut-off is an observable.
* `BVTheory.fieldDerivative_cutJet`: derivatives pass the cut-off.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {φ : M → ℝ}

/-- The function in every place. -/
def powerCutoff (φ : M → ℝ) (k : ℕ) : (Fin k → M) → ℝ :=
  fun x => ∏ i, φ (x i)

/-- Coefficients multiplied by the function in every place. -/
def cutJet (φ : M → ℝ) (A : Jet E) : Jet E :=
  fun k => mulFunctional (powerCutoff φ k) (A k)

/-- The cut-off function is smooth. -/
theorem contMDiff_powerCutoff (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (k : ℕ) :
    ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ (powerCutoff φ k) :=
  contMDiff_finsetProd fun i _ => hφ.comp (contMDiff_pow_apply i)

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- Its points have all coordinates in the support of the function. -/
theorem tsupport_powerCutoff_subset (φ : M → ℝ) (k : ℕ) :
    tsupport (powerCutoff φ k) ⊆ univ.pi fun _ => tsupport φ :=
  closure_minimal (fun _ hx i _ => subset_tsupport _ fun h => hx
      (Finset.prod_eq_zero (Finset.mem_univ i) h))
    (isClosed_set_pi fun _ _ => isClosed_tsupport φ)

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- Its support is compact with that of the function. -/
theorem isCompact_tsupport_powerCutoff (hφc : HasCompactSupport φ) (k : ℕ) :
    IsCompact (tsupport (powerCutoff φ k)) :=
  (isCompact_univ_pi fun _ => hφc).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_powerCutoff_subset φ k)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- It is symmetric. -/
theorem powerCutoff_comp_perm (φ : M → ℝ) (π : Equiv.Perm (Fin k)) (x : Fin k → M) :
    powerCutoff φ k (x ∘ π) = powerCutoff φ k x :=
  Equiv.prod_comp π fun i => φ (x i)

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- It is one near the tuples of points near which the function is one. -/
theorem powerCutoff_eventuallyEq_one {x : Fin k → M} (h : ∀ i, φ =ᶠ[𝓝 (x i)] 1) :
    powerCutoff φ k =ᶠ[𝓝 x] 1 := by
  filter_upwards [eventually_all.2 fun i => ((continuous_apply i).tendsto x).eventually (h i)]
    with y hy
  exact Finset.prod_eq_one fun i _ => hy i

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- The first place may be split off. -/
theorem powerCutoff_one_add (φ : M → ℝ) (k : ℕ) (y : Fin (1 + k) → M) :
    powerCutoff φ (1 + k) y =
      φ (y (Fin.castAdd k 0)) * powerCutoff φ k (y ∘ Fin.natAdd 1) := by
  simp [powerCutoff, Fin.prod_univ_add]

/-- The cut-off of an array with a field in the first place. -/
theorem powerCutoff_smul_insertField (φ : M → ℝ) (u : M → Fin E.size → ℝ) (v : Kernel E k) :
    powerCutoff φ (1 + k) • insertField u v =
      insertField (φ • u) (powerCutoff φ k • v) := by
  funext y α
  simp [insertField, powerCutoff_one_add]
  ring

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {d : ℤ} {A : Jet E}

/-- The supports of the coefficients of a cut-off jet. -/
theorem distSupport_cutJet_subset (hA : ∀ k, IsDistribution (A k))
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) (k : ℕ) :
    distSupport (cutJet φ A k) ⊆ univ.pi fun _ => tsupport φ :=
  ((hA k).cutoff_spec (contMDiff_powerCutoff hφ k)
    (isCompact_tsupport_powerCutoff hφc k)).2.trans
      (inter_subset_right.trans (tsupport_powerCutoff_subset φ k))

/-- **The cut-off of symmetric coefficients of degree `d` is an observable.** -/
theorem isClassicalObservable_cutJet (hA : ∀ k, IsDistribution (A k))
    (hAs : ∀ k, IsSymmetric (A k)) (hAd : ∀ k, IsOfDegree (A k) d)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) {U : Set M}
    (hU : tsupport φ ⊆ U) : IsClassicalObservable U d (cutJet φ A) where
  isDistribution k := ((hA k).cutoff_spec (contMDiff_powerCutoff hφ k)
    (isCompact_tsupport_powerCutoff hφc k)).1
  isSymmetric k := (hAs k).mulFunctional (contMDiff_powerCutoff hφ k) (powerCutoff_comp_perm φ)
  isOfDegree k := (hAd k).mulFunctional (contMDiff_powerCutoff hφ k)
  hasCompactSupportIn k :=
    ⟨tsupport φ, hU, hφc, distSupport_cutJet_subset hA hφ hφc k⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- **Derivatives pass the cut-off** at the price of cutting off the field. -/
theorem fieldDerivative_cutJet (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (A : Jet E) :
    fieldDerivative u (cutJet φ A) = cutJet φ (fieldDerivative (φ • u) A) := by
  funext k v
  by_cases hv : IsSmoothKernel v
  swap
  · simp [fieldDerivative, cutJet, mulFunctional, onSmooth_of_not _ hv, hv]
  simp only [fieldDerivative, cutJet]
  rw [onSmooth_apply _ hv, mulFunctional_apply hv,
    mulFunctional_apply (isSmoothKernel_insertField hu hv),
    onSmooth_apply _ (hv.mul_fun (contMDiff_powerCutoff hφ k)), powerCutoff_smul_insertField]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The derivative of cut-off coefficients with a smooth first derivative is an integral against
that derivative. -/
theorem fieldDerivative_cutJet_eq_integral [MeasurableSpace M] {μ : Measure M}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) {δ : M → Fin E.size → Functional E k}
    (hδ : IsFirstDerivative μ (A (1 + k)) δ) {v : Kernel E k} (hv : IsSmoothKernel v) :
    fieldDerivative u (cutJet φ A) k v =
      ∫ x, ∑ c, u x c * (φ x * δ x c (powerCutoff φ k • v)) ∂μ := by
  have hφk := contMDiff_powerCutoff (n := n) hφ k
  have hφu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (φ • u) := hφ.smul hu
  have hw : IsTestKernel (powerCutoff φ k • v) :=
    hv.isTestKernel_mul_fun hφk (isCompact_tsupport_powerCutoff hφc k)
  rw [fieldDerivative_cutJet hφ hu, cutJet, mulFunctional_apply hv, fieldDerivative,
    onSmooth_apply _ hw.1,
    hδ.apply_eq _ (isTestKernel_insertField hφu hφc.smul_right hw)]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
  have e : sliceFirst x c (insertField (φ • u) (powerCutoff φ k • v)) =
      (φ x * u x c) • (powerCutoff φ k • v) := by
    funext z β
    simp [sliceFirst, insertField, Function.comp_def, mul_assoc]
  rw [e, (hδ.isDistribution x c).map_smul _ _ (hw.isAdmissible _)]
  ring

end BVTheory

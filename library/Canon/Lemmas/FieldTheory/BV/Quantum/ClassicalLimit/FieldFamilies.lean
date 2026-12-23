/-
Families of fields whose pairings with test fields converge.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cutoff
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Families
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.KernelField
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Operators

/-!
# Convergent families of fields

Fields indexed by the points converge when their pairings with each test field converge smoothly
in the point.  The rows of kernels whose operators converge are such families.  Cut-off
coefficients with smooth first derivative have convergent derivatives in their directions.

## Main definitions and results

* `BVTheory.IsConvergentFieldFamily`, `BVTheory.isConvergentFieldFamily_kernelRow`.
* `BVTheory.IsConvergentFieldFamily.isConvergentFamily_cutJet`: the derivatives.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M} {μ : Measure M} {f : ℤ}
  {u : ℕ → M → M → Fin E.size → ℝ} {φ : M → ℝ} {k : ℕ}

/-- Fields of degree `f` at each step and point, smooth in both points, whose pairings with each
test field converge smoothly in the first point. -/
structure IsConvergentFieldFamily (μ : Measure M) (f : ℤ)
    (u : ℕ → M → M → Fin E.size → ℝ) : Prop where
  /-- The fields are smooth in both points. -/
  contMDiff : ∀ j, ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
    fun q : M × M => u j q.1 q.2
  /-- They have degree `f`. -/
  apply_eq_zero : ∀ j z x c, E.degree c ≠ f → u j z x c = 0
  /-- They are fields. -/
  projectField_eq : ∀ j z, E.projectField (u j z) = u j z
  /-- Their pairings converge. -/
  exists_tendsto : ∀ g : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g → HasCompactSupport g →
    ∃ L, TendstoSmoothly (𝓡 n) (fun j z => ∫ x, ∑ c, u j z x c * g x c ∂μ) L

/-- Each of the fields is smooth. -/
theorem IsConvergentFieldFamily.contMDiff_apply (h : IsConvergentFieldFamily μ f u) (j : ℕ)
    (z : M) : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (u j z) :=
  (h.contMDiff j).comp (contMDiff_const.prodMk contMDiff_id)

/-- A smooth function may be multiplied into a convergent family of fields. -/
theorem IsConvergentFieldFamily.smul (h : IsConvergentFieldFamily μ f u)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) :
    IsConvergentFieldFamily μ f fun j z => φ • u j z where
  contMDiff j := (hφ.comp contMDiff_snd).smul (h.contMDiff j)
  apply_eq_zero j z x c hc := by simp [h.apply_eq_zero j z x c hc]
  projectField_eq j z := funext fun x => by
    show (E.proj x).mulVec (φ x • u j z x) = φ x • u j z x
    rw [Matrix.mulVec_smul]
    exact congrArg (φ x • ·) (congrFun (h.projectField_eq j z) x)
  exists_tendsto g hg hgc := by
    obtain ⟨L, hL⟩ := h.exists_tendsto (φ • g) (hφ.smul hg) hgc.smul_left
    refine ⟨L, ?_⟩
    convert hL using 3 with j z
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
    simp
    ring

/-- **The rows of kernels with convergent operators** form convergent families of fields. -/
theorem isConvergentFieldFamily_kernelRow {K : ℕ → Kernel E 2} {e : ℤ}
    (hK : ∀ j, IsSmoothKernel (K j)) (hKe : ∀ j x α, E.wordDegree α ≠ e → K j x α = 0)
    (hKp : ∀ j, E.projectKernel (K j) = K j)
    (hKs : ∀ j (π : Equiv.Perm (Fin 2)), reindex π (K j) = K j)
    (hop : ∀ g : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g → HasCompactSupport g →
      ∃ v, TendstoSmoothly (𝓡 n) (fun j => kernelOperator μ (K j) g) v) (c' : Fin E.size) :
    IsConvergentFieldFamily μ (e - E.degree c') fun j z => kernelRow (K j) z c' where
  contMDiff j := contMDiff_kernelRow_family (hK j) c'
  apply_eq_zero j z x c hc := kernelRow_eq_zero (hKe j) z c' x c hc
  projectField_eq j z := projectField_kernelRow (hKp j) (hKs j) z c'
  exists_tendsto g hg hgc := by
    obtain ⟨v, hv⟩ := hop g hg hgc
    exact ⟨_, hv.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.size => ℝ) c')⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

omit [MeasurableSpace M] in
/-- A cut-off of a convergent family converges. -/
theorem IsConvergentFamily.cutoff {H : ℕ → M → Functional E k} (h : IsConvergentFamily H)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    IsConvergentFamily fun j x => mulFunctional (powerCutoff φ k) (H j x) := by
  obtain ⟨C, H₀, -, hd, -, hl⟩ := h
  refine isConvergentFamily_of_tendsto hφc (fun j x => ?_) fun s hs => ?_
  · obtain ⟨h1, h2⟩ := (hd j x).1.cutoff_spec (contMDiff_powerCutoff (n := n) hφ k)
      (isCompact_tsupport_powerCutoff hφc k)
    exact ⟨h1, h2.trans (inter_subset_right.trans (tsupport_powerCutoff_subset φ k))⟩
  · simp only [mulFunctional_apply hs]
    exact ⟨_, hl _ (hs.mul_fun (contMDiff_powerCutoff hφ k))⟩

/-- **Cut-off coefficients with smooth first derivative** have convergent derivatives in the
directions of a convergent family of fields. -/
theorem IsConvergentFieldFamily.isConvergentFamily_cutJet {d : ℤ} {A : Jet E}
    (hu : IsConvergentFieldFamily μ f u) (hA : ∀ k, IsDistribution (A k))
    (hAs : ∀ k, IsSymmetric (A k)) (hAd : ∀ k, IsOfDegree (A k) d)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hδ : ∃ δ, IsFirstDerivative μ (A (1 + k)) δ) :
    IsConvergentFamily fun j z => fieldDerivative (u j z) (cutJet φ A) k := by
  obtain ⟨δ, hδ⟩ := hδ
  have hobs := fun j z => (isClassicalObservable_cutJet hA hAs hAd hφ hφc (subset_refl _)).fieldDerivative
    (hu.contMDiff_apply j z) (hu.apply_eq_zero j z) (hu.projectField_eq j z)
  refine isConvergentFamily_of_tendsto hφc (fun j z => ?_) fun v hv => ?_
  · obtain ⟨C, hC, -, hsupp⟩ := (hobs j z).hasCompactSupportIn k
    exact ⟨(hobs j z).isDistribution k, hsupp.trans (pi_mono fun _ _ => hC)⟩
  · have hw : IsTestKernel (powerCutoff φ k • v) := hv.isTestKernel_mul_fun
      (contMDiff_powerCutoff hφ k) (isCompact_tsupport_powerCutoff hφc k)
    obtain ⟨L, hL⟩ := hu.exists_tendsto (fun x c => φ x * δ x c (powerCutoff φ k • v))
      (contMDiff_pi_space.2 fun c => hφ.mul (hδ.contMDiff_apply c _ hw))
      (hφc.mono fun x hx h0 => hx (funext fun c => by simp [h0]))
    refine ⟨L, ?_⟩
    simpa only [fieldDerivative_cutJet_eq_integral hφ hφc (hu.contMDiff_apply _ _) hδ hv] using hL

end BVTheory

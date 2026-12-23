/-
Contractions and cross terms keep smooth first derivatives.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ProperFieldMap
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.SmoothSections
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Terms
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Jets

/-!
# Smooth first derivatives under the operators of the flow

A contraction of a functional with smooth first derivative has the contractions of the values of
the derivative as its first derivative.  The derivative of cross terms in the direction of a field
is the sum of two coderivations of the derivatives of the factors, so it is a smooth section as
well.

## Main results

* `BVTheory.contract_mem_smoothTerms`: contractions.
* `BVTheory.hasSmoothFirstDerivative_observableCross`: cross terms.
* `BVTheory.flowField_mem_smoothTerms`: the right hand side of the flow.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {P : Kernel E 2} {k m : ℕ} {U : Set M} {d : ℤ}

/-- A kernel of degree zero moves past a point in front. -/
theorem sliceFirst_movePair (hP0 : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0)
    (h : 2 + (1 + k) = 1 + (2 + k)) (w : Kernel E (1 + k)) (x : M) (c : Fin E.size) :
    sliceFirst x c (reindex (movePair 1 k) (castKernel h (insertKernel P w))) =
      insertKernel P (sliceFirst x c w) := by
  funext y β
  have h1 := congrFun (congrFun (tensorSlice_movePair h P w ![x] ![c]) y) β
  simp only [tensorSlice, insertKernel] at h1
  by_cases hβ : E.wordDegree (β ∘ Fin.castAdd k) = 0
  · have hs : E.wordDegree β = E.wordDegree (β ∘ Fin.natAdd 2) := by
      rw [← zero_add (E.wordDegree (β ∘ Fin.natAdd 2)), ← hβ]
      simp [FieldBundle.wordDegree, Fin.sum_univ_add]
    rw [hs, mul_left_comm] at h1
    exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num)) h1
  · rw [hP0 _ _ hβ, zero_mul] at h1
    rw [insertKernel, hP0 _ _ hβ, zero_mul]
    exact (mul_eq_zero.1 h1).resolve_left (zpow_ne_zero _ (by norm_num))

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsSmoothPositiveDensity n μ}

/-- **A contraction with a kernel of degree zero keeps smooth first derivatives.** -/
theorem contract_mem_smoothTerms {F : Functional E (2 + m)} (hF : F ∈ smoothTerms E (2 + m) hμ U d)
    (hP : IsSmoothKernel P) (hP0 : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0) :
    onSmooth (contract P F) ∈ smoothTerms E m hμ U d := by
  refine ⟨contract_mem hF.1 hP hP0, fun k hk => ?_⟩
  subst hk
  have h : 2 + (1 + k) = 1 + (2 + k) := by omega
  obtain ⟨δ, hδ⟩ := hF.2 (2 + k) h.symm
  have hF' := castFunctional_mem h hF.1
  obtain ⟨hd, ⟨C, hCU, hC, hFC⟩, hs, -⟩ := id hF'
  refine ⟨fun x c => onSmooth (contract P (δ x c)), fun x c =>
    (contract_spec (hδ.isDistribution x c) (hδ.isCompact_distSupport hC hFC hμ hd x c) hP).1,
    fun c w hw => ?_, fun s hs' => ?_⟩
  · simp only [onSmooth_apply _ hw.1]
    exact contMDiff_const.mul ((hδ.isSmoothFamily hC hFC hμ hd).contMDiff_apply_isSmoothKernel hC c
      (hP.insertKernel hw.1))
  · have hi := hP.insertKernel hs'.1
    show onSmooth (contract P F) s = _
    rw [onSmooth_apply _ hs'.1, contract,
      show F (insertKernel P s) = castFunctional h F (castKernel h (insertKernel P s)) from rfl,
      ← hs.apply_reindex hd hF'.2.1.isCompact_distSupport (movePair 1 k) (hi.castKernel h),
      hδ.apply_eq_of_isSmoothKernel hC hFC hμ hd ((hi.castKernel h).reindex _),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Finset.mul_sum, sliceFirst_movePair hP0, onSmooth_apply _ (hs'.1.sliceFirst x _)]
    rfl

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- Directions of derivatives of observables see only their projection. -/
theorem fieldDerivative_projectField {B : Jet E} (hB : IsClassicalObservable U d B)
    {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    fieldDerivative (E.projectField u) B = fieldDerivative u B := by
  funext j
  refine onSmooth_congr fun v hv => ?_
  have hF := hB.isDistribution (1 + j)
  have hadm : ∀ {s : Kernel E (1 + j)}, IsSmoothKernel s → IsAdmissible (B (1 + j)) s :=
    (isAdmissible_iff (hB.hasCompactSupportIn _).isCompact_distSupport).2
  rw [← hF.apply_projectKernel _ (hadm (isSmoothKernel_insertField (contMDiff_projectField hu) hv)),
    ← hF.apply_projectKernel _ (hadm (isSmoothKernel_insertField hu hv)), projectKernel_insertField,
    projectKernel_insertField, projectField_idem]

/-- Along the values of an insertion the derivatives of an observable with smooth first derivative
are smooth sections. -/
theorem exists_coderivation_fieldDerivative {e : ℤ} {K : (j : ℕ) → MultiOp E j}
    (hK : ∀ j, IsInsertion e (K j)) {A : Jet E} (hA : IsClassicalObservable U d A)
    (hA2 : HasSmoothFirstDerivative μ A) (hμ : IsSmoothPositiveDensity n μ) (c : Fin E.size)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      Integrable (fun x => f x * g x) μ ∧
        coderivation e K (fieldDerivative (fun x a => if a = c then f x else 0) A) m w =
          ∫ x, f x * g x ∂μ := by
  choose C _ hC hAC using fun l => hA.hasCompactSupportIn (1 + l)
  choose δ hδ using hA2
  have hfam := fun l => (hδ l).isSmoothFamily (hC l) (hAC l) hμ (hA.isDistribution _)
  have hsm : ∀ (r : antidiagonal m) π, IsSmoothKernel
      (coderivationArray e (K r.1.1) (HasAntidiagonal.mem_antidiagonal.mp r.2) π w) := fun r π =>
    (hK r.1.1).isSmoothKernel_applyFirst (((hw.degreeTwist _).castKernel _).reindex π)
  refine ⟨fun x => ∑ r : antidiagonal m, ∑ π ∈ shuffles r.1.1 r.1.2, δ (1 + r.1.2) x c
      (coderivationArray e (K r.1.1) (HasAntidiagonal.mem_antidiagonal.mp r.2) π w),
    contMDiff_finsetSum fun r _ => contMDiff_finsetSum fun π _ =>
      (hfam _).contMDiff_apply_isSmoothKernel (hC _) c (hsm r π), fun f hf => ?_⟩
  have hint : ∀ (r : antidiagonal m) π, Integrable (fun x => f x * δ (1 + r.1.2) x c
      (coderivationArray e (K r.1.1) (HasAntidiagonal.mem_antidiagonal.mp r.2) π w)) μ := fun r π =>
    (hfam _).integrable_apply (hC _) hμ c (fun _ => _) ((hsm r π).comp contMDiff_snd) hf.continuous
  simp only [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun π _ => hint r π, ?_⟩
  rw [coderivation_apply _ _ hw, integral_finsetSum _ fun r _ => integrable_finsetSum _ fun π _ =>
    hint r π]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun π _ => hint r π]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [fieldDerivative, onSmooth_apply _ (hsm r π), insertField_ite,
    (hδ _).apply_firstTensor_of_isSmoothKernel (hC _) (hAC _) hμ (hA.isDistribution _) hf c
      (hsm r π)]

/-- **Cross terms keep smooth first derivatives**, for observables of degree zero. -/
theorem hasSmoothFirstDerivative_observableCross (hμ : IsSmoothPositiveDensity n μ)
    (hP : IsContractionKernel P) {A B : Jet E} (hA : A ∈ observableJets E 0)
    (hB : B ∈ observableJets E 0) (hA2 : HasSmoothFirstDerivative μ A)
    (hB2 : HasSmoothFirstDerivative μ B) : HasSmoothFirstDerivative μ (observableCross P A B) := by
  have hAB := isClassicalObservable_of_mem (observableCross_mem hP hA hB)
  replace hA := isClassicalObservable_of_mem hA
  replace hB := isClassicalObservable_of_mem hB
  have hK : ∀ {X : Jet E}, IsClassicalObservable univ 0 X →
      ∀ j, IsInsertion 0 (kernelField P 0 X j) := fun hX j => by
    simpa using isInsertion_kernelField hP.isSmoothKernel hP.apply_eq_zero hP.projectKernel_eq
      hP.reindex_eq hX j
  refine fun k => exists_isFirstDerivative_of_forall_firstTensor hμ (hAB.isDistribution _)
    fun w hw c => ?_
  obtain ⟨g₁, hg₁, h₁⟩ := exists_coderivation_fieldDerivative (hK hB) hA hA2 hμ c hw.1
  obtain ⟨g₂, hg₂, h₂⟩ := exists_coderivation_fieldDerivative (hK hA) hB hB2 hμ c hw.1
  refine ⟨g₁ + g₂, hg₁.add hg₂, fun f hf hfc => ?_⟩
  set u : M → Fin E.size → ℝ := fun x a => if a = c then f x else 0 with hu
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u := contMDiff_pi_space.2 fun a => by
    by_cases ha : a = c
    · simpa only [hu, if_pos ha] using hf
    · simpa only [hu, if_neg ha] using contMDiff_const
  have e : observableCross P A B (1 + k) (firstTensor f c w) =
      fieldDerivative u (observableCross P A B) k w := by
    rw [fieldDerivative, onSmooth_apply _ hw.1, insertField_ite]
  rw [e, ← fieldDerivative_projectField hAB hus, fieldDerivative_observableCross hP.isSmoothKernel
      hP.apply_eq_zero hP.projectKernel_eq hP.reindex_eq (f := E.degree c)
      (contMDiff_projectField hus) (fun z a ha => ?_) (projectField_idem u) hA hB,
    fieldDerivative_projectField hA hus, fieldDerivative_projectField hB hus, Pi.add_apply,
    Pi.add_apply, (h₁ f hf).2, (h₂ f hf).2, ← integral_add (h₁ f hf).1 (h₂ f hf).1]
  · simp only [Pi.add_apply, mul_add]
  · simp [FieldBundle.projectField, Matrix.mulVec, dotProduct, hu, E.proj_eq_zero z a c ha]

/-- **The right hand side of the flow** has smooth first derivatives if the series does. -/
theorem flowField_mem_smoothTerms (hP : IsContractionKernel P) {A : Series E}
    (hA : ∀ i m, A i m ∈ smoothTerms E m hμ univ 0) (i m : ℕ) :
    flowField P A i m ∈ smoothTerms E m hμ univ 0 := by
  have hj : ∀ i, A i ∈ observableJets E 0 := fun i => mem_observableJets.2 fun m => (hA i m).1
  have e : flowField P A i m = onSmooth (hbarShift (fun _ => contract P) A i m) +
      (1 / 2 : ℝ) • ∑ q ∈ antidiagonal i, observableCross P (A q.1) (A q.2) m := by
    funext w
    by_cases hw : IsSmoothKernel w
    · simp [flowField, onSmooth_apply _ hw, seriesCross, observableCross, Finset.sum_apply]
    · simp [flowField, onSmooth_of_not _ hw, observableCross]
  rw [e]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ =>
    ⟨mem_observableJets.1 (add_zero (0 : ℤ) ▸ observableCross_mem hP (hj _) (hj _)) m,
      fun k hk => ?_⟩))
  · rcases i with _ | i
    · convert Submodule.zero_mem _
      funext w
      by_cases hw : IsSmoothKernel w
      · rw [onSmooth_apply _ hw]; rfl
      · rw [onSmooth_of_not _ hw]; rfl
    · exact contract_mem_smoothTerms (hA i (2 + m)) hP.isSmoothKernel hP.apply_eq_zero
  · subst hk
    exact hasSmoothFirstDerivative_observableCross hμ hP (hj _) (hj _)
      (fun k => (hA _ (1 + k)).2 k rfl) (fun k => (hA _ (1 + k)).2 k rfl) k

end BVTheory

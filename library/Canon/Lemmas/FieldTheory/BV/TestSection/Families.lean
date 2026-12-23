/-
Linear forms on test kernels that are continuous on smooth families are smooth on them.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Family
import Canon.Lemmas.FieldTheory.BV.TestSection.Basic
import Canon.Lemmas.Manifold.FamilyIncrement
import Canon.Lemmas.Manifold.SmoothFormTopology.Functions

/-!
# Continuity and smoothness on families

A linear form on test kernels which is continuous on the smooth families with supports in one
compact set is smooth on them: by Hadamard's lemma its derivatives are its values on the derivatives
of the family.  Hence a continuous linear form on test sections takes smooth families to smooth
functions.

## Main definitions and results

* `BVTheory.contDiff_of_forall_continuous`: continuity on families is smoothness.
* `BVTheory.TestSection.formOfDual`: the form on arrays that a form on test sections gives.
* `BVTheory.TestSection.isTestFunctional_formOfDual`: it is a functional on test kernels.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k m : ℕ}

/-- **Continuity on families is smoothness.**  A linear form on test kernels that is continuous on
the smooth families with supports in one compact set is smooth on them. -/
theorem contDiff_of_forall_continuous [IsManifold (𝓡 n) ∞ M] [T2Space M] {K : Set (Fin k → M)}
    {H : Functional E k} (hK : IsCompact K)
    (hadd : ∀ s t, IsTestKernel s → IsTestKernel t → H (s + t) = H s + H t)
    (hsmul : ∀ (c : ℝ) s, IsTestKernel s → H (c • s) = c * H s)
    (hcont : ∀ σ : EuclideanSpace ℝ (Fin m) → Kernel E k,
      ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
          (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ p.1 p.2) →
        (∀ t, ∀ x ∉ K, σ t x = 0) → Continuous fun t => H (σ t))
    {σ : EuclideanSpace ℝ (Fin m) → Kernel E k}
    (hσ : ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ p.1 p.2)
    (hσK : ∀ t, ∀ x ∉ K, σ t x = 0) : ContDiff ℝ ∞ fun t => H (σ t) := by
  have htest {τ : EuclideanSpace ℝ (Fin m) → Kernel E k}
      (hτ : ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => τ p.1 p.2)
      (hτK : ∀ t, ∀ x ∉ K, τ t x = 0) (t : EuclideanSpace ℝ (Fin m)) : IsTestKernel (τ t) :=
    ⟨hτ.comp (contMDiff_const.prodMk contMDiff_id), HasCompactSupport.intro hK (hτK t)⟩
  have hsum (c : Fin m → ℝ) {τ : Fin m → Kernel E k} (hτ : ∀ i, IsTestKernel (τ i)) :
      H (∑ i, c i • τ i) = ∑ i, c i * H (τ i) := by
    suffices h : ∀ t : Finset (Fin m), H (∑ i ∈ t, c i • τ i) = ∑ i ∈ t, c i * H (τ i) from h _
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hsmul 0 0 isTestKernel_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd _ _ ((hτ a).const_smul _)
        (isTestKernel_sum t fun i _ => (hτ i).const_smul _), hsmul _ _ (hτ a), ih]
  have := boundaryless_powModel n k
  rw [contDiff_infty]
  intro r
  induction r generalizing σ with
  | zero => exact contDiff_zero.2 (hcont σ hσ hσK)
  | succ r ih =>
    let D : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → Kernel E k :=
      fun y t x => fderiv ℝ (fun p => σ p x) t y
    have hD (y) : ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => D y p.1 p.2 := by
      have h := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
        (hσ.contMDiffOn (s := univ ×ˢ univ))
      rw [univ_prod_univ, contMDiffOn_univ] at h
      exact h.clm_apply contMDiff_const
    have hDK (y t) (x) (hx : x ∉ K) : D y t x = 0 := by
      show fderiv ℝ (fun p => σ p x) t y = 0
      simp only [hσK _ x hx]
      simp
    have key (t : EuclideanSpace ℝ (Fin m)) : ∃ L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ,
        HasFDerivAt (fun t => H (σ t)) L t ∧ ∀ y, L y = H (D y t) := by
      obtain ⟨Q, hQ, hinc, h0, hz⟩ := exists_increments hσ t
      have hQK (i h) (x) (hx : x ∉ K) : Q i (h, x) = 0 := hz x (fun p => hσK p x hx) i h
      let a : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun h =>
        ∑ i, (H fun x => Q i (h, x)) • EuclideanSpace.proj i
      have ha (h y) : a h y = H (∑ i, y i • fun x => Q i (h, x)) := by
        rw [hsum y fun i => htest (τ := fun h x => Q i (h, x)) (hQ i) (hQK i) h]
        simp [a, mul_comm]
      have hac : Continuous a := continuous_finsetSum _ fun i _ =>
        (hcont (fun h x => Q i (h, x)) (hQ i) (hQK i)).smul continuous_const
      have he (h) : H (σ (t + h)) = H (σ t) + a h h := by
        rw [ha, ← hadd _ _ (htest hσ hσK t) (isTestKernel_sum _ fun i _ =>
          (htest (τ := fun h x => Q i (h, x)) (hQ i) (hQK i) h).const_smul _)]
        congr 1
        funext x
        simpa using hinc h x
      refine ⟨a 0, ?_, fun y => ?_⟩
      · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro ε hε
        filter_upwards [(hac.tendsto 0).eventually (Metric.ball_mem_nhds _ hε)] with h hh
        rw [he, add_sub_cancel_left, ← sub_apply]
        exact (a h - a 0).le_of_opNorm_le (dist_eq_norm (a h) (a 0) ▸ hh.le) h
      · rw [ha]
        congr 1
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, h0, D]
        conv_rhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr y]
        simp
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun t => (key t).choose_spec.1.differentiableAt, by simp, fun y => ?_⟩
    have e : (fun t => fderiv ℝ (fun t => H (σ t)) t y) = fun t => H (D y t) := funext fun t => by
      obtain ⟨L, hL, hLy⟩ := key t
      rw [hL.fderiv, hLy]
    rw [e]
    exact ih (hD y) (hDK y)

namespace TestSection

variable {T : TestSection E k →ₗ[ℝ] ℝ}

open scoped Classical in
/-- The form on arrays given by a form on test sections: its value on the projection of a test
kernel, and zero on the other arrays. -/
def formOfDual (T : TestSection E k →ₗ[ℝ] ℝ) : Functional E k :=
  fun s => if h : IsTestKernel s then T h.toTestSection else 0

/-- The value on a test kernel. -/
theorem formOfDual_apply {s : Kernel E k} (hs : IsTestKernel s) :
    formOfDual T s = T hs.toTestSection :=
  dif_pos hs

/-- **A continuous linear form on test sections is smooth** on the smooth families of test
kernels. -/
theorem isTestFunctional_formOfDual [IsManifold (𝓡 n) ∞ M] [T2Space M] (hT : Continuous T) :
    IsTestFunctional (formOfDual T) := by
  have hadd (s t : Kernel E k) (hs : IsTestKernel s) (ht : IsTestKernel t) :
      formOfDual T (s + t) = formOfDual T s + formOfDual T t := by
    rw [formOfDual_apply hs, formOfDual_apply ht, formOfDual_apply (hs.add ht), ← map_add]
    exact congrArg T (toKernel_injective (projectKernel_add s t))
  have hsmul (c : ℝ) (s : Kernel E k) (hs : IsTestKernel s) :
      formOfDual T (c • s) = c * formOfDual T s := by
    rw [formOfDual_apply hs, formOfDual_apply (hs.const_smul c), ← smul_eq_mul, ← map_smul]
    exact congrArg T (toKernel_injective (projectKernel_const_smul c s))
  refine ⟨hadd, hsmul, fun s hs => ?_, fun m σ hσ hloc => contDiff_iff_contDiffAt.2 fun t₀ => ?_⟩
  · rw [formOfDual_apply hs, formOfDual_apply hs.projectKernel]
    exact congrArg T (toKernel_injective (projectKernel_projectKernel s))
  obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hC isOpen_univ (subset_univ _)
  refine ((contDiff_of_forall_continuous (m := m) (σ := fun t => χ • σ t) hc hadd hsmul
    (fun τ hτ hτK => ?_) ?_ fun t x hx => ?_).contDiffAt (x := t₀)).congr_of_eventuallyEq ?_
  · have hτt (t) : IsTestKernel (τ t) := ⟨hτ.comp (contMDiff_const.prodMk contMDiff_id),
      HasCompactSupport.intro hc (hτK t)⟩
    have hs (t) : tsupport (toKernel (hτt t).toTestSection) ⊆ tsupport χ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
      by_contra h
      refine hx (?_ : E.projectKernel (τ t) x = 0)
      funext α
      simp [FieldBundle.projectKernel, hτK t x h]
    have h2 : (fun t => formOfDual T (τ t)) = fun t =>
        (fun s : {s : TestSection E k // tsupport (toKernel s) ⊆ tsupport χ} => T s.1)
          ⟨(hτt t).toTestSection, hs t⟩ := funext fun t => formOfDual_apply (hτt t)
    rw [h2]
    refine @Continuous.comp _ _ _ _ (supportTopology (tsupport χ)) _ _ _
      (continuous_iff.1 hT _ hc) ?_
    refine continuous_induced_rng.2 (continuous_iInf_rng.2 fun α => continuous_induced_rng.2 ?_)
    refine Manifold.continuous_functionForm (I := powModel n k)
      (g := fun t x => E.projectKernel (τ t) x α) ?_
    exact contMDiff_finsetSum fun β _ => (contMDiff_finsetProd fun i _ =>
      (E.contMDiff_proj (α i) (β i)).comp ((contMDiff_pow_apply i).comp contMDiff_snd)).mul
        (contMDiff_pi_space.1 hτ β)
  · exact contMDiff_pi_space.2 fun α => (hχ.comp contMDiff_snd).mul (contMDiff_pi_space.1 hσ α)
  · simp [image_eq_zero_of_notMem_tsupport hx]
  · filter_upwards [hV] with t ht
    congr 1
    funext x
    by_cases hx : x ∈ tsupport (σ t)
    · simp [(h1 x (hVC t ht hx)).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]

end TestSection

end BVTheory

/-
The arrays that coefficients of observables see, and coefficients determined by values at points.
-/
import Canon.Lemmas.Analysis.JetEvaluations
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.LocalConstancy.Homogeneous
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearLifting

/-!
# Coefficients and values at points

The coefficients of observables of one degree see of an array only its average over the permutations
of the factors, projected to the sections of the bundle, in the components of one total degree.  On
such arrays they are limits of combinations of values at the points of any dense set, so a bounded
linear form that kills the coefficients with such values is zero.

## Main definitions and results

* `BVTheory.visibleArrays`: the arrays.
* `BVTheory.eq_zero_of_dense`: bounded linear forms on coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Function JetBoundedForm

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {k : ℕ} {p : ℤ}

/-- The permutation of the factors as a linear map. -/
def reindexLinear (π : Equiv.Perm (Fin k)) : Kernel E k →ₗ[ℝ] Kernel E k where
  toFun := reindex π
  map_add' s t := by funext x α; simp [reindex, mul_add]
  map_smul' c s := by funext x α; simp [reindex, mul_left_comm]

variable (E k) in
/-- The projection to the sections of the bundle as a linear map. -/
def projectLinear : Kernel E k →ₗ[ℝ] Kernel E k where
  toFun := E.projectKernel
  map_add' s t := by
    funext x α; simp [FieldBundle.projectKernel, mul_add, Finset.sum_add_distrib]
  map_smul' c := projectKernel_mul_fun fun _ => c

variable (E k p) in
/-- The smooth arrays that coefficients of observables of degree `p` see: graded symmetric sections
of the bundle with components of total degree `-p` alone. -/
def visibleArrays : Submodule ℝ (smoothArrays E k) where
  carrier := {s | (∀ π, reindexLinear π s.1 = s.1) ∧ projectLinear E k s.1 = s.1 ∧
    ∀ x α, E.wordDegree α + p ≠ 0 → s.1 x α = 0}
  add_mem' hs ht := ⟨fun π => (map_add _ _ _).trans (congrArg₂ _ (hs.1 π) (ht.1 π)),
    (map_add _ _ _).trans (congrArg₂ _ hs.2.1 ht.2.1),
    fun x α h => (congrArg₂ _ (hs.2.2 x α h) (ht.2.2 x α h)).trans (add_zero 0)⟩
  zero_mem' := ⟨fun _ => map_zero _, map_zero _, fun _ _ _ => rfl⟩
  smul_mem' c _ hs := ⟨fun π => (map_smul _ _ _).trans (congrArg _ (hs.1 π)),
    (map_smul _ _ _).trans (congrArg _ hs.2.1),
    fun x α h => (congrArg (c * ·) (hs.2.2 x α h)).trans (mul_zero c)⟩

/-- Every smooth array has a visible one with the same values of all coefficients. -/
theorem exists_visibleArrays {s : Kernel E k} (hs : IsSmoothKernel s) :
    ∃ t ∈ visibleArrays E k p, ∀ F ∈ observableTerms E k univ p, F s = F t.1 := by
  classical
  let P : (Fin k → ℤ) → Prop := fun d => ∑ i, d i + p = 0
  let u : Kernel E k := degreeMask P (E.projectKernel s)
  have hu : IsSmoothKernel u := hs.projectKernel.degreeMask P
  let t : Kernel E k := (k.factorial : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin k), reindex π u
  have ht : IsSmoothKernel t := (isSmoothKernel_sum _ fun π _ => hu.reindex π).const_smul _
  refine ⟨⟨t, isSmoothKernel_iff_contDiff.1 ht⟩, ⟨fun ρ => ?_, ?_, fun x α hα => ?_⟩,
    fun F hF => ?_⟩
  · show reindexLinear ρ t = t
    rw [map_smul, map_sum]
    refine congrArg _ ((Finset.sum_congr rfl fun π _ => reindex_reindex ρ π u).trans ?_)
    exact Equiv.sum_comp (Equiv.mulLeft ρ) fun π => reindex π u
  · show projectLinear E k t = t
    rw [map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
    refine (projectKernel_reindex π u).trans ?_
    rw [projectKernel_degreeMask, projectKernel_projectKernel]
  · show t x α = 0
    simp only [t, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun π _ => ?_, mul_zero]
    simp only [reindex, u, degreeMask]
    rw [if_neg, mul_zero]
    intro h
    exact hα (by rwa [← wordDegree_comp_perm α π])
  · have hFc := hF.2.1.isCompact_distSupport
    have e : F u = F s := by
      rw [← hF.1.apply_projectKernel s ((isAdmissible_iff hFc).2 hs)]
      exact hF.2.2.2.apply_congr hF.1 hFc hu hs.projectKernel fun x α hα => if_pos hα
    show F s = F t
    rw [hF.1.map_smul _ _ ((isAdmissible_iff hFc).2 (isSmoothKernel_sum _ fun π _ => hu.reindex π)),
      hF.1.map_sum hFc _ fun π _ => hu.reindex π, Finset.sum_congr rfl fun π _ =>
        hF.2.2.1.apply_reindex hF.1 hFc π hu, e]
    simp [Fintype.card_perm, Nat.factorial_ne_zero]

/-- **A bounded linear form on coefficients is determined by those that take values at points** of a
dense set. -/
theorem eq_zero_of_dense {A : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hA : Dense A)
    (ψ : observableTerms E k (univ : Set (EuclideanSpace ℝ (Fin n))) p →ₗ[ℝ] ℝ)
    (hbd : ∀ B : Set (observableTerms E k (univ : Set (EuclideanSpace ℝ (Fin n))) p),
      (∀ s, IsSmoothKernel s → ∃ c : ℝ, ∀ F ∈ B, |F.1 s| ≤ c) → ∃ c : ℝ, ∀ F ∈ B, |ψ F| ≤ c)
    (hev : ∀ y ∈ A, ∀ α, E.wordDegree α + p = 0 →
      ∃ F, ψ F = 0 ∧ ∀ s ∈ visibleArrays E k p, F.1 s.1 = s.1 y α) : ψ = 0 := by
  refine LinearMap.ext fun F => ?_
  have hFc := F.2.2.1.isCompact_distSupport
  obtain ⟨L, hL, -, N, K, hK, hb⟩ := F.2.1.exists_bound hFc isOpen_univ (subset_univ _)
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  let q : Seminorm ℝ (visibleArrays E k p) := (normSeminorm ℝ _).comp
    ((jet (Metric.closedBall 0 (R + 1)) (N + 1)).comp (visibleArrays E k p).subtype)
  obtain ⟨C, hC⟩ := hbd {H | ∀ v : visibleArrays E k p, |H.1 v.1.1| ≤ q v} fun s hs => by
    obtain ⟨t, ht, hst⟩ := exists_visibleArrays (p := p) hs
    exact ⟨q ⟨t, ht⟩, fun H hH => hst H.1 H.2 ▸ hH ⟨t, ht⟩⟩
  have hev' : ∀ y ∈ A, ∀ α, ∃ F, ψ F = 0 ∧ ∀ s ∈ visibleArrays E k p, F.1 s.1 = s.1 y α :=
    fun y hy α => by
      by_cases hα : E.wordDegree α + p = 0
      · exact hev y hy α hα
      · exact ⟨0, map_zero ψ, fun s hs => (hs.2.2 y α hα).symm⟩
  have key : ∀ ε : ℝ, 0 < ε → |ψ F| ≤ ε * C := fun ε hε => by
    obtain ⟨S, hSA, hS⟩ := exists_finset_forall_norm_iteratedFDeriv_le
      (V := (Fin k → Fin E.size) → ℝ) hA N R one_pos (ε := ε / (K + 1)) (by positivity)
    let g : S × (Fin k → Fin E.size) → visibleArrays E k p →ₗ[ℝ] ℝ := fun z =>
      { toFun := fun v => v.1.1 z.1 z.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hspan : ∀ G ∈ Submodule.span ℝ (range g),
        ∃ H, ψ H = 0 ∧ ∀ v : visibleArrays E k p, H.1 v.1.1 = G v := fun G hG => by
      induction hG using Submodule.span_induction with
      | mem G hG =>
        obtain ⟨z, rfl⟩ := hG
        obtain ⟨H, hH, h⟩ := hev' z.1 (hSA z.1.2) z.2
        exact ⟨H, hH, fun v => h v.1 v.2⟩
      | zero => exact ⟨0, map_zero ψ, fun _ => rfl⟩
      | add G G' _ _ h h' =>
        obtain ⟨⟨H, hH, h⟩, H', hH', h'⟩ := And.intro h h'
        exact ⟨H + H', by rw [map_add, hH, hH', add_zero],
          fun v => congrArg₂ (· + ·) (h v) (h' v)⟩
      | smul c G _ h =>
        obtain ⟨H, hH, h⟩ := h
        exact ⟨c • H, by rw [map_smul, hH, smul_zero], fun v => congrArg (c * ·) (h v)⟩
    obtain ⟨G, hG, hFG⟩ := exists_mem_span_range_abs_sub_le (ε.toNNReal • q) g
      (F := (functionalForm F.2.1 hFc).comp (visibleArrays E k p).subtype) fun v hv => by
        have h := hS v.1.1 v.1.2 (q v) (apply_nonneg q v) ((norm_jet_le_iff (apply_nonneg q v)).1
          le_rfl) fun y hy => funext fun α => hv (⟨y, hy⟩, α)
        refine (hb v.1.1 (isSmoothKernel_smoothArrays v.1) _ (by positivity)
          fun i hi x hx => h i hi x (hR hx)).trans ?_
        show K * (ε / (K + 1) * q v) ≤ ε.toNNReal * q v
        rw [Real.coe_toNNReal ε hε.le, ← mul_assoc, mul_div_assoc']
        refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg q v)
        rw [div_le_iff₀ (by positivity)]
        linarith
    obtain ⟨H, hH, hHG⟩ := hspan G hG
    have h := hC (ε⁻¹ • (F - H)) fun v => by
      show |ε⁻¹ * (F.1 v.1.1 - H.1 v.1.1)| ≤ q v
      rw [hHG, abs_mul, abs_inv, abs_of_pos hε, inv_mul_le_iff₀ hε]
      exact (hFG v).trans_eq (congrArg (· * q v) (Real.coe_toNNReal ε hε.le))
    rwa [map_smul, map_sub, hH, sub_zero, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hε,
      inv_mul_le_iff₀ hε] at h
  have hlim : Filter.Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Filter.tendsto_id.mul_const C).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  exact abs_nonpos_iff.1 (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key))

end BVTheory

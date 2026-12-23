import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Trivial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The Alexander isotopy

A diffeomorphism `g` of the disk that is the identity near the boundary is joined to the identity
by the maps `v ↦ b g(v / b)`, `0 ≤ b ≤ 1`. They are diffeomorphisms that depend continuously on `b`,
but smoothly only if `g` is the identity.

## Main definitions and results

* `ComplementaryLemmas.DiskBundle.alexander`: the Alexander isotopy.
* `ComplementaryLemmas.DiskBundle.continuous_alexander`: it is continuous.
* `ComplementaryLemmas.DiskBundle.eq_one_of_contMDiff_alexander`: if it is smooth, then `g = 1`.
-/

open Set Filter Metric Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.DiskBundle

variable {d : ℕ} (g : diffDiskBoundary d)

/-- Conjugating an element of `Diff(D^d, ∂)` by the multiplication with `b`, `0 < b ≤ 1`, gives an
element of `Diff(D^d, ∂)`. -/
theorem conj_smul_mem {b : ℝ} (hb : b ≠ 0) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    MulAction.toPerm (Units.mk0 b hb) * (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) *
      (MulAction.toPerm (Units.mk0 b hb))⁻¹ ∈ diffDiskBoundary d := by
  obtain ⟨⟨φ, hφ⟩, hg⟩ := g.2
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 b hb)
  refine ⟨⟨(L.symm.toDiffeomorph.trans φ).trans L.toDiffeomorph, funext fun v ↦ ?_⟩, ?_⟩
  · exact congrArg L (congrFun hφ (L.symm v))
  · have ht : Tendsto (fun v : EuclideanSpace ℝ (Fin d) ↦ L.symm v) (𝓝ˢ (ball 0 1)ᶜ)
        (𝓝ˢ (ball 0 1)ᶜ) := by
      refine L.symm.continuous.tendsto_nhdsSet fun v hv ↦ ?_
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hv ⊢
      have hL : ‖L.symm v‖ = b⁻¹ * ‖v‖ :=
        (norm_smul b⁻¹ v).trans (by rw [Real.norm_of_nonneg (inv_nonneg.2 h0)])
      rw [hL]
      exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ (h0.lt_of_ne' hb)).2 h1) hv
    filter_upwards [ht.eventually hg] with v hv
    exact (congrArg L hv).trans (L.apply_symm_apply v)

/-- The Alexander isotopy `v ↦ b g(v / b)` from the identity, at `b = 0`, to `g`, at `b = 1`. -/
def alexander (b : Icc (0 : ℝ) 1) : diffDiskBoundary d :=
  if hb : (b : ℝ) = 0 then 1 else ⟨_, conj_smul_mem g hb b.2.1 b.2.2⟩

/-- The values of the Alexander isotopy. -/
theorem alexander_apply (b : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin d)) :
    (alexander g b : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v = v + (b : ℝ) •
      ((g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) ((b : ℝ)⁻¹ • v) - (b : ℝ)⁻¹ • v) := by
  by_cases hb : (b : ℝ) = 0
  · rw [alexander, dif_pos hb, hb, zero_smul, add_zero]
    rfl
  · rw [alexander, dif_neg hb, smul_sub, smul_inv_smul₀ hb, add_sub_cancel]
    rfl

/-- The Alexander isotopy of the identity is constant. -/
theorem alexander_one (b : Icc (0 : ℝ) 1) : alexander (1 : diffDiskBoundary d) b = 1 :=
  Subtype.ext (Equiv.ext fun v ↦ by
    rw [alexander_apply, OneMemClass.coe_one, Equiv.Perm.one_apply, sub_self, smul_zero, add_zero,
      Equiv.Perm.one_apply])

/-- The displacement of a point by a diffeomorphism of the disk is bounded. -/
theorem exists_norm_sub_le : ∃ C, ∀ v,
    ‖(g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v - v‖ ≤ C := by
  obtain ⟨⟨φ, hφ⟩, hg⟩ := g.2
  have hc : Continuous fun v ↦ (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v - v := by
    rw [← hφ]
    exact φ.continuous.sub continuous_id
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, fun v ↦ ?_⟩
  by_cases hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  · exact (hC v hv).trans (le_max_left _ _)
  · have := hg.self_of_nhdsSet v fun h ↦ hv (ball_subset_closedBall h)
    rw [this, sub_self, norm_zero]
    exact le_max_right _ _

/-- The Alexander isotopy is continuous. -/
theorem continuous_alexander : Continuous fun p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦
    (alexander g p.1 : Equiv.Perm (EuclideanSpace ℝ (Fin d))) p.2 := by
  simp only [alexander_apply]
  refine continuous_snd.add (continuous_iff_continuousAt.2 fun p ↦ ?_)
  obtain ⟨C, hC⟩ := exists_norm_sub_le g
  obtain ⟨⟨φ, hφ⟩, -⟩ := g.2
  by_cases hb : (p.1 : ℝ) = 0
  · have h0 : Tendsto (fun q : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦ ‖(q.1 : ℝ)‖ * C) (𝓝 p)
        (𝓝 0) := by
      have : Continuous fun q : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦ ‖(q.1 : ℝ)‖ * C := by
        fun_prop
      simpa [hb] using this.tendsto p
    rw [ContinuousAt, hb, zero_smul]
    refine squeeze_zero_norm (fun q ↦ ?_) h0
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · have h1 : ContinuousAt (fun q : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦
        (q.1 : ℝ)⁻¹ • q.2) p :=
      ((continuous_subtype_val.comp continuous_fst).continuousAt.inv₀ hb).smul continuousAt_snd
    have h2 : ContinuousAt (fun q : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦ (q.1 : ℝ)) p :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    rw [← hφ]
    exact h2.smul ((φ.continuous.continuousAt.comp h1).sub h1)

/-- If the Alexander isotopy of `g` is differentiable, then `g` is the identity. -/
theorem eq_one_of_contMDiff_alexander (h : ContMDiff ((𝓡∂ 1).prod (𝓡 d)) (𝓡 d) 1
    fun p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦
      (alexander g p.1 : Equiv.Perm (EuclideanSpace ℝ (Fin d))) p.2) : g = 1 := by
  set A := fun p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦
    (alexander g p.1 : Equiv.Perm (EuclideanSpace ℝ (Fin d))) p.2 with hA
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 d)) (𝓡 d) A (0, 0) :=
    h.contMDiffAt.mdifferentiableAt one_ne_zero
  have hline : ∀ w : EuclideanSpace ℝ (Fin d), HasMFDerivAt (𝓡∂ 1) (𝓡 d)
      (fun s : Icc (0 : ℝ) 1 ↦ (s : ℝ) • w) 0 ((ContinuousLinearMap.toSpanSingleton ℝ w).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s : Icc (0 : ℝ) 1 ↦ (s : ℝ)) 0)) := fun w ↦
    (ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt.hasMFDerivAt.comp 0
      ((contMDiff_subtypeVal_Icc (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
  set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 d)) (𝓡 d) A (0, 0) with hD
  let e : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) (0 : Icc (0 : ℝ) 1))
  have key : ∀ w, D (e, w) = (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) w := by
    intro w
    have h0 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 d)) (𝓡 d) A
        ((0 : Icc (0 : ℝ) 1), ((0 : Icc (0 : ℝ) 1) : ℝ) • w) D := by
      rw [Set.Icc.coe_zero, zero_smul]
      exact hd.hasMFDerivAt
    have h1 := h0.comp (0 : Icc (0 : ℝ) 1) ((hasMFDerivAt_id 0).prodMk (hline w))
    have h2 : A ∘ (fun s : Icc (0 : ℝ) 1 ↦ (id s, (s : ℝ) • w)) =
        fun s : Icc (0 : ℝ) 1 ↦ (s : ℝ) • (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) w := by
      funext s
      simp only [hA, Function.comp_apply, id, alexander_apply]
      by_cases hs : (s : ℝ) = 0
      · simp only [hs, zero_smul, add_zero]
      · rw [inv_smul_smul₀ hs, smul_sub, add_sub_cancel]
    have h3 := hline ((g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) w)
    rw [← h2] at h3
    have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L e)
      (hasMFDerivAt_unique h1 h3)
    let c : ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s : Icc (0 : ℝ) 1 ↦ (s : ℝ)) 0 e
    have hc : c = 1 := mfderiv_subtypeVal_Icc_one 0
    change D (e, c • w) = c • _ at h4
    rwa [hc, one_smul, one_smul] at h4
  have hfib : ∀ w, D (0, w) = w := by
    intro w
    have h1 := hd.hasMFDerivAt.comp (0 : EuclideanSpace ℝ (Fin d))
      ((hasMFDerivAt_const (I := 𝓡 d) (0 : Icc (0 : ℝ) 1) 0).prodMk (hasMFDerivAt_id 0))
    have h2 : A ∘ Prod.mk (0 : Icc (0 : ℝ) 1) = id := by
      funext v
      simp only [hA, Function.comp_apply, id, alexander_apply, Set.Icc.coe_zero, zero_smul,
        add_zero]
    rw [h2] at h1
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L w)
      (hasMFDerivAt_unique h1 (hasMFDerivAt_id 0))
  have hg : ∀ w, (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) w =
      (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) 0 + w := fun w ↦ by
    rw [← key, ← key, ← hfib w, ← map_add, Prod.mk_add_mk, add_zero, zero_add, hfib]
  refine Subtype.ext (Equiv.ext fun w ↦ ?_)
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin d)) with _ | _
  · exact Subsingleton.elim _ _
  · obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) zero_le_one
    have h0 := g.2.2.self_of_nhdsSet v fun h ↦ (mem_ball_zero_iff.1 h).ne hv
    have h1 := (hg v).symm.trans h0
    rw [hg w, add_eq_right.1 h1, zero_add]
    rfl

end ComplementaryLemmas.DiskBundle

/-
Reparametrising the fibres of flat discs.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DualPosition
import Canon.Lemmas.DiscEmbedding.NormalThickening
import Canon.TopManifold.FlatDisc
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reparametrising the fibres of flat discs

A smooth immersion of the plane which moves every vector along its ray is a homeomorphism onto an
open neighbourhood of the origin.  So a flat disc which over the circle is a thickening rescaled
by such a map and squeezed into a small disc becomes, after a change of its fibre coordinate, the
thickening itself squeezed into a smaller disc, with a smaller range.

## Main results

* `DiscEmbedding.isOpenEmbedding_of_rayPreserving`: the immersion is an open embedding.
* `DiscEmbedding.exists_flatDisc_reparam`: the reparametrised flat disc.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → E}

/-- An immersion moving every vector along its ray is injective. -/
theorem injective_of_rayPreserving (hσ : Differentiable ℝ σ)
    (hi : ∀ v, Injective (fderiv ℝ σ v)) (hr : ∀ v, ∃ a : ℝ, 0 < a ∧ σ v = a • v) :
    Injective σ := by
  intro v w h
  obtain ⟨a, ha, hav⟩ := hr v
  obtain ⟨b, hb, hbw⟩ := hr w
  rw [hav, hbw] at h
  have hw : w = (a / b) • v := by
    rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  by_cases hv : v = 0
  · simp [hw, hv]
  -- along the ray of `v` the length of the image is strictly monotone
  set φ : ℝ → E := fun t => σ (t • v)
  have hφ : ∀ t, HasDerivAt φ (fderiv ℝ σ (t • v) v) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    exact (hσ _).hasFDerivAt.comp_hasDerivAt t h1
  by_contra hne
  have hab : (1 : ℝ) ≠ a / b := fun he => hne (by rw [hw, ← he, one_smul])
  have heq : φ 1 = φ (a / b) := by
    simp only [φ, one_smul, ← hw, hav, hbw]
    exact h
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  have hl' : ∀ t, HasDerivAt (fun t => l (φ t)) (l (fderiv ℝ σ (t • v) v)) t := fun t =>
    l.hasFDerivAt.comp_hasDerivAt t (hφ t)
  have hmem : ∀ t, ∃ k : ℝ, φ t = k • v := fun t => by
    obtain ⟨c, -, hc⟩ := hr (t • v)
    exact ⟨c * t, by rw [show φ t = σ (t • v) from rfl, hc, smul_smul]⟩
  choose k hk using hmem
  -- the derivative is a nonzero multiple of `v`
  have hd0 : ∀ t, l (fderiv ℝ σ (t • v) v) ≠ 0 := fun t h0 => by
    have hkl : (fun s => l (φ s)) = fun s => k s * l v := funext fun s => by simp [hk s]
    have hkd : HasDerivAt k 0 t := by
      have := ((hl' t).congr_deriv h0).div_const (l v)
      simp only [zero_div] at this
      refine this.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [congrFun hkl s, hl]
    have hφ0 : HasDerivAt φ 0 t := by
      have := hkd.smul_const v
      rw [zero_smul] at this
      exact this.congr_of_eventuallyEq (.of_forall fun s => hk s)
    exact hv (hi _ (((hφ t).unique hφ0).trans (map_zero _).symm))
  rcases lt_or_gt_of_ne hab with hlt | hlt <;>
  · obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero hlt
      (fun t _ => (hl' t).continuousAt.continuousWithinAt) (by simp [heq]) fun t _ => hl' t
    exact hd0 t ht

variable [FiniteDimensional ℝ E]

/-- An immersion of a vector space in itself moving every vector along its ray is an open
embedding. -/
theorem isOpenEmbedding_of_rayPreserving (hσ : ContDiff ℝ ∞ σ)
    (hi : ∀ v, Injective (fderiv ℝ σ v)) (hr : ∀ v, ∃ a : ℝ, 0 < a ∧ σ v = a • v) :
    IsOpenEmbedding σ := by
  refine .of_continuous_injective_isOpenMap hσ.continuous
    (injective_of_rayPreserving (hσ.differentiable (by simp)) hi hr)
    (IsLocalHomeomorph.isOpenMap fun v => ?_)
  set e : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ σ v).toLinearMap (hi v)).toContinuousLinearEquiv
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have he : HasFDerivAt σ (e : E →L[ℝ] E) v :=
    ((hσ.differentiable (by simp)) v).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun w => rfl)
  exact ⟨hσ.contDiffAt.toOpenPartialHomeomorph σ he (by simp),
    hσ.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp),
    (hσ.contDiffAt.toOpenPartialHomeomorph_coe he (by simp)).symm⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]


/-- **Removing a rescaling from a flat disc**: if over the circle the flat disc is a thickening,
rescaled by `σ` and squeezed into the disc of radius `c`, then a reparametrisation of its fibres
is the thickening squeezed into a smaller disc. -/
theorem exists_flatDisc_reparam {F : Plane × Plane → M} {σ : Plane → Plane} (hσ : ContDiff ℝ ∞ σ)
    (hi : ∀ v, Injective (fderiv ℝ σ v)) (hr : ∀ v, ∃ a : ℝ, 0 < a ∧ σ v = a • v)
    {e : closedBall (0 : Plane) 1 × Plane → M} (he : TopManifold.IsFlatDiscEmbedding e) {c : ℝ}
    (hc : 0 < c)
    (hce : ∀ (s : sphere (0 : Plane) 1) v, e (⟨s, sphere_subset_closedBall s.2⟩, v) =
      F (s, σ (c • OpenPartialHomeomorph.univUnitBall v))) :
    ∃ (e' : closedBall (0 : Plane) 1 × Plane → M) (c' : ℝ), 0 < c' ∧
      TopManifold.IsFlatDiscEmbedding e' ∧ range e' ⊆ range e ∧
      (∀ x, e' (x, 0) = e (x, 0)) ∧
      ∀ (s : sphere (0 : Plane) 1) v, e' (⟨s, sphere_subset_closedBall s.2⟩, v) =
        F (s, c' • OpenPartialHomeomorph.univUnitBall v) := by
  have hu : IsOpenEmbedding fun v : Plane =>
      (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph Plane Plane) v :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  have hsm : ∀ {d : ℝ}, 0 < d → IsOpenEmbedding fun v : Plane =>
      d • (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph Plane Plane) v := fun hd =>
    (Homeomorph.smulOfNeZero _ hd.ne').isOpenEmbedding.comp hu
  set J : Plane → Plane := fun v => σ (c • OpenPartialHomeomorph.univUnitBall v)
  have hJ : IsOpenEmbedding J := (isOpenEmbedding_of_rayPreserving hσ hi hr).comp (hsm hc)
  have hJ0 : J 0 = 0 := by
    obtain ⟨a, -, ha⟩ := hr 0
    simp [J, ha]
  obtain ⟨d, hd, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (hJ.isOpen_range.mem_nhds ⟨0, hJ0⟩)
  choose ρ hρ using fun v : Plane => hball (show d • (OpenPartialHomeomorph.univUnitBall :
      OpenPartialHomeomorph Plane Plane) v ∈ closedBall (0 : Plane) d by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hd.le]
    exact mul_le_of_le_one_right hd.le (mem_ball_zero_iff.1
      (OpenPartialHomeomorph.univUnitBall_target (E := Plane) ▸
        OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v))).le)
  have hρemb : IsOpenEmbedding ρ := IsOpenEmbedding.of_comp ρ hJ (by
    rw [show J ∘ ρ = fun v => d • OpenPartialHomeomorph.univUnitBall v from funext hρ]
    exact hsm hd)
  have hρ0 : ρ 0 = 0 := hJ.injective (by simp [hρ, hJ0])
  have hprod : IsOpenEmbedding (Prod.map id ρ : closedBall (0 : Plane) 1 × Plane → _) :=
    .prodMap .id hρemb
  refine ⟨e ∘ Prod.map id ρ, d, hd, ⟨he.isOpenEmbedding.comp hprod, fun p => ?_⟩,
    range_comp_subset_range _ _, fun x => by simp [hρ0], fun s v => ?_⟩
  · exact he.mem_boundary_iff _
  · simp only [comp_apply, Prod.map_apply, id_eq, hce]
    exact congrArg (fun w => F ((s : Plane), w)) (hρ v)

end DiscEmbedding

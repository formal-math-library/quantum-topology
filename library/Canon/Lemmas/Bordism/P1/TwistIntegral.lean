/-
The relative Pontryagin integral of a changed trivialisation.
-/
import Canon.Lemmas.Bordism.P1.CollarIntegral
import Canon.Lemmas.Bordism.P1.TwistDensity

/-!
# The relative Pontryagin integral of a changed trivialisation

Let the outward normal and the frame `τ` be parallel near the boundary for a connection `∇`.  The
Pontryagin integral of the complex connection which is adapted to the trivialisation `g τ` is that
of `∇` plus `1 / 24π²` times the integral over the boundary of `Re tr (a ∧ a ∧ a)`, `a = g⁻¹ dg`.

## Main results

* `BordismB.integral_complexPontryaginForm_twist`: the formula.
-/

open Set Filter Module Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

/-- An alternating sum on the product of the half-line direction with three vectors. -/
theorem altSum_product_mul {R V : Type*} [Mul R] {T : R → ℝ} (s : ℝ) (a : V → R)
    (u : Fin 4 → EuclideanSpace ℝ (Fin 1) × V) (h0 : (u 0).1 0 = 1)
    (hs : ∀ k : Fin 3, (u k.succ).1 0 = 0) :
    (altSum fun σ => s * (u (σ 0)).1 0 * T (a (u (σ 1)).2 * a (u (σ 2)).2 * a (u (σ 3)).2)) =
      s * ∑ e : Equiv.Perm (Fin 3), ((Equiv.Perm.sign e : ℤ) : ℝ) *
        T (a (u (e 0).succ).2 * a (u (e 1).succ).2 * a (u (e 2).succ).2) := by
  rw [altSum_fix_zero fun σ hσ => by
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 hσ
    rw [← hk, hs, mul_zero, zero_mul], Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : ∀ j : Fin 3, Equiv.Perm.decomposeFin.symm (0, e) j.succ = (e j).succ := fun j => by
    simp
  rw [Equiv.Perm.decomposeFin_symm_apply_zero, h0,
    show Equiv.Perm.decomposeFin.symm (0, e) (1 : Fin 4) = (e 0).succ from h 0,
    show Equiv.Perm.decomposeFin.symm (0, e) (2 : Fin 4) = (e 1).succ from h 1,
    show Equiv.Perm.decomposeFin.symm (0, e) (3 : Fin 4) = (e 2).succ from h 2]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {W : BordismB.Bounding (𝓡 3) M o}
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {g : M → ComplexEnd 3}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}
  (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
  (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i x => τ x (EuclideanSpace.single i 1)) univ)
  (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) (hgu : ∀ x, IsUnit (g x))
  (hgc : ∀ x, Commute (mulI 3) (g x)) {δ : ℝ} (hδ : 0 < δ)
  (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
    (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
      s (W.collar p) =
        mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
    ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)

variable (τ g cov) in
/-- The change of the Pontryagin form. -/
def twistChange (δ : ℝ) (q : W.carrier) : TangentSpace boundingCorners q [⋀^Fin 4]→L[ℝ] ℝ :=
  complexPontryaginForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
    (twistField W τ g Complex.imCLM δ) q - pontryaginForm cov q

include hcov hτ hg hgu hδ in
/-- The change is continuous in charts. -/
theorem continuousInCharts_twistChange :
    ContinuousInCharts boundingCorners (twistChange τ g cov δ) :=
  fun c v => (continuousInCharts_complexPontryaginForm
    (contMDiff_twistConnection hcov hτ hg hgu hδ)
    (isSmoothBilinear_twistField W hτ hg hgu _ hδ) c v).sub
      (continuousInCharts_pontryaginForm hcov c v)

include hcov hτ hg hgu hgc hδ hpar

/-- The change along the collar. -/
theorem twistChange_collar {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ)
    (u : Fin 4 → BoundingModel) :
    twistChange τ g cov δ (W.collar p)
        (fun i => mfderiv boundingCorners boundingCorners W.collar p (u i)) =
      1 / (4 * Real.pi ^ 2) * (collarStep δ (p.1.1 0) ^ 2 - collarStep δ (p.1.1 0)) *
        altSum fun σ => deriv (collarStep δ) (p.1.1 0) * (u (σ 0)).1 0 *
          reTrace 3 (leftForm g p.2 (u (σ 1)).2 * leftForm g p.2 (u (σ 2)).2 *
            leftForm g p.2 (u (σ 3)).2) := by
  rw [twistChange, pontryaginForm_eq_zero_of_parallel hcov hτ hpar hp, sub_zero]
  exact complexPontryaginForm_twist_collar hcov hτ hg hgu hgc hδ hpar hp u

/-- The change is carried by the collar. -/
theorem twistChange_eq_zero {q : W.carrier}
    (hq : ∀ p : EuclideanHalfSpace 1 × M, 0 < p.1.1 0 → p.1.1 0 < δ → W.collar p ≠ q) :
    twistChange τ g cov δ q = 0 := by
  by_cases h : ∃ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ ∧ W.collar p = q
  · obtain ⟨p, hp, rfl⟩ := h
    have hp' : p.1.1 0 ≤ δ / 3 := (not_lt.1 fun h => hq p h hp rfl).trans (by positivity)
    refine ContinuousAlternatingMap.ext fun v => ?_
    obtain ⟨u, hu⟩ : ∃ u : Fin 4 → BoundingModel, (fun i =>
        mfderiv boundingCorners boundingCorners W.collar p (u i)) = v := by
      choose u hu using fun i => (((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv
        (by simp)).surjective (v i))
      exact ⟨u, funext fun i => (DFunLike.congr_fun
        ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv_coe (by simp)) _).symm.trans
        (hu i)⟩
    rw [← hu, twistChange_collar hcov hτ hg hgu hgc hδ hpar hp, collarStep_eq_zero hδ hp']
    show _ = (0 : ℝ)
    ring
  · rw [twistChange, complexPontryaginForm_twist_eq hcov hτ hg hgu hδ
      fun p hp he => h ⟨p, hp, he⟩, sub_self]

variable [T2Space M] [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]

/-- **The relative Pontryagin integral of a changed trivialisation.** -/
theorem integral_complexPontryaginForm_twist :
    Manifold.integral boundingCorners W.orientation
        (complexPontryaginForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
          (twistField W τ g Complex.imCLM δ)) =
      Manifold.integral boundingCorners W.orientation (pontryaginForm cov) +
        1 / (24 * Real.pi ^ 2) * Manifold.integral (𝓡 3) o (cubeForm g) := by
  have h4 : 4 = finrank ℝ BoundingModel := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hc := continuousInCharts_twistChange hcov hτ hg hgu hδ
  have h := integral_of_collar (W := W) hc
    (fun q => twistChange_eq_zero hcov hτ hg hgu hgc hδ hpar (q := q)) hδ
    (f := fun t => 1 / (4 * Real.pi ^ 2) *
      ((collarStep δ t ^ 2 - collarStep δ t) * deriv (collarStep δ) t)) (η := cubeForm g)
    fun p _ hp u h0 hs => by
      rw [twistChange_collar hcov hτ hg hgu hgc hδ hpar hp, altSum_product_mul _ _ u h0 hs]
      refine Eq.trans ?_ (congrArg (_ * ·) (cubeForm_apply g p.2 fun k => (u k.succ).2).symm)
      ring
  rw [integral_stepDensity hδ, neg_neg] at h
  rw [← h, ← integral_add_of_continuousInCharts boundingCorners W.orientation
    (continuousInCharts_pontryaginForm hcov) hc h4]
  refine congrArg _ (funext fun q => ?_)
  rw [twistChange, add_sub_cancel]

end BordismB

end

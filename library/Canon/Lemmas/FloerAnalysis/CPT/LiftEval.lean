/-
Symmetrised functions of tangent vectors of a symmetric product off the diagonal.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LocalSection

/-!
# Symmetrised forms on a symmetric product

A function `F` of a point of the surface and two tangent vectors there gives, at a point of the
symmetric product with distinct entries and two tangent vectors, the sum over the entries of the
values on the components of the lifted vectors.  For `F p v w = η (v, w)` this is the form induced
by `η × ⋯ × η`, for `F p v w = lam p v` the one-form induced by `lam × ⋯ × lam`.

## Main definitions and results

* `FloerAnalysis.liftEval F x ξ ξ'`: the sum, zero on the diagonal.
* `FloerAnalysis.liftEval_eq`: any lift computes it.
* `FloerAnalysis.liftEval_eq_section`: a local section computes it.
* `FloerAnalysis.liftEval_area_eq_areaDensity`: for `η` along a map of the plane it is the area
  density.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

open Classical in
/-- The sum over the entries of the values of `F` at the entries of a tuple over `x` and the
components of the preimages of `ξ` and `ξ'` under the derivative of the quotient map; zero if no
tuple of distinct points lies over `x`. -/
def liftEval (F : S → ℂ → ℂ → ℝ) (x : SymmetricProductSpace S d) (ξ ξ' : Fin d → ℂ) : ℝ :=
  if h : ∃ a : (Fin d → S) × (Fin d → ℂ) × (Fin d → ℂ), mk a.1 = x ∧ Function.Injective a.1 ∧
      mkDeriv a.1 a.2.1 = ξ ∧ mkDeriv a.1 a.2.2 = ξ' then
    ∑ k, F (h.choose.1 k) (h.choose.2.1 k) (h.choose.2.2 k)
  else 0

/-- Any lift computes the sum. -/
theorem liftEval_eq {F : S → ℂ → ℂ → ℝ} {x : SymmetricProductSpace S d} {ξ ξ' : Fin d → ℂ}
    {p : Fin d → S} {v w : Fin d → ℂ} (hp : mk p = x) (hinj : Function.Injective p)
    (hv : mkDeriv p v = ξ) (hw : mkDeriv p w = ξ') :
    liftEval F x ξ ξ' = ∑ k, F (p k) (v k) (w k) := by
  classical
  have hex : ∃ a : (Fin d → S) × (Fin d → ℂ) × (Fin d → ℂ), mk a.1 = x ∧ Function.Injective a.1 ∧
      mkDeriv a.1 a.2.1 = ξ ∧ mkDeriv a.1 a.2.2 = ξ' := ⟨(p, v, w), hp, hinj, hv, hw⟩
  rw [liftEval, dif_pos hex]
  obtain ⟨hp', hinj', hv', hw'⟩ := hex.choose_spec
  generalize hex.choose.1 = p', hex.choose.2.1 = v', hex.choose.2.2 = w' at hp' hinj' hv' hw' ⊢
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p p').1 (hp.trans hp'.symm)
  have hb := bijective_mkDeriv hinj'
  obtain rfl : v' = v ∘ σ := hb.1 (by rw [hv', mkDeriv_comp_perm, hv])
  obtain rfl : w' = w ∘ σ := hb.1 (by rw [hw', mkDeriv_comp_perm, hw])
  exact Equiv.sum_comp σ fun k => F (p k) (v k) (w k)

/-- A local section computes the sum: the components are the derivatives of its entries. -/
theorem liftEval_eq_section {F : S → ℂ → ℂ → ℝ} {σ : SymmetricProductSpace S d → Fin d → S}
    {x : SymmetricProductSpace S d} (hσ : mk (σ x) = x ∧ Function.Injective (σ x))
    (hd : ∀ ξ : Fin d → ℂ,
      mkDeriv (σ x) (fun k => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y => σ y k) x ξ) = ξ)
    (ξ ξ' : Fin d → ℂ) :
    liftEval F x ξ ξ' = ∑ k, F (σ x k) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y => σ y k) x ξ)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y => σ y k) x ξ') :=
  liftEval_eq hσ.1 hσ.2 (hd ξ) (hd ξ')

/-- For the area form along a map of the plane the sum is the area density. -/
theorem liftEval_area_eq_areaDensity
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    {u : ℂ → SymmetricProductSpace S d} {z : ℂ} {p : Fin d → S} {v w : Fin d → ℂ}
    (h : IsVectorLift u z p v w) :
    liftEval (fun p v w => g.inner p (Complex.I * v) w) (u z) (planeDeriv u z 1)
      (planeDeriv u z Complex.I) = areaDensity g u z := by
  rw [areaDensity_eq_of_lift h, liftEval_eq h.1 h.2.1 h.2.2.1 h.2.2.2]
  rfl

end FloerAnalysis

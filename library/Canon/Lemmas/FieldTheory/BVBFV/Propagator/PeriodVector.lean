/-
Period vectors of the effective action of a gauge fixing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Periods
import Canon.Lemmas.FieldTheory.BVBFV.GluingExact
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Periods
import Canon.Lemmas.FieldTheory.BVBFV.State.Action
import Canon.Lemmas.Manifold.Integral.BoundaryParts

/-!
# Period vectors of the effective action

A closed form `Φ` on the manifold and its restriction `φ` to `∂₁M` have a period vector of pure
`A` kind for the action of any gauge fixing: its coordinates are the integrals of the dual
representatives against `Φ`.  This is the period formula of the propagator.

## Main results

* `BVBFV.GaugeFixing.exists_isPeriodVector`.
-/

open scoped Manifold ContDiff
open Manifold Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.GaugeFixing

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)

/-- A representative relative to `∂₂M` integrates to zero over `∂₁M` against a closed form. -/
theorem boundaryWedgeIntegral_repB_eq_zero {k q : ℕ} (x : P.cohomologyB k) (φ : formsOn P P.aPart q)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) (hΦd : Manifold.extDeriv (𝓡∂ (n + 1)) Φ = 0)
    (hφ : ∀ y ∈ P.aPart, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y) :
    boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) φ.1 = 0 := by
  by_cases hkq : k + q = n
  swap
  · exact boundaryWedgeIntegral_eq_zero_of_degree _ _ hkq
  have e : wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) φ.1 =
      wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ) :=
    funext fun y => by
      by_cases hy : y ∈ P.aPart
      · exact LocalCohomology.wedgeForms_apply_congr rfl (hφ y hy)
      · exact (BoundaryKernel.wedgeForms_eq_zero_left ((G.repB k x).1.2.2 y hy)).trans
          (BoundaryKernel.wedgeForms_eq_zero_left ((G.repB k x).1.2.2 y hy)).symm
  have h1 := P.wedgeIntegral_eq_zero_left (b := Φ) (P.extDeriv_eq_zero (G.repB k x))
  have h2 := P.wedgeIntegral_eq_zero_right (G.repB k x).1.1 hΦd
  rw [boundaryWedgeIntegral, e,
    P.isBoundary.integral_wedge_pullback P.smooth_incl hkq (G.repB k x).1.2.1 hΦ]
  show P.wedgeIntegral _ Φ + _ * P.wedgeIntegral _ _ = 0
  rw [h1, h2, mul_zero, add_zero]

/-- The action of a residual field against a restriction of a closed form and another residual
field vanishes. -/
theorem effectiveAction_residual_add_eq_zero {g h : ℤ} (v : ResidualFields P g)
    (w : ResidualFields P h) {q : ℕ} (φ : formsOn P P.aPart q)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) (hΦd : Manifold.extDeriv (𝓡∂ (n + 1)) Φ = 0)
    (hφ : ∀ y ∈ P.aPart, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y) :
    effectiveAction G [leftPoint _ v, ⟨Sum.inr (Sum.inl q), φ⟩] +
      effectiveAction G [leftPoint _ v, leftPoint _ w] = 0 := by
  have h1 : orderedAction G (leftPoint _ v) ⟨Sum.inr (Sum.inl q), φ⟩ = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun k =>
      mul_eq_zero_of_right _ (G.boundaryWedgeIntegral_repB_eq_zero (v.2 k) φ hΦ hΦd hφ)
  have h2 : orderedAction G ⟨Sum.inr (Sum.inl q), φ⟩ (leftPoint _ v) = 0 := rfl
  have h3 : orderedAction G (leftPoint _ v) (leftPoint _ w) = 0 := rfl
  have h4 : orderedAction G (leftPoint _ w) (leftPoint _ v) = 0 := rfl
  simp only [effectiveAction, h1, h2, h3, h4, mul_zero, add_zero]

/-- The action of a field on `∂₂M` against an `𝔸`-field and a residual field. -/
theorem effectiveAction_bField_add {p q : ℕ} (ψ : formsOn P P.bPart p) (φ : formsOn P P.aPart q)
    (w : ResidualFields P (1 - (q : ℤ))) :
    effectiveAction G [⟨Sum.inr (Sum.inr p), ψ⟩, ⟨Sum.inr (Sum.inl q), φ⟩] +
        effectiveAction G [⟨Sum.inr (Sum.inr p), ψ⟩, leftPoint _ w] =
      (-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q)) *
          boundaryKernelIntegral G.propagator ψ.1 φ.1 +
        (-1) ^ n * (-1) ^ (p * (1 + q)) * boundaryWedgeIntegral ψ.1
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA q (w.1 ⟨q, by ring⟩)).1.1) := by
  have h2 : orderedAction G ⟨Sum.inr (Sum.inl q), φ⟩ ⟨Sum.inr (Sum.inr p), ψ⟩ = 0 := rfl
  have h4 : orderedAction G (leftPoint _ w) ⟨Sum.inr (Sum.inr p), ψ⟩ = 0 := rfl
  simp only [effectiveAction, h2, h4, mul_zero, add_zero]
  refine congrArg₂ (· + ·) rfl ?_
  exact finsum_eq_single _ (⟨q, by ring⟩ : {k : ℕ // (k : ℤ) = 1 - (1 - (q : ℤ))})
    fun k hk => absurd (Subtype.ext (Nat.cast_injective (k.2.trans (by ring)))) hk

/-- **Every closed form on the manifold has a period vector** of pure `A` kind for the effective
action of a gauge fixing. -/
theorem exists_isPeriodVector (ħ : ℝ) {q : ℕ} (φ : formsOn P P.aPart q)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) (hΦd : Manifold.extDeriv (𝓡∂ (n + 1)) Φ = 0)
    (hφ : ∀ y ∈ P.aPart, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y) :
    ∃ w : ResidualFields P (1 - (q : ℤ)), w.2 = 0 ∧
      IsPeriodVector ħ ((Complex.I / ħ) • complexAction G) φ Φ w := by
  obtain ⟨r, eA, eB, -, hdη⟩ := G.isPropagator.2.2.2.1
  suffices h : ∃ x : P.cohomologyA q, ∀ p, p + q = n → ∀ ψ : formsOn P P.bPart p,
      Manifold.extDeriv (𝓡 n) ψ.1 = 0 →
      (-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q)) *
            boundaryKernelIntegral G.propagator ψ.1 φ.1 +
          (-1) ^ n * (-1) ^ (p * (1 + q)) * boundaryWedgeIntegral ψ.1
            (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA q x).1.1) =
        (-1 : ℝ) ^ (n + p * (1 + q)) *
          boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ) by
    obtain ⟨x, hx⟩ := h
    refine ⟨residualA P q x, rfl, fun g v => ?_, fun p hp ψ hψd => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, complexAction, ← mul_add, ← Complex.ofReal_add,
        G.effectiveAction_residual_add_eq_zero v (residualA P q x) φ hΦ hΦd hφ,
        Complex.ofReal_zero, mul_zero]
    · have hc : (residualA P q x).1 ⟨q, by ring⟩ = x := Pi.single_eq_same _ _
      simp only [Pi.smul_apply, smul_eq_mul, complexAction, ← mul_add, ← Complex.ofReal_add,
        G.effectiveAction_bField_add ψ φ (residualA P q x), hc, hx p hp ψ hψd]
  by_cases hq : q ≤ n + 1
  swap
  · exact ⟨0, fun p hp => absurd hp (by omega)⟩
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin (n + 2), (k₀ : ℕ) = q := ⟨⟨q, by omega⟩, rfl⟩
  let α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k := fun k i => G.repA _ (eA k i)
  let β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k) := fun k i => G.repB _ (eB k i)
  refine ⟨∑ i, P.wedgeIntegral (β k₀ i).1.1 Φ • eA k₀ i, fun p hp ψ hψd => ?_⟩
  have hKI := G.isPropagator.boundaryKernelIntegral_eq (α := α) (β := β) (fun z hz => by
      ext w
      exact (hdη z hz w).trans (crossForm_apply α β z w).symm) hp ψ.2.1 hψd
    (formsOn_bPart_apply ψ) hΦ hΦd hφ φ.2.2
  let f : P.cohomologyA k₀ →ₗ[ℝ] ℝ :=
    { toFun := fun x => boundaryWedgeIntegral ψ.1
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k₀ x).1.1)
      map_add' := fun x x' => boundaryWedgeIntegral_repA_add G x x' ψ.2.1
      map_smul' := fun c x => boundaryWedgeIntegral_repA_smul G c x ψ.1 }
  have hf : boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
      (G.repA k₀ (∑ i, P.wedgeIntegral (β k₀ i).1.1 Φ • eA k₀ i)).1.1) =
      ∑ k : Fin (n + 2), ∑ i, boundaryWedgeIntegral ψ.1
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) * P.wedgeIntegral (β k i).1.1 Φ := by
    refine Eq.trans (show _ = f _ from rfl) ?_
    rw [Finset.sum_eq_single k₀ (fun k _ hk => Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ (P.wedgeIntegral_eq_zero_of_ne ?_ _ _)) (by simp), map_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    · have := k.2
      have := fun h : (k : ℕ) = k₀ => hk (Fin.ext h)
      omega
  have hsgn : (-1 : ℝ) ^ (n + 1) * (-1) ^ ((p + n) * (1 + (k₀ : ℕ))) * (-1) ^ (n * p) =
      -((-1) ^ (n + p * (1 + (k₀ : ℕ)))) := by
    rw [← pow_add, ← pow_add, ← mul_neg_one (a := (-1 : ℝ) ^ _), ← pow_succ]
    generalize (k₀ : ℕ) = q at hp ⊢
    subst hp
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self (p + q)
    rw [show p + q + 1 + (p + (p + q)) * (1 + q) + (p + q) * p =
      p + q + p * (1 + q) + 1 + (j + j) by linear_combination hj]
    rw [pow_add, Even.neg_one_pow ⟨j, rfl⟩, mul_one]
  rw [hKI, hf, ← pow_add (-1 : ℝ) n]
  linear_combination ((∑ k : Fin (n + 2), ∑ i, boundaryWedgeIntegral ψ.1
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) * P.wedgeIntegral (β k i).1.1 Φ) -
      boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ)) * hsgn

end BVBFV.GaugeFixing

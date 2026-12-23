/-
The kernel of the projection onto the residual fields as a form on pairs of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.FieldTheory.BVBFV.ResidualKernel
import Canon.Lemmas.Manifold.BoundaryKernel.Periods

/-!
# The derivative of a propagator

The kernel of the residual fields `crossForm` is the derivative of propagators.

* `BVBFV.crossValue_eq_externalWedge`: the values used in the definition of propagators are those
  of external products.
* `BVBFV.pullback_castForm`: pull-backs and the renaming of degrees.
* `BVBFV.pullback_snd_crossForm`, `BVBFV.pullback_fst_crossForm`: the kernel satisfies both
  boundary conditions.
* `BVBFV.IsPropagator.exists_bases`: the derivative of a propagator is such a form, for
  representatives of dual bases.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The values used in the definition of propagators are those of external products. -/
theorem crossValue_eq_externalWedge {p q N : ℕ} (h : p + q = N)
    (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (x : P.M × P.M)
    (w : Fin N → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    crossValue (a x.1) (b x.2) w = castForm h (externalWedge a b) x w :=
  wedgeValue_eq_externalWedge h a b x w

/-- The kernel at a pair of points, in the form of the definition of propagators. -/
theorem crossForm_apply {r : Fin (n + 2) → ℕ} (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) (x : P.M × P.M)
    (w : Fin (n + 1) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    crossForm α β x w = ∑ p : Fin (n + 2), (-1) ^ (n + (n + 1) * (p : ℕ)) * ∑ i,
      crossValue ((α p i).1.1 x.1) ((β p i).1.1 x.2) w :=
  crossForm_eq_sum_wedgeValue α β x w

variable {r : Fin (n + 2) → ℕ} (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
  (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p))

/-- The pull-back of a form whose degree has been renamed. -/
theorem pullback_castForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H' Y] {p q : ℕ} (h : p = q) (f : X → Y)
    (θ : (y : Y) → TangentSpace J y [⋀^Fin p]→L[ℝ] ℝ) :
    pullback I J f (castForm h θ) = castForm h (pullback I J f θ) := by
  subst h
  rfl

/-- A product with second factor zero is zero. -/
theorem wedgeAt_zero_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q : ℕ}
    (a : V [⋀^Fin p]→L[ℝ] ℝ) : wedgeAt a (0 : V [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
  ext u
  simp [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum]

/-- A product with first factor zero is zero. -/
theorem wedgeAt_zero_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q : ℕ}
    (b : V [⋀^Fin q]→L[ℝ] ℝ) : wedgeAt (0 : V [⋀^Fin p]→L[ℝ] ℝ) b = 0 := by
  ext u
  simp [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum]

/-- The pull-back of the kernel by a map whose pull-backs of all second factors vanish at a point
vanishes there. -/
theorem pullback_crossForm_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → P.M × P.M} {x : X}
    (h : ∀ p i, wedgeAt (E := E)
      (pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f
        (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst (α p i).1.1) x)
      (pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f
        (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd (β p i).1.1) x) = 0) :
    pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f (crossForm α β) x = 0 := by
  ext v
  rw [pullback_apply]
  simp only [crossForm, Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  rw [castForm_apply]
  have h0 := congrFun (WedgeAlgebra.pullback_wedgeForms (I := I) f
    (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst (α p i).1.1)
    (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd (β p i).1.1)) x
  exact congrArg (fun T : TangentSpace I x [⋀^Fin _]→L[ℝ] ℝ =>
    T (v ∘ ⇑(finCongr (show (p : ℕ) + (n + 1 - p) = n + 1 by omega)))) (h0.trans (h p i))

/-- The boundary condition of the kernel in the second point. -/
theorem pullback_snd_crossForm (x : P.M) {y : P.N} (hy : y ∈ P.bPart) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) (crossForm α β) (x, y) = 0 := by
  refine pullback_crossForm_eq_zero α β fun p i => ?_
  have hf : MDifferentiable ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl : P.M × P.N → P.M × P.M) :=
    (contMDiff_id.prodMap P.smooth_incl).mdifferentiable (by simp)
  have h0 : pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd
        (β p i).1.1) (x, y) = 0 := by
    rw [← pullback_comp mdifferentiable_snd hf,
      show (Prod.snd : P.M × P.M → P.M) ∘ Prod.map id P.incl = P.incl ∘ Prod.snd from rfl,
      pullback_comp (P.smooth_incl.mdifferentiable (by simp)) mdifferentiable_snd]
    exact BoundaryKernel.pullback_eq_zero_apply ((β p i).1.2.2 y hy)
  rw [h0]
  exact wedgeAt_zero_snd _

/-- The boundary condition of the kernel in the first point. -/
theorem pullback_fst_crossForm {z : P.N} (hz : z ∈ P.aPart) (x : P.M) :
    pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) (crossForm α β) (z, x) = 0 := by
  refine pullback_crossForm_eq_zero α β fun p i => ?_
  have hf : MDifferentiable ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id : P.N × P.M → P.M × P.M) :=
    (P.smooth_incl.prodMap contMDiff_id).mdifferentiable (by simp)
  have h0 : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst
        (α p i).1.1) (z, x) = 0 := by
    rw [← pullback_comp mdifferentiable_fst hf,
      show (Prod.fst : P.M × P.M → P.M) ∘ Prod.map P.incl id = P.incl ∘ Prod.fst from rfl,
      pullback_comp (P.smooth_incl.mdifferentiable (by simp)) mdifferentiable_fst]
    exact BoundaryKernel.pullback_eq_zero_apply ((α p i).1.2.2 z hz)
  rw [h0]
  exact wedgeAt_zero_fst _

/-- The derivative of a propagator is the kernel of representatives of dual bases. -/
theorem IsPropagator.exists_bases {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η : P.PairForm n}
    (h : IsPropagator P repA repB η) :
    ∃ (r : Fin (n + 2) → ℕ) (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
      (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))),
      (∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
        if i = j then 1 else 0) ∧
      ∀ z : P.M × P.M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z =
        crossForm (fun p i => repA _ (eA p i)) (fun p i => repB _ (eB p i)) z := by
  obtain ⟨r, eA, eB, hd, hdη⟩ := h.2.2.2.1
  exact ⟨r, eA, eB, hd, fun z hz =>
    ContinuousAlternatingMap.ext fun w => (hdη z hz w).trans (crossForm_apply _ _ z w).symm⟩

end BVBFV

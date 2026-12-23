/-
The periods of a propagator with a closed form on the manifold in the first point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Periods
import Canon.Lemmas.Manifold.Integral.ProdSwap

/-!
# Periods of the boundary kernel, the mirror case

For a closed form `Ψ` on `M`, its restriction `ψ` to `∂₂M` and a closed form `φ` on `∂₁M` the
integral of `π₁*ψ ∧ η ∧ π₂*φ` over `∂₂M × ∂₁M` is
`(-1) ^ (n p) (∫ Ψ ∧ φ - ∑ ∫ b p i ∧ φ · ∫ Ψ ∧ a p i)`.
This is the period formula for the kernel with its points exchanged: the normalisation of a
propagator is by small spheres of first points, so it gives the integral over first points on the
boundary at once.

* `BVBFV.IsPropagator.integral_slice_fst`: the integral over first points on the boundary.
* `BVBFV.IsPropagator.boundaryKernelIntegral_eq_of_mirror`: the formula.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}
  {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p} {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
  {η : P.PairForm n}

/-- The exchange of the two points is smooth. -/
theorem contMDiff_swapPoints : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ (Prod.swap : P.M × P.M → P.M × P.M) :=
  contMDiff_snd.prodMk contMDiff_fst

/-- The integral over first points on the boundary, the second being an interior point. -/
theorem IsPropagator.integral_slice_fst (h : IsPropagator P repA repB η) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {χ : P.PairForm (n + 1)}
    (hχ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
    (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = χ z) :
    integral (𝓡 n) P.boundaryOrientation
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (P.incl y, x)) η) =
      1 + integral (𝓡∂ (n + 1)) P.orientation
        (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (y, x)) χ) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set ι : P.M → P.M × P.M := fun y => (y, x)
  set e := extChartAt (𝓡∂ (n + 1)) x
  set c₀ := e x
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ ι :=
    contMDiff_id.prodMk contMDiff_const
  set θ := pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι η
  have hθ : ∀ y, y ≠ x → ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ (n + 1)) y θ)
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) y y) := fun y hy =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun y' => hι y')
      (h.1.contDiffWithinAt _ hy)
  have hdθ : ∀ y, y ≠ x → extDeriv (𝓡∂ (n + 1)) θ y =
      pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι χ y := fun y hy => by
    rw [extDeriv_pullback_apply (Eventually.of_forall fun y' => hι y')
      ((h.1.contDiffWithinAt (ι y) hy).differentiableWithinAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    exact BoundaryKernel.pullback_congr_apply (hdη _ hy)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (isOpen_interior.mem_nhds ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hx))
  have hL : Tendsto (fun r : ℝ => frameSign (P.orientation.toFun x) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)) (𝓝[>] 0) (𝓝 1) := by
    refine (h.2.2.2.2 x hx).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hg : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
        fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1)))) :=
      (contMDiffOn_extChartAt_symm x).comp_contMDiff (contMDiff_const.add
        ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => r).smul contMDiff_coe_sphere))
        fun u => interior_subset (hball (by simp [c₀, e, norm_smul, abs_of_pos hr.1, hr.2.le]))
    rw [← pullback_comp (hι.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
    rfl
  rw [show (fun y : P.N => (P.incl y, x)) = ι ∘ P.incl from rfl,
    pullback_comp (hι.mdifferentiable (by simp)) (P.smooth_incl.mdifferentiable (by simp)),
    BoundaryKernel.integral_boundary_eq_add P.isBoundary P.smooth_incl hx hθ (hχ.pullback hι)
      hdθ hL, add_comm]

variable {p q : ℕ} {Ψ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
  {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}

/-- The integral against one term of the derivative with its points exchanged, with its sign in
the derivative. -/
theorem kernelPeriod_swap_term (hpq : q + p = n) (hφ : IsSmoothForm (𝓡 n) φ)
    (hΨ : IsSmoothForm (𝓡∂ (n + 1)) Ψ) {k l : ℕ} (hkl : k + l = n + 1)
    {a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    {b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin l]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hb : IsSmoothForm (𝓡∂ (n + 1)) b) :
    (-1 : ℝ) ^ (n + (n + 1) * k) * kernelPeriod φ Ψ (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Prod.swap (castForm hkl (externalWedge a b))) =
      -((-1 : ℝ) ^ (p * q) * (boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl b) φ *
        P.wedgeIntegral Ψ a)) := by
  rw [pullback_castForm, pullback_prod_swap_externalWedge, castForm_smul, castForm_castForm,
    kernelPeriod_smul hpq, integral_externalWedge_wedge hpq hφ hΨ _ hb ha]
  set jb := pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl b
  by_cases hk : q + l = n
  · obtain rfl : l = p := by omega
    obtain rfl : k = q + 1 := by omega
    have hφb : boundaryWedgeIntegral φ jb = (-1 : ℝ) ^ (q * l) * boundaryWedgeIntegral jb φ := by
      rw [boundaryWedgeIntegral, wedgeForms_comm, integral_smul_form _ _ _ (by simp; omega),
        integral_castForm]
      rfl
    have haΨ : P.wedgeIntegral a Ψ = (-1 : ℝ) ^ ((q + 1) * l) * P.wedgeIntegral Ψ a := by
      rw [PolarisedManifold.wedgeIntegral, wedgeForms_comm,
        integral_smul_form _ _ _ (by simp; omega), integral_castForm]
      rfl
    subst hpq
    rw [hφb, haΨ]
    set B := boundaryWedgeIntegral jb φ
    set W := P.wedgeIntegral Ψ a
    have hs : (-1 : ℝ) ^ (q + l + (q + l + 1) * (q + 1) + (q + 1) * l + (q + l + 1) * q + q * l +
        (q + 1) * l) = -(-1 : ℝ) ^ (l * q) := by
      rw [neg_eq_neg_one_mul ((-1 : ℝ) ^ (l * q)), ← pow_succ', neg_one_pow_eq_pow_mod_two,
        neg_one_pow_eq_pow_mod_two (n := l * q + 1)]
      congr 1
      rw [show q + l + (q + l + 1) * (q + 1) + (q + 1) * l + (q + l + 1) * q + q * l + (q + 1) * l =
        l * q + 1 + 2 * (q * q + 2 * (q * l) + 2 * q + 2 * l) by ring]
      omega
    linear_combination (B * W) * hs
  · rw [show boundaryWedgeIntegral φ jb = 0 by
        rw [boundaryWedgeIntegral, integral, dif_neg (by simp; omega)],
      show boundaryWedgeIntegral jb φ = 0 by
        rw [boundaryWedgeIntegral, integral, dif_neg (by simp; omega)]]
    simp

/-- The integral against the derivative of a propagator with its points exchanged. -/
theorem kernelPeriod_swap_crossForm (hpq : q + p = n) (hφ : IsSmoothForm (𝓡 n) φ)
    (hΨ : IsSmoothForm (𝓡∂ (n + 1)) Ψ) {r : Fin (n + 2) → ℕ}
    (α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k)
    (β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k)) :
    kernelPeriod φ Ψ (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Prod.swap (crossForm α β)) =
      -((-1 : ℝ) ^ (p * q) * ∑ k : Fin (n + 2), ∑ i,
        boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β k i).1.1) φ *
          P.wedgeIntegral Ψ (α k i).1.1) := by
  set I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set Λ := kernelPeriodLinear hpq hφ hΨ
  let L : smoothForms I₂ (P.M × P.M) (n + 1) →ₗ[ℝ] smoothForms I₂ (P.M × P.M) (n + 1) :=
    { toFun := fun χ => ⟨pullback I₂ I₂ Prod.swap χ.1, χ.2.pullback contMDiff_swapPoints⟩
      map_add' := fun χ χ' => Subtype.ext (pullback_add _ _ _)
      map_smul' := fun c χ => Subtype.ext (pullback_smul _ _ _) }
  have hterm := fun (k : Fin (n + 2)) (i : Fin (r k)) => (castForm_smooth_closed (I := I₂)
    (X := P.M × P.M) (show (k : ℕ) + (n + 1 - k) = n + 1 by omega)
    (externalWedge_smooth_closed (α k i) (β k i)).1
    (externalWedge_smooth_closed (α k i) (β k i)).2).1
  let S : Fin (n + 2) → smoothForms I₂ (P.M × P.M) (n + 1) :=
    fun k => (-1 : ℝ) ^ (n + (n + 1) * (k : ℕ)) • ∑ i, ⟨_, hterm k i⟩
  have hsum : crossForm α β = (∑ k, S k).1 := by simp [crossForm, S]
  rw [hsum, show kernelPeriod φ Ψ (pullback I₂ I₂ Prod.swap (∑ k, S k).1) =
    (Λ ∘ₗ L) (∑ k, S k) from rfl, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ • kernelPeriod φ Ψ (pullback I₂ I₂ Prod.swap _) = _
  exact kernelPeriod_swap_term hpq hφ hΨ (show (k : ℕ) + (n + 1 - k) = n + 1 by omega)
    (α k i).1.2.1 (β k i).1.2.1

/-- The integral over pairs of boundary points with the two points exchanged. -/
theorem IsPropagator.integral_swap_boundary (h : IsPropagator P repA repB η) (hpq : p + q = n)
    {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (hψs : IsSmoothForm (𝓡 n) ψ) (hψ : ∀ y ∉ P.bPart, ψ y = 0) (hφ : IsSmoothForm (𝓡 n) φ)
    (hφB : ∀ y ∈ P.bPart, φ y = 0) :
    integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
      (wedgeForms (wedgeForms
        (pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl P.incl)
          (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            Prod.swap η))
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst φ))
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd ψ)) =
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ ((n + q) * p) * boundaryKernelIntegral η ψ φ) := by
  set I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hσ := (contMDiff_swapPoints (P := P)).mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  set S : P.N × P.N → P.N × P.N := Prod.swap
  have hS : ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞ S :=
    contMDiff_snd.prodMk contMDiff_fst
  have hSd := hS.mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hii := (P.smooth_incl.prodMap P.smooth_incl).mdifferentiable
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  set E₂ := pullback ((𝓡 n).prod (𝓡 n)) I₂ (Prod.map P.incl P.incl) η
  set ψ₁ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) ψ
  set φ₂ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) φ
  have hB : wedgeForms (wedgeForms E₂ φ₂) ψ₁ =
      wedgeForms (wedgeForms (boundaryPart η) φ₂) ψ₁ := by
    funext z
    by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
    · show wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) _ _) _ = _
      rw [show E₂ z = boundaryPart η z from (boundaryPart_of_mem η hz.1 hz.2).symm]
      rfl
    · by_cases h₁ : z.1 ∈ P.bPart
      · have h₂ : z.2 ∈ P.bPart := fun h₂ => hz ⟨h₁, h₂⟩
        have h0 : φ₂ z = 0 := BoundaryKernel.pullback_eq_zero_apply (hφB _ h₂)
        exact (BoundaryKernel.wedgeForms_eq_zero_left
          (BoundaryKernel.wedgeForms_eq_zero_right h0)).trans
          (BoundaryKernel.wedgeForms_eq_zero_left
            (BoundaryKernel.wedgeForms_eq_zero_right h0)).symm
      · have h0 : ψ₁ z = 0 := BoundaryKernel.pullback_eq_zero_apply (hψ _ h₁)
        exact (BoundaryKernel.wedgeForms_eq_zero_right h0).trans
          (BoundaryKernel.wedgeForms_eq_zero_right h0).symm
  have hsm : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (wedgeForms (wedgeForms E₂ φ₂) ψ₁) :=
    hB ▸ WedgeAlgebra.isSmoothForm_wedgeForms (WedgeAlgebra.isSmoothForm_wedgeForms
      h.isSmoothForm_boundaryPart (hφ.pullback contMDiff_snd)) (hψs.pullback contMDiff_fst)
  calc _ = integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
        (pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) S
          (wedgeForms (wedgeForms E₂ φ₂) ψ₁)) := by
          rw [WedgeAlgebra.pullback_wedgeForms, WedgeAlgebra.pullback_wedgeForms,
            ← pullback_comp hii hSd, ← pullback_comp mdifferentiable_snd hSd,
            ← pullback_comp mdifferentiable_fst hSd, ← pullback_comp hσ hii]
          rfl
    _ = _ := by
      rw [integral_pullback_prod_swap _ _ (𝓡 n).range_eq_univ (𝓡 n).range_eq_univ hsm,
        finrank_euclideanSpace_fin, wedgeForms_comm, integral_smul_form _ _ _ (by simp; omega),
        integral_castForm]
      rfl

/-- **The periods of a propagator with a closed form on the manifold in the first point.** -/
theorem IsPropagator.boundaryKernelIntegral_eq_of_mirror (h : IsPropagator P repA repB η)
    {r : Fin (n + 2) → ℕ} {α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k}
    {β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k)}
    (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = crossForm α β z)
    (hpq : p + q = n) (hΨ : IsSmoothForm (𝓡∂ (n + 1)) Ψ)
    (hΨd : extDeriv (𝓡∂ (n + 1)) Ψ = 0)
    {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (hψB : ∀ y ∈ P.bPart, ψ y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ y)
    (hψs : IsSmoothForm (𝓡 n) ψ) (hψ : ∀ y ∉ P.bPart, ψ y = 0) (hφ : IsSmoothForm (𝓡 n) φ)
    (hφd : extDeriv (𝓡 n) φ = 0)
    (hφB : ∀ y ∈ P.bPart, φ y = 0) :
    boundaryKernelIntegral η ψ φ = (-1 : ℝ) ^ (n * p) *
      (boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ) φ -
        ∑ k : Fin (n + 2), ∑ i,
          boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β k i).1.1) φ *
            P.wedgeIntegral Ψ (α k i).1.1) := by
  set I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hχ := crossForm_smooth_closed α β
  have hσ := (contMDiff_swapPoints (P := P)).mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  set η' := pullback I₂ I₂ (Prod.swap : P.M × P.M → P.M × P.M) η
  set χ' := pullback I₂ I₂ (Prod.swap : P.M × P.M → P.M × P.M) (crossForm α β)
  have hη' : ∀ z : P.M × P.M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞ (formInChartB I₂ z η')
      (range I₂) (extChartAt I₂ z z) := fun z hz =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z' => contMDiff_swapPoints z')
      (h.1.contDiffWithinAt z.swap hz.symm)
  have hdη' : ∀ z : P.M × P.M, z.1 ≠ z.2 → extDeriv I₂ η' z = χ' z := fun z hz => by
    rw [extDeriv_pullback_apply (Eventually.of_forall fun z' => contMDiff_swapPoints z')
      ((h.1.contDiffWithinAt z.swap hz.symm).differentiableWithinAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    exact BoundaryKernel.pullback_congr_apply (hdη _ hz.symm)
  have hχd' : extDeriv I₂ χ' = 0 := by
    rw [extDeriv_pullback hχ.1 contMDiff_swapPoints, hχ.2, pullback_zero]
  have hswapMN : MDifferentiable ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡 n).prod (𝓡∂ (n + 1)))
      (Prod.swap : P.M × P.N → P.N × P.M) :=
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hzero : ∀ {i : ℕ} {θ : P.PairForm i} (x : P.M) (y : P.N),
      pullback ((𝓡 n).prod (𝓡∂ (n + 1))) I₂ (Prod.map P.incl id) θ (y, x) = 0 →
      pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) I₂ (Prod.map id P.incl)
        (pullback I₂ I₂ Prod.swap θ) (x, y) = 0 := fun {i θ} x y h0 => by
    rw [← pullback_comp hσ ((contMDiff_id.prodMap P.smooth_incl).mdifferentiable (by simp)),
      show (Prod.swap : P.M × P.M → P.M × P.M) ∘ Prod.map id P.incl =
        Prod.map P.incl id ∘ (Prod.swap : P.M × P.N → P.N × P.M) from rfl,
      pullback_comp ((P.smooth_incl.prodMap contMDiff_id).mdifferentiable (by simp)) hswapMN]
    exact BoundaryKernel.pullback_eq_zero_apply h0
  have haPart : ∀ y ∉ P.bPart, y ∈ P.aPart := fun y hy => not_not.1 hy
  have hP := BoundaryKernel.integral_kernel_eq (A := P.bPart) P.isBoundary P.smooth_incl
    P.isClopen_aPart.compl hη' (hχ.1.pullback contMDiff_swapPoints) hχd' hdη'
    (fun x y hy hxy => hzero x y (h.pullback_fst_eq_zero (haPart y hy) x hxy.symm))
    (fun x y hy => hzero x y (pullback_fst_crossForm α β (haPart y hy) x)) (c := 1)
    (fun x hx => by
      have hN : ContMDiff (𝓡 n) I₂ ∞ fun y : P.N => (x, P.incl y) :=
        contMDiff_const.prodMk P.smooth_incl
      have hM : ContMDiff (𝓡∂ (n + 1)) I₂ ∞ fun y : P.M => (x, y) :=
        contMDiff_const.prodMk contMDiff_id
      rw [← pullback_comp hσ (hN.mdifferentiable (by simp)),
        ← pullback_comp hσ (hM.mdifferentiable (by simp))]
      exact h.integral_slice_fst hx hχ.1 hdη)
    ((add_comm q p).trans hpq) hφ hφd hφB hΨ hΨd hψB hψ
  have hT := kernelPeriod_swap_crossForm ((add_comm q p).trans hpq) hφ hΨ α β
  rw [kernelPeriod] at hT
  rw [hT] at hP
  have hl := h.integral_swap_boundary hpq hψs hψ hφ hφB
  rw [hl] at hP
  have hb : integral (𝓡 n) P.boundaryOrientation
      (wedgeForms φ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ)) = (-1 : ℝ) ^ (q * p) *
        boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ) φ := by
    rw [wedgeForms_comm, integral_smul_form _ _ _ (by simp; omega), integral_castForm]
    rfl
  rw [hb, one_mul] at hP
  subst hpq
  set B := boundaryKernelIntegral η ψ φ
  have hone : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs : (-1 : ℝ) ^ ((p + q + q) * p) * (-1 : ℝ) ^ (q * p) = (-1 : ℝ) ^ ((p + q) * p) *
      ((-1 : ℝ) ^ (q * p)) ^ 2 := by ring
  rw [hone, mul_one] at hs
  have hP' : (-1 : ℝ) ^ ((p + q + q) * p) * B = (-1 : ℝ) ^ (q * p) *
      (boundaryWedgeIntegral (pullback (𝓡 (p + q)) (𝓡∂ (p + q + 1)) P.incl Ψ) φ -
        ∑ k : Fin (p + q + 2), ∑ i,
          boundaryWedgeIntegral (pullback (𝓡 (p + q)) (𝓡∂ (p + q + 1)) P.incl (β k i).1.1) φ *
            P.wedgeIntegral Ψ (α k i).1.1) := by
    rw [mul_comm p q] at hP
    linear_combination hP - (-1 : ℝ) ^ ((p + q + q) * p) * B * hone (p + q)
  calc B = ((-1 : ℝ) ^ ((p + q + q) * p)) ^ 2 * B := by rw [hone, one_mul]
    _ = (-1 : ℝ) ^ ((p + q + q) * p) * ((-1 : ℝ) ^ ((p + q + q) * p) * B) := by ring
    _ = _ := by rw [hP', ← mul_assoc, hs]

end BVBFV

/-
The kernel of the effective action on pairs of boundary points.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.Manifold.Integral.InteriorStokes

/-!
# The boundary kernel of a propagator

* `BVBFV.boundaryPart η`: the restriction of a form on pairs of points to `∂₂M × ∂₁M`, extended
  by zero to all pairs of boundary points.
* `BVBFV.IsPropagator.isSmoothForm_boundaryPart`, `BVBFV.IsPropagator.extDeriv_boundaryPart`: it
  is smooth, and its derivative is the same restriction of the kernel of the residual fields.
* `BVBFV.boundaryKernelIntegral_eq_boundaryPart`: the effective action only sees this restriction.
* `BVBFV.IsPropagator.boundaryKernelIntegral_extDeriv`: the derivative identity of the kernel,
  from Stokes' theorem on pairs of boundary points.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

open Classical in
/-- The restriction of a form on pairs of points to `∂₂M × ∂₁M`, extended by zero to all pairs of
boundary points. -/
def boundaryPart {k : ℕ} (χ : P.PairForm k) :
    (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin k]→L[ℝ] ℝ :=
  fun z => if z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart then
    pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl P.incl) χ z
  else 0

/-- On `∂₂M × ∂₁M` it is the pull-back. -/
theorem boundaryPart_of_mem {k : ℕ} (χ : P.PairForm k) {z : P.N × P.N} (h₁ : z.1 ∈ P.bPart)
    (h₂ : z.2 ∈ P.aPart) : boundaryPart χ z =
      pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map P.incl P.incl) χ z :=
  if_pos ⟨h₁, h₂⟩

/-- Elsewhere it is zero. -/
theorem boundaryPart_of_not_mem {k : ℕ} (χ : P.PairForm k) {z : P.N × P.N}
    (h : ¬(z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart)) : boundaryPart χ z = 0 :=
  if_neg h

/-- The pairs of points of `∂₂M × ∂₁M` form an open and closed set. -/
theorem isClopen_boundaryPairs :
    IsClopen {z : P.N × P.N | z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart} :=
  IsClopen.prod P.isClopen_aPart.compl P.isClopen_aPart

/-- Points of `∂₂M` and of `∂₁M` are distinct in the manifold. -/
theorem incl_ne_incl {z : P.N × P.N} (h : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart) :
    (Prod.map P.incl P.incl z).1 ≠ (Prod.map P.incl P.incl z).2 := fun he =>
  h.1 (P.isBoundary.2.1.injective he ▸ h.2)

/-- The integral over pairs of boundary points only sees this restriction. -/
theorem boundaryKernelIntegral_eq_boundaryPart (η : P.PairForm n) {p q : ℕ}
    {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hψ : ∀ y ∈ P.aPart, ψ y = 0) (hφ : ∀ y ∉ P.aPart, φ y = 0) :
    boundaryKernelIntegral η ψ φ =
      integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
        (wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst ψ)
          (wedgeForms (boundaryPart η) (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ))) := by
  unfold boundaryKernelIntegral
  congr 1
  funext z
  by_cases h : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
  · exact wedgeForms_apply_congr rfl
      (wedgeForms_apply_congr (boundaryPart_of_mem η h.1 h.2).symm rfl)
  · by_cases h₁ : z.1 ∈ P.bPart
    · have hz : pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) φ z = 0 :=
        BoundaryKernel.pullback_eq_zero_apply (hφ _ fun h₂ => h ⟨h₁, h₂⟩)
      exact wedgeForms_apply_congr rfl
        ((BoundaryKernel.wedgeForms_eq_zero_right hz).trans
          (BoundaryKernel.wedgeForms_eq_zero_right hz).symm)
    · have hz : pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) ψ z = 0 :=
        BoundaryKernel.pullback_eq_zero_apply (hψ _ (not_not.1 h₁))
      exact (BoundaryKernel.wedgeForms_eq_zero_left hz).trans
        (BoundaryKernel.wedgeForms_eq_zero_left hz).symm

variable {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
  {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η : P.PairForm n}

/-- The boundary part of a propagator is smooth. -/
theorem IsPropagator.isSmoothForm_boundaryPart (h : IsPropagator P repA repB η) :
    IsSmoothForm ((𝓡 n).prod (𝓡 n)) (boundaryPart η) := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun z => ?_
  set e := extChartAt ((𝓡 n).prod (𝓡 n)) z
  have hf : ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      (Prod.map P.incl P.incl) := P.smooth_incl.prodMap P.smooth_incl
  by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
  · refine (contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z' => hf z')
      (h.1.contDiffWithinAt _ (incl_ne_incl hz))).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq z (mem_extChartAt_target z) ?_) (mem_range_self _)
    rw [e.left_inv (mem_extChartAt_source z)]
    filter_upwards [isClopen_boundaryPairs.isOpen.mem_nhds hz] with y hy
    exact boundaryPart_of_mem η hy.1 hy.2
  · refine (isSmoothForm_zero z _ (mem_extChartAt_target z) |>.mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin z)).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq z (mem_extChartAt_target z) ?_) (mem_range_self _)
    rw [e.left_inv (mem_extChartAt_source z)]
    filter_upwards [isClopen_boundaryPairs.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact boundaryPart_of_not_mem η hy

/-- The derivative of the boundary part of a propagator. -/
theorem IsPropagator.extDeriv_boundaryPart (h : IsPropagator P repA repB η)
    {χ : P.PairForm (n + 1)} (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = χ z) :
    extDeriv ((𝓡 n).prod (𝓡 n)) (boundaryPart η) = boundaryPart χ := by
  funext z
  by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
  · rw [extDeriv_congr_of_eqOn isClopen_boundaryPairs.isOpen
      (fun y hy => boundaryPart_of_mem η hy.1 hy.2) hz, boundaryPart_of_mem χ hz.1 hz.2,
      extDeriv_pullback_apply
        (Eventually.of_forall fun z' => (P.smooth_incl.prodMap P.smooth_incl) z')
        ((h.1.contDiffWithinAt _ (incl_ne_incl hz)).differentiableWithinAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    exact BoundaryKernel.pullback_congr_apply (hdη _ (incl_ne_incl hz))
  · rw [extDeriv_congr_of_eqOn isClopen_boundaryPairs.isClosed.isOpen_compl
      (η' := 0) (fun y hy => boundaryPart_of_not_mem η hy) hz, boundaryPart_of_not_mem χ hz]
    exact congrFun ((extDerivLinear ((𝓡 n).prod (𝓡 n)) (P.N × P.N) n).map_zero) z

/-- The term of one pair of closed forms in the derivative identity. -/
theorem integral_wedge_boundaryPart_term {p q : ℕ}
    {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hψ : IsSmoothForm (𝓡 n) ψ)
    (hψA : ∀ y ∈ P.aPart, ψ y = 0)
    {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hφ : IsSmoothForm (𝓡 n) φ)
    (hφA : ∀ y ∉ P.aPart, φ y = 0) (hpq : p + q + 1 = n) {k l : ℕ} (hkl : k + l = n + 1)
    (a : P.closedA k) (b : P.closedB l) :
    integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
      (wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst ψ)
        (wedgeForms (boundaryPart (castForm hkl (externalWedge a.1.1 b.1.1)))
          (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ))) =
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a.1.1) *
        boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl b.1.1) φ := by
  set ja := pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a.1.1
  set jb := pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl b.1.1
  have hjj : MDifferentiable ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl P.incl : P.N × P.N → P.M × P.M) :=
    (P.smooth_incl.prodMap P.smooth_incl).mdifferentiable (by simp)
  have hext : pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl P.incl) (externalWedge a.1.1 b.1.1) = externalWedge ja jb := by
    rw [externalWedge, WedgeAlgebra.pullback_wedgeForms, ← pullback_comp mdifferentiable_fst hjj,
      ← pullback_comp mdifferentiable_snd hjj,
      show (Prod.fst : P.M × P.M → P.M) ∘ Prod.map P.incl P.incl = P.incl ∘ Prod.fst from rfl,
      pullback_comp (P.smooth_incl.mdifferentiable (by simp)) mdifferentiable_fst,
      show (Prod.snd : P.M × P.M → P.M) ∘ Prod.map P.incl P.incl = P.incl ∘ Prod.snd from rfl,
      pullback_comp (P.smooth_incl.mdifferentiable (by simp)) mdifferentiable_snd]
    rfl
  -- off `∂₂M × ∂₁M` one of the outer factors vanishes
  have hoff : wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst ψ)
        (wedgeForms (boundaryPart (castForm hkl (externalWedge a.1.1 b.1.1)))
          (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ)) =
      wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst ψ)
        (wedgeForms (castForm hkl (externalWedge ja jb))
          (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ)) := by
    rw [← hext, ← pullback_castForm]
    funext z
    by_cases h₁ : z.1 ∈ P.bPart
    · by_cases h₂ : z.2 ∈ P.aPart
      · exact wedgeForms_apply_congr rfl
          (wedgeForms_apply_congr (boundaryPart_of_mem _ h₁ h₂) rfl)
      · have hz : pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) φ z = 0 :=
          BoundaryKernel.pullback_eq_zero_apply (hφA _ h₂)
        exact wedgeForms_apply_congr rfl ((BoundaryKernel.wedgeForms_eq_zero_right hz).trans
          (BoundaryKernel.wedgeForms_eq_zero_right hz).symm)
    · have hz : pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) ψ z = 0 :=
        BoundaryKernel.pullback_eq_zero_apply (hψA _ (not_not.1 h₁))
      exact (BoundaryKernel.wedgeForms_eq_zero_left hz).trans
        (BoundaryKernel.wedgeForms_eq_zero_left hz).symm
  rw [hoff, wedgeForms_castForm_left, wedgeForms_castForm_right, integral_castForm, externalWedge,
    wedgeForms_assoc, wedgeForms_castForm_right, integral_castForm,
    ← integral_castForm _ (Nat.add_assoc p k (l + q)).symm, ← wedgeForms_assoc,
    ← WedgeAlgebra.pullback_wedgeForms, ← WedgeAlgebra.pullback_wedgeForms]
  by_cases hk : p + k = n
  · exact WedgeAlgebra.integral_wedgeForms_fst_snd _ _ (by simpa using hk) (by simp; omega)
      ((WedgeAlgebra.isSmoothForm_wedgeForms hψ
        (a.1.2.1.pullback P.smooth_incl)).continuousInCharts _)
      ((WedgeAlgebra.isSmoothForm_wedgeForms
        (b.1.2.1.pullback P.smooth_incl) hφ).continuousInCharts _)
  · rw [show boundaryWedgeIntegral ψ ja = 0 by
      rw [boundaryWedgeIntegral, integral, dif_neg (by simp; omega)], zero_mul]
    have hz : wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst (wedgeForms ψ ja))
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd (wedgeForms jb φ)) = 0 := by
      funext z
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact BoundaryKernel.wedgeForms_eq_zero_right (BoundaryKernel.pullback_eq_zero_apply
          (PolarisedManifold.alternating_eq_zero (by omega) _))
      · exact BoundaryKernel.wedgeForms_eq_zero_left (BoundaryKernel.pullback_eq_zero_apply
          (PolarisedManifold.alternating_eq_zero (by omega) _))
    rw [hz, ← zero_smul ℝ (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z
      [⋀^Fin (p + k + (l + q))]→L[ℝ] ℝ), integral_smul_form _ _ _ (by simp; omega), zero_mul]

/-- The derivative of a product of two smooth forms. -/
theorem extDeriv_wedgeForms_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {p q : ℕ}
    {a : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {b : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (ha : IsSmoothForm I a)
    (hb : IsSmoothForm I b) :
    extDeriv I (wedgeForms a b) = castForm (Nat.add_right_comm p 1 q)
      (wedgeForms (extDeriv I a) b) + (-1 : ℝ) ^ p • wedgeForms a (extDeriv I b) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (WedgeAlgebra.extDeriv_wedgeForms_apply ha hb x v).trans ?_
  show _ = castForm _ (wedgeForms (extDeriv I a) b) x v +
    (-1 : ℝ) ^ p • wedgeForms a (extDeriv I b) x v
  rw [castForm_apply]

/-- The wedge product is additive in the second form. -/
theorem wedgeForms_add_right_fields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {p q : ℕ} (a : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (b b' : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms a (b + b') = wedgeForms a b + wedgeForms a b' :=
  funext fun _ => WedgeAlgebra.wedgeAt_add_right _ _ _

/-- Renaming the degree keeps a form smooth. -/
theorem isSmoothForm_castForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {p q : ℕ} (h : p = q)
    {θ : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ) :
    IsSmoothForm I (castForm h θ) := by
  subst h
  exact hθ

/-- The integral of a sum of smooth forms on pairs of boundary points. -/
theorem integral_add_smooth {m : ℕ}
    {a b : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin m]→L[ℝ] ℝ}
    (ha : IsSmoothForm ((𝓡 n).prod (𝓡 n)) a) (hb : IsSmoothForm ((𝓡 n).prod (𝓡 n)) b)
    (hm : m = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation) (a + b) =
      integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation) a +
        integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation) b :=
  integral_add_of_continuousInCharts _ _ (ha.continuousInCharts _) (hb.continuousInCharts _) hm

/-- The pairing of the kernel with the two fields, as a linear map of the kernel. -/
def boundaryPairing {p q k : ℕ} (Ψ : (z : P.N × P.N) →
      TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin p]→L[ℝ] ℝ)
    (φ₂ : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin q]→L[ℝ] ℝ)
    (hΨ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) Ψ) (hφ₂ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) φ₂)
    (hdim : p + (k + q) = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    smoothForms ((𝓡 n).prod (𝓡 n)) (P.N × P.N) k →ₗ[ℝ] ℝ where
  toFun K := integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
    (wedgeForms Ψ (wedgeForms K.1 φ₂))
  map_add' K K' := by
    refine Eq.trans ?_ (integral_add_of_continuousInCharts ((𝓡 n).prod (𝓡 n))
      (P.boundaryOrientation.prod P.boundaryOrientation)
      ((WedgeAlgebra.isSmoothForm_wedgeForms hΨ
        (WedgeAlgebra.isSmoothForm_wedgeForms K.2 hφ₂)).continuousInCharts _)
      ((WedgeAlgebra.isSmoothForm_wedgeForms hΨ
        (WedgeAlgebra.isSmoothForm_wedgeForms K'.2 hφ₂)).continuousInCharts _) hdim)
    congr 1
    funext z
    exact (congrArg (wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (Ψ z))
      (WedgeAlgebra.wedgeAt_add_left _ _ _)).trans (WedgeAlgebra.wedgeAt_add_right _ _ _)
  map_smul' c K := by
    show integral _ _ (wedgeForms Ψ (wedgeForms (c • K.1) φ₂)) = _
    rw [wedgeForms_smul_left, wedgeForms_smul_right, integral_smul_form _ _ _ hdim]
    rfl

/-- The value of the pairing at a kernel. -/
theorem boundaryPairing_apply {p q k : ℕ}
    {Ψ : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin p]→L[ℝ] ℝ}
    {φ₂ : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin q]→L[ℝ] ℝ}
    (hΨ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) Ψ) (hφ₂ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) φ₂)
    (hdim : p + (k + q) = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (K : smoothForms ((𝓡 n).prod (𝓡 n)) (P.N × P.N) k) :
    boundaryPairing Ψ φ₂ hΨ hφ₂ hdim K =
      integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
        (wedgeForms Ψ (wedgeForms K.1 φ₂)) :=
  rfl

/-- The restriction to `∂₂M × ∂₁M` of a smooth form is smooth. -/
theorem isSmoothForm_boundaryPart_of_smooth {k : ℕ} {χ : P.PairForm k}
    (hχ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ) :
    IsSmoothForm ((𝓡 n).prod (𝓡 n)) (boundaryPart χ) := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun z => ?_
  set e := extChartAt ((𝓡 n).prod (𝓡 n)) z
  by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
  · refine ((hχ.pullback (P.smooth_incl.prodMap P.smooth_incl)) z _
      (mem_extChartAt_target z) |>.mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin z)).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq z (mem_extChartAt_target z) ?_) (mem_range_self _)
    rw [e.left_inv (mem_extChartAt_source z)]
    filter_upwards [isClopen_boundaryPairs.isOpen.mem_nhds hz] with y hy
    exact boundaryPart_of_mem χ hy.1 hy.2
  · refine (isSmoothForm_zero z _ (mem_extChartAt_target z) |>.mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin z)).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq z (mem_extChartAt_target z) ?_) (mem_range_self _)
    rw [e.left_inv (mem_extChartAt_source z)]
    filter_upwards [isClopen_boundaryPairs.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact boundaryPart_of_not_mem χ hy

/-- The pairing of the two fields with the boundary part of the kernel of the residual fields. -/
theorem boundaryPairing_crossForm {p q : ℕ} (hpq : p + q + 1 = n)
    {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hψ : IsSmoothForm (𝓡 n) ψ)
    (hψA : ∀ y ∈ P.aPart, ψ y = 0)
    {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hφ : IsSmoothForm (𝓡 n) φ)
    (hφA : ∀ y ∉ P.aPart, φ y = 0) {r : Fin (n + 2) → ℕ}
    (α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k)
    (β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k))
    (hdim : p + (n + 1 + q) = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hKd : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (boundaryPart (crossForm α β))) :
    boundaryPairing (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst ψ)
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ) (hψ.pullback contMDiff_fst)
        (hφ.pullback contMDiff_snd) hdim ⟨_, hKd⟩ =
      (-1 : ℝ) ^ (n + (n + 1) * p) * ∑ k : Fin (n + 2), ∑ i,
        boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) *
          boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β k i).1.1) φ := by
  let S : Fin (n + 2) → smoothForms ((𝓡 n).prod (𝓡 n)) (P.N × P.N) (n + 1) := fun k =>
    (-1 : ℝ) ^ (n + (n + 1) * (k : ℕ)) • ∑ i, ⟨_, isSmoothForm_boundaryPart_of_smooth
      (castForm_smooth_closed (show (k : ℕ) + (n + 1 - k) = n + 1 by omega)
        (externalWedge_smooth_closed (α k i) (β k i)).1
        (externalWedge_smooth_closed (α k i) (β k i)).2).1⟩
  have hsum : boundaryPart (crossForm α β) = (∑ k, S k).1 := by
    funext z
    by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
    · ext v
      simp [boundaryPart_of_mem _ hz.1 hz.2, S, crossForm, pullback_apply]
    · simp [boundaryPart_of_not_mem _ hz, S]
  rw [show (⟨_, hKd⟩ : smoothForms ((𝓡 n).prod (𝓡 n)) (P.N × P.N) (n + 1)) = ∑ k, S k from
    Subtype.ext hsum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum, smul_eq_mul]
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_congr rfl fun i _ => ?_).trans
    (Finset.mul_sum _ _ _).symm)
  rw [boundaryPairing_apply, integral_wedge_boundaryPart_term hψ hψA hφ hφA hpq
    (show (k : ℕ) + (n + 1 - k) = n + 1 by omega) (α k i) (β k i)]
  by_cases hk : p + (k : ℕ) = n
  · congr 1
    refine neg_one_pow_congr ?_
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
    have : (n + 1) * (k : ℕ) + (n + 1) * p = n * (n + 1) := by
      rw [← Nat.mul_add, add_comm (k : ℕ), hk, mul_comm]
    grind
  · rw [show boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) = 0 by
      rw [boundaryWedgeIntegral, integral, dif_neg (by simp; omega)]]
    simp

/-- **The derivative identity of the boundary kernel.** -/
theorem IsPropagator.boundaryKernelIntegral_extDeriv (h : IsPropagator P repA repB η)
    {r : Fin (n + 2) → ℕ} {α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k}
    {β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k)}
    (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = crossForm α β z)
    {p q : ℕ} (hpq : p + q + 1 = n)
    {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hψ : IsSmoothForm (𝓡 n) ψ)
    (hψA : ∀ y ∈ P.aPart, ψ y = 0)
    {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hφ : IsSmoothForm (𝓡 n) φ)
    (hφA : ∀ y ∉ P.aPart, φ y = 0) :
    boundaryKernelIntegral η (extDeriv (𝓡 n) ψ) φ +
        (-1 : ℝ) ^ (p + n) * boundaryKernelIntegral η ψ (extDeriv (𝓡 n) φ) =
      (-1 : ℝ) ^ (n + 1 + n * p) * ∑ k : Fin (n + 2), ∑ i,
        boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) *
          boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β k i).1.1) φ := by
  have hψd : ∀ y ∈ P.aPart, extDeriv (𝓡 n) ψ y = 0 := fun y hy =>
    (extDeriv_congr_of_eqOn (η' := 0) P.isClopen_aPart.isOpen hψA hy).trans
      (congrFun ((extDerivLinear (𝓡 n) P.N p).map_zero) y)
  have hφd : ∀ y ∉ P.aPart, extDeriv (𝓡 n) φ y = 0 := fun y hy =>
    (extDeriv_congr_of_eqOn (η' := 0) P.isClopen_aPart.isClosed.isOpen_compl hφA hy).trans
      (congrFun ((extDerivLinear (𝓡 n) P.N q).map_zero) y)
  rw [boundaryKernelIntegral_eq_boundaryPart η hψd hφA,
    boundaryKernelIntegral_eq_boundaryPart η hψA hφd]
  set K := boundaryPart η
  set Ψ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) ψ
  set φ₂ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) φ
  have hΨ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) Ψ := hψ.pullback contMDiff_fst
  have hφ₂ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) φ₂ := hφ.pullback contMDiff_snd
  have hK := h.isSmoothForm_boundaryPart
  have hdim : p + (n + q) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
    simp; omega
  have h0 := Manifold.integral_extDeriv_eq_zero
    (P.boundaryOrientation.prod P.boundaryOrientation) hdim
    (WedgeAlgebra.isSmoothForm_wedgeForms hΨ (WedgeAlgebra.isSmoothForm_wedgeForms hK hφ₂))
  have hKd : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (boundaryPart (crossForm α β)) :=
    isSmoothForm_boundaryPart_of_smooth (crossForm_smooth_closed α β).1
  set B := boundaryPairing (k := n + 1) Ψ φ₂ hΨ hφ₂ (by omega) ⟨_, hKd⟩ with hB
  have hA : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (wedgeForms (extDeriv _ Ψ) (wedgeForms K φ₂)) :=
    WedgeAlgebra.isSmoothForm_wedgeForms hΨ.extDeriv (WedgeAlgebra.isSmoothForm_wedgeForms hK hφ₂)
  have hC : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (wedgeForms Ψ (extDeriv _ (wedgeForms K φ₂))) :=
    WedgeAlgebra.isSmoothForm_wedgeForms hΨ (WedgeAlgebra.isSmoothForm_wedgeForms hK hφ₂).extDeriv
  rw [extDeriv_wedgeForms_eq hΨ (WedgeAlgebra.isSmoothForm_wedgeForms hK hφ₂),
    integral_add_smooth ((isSmoothForm_castForm _ hA)) (hC.const_smul _) hdim,
    integral_castForm, integral_smul_form _ _ _ hdim] at h0
  have hin : integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
      (wedgeForms Ψ (extDeriv ((𝓡 n).prod (𝓡 n)) (wedgeForms K φ₂))) =
      B + (-1 : ℝ) ^ n * integral ((𝓡 n).prod (𝓡 n))
        (P.boundaryOrientation.prod P.boundaryOrientation)
        (wedgeForms Ψ (wedgeForms K (extDeriv ((𝓡 n).prod (𝓡 n)) φ₂))) := by
    have h1 : IsSmoothForm ((𝓡 n).prod (𝓡 n))
        (wedgeForms Ψ (wedgeForms (extDeriv _ K) φ₂)) :=
      WedgeAlgebra.isSmoothForm_wedgeForms hΨ
        (WedgeAlgebra.isSmoothForm_wedgeForms hK.extDeriv hφ₂)
    have h2 : IsSmoothForm ((𝓡 n).prod (𝓡 n))
        (wedgeForms Ψ (wedgeForms K (extDeriv _ φ₂))) :=
      WedgeAlgebra.isSmoothForm_wedgeForms hΨ
        (WedgeAlgebra.isSmoothForm_wedgeForms hK hφ₂.extDeriv)
    rw [extDeriv_wedgeForms_eq hK hφ₂, wedgeForms_add_right_fields, wedgeForms_castForm_right,
      wedgeForms_smul_right, integral_add_smooth (isSmoothForm_castForm _ h1) (h2.const_smul _)
        hdim, integral_castForm, integral_smul_form _ _ _ hdim, hB]
    rw [show extDeriv ((𝓡 n).prod (𝓡 n)) K = boundaryPart (crossForm α β) from
      h.extDeriv_boundaryPart hdη]
    rfl
  rw [hin, extDeriv_pullback hψ contMDiff_fst, extDeriv_pullback hφ contMDiff_snd] at h0
  have hBval := hB.trans (boundaryPairing_crossForm hpq hψ hψA hφ hφA α β (by omega) hKd)
  rw [hBval] at h0
  have h2 : ((-1 : ℝ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have e1 : (-1 : ℝ) ^ (p + n) = (-1) ^ p * (-1) ^ n := pow_add _ _ _
  have e2 : (-1 : ℝ) ^ (n + (n + 1) * p) = (-1) ^ n * (-1) ^ p * (-1) ^ (n * p) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have e3 : (-1 : ℝ) ^ (n + 1 + n * p) = -((-1) ^ n * (-1) ^ (n * p)) := by
    rw [pow_add, pow_succ]; ring
  rw [e1, e3]
  rw [e2] at h0
  linear_combination h0 - ((-1 : ℝ) ^ n * (-1) ^ (n * p) * ∑ k : Fin (n + 2), ∑ i,
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) *
        boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β k i).1.1) φ) * h2

end BVBFV

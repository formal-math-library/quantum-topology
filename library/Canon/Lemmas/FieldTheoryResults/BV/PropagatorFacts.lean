/-
Facts for the comparison of two propagators.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.FieldTheoryResults.BV.CrossPrimitive
import Canon.Lemmas.FieldTheoryResults.BV.RegularForms

/-!
# Comparing propagators

The kernel of dual bases does not depend on the bases; forms of equal class differ by derivatives;
the integrals over small spheres of a difference tend to the difference of the limits; smooth forms
with the conditions at the pairs of distinct points have them at all pairs.

## Main results

* `FieldTheoryResults.BV.crossForm_eq_of_dual`: independence of the bases.
* `FieldTheoryResults.BV.exists_primitiveA`, `FieldTheoryResults.BV.exists_primitiveB`: the primitives.
* `FieldTheoryResults.BV.IsRegular.mem_pairForms`: the conditions at all pairs.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

/-- The sum of the values of a bilinear form on dual families is the same for all dual bases. -/
theorem sum_apply_dual_eq {U W κ κ' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W]
    [Module ℝ W] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (T D : U →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u : Basis κ ℝ U) (w : Basis κ ℝ W)
    (h : ∀ i j, D (u j) (w i) = if i = j then 1 else 0) (u' : Basis κ' ℝ U) (w' : Basis κ' ℝ W)
    (h' : ∀ i j, D (u' j) (w' i) = if i = j then 1 else 0) :
    ∑ i, T (u i) (w i) = ∑ j, T (u' j) (w' j) := by
  have hu : ∀ i, T (u i) (w i) = ∑ j, T (u' j) (w i) * D (u i) (w' j) := fun i =>
    PolarisedManifold.apply_eq_sum_of_biorthogonal u' (fun j => D.flip (w' j)) h'
      (T.flip (w i)) (u i)
  have hw : ∀ j, T (u' j) (w' j) = ∑ i, T (u' j) (w i) * D (u i) (w' j) := fun j =>
    PolarisedManifold.apply_eq_sum_of_biorthogonal w (fun i => D (u i))
      (fun i l => (h l i).trans (if_congr eq_comm rfl rfl)) (T (u' j)) (w' j)
  rw [Finset.sum_congr rfl fun i _ => hu i, Finset.sum_congr rfl fun j _ => hw j, Finset.sum_comm]

variable {n : ℕ} {P : PolarisedManifold n}

/-- **The kernel does not depend on the dual bases.** -/
theorem crossForm_eq_of_dual {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
    (hA : ∀ p x, P.classA p (repA p x) = x) (hB : ∀ p x, P.classB p (repB p x) = x)
    {r r' : Fin (n + 2) → ℕ}
    (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
    (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p)))
    (hd : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    (eA' : ∀ p : Fin (n + 2), Basis (Fin (r' p)) ℝ (P.cohomologyA p))
    (eB' : ∀ p : Fin (n + 2), Basis (Fin (r' p)) ℝ (P.cohomologyB (n + 1 - p)))
    (hd' : ∀ p i j, P.wedgeIntegral (repB _ (eB' p i)).1.1 (repA _ (eA' p j)).1.1 =
      if i = j then 1 else 0) :
    crossForm (fun p i => repA _ (eA p i)) (fun p i => repB _ (eB p i)) =
      crossForm (fun p i => repA _ (eA' p i)) fun p i => repB _ (eB' p i) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [crossForm_apply, crossForm_apply]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  simp only [crossValue_eq_externalWedge (show (p : ℕ) + (n + 1 - p) = n + 1 by omega),
    castForm_apply]
  let T : P.cohomologyA p →ₗ[ℝ] P.cohomologyB (n + 1 - p) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun a b => externalWedge (repA _ a).1.1 (repB _ b).1.1 x
      (v ∘ finCongr (show (p : ℕ) + (n + 1 - p) = n + 1 by omega)))
    (fun a a' b => by
      simp only [map_add, Submodule.coe_add, externalWedge_add_left, Pi.add_apply,
        ContinuousAlternatingMap.add_apply])
    (fun c a b => by
      simp only [map_smul, SetLike.val_smul, externalWedge_smul_left, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply])
    (fun a b b' => by
      simp only [map_add, Submodule.coe_add, externalWedge_add_right, Pi.add_apply,
        ContinuousAlternatingMap.add_apply])
    (fun c a b => by
      simp only [map_smul, SetLike.val_smul, externalWedge_smul_right, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply])
  obtain ⟨D, hD⟩ := P.exists_cohomologyPairing (p : ℕ) (n + 1 - p)
  have hdual : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : Basis κ ℝ (P.cohomologyA p))
      (b : Basis κ ℝ (P.cohomologyB (n + 1 - p))),
      (∀ i j, P.wedgeIntegral (repB _ (b i)).1.1 (repA _ (a j)).1.1 = if i = j then 1 else 0) →
      ∀ i j, D.flip (a j) (b i) = if i = j then 1 else 0 := fun a b h i j => by
    rw [LinearMap.flip_apply, ← hA _ (a j), ← hB _ (b i), hD, h i j]
  exact sum_apply_dual_eq T D.flip (eA p) (eB p) (hdual _ _ (hd p)) (eA' p) (eB' p)
    (hdual _ _ (hd' p))

/-- A closed form of class zero and positive degree is the derivative of a form with the
condition. -/
theorem exists_primitiveA {q : ℕ} (α : P.closedA (q + 1)) (h : P.classA (q + 1) α = 0) :
    ∃ a : formsA P q, Manifold.extDeriv (𝓡∂ (n + 1)) a.1 = α.1.1 := by
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _ (x := α)).1 h
  exact ⟨a, ha⟩

/-- The same for the second part, with the degree renamed. -/
theorem exists_primitiveB {q q' : ℕ} (hq : q' + 1 = q) (β : P.closedB q)
    (h : P.classB q β = 0) :
    ∃ b : formsB P q', castForm hq (Manifold.extDeriv (𝓡∂ (n + 1)) b.1) = β.1.1 := by
  subst hq
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _ (x := β)).1 h
  exact ⟨b, hb⟩

/-- In degree zero a closed form of class zero is zero. -/
theorem closedA_eq_zero (α : P.closedA 0) (h : P.classA 0 α = 0) : α = 0 :=
  Subtype.ext (Subtype.ext ((Submodule.mem_bot ℝ).1 ((Submodule.Quotient.mk_eq_zero _ (x := α)).1 h)))

/-- The same for the second part. -/
theorem closedB_eq_zero {q : ℕ} (hq : q = 0) (β : P.closedB q) (h : P.classB q β = 0) : β = 0 := by
  subst hq
  exact Subtype.ext (Subtype.ext
    ((Submodule.mem_bot ℝ).1 ((Submodule.Quotient.mk_eq_zero _ (x := β)).1 h)))

/-- The integrals over small spheres of a difference. -/
theorem tendsto_integral_spherePair_diff {η η' : P.PairForm n} {u u' : ℝ}
    (hη : IsSmoothOnTwoPoints P η) (hη' : IsSmoothOnTwoPoints P η') {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y)
    (h : Tendsto (fun s => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y s) η))
      (𝓝[>] 0) (𝓝 u))
    (h' : Tendsto (fun s => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y s) η'))
      (𝓝[>] 0) (𝓝 u')) :
    Tendsto (fun s => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y s) (η' - η)))
      (𝓝[>] 0) (𝓝 (u' - u)) := by
  refine (h'.sub h).congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy] with s hs
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set g := spherePair P y s
  have hS : ∀ {θ : P.PairForm n}, IsSmoothOnTwoPoints P θ →
      IsSmoothForm (𝓡 n) (Manifold.pullback (𝓡 n) II g θ) := fun hθ =>
    Manifold.isSmoothForm_of_forall_contDiffWithinAt fun v =>
      Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun v' => hs.1 v')
        (hθ.contDiffWithinAt _ (hs.2 v))
  have hadd := Manifold.integral_add_of_continuousInCharts (I := 𝓡 n)
    (Manifold.sphereOrientation n) ((hS hη').sub (hS hη)).continuousInCharts
    (hS hη).continuousInCharts finrank_euclideanSpace_fin.symm
  rw [Manifold.pullback_sub, ((congrArg (Manifold.integral (𝓡 n) (Manifold.sphereOrientation n))
    (funext fun v => (sub_add_cancel (Manifold.pullback (𝓡 n) II g η' v)
      (Manifold.pullback (𝓡 n) II g η v)).symm)).trans hadd :
    Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) (Manifold.pullback (𝓡 n) II g η') = _)]
  ring

/-- **A smooth form with the conditions has them at all pairs.** -/
theorem IsRegular.mem_pairForms {q : ℕ} {σ : P.PairForm q} (h : IsRegular P univ σ) :
    σ ∈ pairForms P q := by
  have hs := h.smooth.isSmoothForm
  have hd : ∀ z, MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) P.incl z := fun z =>
    P.smooth_incl.mdifferentiableAt (by simp)
  have hb : ∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint (P.incl z) := isBoundaryPoint_incl P
  refine fun p _ => ⟨hs.contDiffWithinAt p, fun hp v hv => ?_, fun hp v hv => ?_⟩
  · obtain ⟨z, hz, hzp⟩ := hp
    obtain ⟨x, y⟩ := p
    obtain rfl : P.incl z = x := hzp
    have h0 : Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map P.incl id) σ (z, y) = 0 := by
      refine eq_zero_of_mem_closure
        ((hs.pullback (P.smooth_incl.prodMap contMDiff_id)).contDiffWithinAt (z, y)) ?_
      rcases ne_or_eq (P.incl z) y with hne | rfl
      · exact subset_closure (h.vanishes.1 z hz y hne (mem_univ _))
      refine closure_mono ?_ (mem_closure_image (Continuous.prodMk_right z).continuousAt
        (mem_closure_ne (P.incl z)))
      rintro _ ⟨y, hy, rfl⟩
      exact h.vanishes.1 z hz y (Ne.symm hy) (mem_univ _)
    choose w hw using fun i => exists_mfderiv_eq_of_apply_zero (hd z) (hb z)
      (P.isBoundary.2.2.2.1 z) (hv i)
    have h1 := DFunLike.congr_fun h0 (show Fin q → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) (z, y)
      from fun i => ((w i, (v i).2) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))))
    rw [Manifold.pullback_apply] at h1
    refine Eq.trans (congrArg (σ (P.incl z, y)) (funext fun i => ?_)) h1
    rw [mfderiv_prodMap (hd z) mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (hw i).symm rfl
  · obtain ⟨z, hz, hzp⟩ := hp
    obtain ⟨x, y⟩ := p
    obtain rfl : P.incl z = y := hzp
    have h0 : Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map id P.incl) σ (x, z) = 0 := by
      refine eq_zero_of_mem_closure
        ((hs.pullback (contMDiff_id.prodMap P.smooth_incl)).contDiffWithinAt (x, z)) ?_
      rcases ne_or_eq x (P.incl z) with hne | rfl
      · exact subset_closure (h.vanishes.2 z hz x hne (mem_univ _))
      refine closure_mono ?_ (mem_closure_image (f := fun x : P.M => ((x, z) : P.M × P.N)) (x := P.incl z)
        (continuous_id.prodMk continuous_const).continuousAt
        (mem_closure_ne (P.incl z)))
      rintro _ ⟨x, hx, rfl⟩
      exact h.vanishes.2 z hz x hx (mem_univ _)
    choose w hw using fun i => exists_mfderiv_eq_of_apply_zero (hd z) (hb z)
      (P.isBoundary.2.2.2.1 z) (hv i)
    have h1 := DFunLike.congr_fun h0 (show Fin q → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡 n)) (x, z)
      from fun i => (((v i).1, w i) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)))
    rw [Manifold.pullback_apply] at h1
    refine Eq.trans (congrArg (σ (x, P.incl z)) (funext fun i => ?_)) h1
    rw [mfderiv_prodMap mdifferentiableAt_id (hd z), mfderiv_id]
    exact Prod.ext rfl (hw i).symm

/-- The conditions at all pairs give those on the parts. -/
theorem isRegular_of_mem_pairForms {q : ℕ} {σ : P.PairForm q} (h : σ ∈ pairForms P q) :
    IsRegular P univ σ :=
  ⟨fun p _ => (h p (mem_univ p)).1, vanishesOnParts_iff.2
    ⟨fun z hz _ _ _ v hv => (h _ (mem_univ _)).2.1 ⟨z, hz, rfl⟩ v hv,
      fun z hz _ _ _ v hv => (h _ (mem_univ _)).2.2 ⟨z, hz, rfl⟩ v hv⟩⟩

/-- A propagator is smooth on the blown-up pairs with the conditions. -/
theorem isAdmissible_of_isPropagator {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η : P.PairForm n}
    (h : IsPropagator P repA repB η) : IsAdmissible P univ η :=
  ⟨isSmoothOnTwoPointsIn_univ_iff.2 h.1,
    fun _ hz y hne _ => h.pullback_fst_eq_zero hz y hne,
    fun _ hz x hne _ => h.pullback_snd_eq_zero x hz hne⟩

end FieldTheoryResults.BV

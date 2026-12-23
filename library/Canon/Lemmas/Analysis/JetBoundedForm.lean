/-
Linear forms bounded by finitely many derivatives take smooth families to smooth functions.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Linear forms on smooth maps bounded by a jet

A linear form on the smooth maps `X → V` that is bounded by the derivatives up to order `N` on a
compact set takes a smooth family with a finite dimensional parameter to a smooth function, whose
derivative is the form applied to the derivative of the family.

## Main results

* `fderiv_iteratedFDeriv_apply`: a directional derivative commutes with iterated derivatives.
* `JetBoundedForm.contDiff_apply_family`: smooth families.
* `JetBoundedForm.hasFDerivAt_apply_family`: the derivative.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A directional derivative commutes with the iterated derivatives. -/
theorem fderiv_iteratedFDeriv_apply {f : Z → F} (hf : ContDiff ℝ ∞ f) (h : Z) (i : ℕ) (z : Z) :
    fderiv ℝ (iteratedFDeriv ℝ i f) z h = iteratedFDeriv ℝ i (fun y => fderiv ℝ f y h) z := by
  induction i generalizing z with
  | zero =>
    ext m
    rw [iteratedFDeriv_zero_eq_comp,
      (continuousMultilinearCurryFin0 ℝ Z F).symm.comp_fderiv]
    simp [iteratedFDeriv_zero_apply]
  | succ i ih =>
    have hG : ContDiff ℝ ∞ (iteratedFDeriv ℝ i f) :=
      hf.iteratedFDeriv_right (by exact_mod_cast le_top)
    have hsym : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ i f) z :=
      hG.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)
    have hd : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) z :=
      ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
    ext m
    have e1 : fderiv ℝ (iteratedFDeriv ℝ (i + 1) f) z h m =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) z h (m 0) (Fin.tail m) := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      erw [(((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => Z)
        F).symm.toContinuousLinearEquiv : (Z →L[ℝ] Z [×i]→L[ℝ] F) →L[ℝ]
          Z [×(i + 1)]→L[ℝ] F).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
      rfl
    rw [e1, hsym.eq, iteratedFDeriv_succ_apply_left]
    rw [show iteratedFDeriv ℝ i (fun y => fderiv ℝ f y h) =
      fun y => fderiv ℝ (iteratedFDeriv ℝ i f) y h from funext fun y => (ih y).symm,
      fderiv_clm_apply hd (differentiableAt_const h)]
    simp

namespace JetBoundedForm

variable {P X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : (X → V) → ℝ} {L : Set X} {N : ℕ} {K : ℝ}

omit [FiniteDimensional ℝ P] in
/-- The derivatives of a slice are restrictions of those of the family. -/
theorem norm_iteratedFDeriv_slice_le {g : P × X → V} (hg : ContDiff ℝ ∞ g) (t : P) (x : X)
    (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => g (t, y)) x‖ ≤ ‖iteratedFDeriv ℝ i g (t, x)‖ := by
  have e : (fun y => g (t, y)) = (fun z => g ((t, 0) + z)) ∘ ContinuousLinearMap.inr ℝ P X := by
    funext y; simp
  have hg' : ContDiff ℝ ∞ fun z : P × X => g ((t, 0) + z) :=
    hg.comp (contDiff_const.add contDiff_id)
  rw [e, (ContinuousLinearMap.inr ℝ P X).iteratedFDeriv_comp_right (n := ∞) hg' x
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]))).trans ?_
  simp

/-- **The derivative of a bounded form on a smooth family** is the form on the derivative. -/
theorem hasFDerivAt_apply_family (hL : IsCompact L) (hK : 0 ≤ K)
    (hadd : ∀ g g', ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' → H (g + g') = H g + H g')
    (hsmul : ∀ (c : ℝ) g, ContDiff ℝ ∞ g → H (c • g) = c * H g)
    (hbd : ∀ g, ContDiff ℝ ∞ g → ∀ c, 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g x‖ ≤ c) → |H g| ≤ K * c)
    {S : P × X → V} (hS : ContDiff ℝ ∞ S) (t : P) :
    ∃ φ : P →L[ℝ] ℝ, (∀ h, φ h = H fun x => fderiv ℝ S (t, x) (h, 0)) ∧
      HasFDerivAt (fun s => H fun x => S (s, x)) φ t := by
  have hD : ∀ h : P, ContDiff ℝ ∞ fun x => fderiv ℝ S (t, x) (h, 0) := fun h =>
    ((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  let ψ : P →ₗ[ℝ] ℝ :=
    { toFun := fun h => H fun x => fderiv ℝ S (t, x) (h, 0)
      map_add' := fun h h' => by
        rw [← hadd _ _ (hD h) (hD h')]
        congr 1
        funext x
        rw [Pi.add_apply, ← map_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun c h => by
        rw [RingHom.id_apply, smul_eq_mul, ← hsmul _ _ (hD h)]
        congr 1
        funext x
        rw [Pi.smul_apply, ← map_smul, Prod.smul_mk, smul_zero] }
  refine ⟨ψ.toContinuousLinearMap, fun h => rfl, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  -- the differentials of the derivatives of the family are uniformly continuous near `{t} × L`
  have hC : IsCompact ({t} ×ˢ L) := isCompact_singleton.prod hL
  have hG : ∀ i : ℕ, ContDiff ℝ ∞ (iteratedFDeriv ℝ i S) := fun i =>
    hS.iteratedFDeriv_right (by exact_mod_cast le_top)
  obtain ⟨δ, hδ, hu⟩ : ∃ δ > 0, ∀ i ≤ N, ∀ x ∈ L, ∀ z, dist (t, x) z < δ →
      dist (fderiv ℝ (iteratedFDeriv ℝ i S) (t, x)) (fderiv ℝ (iteratedFDeriv ℝ i S) z) <
        ε / (K + 1) := by
    have h1 : ∀ i : ℕ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ L, ∀ z, dist (t, x) z < δ →
        dist (fderiv ℝ (iteratedFDeriv ℝ i S) (t, x)) (fderiv ℝ (iteratedFDeriv ℝ i S) z) <
          ε / (K + 1) := fun i => by
      obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
        (hC.uniformContinuousAt_of_continuousAt _
          (fun a _ => ((hG i).continuous_fderiv (by simp)).continuousAt)
          (Metric.dist_mem_uniformity (div_pos hε (by linarith : (0 : ℝ) < K + 1))))
      filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' x hx z hz
      exact h (hz.trans hδ'.2) ⟨rfl, hx⟩
    obtain ⟨δ, hδ, hpos⟩ :=
      (((Finset.eventually_all (Finset.range (N + 1))).2 fun i _ => h1 i).and
        self_mem_nhdsWithin).exists
    exact ⟨δ, hpos, fun i hi => hδ i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩
  filter_upwards [Metric.ball_mem_nhds (0 : P) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hsl : ∀ s, ContDiff ℝ ∞ fun x => S (s, x) := fun s =>
    hS.comp (contDiff_const.prodMk contDiff_id)
  -- the remainder as the form on one map
  let R : P × X → V := fun q => S (q + (h, 0)) - S q - fderiv ℝ S q (h, 0)
  have hR : ContDiff ℝ ∞ R :=
    ((hS.comp (contDiff_id.add contDiff_const)).sub hS).sub
      ((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have e : (fun x => S (t + h, x)) =
      (fun x => R (t, x)) + ((fun x => S (t, x)) + fun x => fderiv ℝ S (t, x) (h, 0)) := by
    funext x; simp [R]
  have hb : |H fun x => R (t, x)| ≤ K * (ε / (K + 1) * ‖h‖) := by
    refine hbd _ (hR.comp (contDiff_const.prodMk contDiff_id)) _ (by positivity)
      fun i hi x hx => (norm_iteratedFDeriv_slice_le hR t x i).trans ?_
    have hi' : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have hd1 : ContDiff ℝ ∞ fun q : P × X => fderiv ℝ S q (h, 0) :=
      (hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hs1 : ContDiff ℝ ∞ fun q : P × X => S (q + (h, 0)) :=
      hS.comp (contDiff_id.add contDiff_const)
    have eR : iteratedFDeriv ℝ i R (t, x) = iteratedFDeriv ℝ i S ((t, x) + (h, 0)) -
        iteratedFDeriv ℝ i S (t, x) -
          fderiv ℝ (iteratedFDeriv ℝ i S) (t, x) (h, 0) := by
      rw [fderiv_iteratedFDeriv_apply hS]
      show iteratedFDeriv ℝ i (fun q => (S (q + (h, 0)) - S q) - fderiv ℝ S q (h, 0)) (t, x) = _
      rw [fun_iteratedFDeriv_sub_apply ((hs1.sub hS).contDiffAt.of_le hi')
          (hd1.contDiffAt.of_le hi'),
        fun_iteratedFDeriv_sub_apply (hs1.contDiffAt.of_le hi') (hS.contDiffAt.of_le hi'),
        iteratedFDeriv_comp_add_right]
    rw [eR]
    have hn : ‖((h, 0) : P × X)‖ = ‖h‖ := by simp [Prod.norm_def]
    have hmv := (convex_ball ((t, x) : P × X) δ).norm_image_sub_le_of_norm_fderiv_le'
      (f := iteratedFDeriv ℝ i S) (φ := fderiv ℝ (iteratedFDeriv ℝ i S) (t, x))
      (C := ε / (K + 1)) (fun z _ => (hG i).differentiable (by simp) z)
      (fun z hz => by
        rw [← dist_eq_norm, dist_comm]
        exact (hu i hi x hx z (by rwa [Metric.mem_ball, dist_comm] at hz)).le)
      (Metric.mem_ball_self hδ) (y := (t, x) + (h, 0))
      (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; exact hh)
    rwa [add_sub_cancel_left, hn] at hmv
  show ‖H (fun x => S (t + h, x)) - H (fun x => S (t, x)) - ψ h‖ ≤ ε * ‖h‖
  have hRt : ContDiff ℝ ∞ fun x => R (t, x) := hR.comp (contDiff_const.prodMk contDiff_id)
  have hSD : ContDiff ℝ ∞ ((fun x => S (t, x)) + fun x => fderiv ℝ S (t, x) (h, 0)) :=
    (hsl t).add (hD h)
  rw [e, hadd _ _ hRt hSD, hadd _ _ (hsl t) (hD h), Real.norm_eq_abs]
  calc |H (fun x => R (t, x)) + (H (fun x => S (t, x)) + ψ h) - H (fun x => S (t, x)) - ψ h|
      = |H fun x => R (t, x)| := by ring_nf
    _ ≤ K * (ε / (K + 1) * ‖h‖) := hb
    _ ≤ ε * ‖h‖ := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith [mul_nonneg hK hε.le]

/-- **A bounded form on a smooth family is smooth in the parameter.** -/
theorem contDiff_apply_family (hL : IsCompact L) (hK : 0 ≤ K)
    (hadd : ∀ g g', ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' → H (g + g') = H g + H g')
    (hsmul : ∀ (c : ℝ) g, ContDiff ℝ ∞ g → H (c • g) = c * H g)
    (hbd : ∀ g, ContDiff ℝ ∞ g → ∀ c, 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g x‖ ≤ c) → |H g| ≤ K * c)
    {S : P × X → V} (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ fun s => H fun x => S (s, x) := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing S with
  | zero =>
    exact contDiff_zero.2 (Differentiable.continuous fun t =>
      (hasFDerivAt_apply_family hL hK hadd hsmul hbd hS t).choose_spec.2.differentiableAt)
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun t => (hasFDerivAt_apply_family hL hK hadd hsmul hbd hS
      t).choose_spec.2.differentiableAt, fun hω => absurd hω (by simp), fun v => ?_⟩
    have e : (fun t => fderiv ℝ (fun s => H fun x => S (s, x)) t v) =
        fun t => H fun x => fderiv ℝ S (t, x) (v, 0) := funext fun t => by
      obtain ⟨φ, hφ, hd⟩ := hasFDerivAt_apply_family hL hK hadd hsmul hbd hS t
      rw [hd.fderiv, hφ]
    rw [e]
    exact ih ((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

end JetBoundedForm

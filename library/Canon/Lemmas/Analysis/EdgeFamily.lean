/-
Smooth families as smooth maps to the continuous functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.CompactFamily
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Families that are smooth up to an edge

A function of a parameter and a point, which is jointly smooth on a set, also at its edges, gives a
smooth map from the parameters to the continuous functions on a compact space.

## Main results

* `ContDiffOn.of_continuousMap_apply`
-/

open Filter Metric Set Topology
open FurtherTheory.Faithful (flipOperator flipOperator_apply)
open scoped ContDiff

noncomputable section

universe u v

section

variable {P F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Z K : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace K]
  [CompactSpace K] {O : Set P} {S : Set Z} {φ : K → Z}

/-- A family that is smooth on a set, also at its edges, is a smooth map to the continuous
functions: finite order. -/
theorem ContDiffOn.of_continuousMap_apply_nat (hO : IsOpen O) (hS : UniqueDiffOn ℝ S)
    (hφ : Continuous φ) (hφS : ∀ k, φ k ∈ S) (n : ℕ) {f : P × Z → F}
    (hf : ContDiffOn ℝ n f (O ×ˢ S)) {g : P → C(K, F)}
    (hg : ∀ e ∈ O, ∀ k, g e k = f (e, φ k)) : ContDiffOn ℝ n g O := by
  classical
  induction n generalizing F with
  | zero =>
    refine contDiffOn_zero.2 (continuousOn_iff_continuous_domRestrict.2
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_))
    refine (hf.continuousOn.comp_continuous (f := fun q : O × K => ((q.1 : P), φ q.2))
      (by fun_prop) fun q => ⟨q.1.2, hφS q.2⟩).congr fun q => ?_
    exact (hg q.1 q.1.2 q.2).symm
  | succ n ih =>
    have hU : UniqueDiffOn ℝ (O ×ˢ S) := hO.uniqueDiffOn.prod hS
    let f' : P × Z → P →L[ℝ] F := fun q =>
      (fderivWithin ℝ f (O ×ˢ S) q).comp (ContinuousLinearMap.inl ℝ P Z)
    have hf' : ContDiffOn ℝ n f' (O ×ˢ S) :=
      (hf.fderivWithin hU (by simp)).clm_comp contDiffOn_const
    let G : P → C(K, P →L[ℝ] F) := fun e => if h : e ∈ O then
      ⟨fun k => f' (e, φ k), hf'.continuousOn.comp_continuous (by fun_prop) fun k => ⟨h, hφS k⟩⟩
      else 0
    have hG : ∀ e ∈ O, ∀ k, G e k = f' (e, φ k) := fun e he k => by simp [G, he]
    have hGc := ih hf' hG
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hO.uniqueDiffOn).2
      ⟨by simp, fun e => flipOperator (G e),
        (flipOperator (𝕜 := ℝ) (K := K) (A := P) (F := F)).contDiff.comp_contDiffOn hGc,
          fun e he => HasFDerivAt.hasFDerivWithinAt ?_⟩
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 (inter_mem (hO.mem_nhds he)
      ((hGc.continuousOn.continuousAt (hO.mem_nhds he)).preimage_mem_nhds (ball_mem_nhds _ hc)))
    filter_upwards [ball_mem_nhds e hδ] with x hx
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_
    have h1 : ∀ y ∈ ball e δ, HasFDerivWithinAt (fun y => f (y, φ k)) (f' (y, φ k)) (ball e δ) y :=
      fun y hy => by
        have h2 := (hf.differentiableOn (by simp) (y, φ k) ⟨(hδO hy).1, hφS k⟩).hasFDerivWithinAt
        have h3 : MapsTo (fun y => (y, φ k)) (ball e δ) (O ×ˢ S) := fun z hz =>
          ⟨(hδO hz).1, hφS k⟩
        exact h2.comp y (hasFDerivAt_prodMk_left y (φ k)).hasFDerivWithinAt h3
    have h3 := (convex_ball e δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := G e k)
      (C := c) h1 (fun y hy => ?_) (mem_ball_self hδ) hx
    · simpa [hg x (hδO hx).1, hg e he] using h3
    · rw [← hG y (hδO hy).1, ← ContinuousMap.sub_apply]
      exact (ContinuousMap.norm_coe_le_norm _ k).trans (mem_ball_iff_norm.1 (hδO hy).2).le

end

/-- **A family that is smooth on a set**, also at its edges, is a smooth map to the continuous
functions. -/
theorem ContDiffOn.of_continuousMap_apply {P : Type u} {F : Type v} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] {Z K : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [TopologicalSpace K] [CompactSpace K] {O : Set P} {S : Set Z} {φ : K → Z}
    (hO : IsOpen O) (hS : UniqueDiffOn ℝ S) (hφ : Continuous φ) (hφS : ∀ k, φ k ∈ S)
    {f : P × Z → F} (hf : ContDiffOn ℝ ∞ f (O ×ˢ S)) {g : P → C(K, F)}
    (hg : ∀ e ∈ O, ∀ k, g e k = f (e, φ k)) : ContDiffOn ℝ ∞ g O := by
  let a : ULift.{v} P ≃L[ℝ] P := ContinuousLinearEquiv.ulift
  let b : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have h1 : ContDiffOn ℝ ∞ (fun q : ULift.{v} P × Z => b.symm (f (a q.1, q.2)))
      ((a ⁻¹' O) ×ˢ S) := b.symm.contDiff.comp_contDiffOn (hf.comp (by fun_prop) fun q hq => hq)
  have h2 : ContDiffOn ℝ ∞
      (fun e => (b.symm : F →L[ℝ] ULift.{u} F).compLeftContinuous ℝ K (g (a e))) (a ⁻¹' O) :=
    contDiffOn_infty.2 fun n => .of_continuousMap_apply_nat (hO.preimage a.continuous) hS hφ hφS n
      (h1.of_le (by exact_mod_cast le_top)) fun e he k => congrArg b.symm (hg (a e) he k)
  have h3 := ((b : ULift.{u} F →L[ℝ] F).compLeftContinuous ℝ K).contDiff.comp_contDiffOn
    (h2.comp a.symm.contDiff.contDiffOn (s := O) fun e he => by simpa using he)
  refine h3.congr fun e he => ContinuousMap.ext fun k => ?_
  simp

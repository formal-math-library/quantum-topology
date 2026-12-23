/-
Positive charts of a column inside a given open set of a bordism.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Charts of the column near a point

Near an inner point of an oriented bordism, inside any neighbourhood of it, there is a positive
chart defined on a neighbourhood of the column of the cube.

## Main results

* `DefectTQFT.exists_column_chart`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Manifold DGGPR.Spanning Module

noncomputable section

namespace DefectTQFT

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- A scaled linear parametrisation of a neighbourhood of an inner point, followed by a chart,
with an arbitrary sign. -/
private theorem exists_signed_chart (o : Manifold.Orientation (𝓡∂ (2 + 1)) X) {x : X}
    (hx : (𝓡∂ (2 + 1)).IsInteriorPoint x) {V : Set X} (hV : IsOpen V) (hxV : x ∈ V)
    (L : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) :
    ∃ (a : ℝ) (U : Set (ℝ × ℝ × ℝ)), 0 < a ∧ IsOpen U ∧ column ⊆ U ∧
      (let χ := fun p => (extChartAt (𝓡∂ (2 + 1)) x).symm
        (extChartAt (𝓡∂ (2 + 1)) x x + a • L p)
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U ∧ InjOn χ U ∧ MapsTo χ U V ∧
      ((∀ p ∈ U, spaceManifoldOrientation.PreservesAt o χ p) ∨
        ∀ p ∈ U, spaceManifoldOrientation.PreservesAt (-o) χ p)) := by
  set e := extChartAt (𝓡∂ (2 + 1)) x with he
  set c := e x with hc
  have hO : IsOpen (interior e.target ∩ e.symm ⁻¹' V) :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO c
    ⟨(𝓡∂ (2 + 1)).isInteriorPoint_iff.1 hx,
      show e.symm c ∈ V by rw [e.left_inv (mem_extChartAt_source x)]; exact hxV⟩
  obtain ⟨B, hB⟩ := (isCompact_column.image L.continuous).isBounded.subset_ball 0
  set a : ℝ := r / (|B| + 1) with ha
  have ha0 : 0 < a := by positivity
  set U : Set (ℝ × ℝ × ℝ) := L ⁻¹' Metric.ball 0 (r / a) with hU
  set A : (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin (2 + 1)) := fun p => c + a • L p with hA
  have hAU : ∀ p ∈ U, A p ∈ interior e.target ∩ e.symm ⁻¹' V := fun p hp => hball (by
    rw [hU, mem_preimage, mem_ball_zero_iff] at hp
    rw [mem_ball_iff_norm, hA]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
    exact (lt_div_iff₀' ha0).1 hp)
  have hAd : ContDiff ℝ ∞ A := contDiff_const.add (L.contDiff.const_smul a)
  have hcol : column ⊆ U := fun p hp => by
    have h1 := hB (mem_image_of_mem L hp)
    rw [hU, mem_preimage, mem_ball_zero_iff] at *
    refine h1.trans_le ?_
    rw [ha, div_div_eq_mul_div, mul_div_assoc, mul_comm, ← div_mul_comm, div_self hr.ne', one_mul]
    linarith [le_abs_self B]
  have hUo : IsOpen U := Metric.isOpen_ball.preimage L.continuous
  have hUc : _root_.IsPreconnected U :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin (2 + 1))) (r / a)).linear_preimage
      L.toLinearEquiv.toLinearMap).isPreconnected
  set χ : (ℝ × ℝ × ℝ) → X := fun p => e.symm (A p) with hχ
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U :=
    (contMDiffOn_extChartAt_symm x).comp hAd.contMDiff.contMDiffOn
      fun p hp => show A p ∈ e.target from interior_subset (hAU p hp).1
  have hleft : ∀ p ∈ U, e (χ p) = A p := fun p hp => e.right_inv (interior_subset (hAU p hp).1)
  have hinj : InjOn χ U := fun p hp q hq h => by
    have h2 := congrArg e h
    rw [hleft p hp, hleft q hq, hA] at h2
    exact L.injective (smul_right_injective _ ha0.ne' (add_left_cancel h2))
  have hbij : ∀ p ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p) := by
    intro p hp
    have hd := ((hsm.contMDiffAt (hUo.mem_nhds hp))).mdifferentiableAt (by simp)
    have hed : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) e (χ p) :=
      mdifferentiableAt_extChartAt
        (by rw [← extChartAt_source (𝓡∂ (2 + 1))]; exact e.map_target (interior_subset (hAU p hp).1))
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (e ∘ χ) p =
        a • (L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) := by
      have heq : e ∘ χ =ᶠ[𝓝 p] A := Filter.eventuallyEq_of_mem (hUo.mem_nhds hp) hleft
      rw [heq.mfderiv_eq, mfderiv_eq_fderiv]
      exact ((((L : (ℝ × ℝ × ℝ) →L[ℝ] _).hasFDerivAt (x := p)).const_smul a).const_add c).fderiv
    have hinjd : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p) := by
      refine Function.Injective.of_comp (f := mfderiv (𝓡∂ (2 + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) e (χ p)) ?_
      intro v w h
      have h' := congrArg (fun T => T v) (mfderiv_comp p hed hd) |>.trans
        (h.trans (congrArg (fun T => T w) (mfderiv_comp p hed hd)).symm)
      rw [hcomp] at h'
      exact L.injective (smul_right_injective _ ha0.ne' h')
    have hfr : finrank ℝ (ℝ × ℝ × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) :=
      L.toLinearEquiv.finrank_eq
    exact ⟨hinjd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p :
        (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))).toLinearMap) hfr).1 hinjd⟩
  refine ⟨a, U, ha0, hUo, hcol, hsm, hinj, fun p hp => (hAU p hp).2, ?_⟩
  have hc1 : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 χ p := fun p hp =>
    (hsm.contMDiffAt (hUo.mem_nhds hp)).of_le (by simp)
  have h0 : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ U :=
    hcol ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  rcases Manifold.Orientation.preservesAt_or_neg spaceManifoldOrientation o (hbij _ h0) with h | h
  · exact Or.inl fun p hp => h.of_isPreconnected hUc hc1 hbij h0 hp
  · exact Or.inr fun p hp => h.of_isPreconnected hUc hc1 hbij h0 hp

/-- **A positive chart of the column** near an inner point, inside a given neighbourhood. -/
theorem exists_column_chart (o : Manifold.Orientation (𝓡∂ (2 + 1)) X) {x : X}
    (hx : (𝓡∂ (2 + 1)).IsInteriorPoint x) {V : Set X} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ (χ : ℝ × ℝ × ℝ → X) (U : Set (ℝ × ℝ × ℝ)), IsOpen U ∧ column ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U ∧ InjOn χ U ∧ MapsTo χ U V ∧
      ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        o χ p := by
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨a, U, -, hU, hcol, hsm, hinj, hmaps, hsign⟩ := exists_signed_chart o hx hV hxV L
  rcases hsign with hpos | hneg
  · exact ⟨_, U, hU, hcol, hsm, hinj, hmaps, hpos⟩
  let χ₀ : ℝ × ℝ × ℝ → X := fun p => (extChartAt (𝓡∂ (2 + 1)) x).symm
    (extChartAt (𝓡∂ (2 + 1)) x x + a • L p)
  -- the reversed parametrisation: compose with a reflection keeping the column
  let R : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun p => (1 - p.1, p.2)
  have hRd : ∀ p, HasFDerivAt R spaceReflection p := fun p =>
    (((hasFDerivAt_fst (p := p)).const_sub 1).prodMk hasFDerivAt_snd)
  have hRs : ContDiff ℝ ∞ R := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hRR : ∀ p, R (R p) = p := fun p => Prod.ext (sub_sub_cancel 1 p.1) rfl
  refine ⟨_ ∘ R, R ⁻¹' U, hU.preimage hRs.continuous,
    fun p hp => hcol ⟨⟨⟨sub_nonneg.2 hp.1.1.2, sub_le_self 1 hp.1.1.1⟩, hp.1.2⟩, hp.2⟩,
    hsm.comp hRs.contMDiff.contMDiffOn (fun p hp => hp),
    fun p hp q hq h => by rw [← hRR p, hinj hp hq h, hRR], fun p hp => hmaps hp, fun p hp => ?_⟩
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) R p) := by
    rw [mfderiv_eq_fderiv, (hRd p).fderiv]
    refine Function.Involutive.bijective fun q => ?_
    exact Prod.ext (neg_neg q.1) rfl
  have hR : spaceManifoldOrientation.PreservesAt (-spaceManifoldOrientation) R p :=
    (Manifold.Orientation.preservesAt_or_neg spaceManifoldOrientation spaceManifoldOrientation
      hbij).resolve_left (not_preservesAt_space_of_det3_neg (by
        rw [(hRd p).fderiv]
        simp [spaceReflection, det3]))
  have hneg' : (-spaceManifoldOrientation).PreservesAt o χ₀ (R p) := by
    have h := Manifold.Orientation.preservesAt_neg_neg_iff.2 (hneg (R p) hp)
    rwa [Manifold.Orientation.neg_neg] at h
  exact hneg'.comp hR ((hsm.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hRs.contMDiff.contMDiffAt).mdifferentiableAt (by simp))

end DefectTQFT

end

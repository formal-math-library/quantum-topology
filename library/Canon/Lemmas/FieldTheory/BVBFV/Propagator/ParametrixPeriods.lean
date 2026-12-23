/-
The periods of the differential of a parametrix.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.Manifold.BoundaryKernel.DiagonalSubstitution
import Canon.Lemmas.Manifold.BoundaryKernel.Puncture
import Canon.Lemmas.Manifold.WedgeAlgebra.SecondFactor

/-!
# The periods of the differential of a parametrix

Let `η` be smooth on the blown-up pairs of points of a polarised manifold `M`, satisfy both
boundary conditions and be normalised on small spheres, and let `D` be a closed smooth form equal
to `dη` off the diagonal.  For closed forms `θ`, vanishing near `∂₂M`, and `φ`, vanishing near
`∂₁M`, the integral of `D ∧ π₁*θ ∧ π₂*φ` is `-∫ θ ∧ φ`: after a change of `D` by an exact form
it is supported near the diagonal, where `θ` may be moved to the second point, and its integral
over first points is `-1` by Stokes' theorem.

## Main results

* `BVBFV.integral_sub_extDeriv_slice`: the integral of the changed form over first points.
* `BVBFV.pairing_parametrix_externalWedge`: the periods.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology Manifold.BoundaryKernel

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

variable {η : P.PairForm n} {D : P.PairForm (n + 1)}

/-- If a smooth form agrees with a normalised kernel at the pairs of a boundary point and an
interior point `y`, the integral over first points of the differential of the kernel minus that of
the form is `-1`. -/
theorem integral_sub_extDeriv_slice (hη : IsSmoothOnTwoPoints P η)
    (hD : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D)
        (hdη : ∀ q, q.1 ≠ q.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y)
    (hlim : Tendsto (fun r => chartSign P y * integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η)) (𝓝[>] 0) (𝓝 1))
    {η' : P.PairForm n} (hη' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η')
    (heq : ∀ z : P.N, η' (P.incl z, y) = η (P.incl z, y)) :
    integral (𝓡∂ (n + 1)) P.orientation
      (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (x, y))
          (D - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η')) = -1 := by
  set ι : P.M → P.M × P.M := fun x => (x, y)
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ ι := contMDiff_id.prodMk
      contMDiff_const
  have hdim : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := finrank_euclideanSpace_fin.symm
  set θ := pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι η
  have hθ : ∀ x, x ≠ y → ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ (n + 1)) x θ)
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x x) := fun x hx =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun x' => hι x')
      (hη.contDiffWithinAt (x, y) hx)
  have hdθ : ∀ x, x ≠ y → extDeriv (𝓡∂ (n + 1)) θ x = pullback (𝓡∂ (n + 1))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι D x := by
    intro x hx
    rw [extDeriv_pullback_apply (Eventually.of_forall fun x' => hι x')
      ((hη.contDiffWithinAt (ι x) hx).differentiableWithinAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    ext v
    rw [pullback_apply, pullback_apply, hdη _ hx]
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set e := extChartAt (𝓡∂ (n + 1)) y
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (isOpen_interior.mem_nhds ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hy) :
      interior e.target ∈ 𝓝 (e y))
  have hL : Tendsto (fun r : ℝ => chartSign P y * integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        e.symm (e y + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)) (𝓝[>] 0) (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hg : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
        fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (e y + r • (u : EuclideanSpace ℝ (Fin (n + 1)))) :=
      (contMDiffOn_extChartAt_symm y).comp_contMDiff (contMDiff_const.add
        ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => r).smul contMDiff_coe_sphere))
        fun u => interior_subset (hball (by simp [e, norm_smul, abs_of_pos hr.1, hr.2.le]))
    rw [← pullback_comp (hι.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
    rfl
  have hP := integral_boundary_eq_add P.isBoundary P.smooth_incl hy hθ (hD.pullback hι) hdθ hL
  have hS := Orientation.IsBoundary.integral_extDeriv_eq P.isBoundary P.smooth_incl
    (hη'.pullback hι)
  rw [extDeriv_pullback hη' hι] at hS
  have hbd : pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
      (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι η') =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl θ := by
    funext z
    ext v
    rw [pullback_apply, pullback_apply, pullback_apply, pullback_apply, heq z]
  rw [hbd, hP] at hS
  set a := pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι
      (D - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η')
  have hsum : (fun x => a x + pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') x) =
      pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι D := by
    funext x
    ext v
    simp only [a, ContinuousAlternatingMap.add_apply, pullback_apply, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, sub_add_cancel]
  have ha : IsSmoothForm (𝓡∂ (n + 1)) a :=
    ((smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1)).sub_mem hD
        hη'.extDeriv).pullback hι
  have hadd := integral_add_of_continuousInCharts (𝓡∂ (n + 1)) P.orientation ha.continuousInCharts
    (hη'.extDeriv.pullback hι).continuousInCharts hdim
  rw [hsum] at hadd
  linarith

/-- **The periods of the differential of a parametrix.** -/
theorem pairing_parametrix_externalWedge (hη : IsSmoothOnTwoPoints P η)
    (h0 : ∀ q, q.1 ≠ q.2 → (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) → η q = 0)
    (hlim : ∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
      Tendsto (fun r => chartSign P y * integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η)) (𝓝[>] 0) (𝓝 1))
    (hD : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D)
        (hDd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0)
    (hdη : ∀ q, q.1 ≠ q.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) {i j : ℕ}
        (hij : i + j = n + 1)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) (hθd : extDeriv (𝓡∂ (n + 1)) θ = 0)
    (hθ0 : ∀ x ∈ P.incl '' P.bPart, ∀ᶠ x' in 𝓝 x, θ x' = 0)
    {φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : IsSmoothForm (𝓡∂ (n + 1)) φ) (hφd : extDeriv (𝓡∂ (n + 1)) φ = 0)
    (hφ0 : ∀ x ∈ P.incl '' P.aPart, ∀ᶠ x' in 𝓝 x, φ x' = 0) :
    pairing (P.orientation.prod P.orientation) D (externalWedge θ φ) =
      -P.wedgeIntegral θ φ := by
  have hrange : range P.incl = (𝓡∂ (n + 1)).boundary P.M := P.isBoundary.2.2.1
  have hpart : ∀ x ∈ (𝓡∂ (n + 1)).boundary P.M,
      x ∈ P.incl '' P.aPart ∨ x ∈ P.incl '' P.bPart := fun x hx => by
    obtain ⟨z, rfl⟩ := hrange.symm.le hx
    exact (em (z ∈ P.aPart)).imp (mem_image_of_mem _) (mem_image_of_mem _)
  have hsupp : ∀ x ∈ (𝓡∂ (n + 1)).boundary P.M,
      (∀ᶠ x' in 𝓝 x, θ x' = 0) ∨ ∀ᶠ x' in 𝓝 x, φ x' = 0 := fun x hx =>
    ((hpart x hx).imp (hφ0 x) (hθ0 x)).symm
  obtain ⟨O₀, hO₀, hdiag₀, hsubst⟩ :=
    exists_open_pairing_substitution P.isBoundary P.smooth_incl hθ hθd hφ hφd hsupp
  set ζ := wedgeForms θ φ
  set K := (interior {x : P.M | ζ x = 0})ᶜ
  have hKb : ∀ x ∈ K, x ∉ (𝓡∂ (n + 1)).boundary P.M := fun x hx hxb => by
    refine hx (mem_interior_iff_mem_nhds.2 ((hsupp x hxb).elim (fun h => ?_) fun h => ?_))
    · filter_upwards [h] with x' hx' using wedgeForms_eq_zero_left hx'
    · filter_upwards [h] with x' hx' using wedgeForms_eq_zero_right hx'
  set O := O₀ \ ((𝓡∂ (n + 1)).boundary P.M ×ˢ K)
  have hO : IsOpen O := hO₀.sdiff ((ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).prod
    isOpen_interior.isClosed_compl)
  obtain ⟨η', hη', hout, hη'r⟩ := exists_isSmoothForm_eq_outside
      (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
    isClosed_diagonal hO (K := diagonal P.M)
    (fun q (hq : q.1 = q.2) => ⟨by
      rw [show q = (q.1, q.1) from Prod.ext rfl hq.symm]; exact hdiag₀ _,
      fun h => hKb _ h.2 (hq ▸ h.1)⟩)
    (fun q hq => hη.contDiffWithinAt q hq)
  set Ω := externalWedge θ φ
  have h₁ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.fst : P.M × P.M → P.M) θ) :=
    hθ.pullback contMDiff_fst
  have h₂ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : P.M × P.M → P.M) φ) :=
    hφ.pullback contMDiff_snd
  have hΩ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Ω := isSmoothForm_externalWedge hθ hφ
  have hΩd : ∀ z, extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Ω z = 0 := fun z => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    show extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (wedgeForms (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1))
            (Prod.fst : P.M × P.M → P.M) θ)
      (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) (Prod.snd : P.M × P.M → P.M) φ)) z v =
          0
    rw [WedgeAlgebra.extDeriv_wedgeForms_apply h₁ h₂, extDeriv_pullback hθ contMDiff_fst,
      extDeriv_pullback hφ contMDiff_snd, hθd, hφd, pullback_zero, pullback_zero,
      wedgeForms_eq_zero_left rfl, wedgeForms_eq_zero_right rfl]
    simp
  have hdim : n + 1 + (i + j) =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, hij]
  -- Stokes' theorem: the exact part does not contribute
  have hst : pairing (P.orientation.prod P.orientation)
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') Ω = 0 := by
    refine Eq.trans ?_ (integral_extDeriv_eq_zero_of_boundary P.isBoundary P.smooth_incl
      (show n + (i + j) + 1 = n + 1 + (n + 1) by omega)
      (WedgeAlgebra.isSmoothForm_wedgeForms hη' hΩ) fun z hz => ?_)
    · refine (integral_congr_finCongr _ (show n + (i + j) + 1 = n + 1 + (i + j) by omega)
        fun z v => ?_).symm
      rw [WedgeAlgebra.extDeriv_wedgeForms_apply hη' hΩ, wedgeForms_eq_zero_right (hΩd z)]
      simp
    · have hη0 : (z.1 ∈ P.incl '' P.aPart ∨ z.2 ∈ P.incl '' P.bPart) → η' z = 0 := fun h => by
        rcases hη'r z with h' | ⟨hne, r, hr⟩
        · exact h'
        · rw [hr, h0 z hne h, smul_zero]
      rcases hz with hz | hz
      · rcases hpart _ hz with h | h
        · exact wedgeForms_eq_zero_left (hη0 (Or.inl h))
        · exact wedgeForms_eq_zero_right
            (wedgeForms_eq_zero_left (pullback_eq_zero_apply (hθ0 _ h).self_of_nhds))
      · rcases hpart _ hz with h | h
        · exact wedgeForms_eq_zero_right
            (wedgeForms_eq_zero_right (pullback_eq_zero_apply (hφ0 _ h).self_of_nhds))
        · exact wedgeForms_eq_zero_left (hη0 (Or.inr h))
  have hZ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (D - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') :=
    (smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1)).sub_mem hD hη'.extDeriv
  have hZd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (D - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') = 0 := funext fun z => by
    rw [extDeriv_sub_apply (P := unrestricted)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hD univ)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hη'.extDeriv univ) (mem_univ z), hDd,
      extDeriv_extDeriv hη', sub_self, Pi.zero_apply]
  have hsplit : pairing (P.orientation.prod P.orientation)
      (D - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') Ω =
      pairing (P.orientation.prod P.orientation) D Ω := by
    rw [pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _ hdim isOpen_univ
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hD univ)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hη'.extDeriv univ)
      ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hΩ univ, univ, isCompact_univ, subset_rfl,
        fun z hz => absurd (mem_univ z) hz⟩, hst, sub_zero]
  rw [← hsplit, hsubst (show n + 1 + (i + j) = n + 1 + (n + 1) by omega) _ hZ hZd fun z hz => ?_,
    pairing, ← WedgeAlgebra.pullback_wedgeForms,
    WedgeAlgebra.integral_wedgeForms_pullback_snd P.orientation P.orientation
      finrank_euclideanSpace_fin.symm (hij.trans finrank_euclideanSpace_fin.symm) hZ
      (WedgeAlgebra.isSmoothForm_wedgeForms hθ hφ) (c := -1) fun y => ?_]
  · exact neg_one_mul _
  · by_cases hy : ζ y = 0
    · exact Or.inl hy
    have hyK : y ∈ K := fun h => hy (interior_subset (s := {x : P.M | ζ x = 0}) h)
    have hyi : (𝓡∂ (n + 1)).IsInteriorPoint y :=
      ((𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint y).resolve_right (hKb y hyK)
    refine Or.inr (integral_sub_extDeriv_slice hη hD hdη hyi (hlim y hyi) hη' fun z => ?_)
    exact (hout _ fun h => h.2 ⟨hrange.le (mem_range_self z), hyK⟩).1
  · have hzO : z ∉ O := fun h => hz h.1
    have hne : z.1 ≠ z.2 := fun h => hzO ⟨by
      rw [show z = (z.1, z.1) from Prod.ext rfl h.symm]; exact hdiag₀ _,
      fun h' => hKb _ h'.2 (h ▸ h'.1)⟩
    show D z - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' z = 0
    rw [(hout z hzO).2, hdη z hne, sub_self]

end BVBFV

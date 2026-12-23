/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceTube
import Canon.Lemmas.Knot.ThinnedTube
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Surface tubes with a given fibre

Let a curve of a Heegaard surface cross a knot of the surface once and transversally.  In the
annulus of a thin surface tube it is a graph over the diameter of the disc.  Turning the solid torus
along itself by the function of that graph gives a surface tube in whose annulus the curve is a
fibre.

## Main results

* `FloerLinks.Greene.exists_graph_of_deriv_ne_zero`: a curve of the plane as a graph.
* `Knot.Tube.exists_slide`: a tube turned along itself by a function of the disc coordinate.
* `FloerLinks.Greene.exists_isSurfaceTube_fibre`: a surface tube with a given fibre.
* `FloerAnalysis.TwoHandleLink.exists_surfaceTube_fibre`: the case of two circles of a diagram.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerLinks.Greene

/-- **A curve of the plane that moves in the second coordinate is a graph over it.** -/
theorem exists_graph_of_deriv_ne_zero {T X : ℝ → ℝ} {u₀ : ℝ}
    (hT : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ T u) (hX : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ X u)
    (hd : deriv X u₀ ≠ 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ᶠ u in 𝓝 u₀, f (X u) = T u) ∧
      map X (𝓝 u₀) = 𝓝 (X u₀) := by
  obtain ⟨T₁, hT₁, hTT⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hT
  obtain ⟨X₁, hX₁, hXX⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hX
  have hs : ∀ u, HasStrictDerivAt X₁ (deriv X₁ u) u := fun u =>
    hX₁.contDiffAt.hasStrictDerivAt (by simp)
  have hd₁ : deriv X₁ u₀ ≠ 0 := by rwa [hXX.deriv_eq]
  have h0 : X₁ u₀ = X u₀ := hXX.self_of_nhds
  have hmap : map X (𝓝 u₀) = 𝓝 (X u₀) := by
    rw [← h0, ← (hs u₀).map_nhds_eq hd₁]
    exact map_congr hXX.symm
  -- the inverse
  set e := ((hs u₀).hasStrictFDerivAt_equiv hd₁).toOpenPartialHomeomorph X₁ with he
  have hec : ∀ u, e u = X₁ u := fun u => rfl
  have hu₀ : u₀ ∈ e.source :=
    ((hs u₀).hasStrictFDerivAt_equiv hd₁).mem_toOpenPartialHomeomorph_source
  have hy₀ : X₁ u₀ ∈ e.target := e.map_source hu₀
  have hinv : e.symm (X₁ u₀) = u₀ := e.left_inv hu₀
  have hcont : ContinuousAt e.symm (X₁ u₀) := e.continuousAt_symm hy₀
  have hsm : ∀ᶠ y in 𝓝 (X₁ u₀), ContDiffAt ℝ ∞ (T₁ ∘ e.symm) y := by
    have hne : ∀ᶠ u in 𝓝 u₀, deriv X₁ u ≠ 0 :=
      (hX₁.continuous_deriv (by simp)).continuousAt.eventually_ne hd₁
    filter_upwards [e.open_target.mem_nhds hy₀,
      hcont.eventually (by rw [hinv]; exact hne)] with y hy hyd
    exact hT₁.contDiffAt.comp y
      (e.contDiffAt_symm_deriv hyd hy (hs _).hasDerivAt hX₁.contDiffAt)
  obtain ⟨f, hf, hff⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hsm
  refine ⟨f, hf, ?_, hmap⟩
  filter_upwards [hTT, hXX, e.open_source.mem_nhds hu₀,
    hX₁.continuous.continuousAt.eventually hff] with u h1 h2 h3 h4
  rw [← h1, ← h2, h4]
  exact congrArg T₁ (e.left_inv h3)

end FloerLinks.Greene

namespace Knot.Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ} {L : Link (𝓡 3) Y n}

/-- **A tube turned along itself** by a function of the real part of the disc coordinate that
vanishes on the core. -/
theorem exists_slide (T : Tube L) {o : Manifold.Orientation (𝓡 3) Y} (hT : T.PreservesOrientation o)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    ∃ T' : Tube L, T'.PreservesOrientation o ∧
      ∀ i t w, T' i (t, w) = T i (t + f w.re, w) := by
  set σ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1 + f q.2.re, q.2) with hσ
  have hσs : ContDiff ℝ ∞ σ := (contDiff_fst.add (hf.comp
    (Complex.reCLM.contDiff.comp contDiff_snd))).prodMk contDiff_snd
  have hσd : ∀ p, HasFDerivAt σ ((ContinuousLinearMap.fst ℝ ℝ ℂ +
      deriv f p.2.re • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := fun p =>
    (hasFDerivAt_fst.add (((hf.differentiable (by simp) p.2.re).hasDerivAt).comp_hasFDerivAt p
      (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd))).prodMk hasFDerivAt_snd
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ σ) := fun i =>
    (T.contMDiff_self i).comp hσs.contMDiff
  have hd : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ σ) p) := fun i p => by
    rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
      (hσs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (hσd p).fderiv]
    refine (T.mfderiv_self_injective i _).comp fun v w h => ?_
    have h2 : v.2 = w.2 := (Prod.ext_iff.1 h).2
    have h1 : v.1 + deriv f p.2.re * v.2.re = w.1 + deriv f p.2.re * w.2.re :=
      (Prod.ext_iff.1 h).1
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  let T' : Tube L :=
    { toFun := fun i => T i ∘ σ
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hG i
      periodic' := fun i t w => by
        simp only [comp_apply, hσ]
        rw [add_right_comm, T.periodic]
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hd i p
      injective' := fun i j a b w w' h => by
        simp only [comp_apply, hσ] at h
        obtain ⟨hij, rfl, k, hk⟩ := T.injective h
        exact ⟨hij, rfl, k, by linarith⟩
      core' := fun i t => by
        simp only [comp_apply, hσ, Complex.zero_re, h0, add_zero]
        exact T.core i t }
  refine ⟨T', fun i p => (hT i _).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    ((T.contMDiff_self i).mdifferentiableAt (by simp))
    (hσs.contMDiff.mdifferentiableAt (by simp)), fun i t w => rfl⟩
  rw [(hσd p).fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]

end Knot.Tube

namespace FloerLinks.Greene

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1}

/-- **A surface tube with a given fibre.** -/
theorem exists_isSurfaceTube_fibre {H₁ H₂ : Set Y} {o : Manifold.Orientation (𝓡 3) Y}
    {U : Knot.Tube K} (hU : IsSurfaceTube H₁ H₂ U) (hUo : U.PreservesOrientation o)
    {e : Circle → Y} (he : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun u : ℝ => e (Circle.exp u))
    (heH : ∀ u, e u ∈ H₁ ∩ H₂) {u₀ t₀ : ℝ} (h0 : e (Circle.exp u₀) = K 0 t₀)
    (honce : ∀ u t, e u = K 0 t → u = Circle.exp u₀)
    (htr : ∀ a : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => e (Circle.exp u)) u₀ (1 : ℝ) ≠
      a • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) t₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) :
    ∃ U' : Knot.Tube K, IsSurfaceTube H₁ H₂ U' ∧ U'.PreservesOrientation o ∧
      range (U' 0) ⊆ range (U 0) ∧
      ∀ t x : ℝ, tubeAnnulus U' (t₀ + t) x ∈ range e ↔ ∃ m : ℤ, t = m * (2 * π) := by
  -- the curve in the coordinates of the tube
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (U 0) (t₀, 0) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => (U.contMDiff_self 0).contMDiffAt)
      (U.mfderiv_self_bijective 0 _)
  set β : ℝ → Y := fun u => e (Circle.exp u) with hβ
  have hβ0 : β u₀ = U 0 (t₀, 0) := h0.trans (U.core 0 t₀).symm
  set q : ℝ → ℝ × ℂ := fun u => hl.localInverse (β u) with hq
  have hsrc : ∀ᶠ u in 𝓝 u₀, β u ∈ hl.localInverse.source :=
    he.continuous.continuousAt.preimage_mem_nhds (hl.localInverse.open_source.mem_nhds
      (show β u₀ ∈ _ from hβ0 ▸ hl.localInverse_mem_source))
  have hqs : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ q u := hsrc.mono fun u hu =>
    ((hl.localInverse.contMDiffOn_toFun.contMDiffAt
      (hl.localInverse.open_source.mem_nhds hu)).comp u (he u)).contDiffAt
  have hq0 : q u₀ = (t₀, 0) := by
    rw [hq]
    simp only
    rw [hβ0]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have him : ∀ᶠ u in 𝓝 u₀, (q u).2.im = 0 ∧ U 0 ((q u).1, ((q u).2.re : ℂ)) = β u :=
    hsrc.mono fun u hu => by
      have h1 : U 0 (q u) = β u := hl.localInverse_right_inv hu
      have h2 : β u ∈ H₁ ∩ H₂ := heH _
      rw [← h1] at h2
      have h3 : (q u).2.im = 0 := le_antisymm ((hU _ _).1.1 h2.1) ((hU _ _).2.1 h2.2)
      refine ⟨h3, Eq.trans ?_ h1⟩
      exact congrArg (U 0) (Prod.ext rfl (Complex.ext (by simp) (by simp [h3])))
  -- it crosses the core
  have hd : deriv (fun u => (q u).2.re) u₀ ≠ 0 := fun hd0 => by
    have hqd : HasDerivAt q (deriv q u₀) u₀ :=
      (hqs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hre : (deriv q u₀).2.re = 0 := by
      rw [← hd0]
      exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u₀ hqd.snd).deriv).symm
    have him' : (deriv q u₀).2.im = 0 := by
      have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u₀ hqd.snd)
      have h2 : Complex.imCLM ∘ (fun u => (q u).2) =ᶠ[𝓝 u₀] fun _ => 0 := him.mono fun u hu => hu.1
      exact h1.unique ((hasDerivAt_const u₀ (0 : ℝ)).congr_of_eventuallyEq h2)
    have hUd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (U 0) (t₀, 0) :=
      (U.contMDiff_self 0).mdifferentiableAt (by simp)
    let L : ℝ × ℂ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun p =>
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (U 0) p
    have key : ∀ {c : ℝ → ℝ × ℂ} {u : ℝ} {c' : ℝ × ℂ}, HasDerivAt c c' u → c u = (t₀, 0) →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (U 0 ∘ c) u (1 : ℝ) = L (t₀, 0) c' := fun {c u c'} hc hu => by
      have hc2 := mfderiv_comp u (hu ▸ hUd) hc.differentiableAt.mdifferentiableAt
      rw [hc2, mfderiv_eq_fderiv, hc.hasFDerivAt.fderiv]
      change L (c u) ((1 : ℝ) • c') = L (t₀, 0) c'
      rw [one_smul, hu]
    have hK0 : K 0 = U 0 ∘ fun t => (t, (0 : ℂ)) := funext fun t => (U.core 0 t).symm
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) t₀ (1 : ℝ) = L (t₀, 0) (1, 0) := by
      rw [hK0]
      exact key ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℂ))) rfl
    refine htr (deriv q u₀).1 ?_
    have h2 : β =ᶠ[𝓝 u₀] U 0 ∘ q := hsrc.mono fun u hu => (hl.localInverse_right_inv hu).symm
    rw [h2.mfderiv_eq]
    refine (key hqd hq0).trans ?_
    refine Eq.trans ?_ (congrArg ((deriv q u₀).1 • ·) h1.symm)
    refine Eq.trans ?_ ((L (t₀, 0)).map_smul (deriv q u₀).1 (1, 0))
    refine congrArg (L _) (Prod.ext (by simp) (Complex.ext (by simp [hre]) (by simp [him'])))
  -- it is a graph there
  obtain ⟨F, hF, hFX, hmap⟩ := exists_graph_of_deriv_ne_zero (T := fun u => (q u).1)
    (X := fun u => (q u).2.re) (hqs.mono fun u hu => hu.fst)
    (hqs.mono fun u hu => Complex.reCLM.contDiff.contDiffAt.comp u hu.snd) hd
  have hX0 : (q u₀).2.re = 0 := by simp [hq0]
  have hF0 : F 0 = t₀ := by
    have := hFX.self_of_nhds
    simpa [hq0] using this
  -- turn the tube by the function of the graph
  obtain ⟨U₁, hU₁o, hU₁⟩ := U.exists_slide hUo (f := fun x => F x - t₀) (hF.sub contDiff_const)
    (by simp [hF0])
  have hgood := hFX.and him
  set J : Set ℝ := {u | F (q u).2.re = (q u).1 ∧ (q u).2.im = 0 ∧
    U 0 ((q u).1, ((q u).2.re : ℂ)) = β u} with hJ
  have hJn : J ∈ 𝓝 u₀ := hgood
  obtain ⟨r, hr, hrJ⟩ : ∃ r > 0, ∀ x : ℝ, |x| < r → ∃ u ∈ J, (q u).2.re = x := by
    have h1 : (fun u => (q u).2.re) '' J ∈ 𝓝 (0 : ℝ) := by
      rw [← hX0, ← hmap]
      exact image_mem_map hJn
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨r, hr, fun x hx => hsub (by simpa using hx)⟩
  -- away from the crossing the curve misses a thin tube
  set A : Set Circle := interior (Circle.exp '' J) with hA
  have hA0 : Circle.exp u₀ ∈ A := mem_interior_iff_mem_nhds.2
    (Circle.isCoveringMap_exp.isOpenMap.image_mem_nhds hJn)
  have hec : Continuous e := (Circle.isCoveringMap_exp.isOpenMap.isQuotientMap
    Circle.exp.continuous fun z => ⟨(z : ℂ).arg, Circle.exp_arg z⟩).continuous_iff.2 he.continuous
  set O : Set Y := (e '' Aᶜ)ᶜ ∩ U₁ 0 '' (univ ×ˢ ball 0 r) with hO
  have hOo : IsOpen O :=
    (isOpen_interior.isClosed_compl.isCompact.image hec).isClosed.isOpen_compl.inter
      (U₁.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball))
  obtain ⟨s, hs, hsO⟩ := Export.SphereGluing.exists_squeeze_subset U₁ (O := fun _ => O)
    (fun _ => hOo) fun i t => by
      rw [Subsingleton.elim i 0]
      refine ⟨?_, (t, 0), ⟨mem_univ _, mem_ball_self hr⟩, U₁.core 0 t⟩
      rintro ⟨u, hu, hut⟩
      exact hu (honce u t hut ▸ hA0)
  have hsq : ∀ w : ℂ, ∃ c : ℝ, 0 < c ∧ Knot.radialShrink (s 0) w = c * w := fun w => by
    refine ⟨(√(1 + s 0 * Complex.normSq w))⁻¹, inv_pos.2 (Real.sqrt_pos.2 ?_), by
      rw [Knot.radialShrink, Complex.real_smul]⟩
    have := mul_nonneg (hs 0) (Complex.normSq_nonneg w)
    linarith
  refine ⟨U₁.squeeze s hs, fun t w => ?_,
    Export.SphereGluing.preservesOrientation_squeeze hU₁o s hs, ?_, fun t x => ?_⟩
  · obtain ⟨c, hc, hw⟩ := hsq w
    rw [Knot.Tube.squeeze_apply, hw, hU₁, (hU _ _).1, (hU _ _).2, Complex.im_ofReal_mul]
    exact ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩, mul_nonneg_iff_of_pos_left hc⟩
  · rintro _ ⟨⟨t, w⟩, rfl⟩
    rw [Knot.Tube.squeeze_apply, hU₁]
    exact mem_range_self _
  · obtain ⟨c, hc, hx⟩ := hsq (x : ℂ)
    have happ : tubeAnnulus (U₁.squeeze s hs) (t₀ + t) x =
        U 0 (t + F (c * x), ((c * x : ℝ) : ℂ)) := by
      rw [tubeAnnulus, Knot.Tube.squeeze_apply, hx, hU₁]
      refine congrArg (U 0) (Prod.ext ?_ (by push_cast; ring))
      simp
      ring
    have hmem : tubeAnnulus (U₁.squeeze s hs) (t₀ + t) x ∈ O := hsO 0 (t₀ + t, (x : ℂ))
    have hcx : |c * x| < r := by
      obtain ⟨-, ⟨t', w'⟩, ⟨-, hw'⟩, h'⟩ := hmem
      rw [tubeAnnulus, Knot.Tube.squeeze_apply, hx] at h'
      rw [(U₁.injective h').2.1, mem_ball_zero_iff] at hw'
      rwa [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hw'
    constructor
    · rintro ⟨u, hu⟩
      have huA : u ∈ A := by
        by_contra h
        exact hmem.1 ⟨u, h, hu⟩
      obtain ⟨u', ⟨h1, h2, h3⟩, rfl⟩ := interior_subset huA
      rw [happ] at hu
      obtain ⟨-, h4, k, hk⟩ := U.injective (h3.trans hu)
      rw [Complex.ofReal_inj] at h4
      rw [h4] at h1
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨u, ⟨h1, -, h3⟩, h4⟩ := hrJ _ hcx
      refine ⟨Circle.exp u, ?_⟩
      rw [happ]
      refine h3.symm.trans (U.apply_eq_iff.2 ⟨rfl, by rw [h4], -m, ?_⟩)
      rw [← h1, h4]
      push_cast
      ring

end FloerLinks.Greene

namespace FloerAnalysis.TwoHandleLink

open HeegaardFloer FloerLinks.Greene

/-- The velocity of a smooth curve is the derivative of its parametrisation by the angle. -/
theorem mfderiv_comp_circleExp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (u : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => c (Circle.exp u)) u (1 : ℝ) =
      velocity c (Circle.exp u) := by
  rw [MOV.velocity_eq_mfderiv (MOV.mdifferentiableAt_angle hc _ 0)]
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => c (Circle.exp u)) (u + 0) :=
    (hc.comp contMDiff_circleExp).mdifferentiable (by simp) _
  have h2 := mfderiv_comp (0 : ℝ) h1 (f := fun θ : ℝ => u + θ)
    ((differentiableAt_id.const_add u).mdifferentiableAt)
  have h3 : (fun u : ℝ => c (Circle.exp u)) ∘ (fun θ : ℝ => u + θ) =
      fun θ => c (Circle.exp u * Circle.exp θ) := funext fun θ => by simp [Circle.exp_add]
  let G : ℝ → ℝ →L[ℝ] ℂ := fun v =>
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => c (Circle.exp u)) v
  rw [h3] at h2
  rw [h2, mfderiv_eq_fderiv, fderiv_const_add]
  change G u 1 = G (u + 0) (fderiv ℝ (fun θ : ℝ => θ) 0 1)
  rw [add_zero, fderiv_fun_id]
  rfl

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {K : Knot.Link (𝓡 3) Y 1}

/-- A circle `c` on the surface that meets `b` in one point, transversally, has a surface tube in
every neighbourhood that meets `b` in one fibre. -/
theorem exists_surfaceTube_fibre {b c : Circle → D.Surface}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hK : ∀ t, K 0 t = D.inclusion (c (Circle.exp t))) {s t : Circle} (hst : b s = c t)
    (hbc : range b ∩ range c = {b s}) (hsign : crossingSign b c s t ≠ 0) {V : Set Y}
    (hV : IsOpen V) (hcV : ∀ u, D.inclusion (c u) ∈ V) :
    ∃ U : Knot.Tube K, IsSurfaceTube D.lowerBody D.upperBody U ∧ U.PreservesOrientation o ∧
      (∀ p, U 0 p ∈ V) ∧ ∃ t₀ : ℝ, ∀ t x : ℝ, |x| ≤ 1 →
        (tubeAnnulus U (t₀ + t) x ∈ range (D.inclusion ∘ b) ↔ ∃ m : ℤ, t = m * (2 * π)) := by
  have hC := D.isDiagram.complexStructure
  have hs := Grid.isSmoothHeegaardSplitting_of_isEmbedding hC.isHeegaardSplitting hC.contMDiff
    hC.isEmbedding hC.injective_mfderiv hC.range_eq
  have hmem : ∀ x, D.inclusion x ∈ D.lowerBody ∩ D.upperBody := fun x =>
    hC.range_eq ▸ mem_range_self x
  obtain ⟨U, h1, h2, h3⟩ := exists_isSurfaceTube (M := ⟨Y, o⟩) hs K
    (fun t => hK t ▸ (hmem _).1) (fun t => hK t ▸ (hmem _).2) hV fun t => hK t ▸ hcV _
  obtain ⟨u₀, rfl⟩ : ∃ u, Circle.exp u = s := ⟨_, Circle.exp_arg s⟩
  obtain ⟨t₀, rfl⟩ : ∃ u, Circle.exp u = t := ⟨_, Circle.exp_arg t⟩
  have honce : ∀ u t, (D.inclusion ∘ b) u = K 0 t → u = Circle.exp u₀ := fun u t hu => by
    rw [hK] at hu
    have h4 := hC.isEmbedding.injective hu
    have h5 : b u ∈ range b ∩ range c := ⟨mem_range_self u, h4 ▸ mem_range_self _⟩
    rw [hbc] at h5
    exact hb.isEmbedding.injective h5
  obtain ⟨U', g1, g2, g3, g4⟩ := exists_isSurfaceTube_fibre h1 h2 (e := D.inclusion ∘ b)
    (hC.contMDiff.comp (hb.contMDiff.comp contMDiff_circleExp)) (fun u => hmem _)
    (u₀ := u₀) (t₀ := t₀) (by rw [hK, ← hst]; rfl) honce fun a ha => by
      let L : D.Surface → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun p =>
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion p
      have key : ∀ {γ : Circle → D.Surface} (u : ℝ), ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ →
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => D.inclusion (γ (Circle.exp u))) u (1 : ℝ) =
            L (γ (Circle.exp u)) (velocity γ (Circle.exp u)) := fun {γ} u hγ => by
        have h4 := mfderiv_comp u (f := fun u : ℝ => γ (Circle.exp u))
          (hC.contMDiff.mdifferentiableAt (by simp))
          ((hγ.comp contMDiff_circleExp).mdifferentiable (by simp) u)
        rw [← mfderiv_comp_circleExp hγ]
        exact congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h4
      have hK' : K 0 = fun t => D.inclusion (c (Circle.exp t)) := funext hK
      rw [hK'] at ha
      have h5 : L (c (Circle.exp t₀)) (velocity b (Circle.exp u₀)) =
          L (c (Circle.exp t₀)) (a • velocity c (Circle.exp t₀)) := by
        rw [map_smul, ← hst]
        refine (key u₀ hb.contMDiff).symm.trans (ha.trans ?_)
        rw [hst]
        exact congrArg (a • ·) (key t₀ hc.contMDiff)
      have h6 : velocity b (Circle.exp u₀) = a • velocity c (Circle.exp t₀) :=
        hC.injective_mfderiv _ h5
      refine hsign ?_
      rw [crossingSign, h6]
      have h7 : ((starRingEnd ℂ) (a • velocity c (Circle.exp t₀)) *
          velocity c (Circle.exp t₀)).im = 0 := by
        simp [mul_comm]
        ring
      rw [h7, sign_zero]
      rfl
  refine ⟨U', g1, g2, fun p => ?_, t₀, fun t x _ => g4 t x⟩
  obtain ⟨p', hp'⟩ := g3 (mem_range_self p)
  exact hp' ▸ h3 p'

end FloerAnalysis.TwoHandleLink

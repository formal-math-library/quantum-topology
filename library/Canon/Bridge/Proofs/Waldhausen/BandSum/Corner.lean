/-
Rounded corners, and the coordinates at a crossing.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Persistence
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Corners

At a crossing of two cores the two radii are coordinates of the surface.  In these a parallel of
the one core and a parallel of the other are joined by a rounded corner.

## Main definitions

* `WaldhausenSphere.cornerPath`: the rounded corner of two monotone branches.

## Main results

* `WaldhausenSphere.cornerPath_spec`: it is regular and lies in the quadrant.
* `WaldhausenSphere.Band.Tube.exists_cornerBox`: the two radii as coordinates at a crossing.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

/-- The rounded corner at `(ε, ε)`: along `U` up to time zero, along `X` from time `η` on. -/
def cornerPath (ε η : ℝ) (X U : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (ε + Real.smoothTransition (t / η) * X t, ε + (1 - Real.smoothTransition (t / η)) * U t)

/-- Up to time zero the corner runs along `U`. -/
theorem cornerPath_of_nonpos {ε η : ℝ} (hη : 0 < η) (X U : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    cornerPath ε η X U t = (ε, ε + U t) := by
  simp [cornerPath,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hη.le)]

/-- From time `η` on the corner runs along `X`. -/
theorem cornerPath_of_le {ε η : ℝ} (hη : 0 < η) (X U : ℝ → ℝ) {t : ℝ} (ht : η ≤ t) :
    cornerPath ε η X U t = (ε + X t, ε) := by
  simp [cornerPath, Real.smoothTransition.one_of_one_le ((one_le_div hη).2 ht)]

/-- The corner is smooth where both branches are. -/
theorem contDiffAt_cornerPath (ε η : ℝ) {X U : ℝ → ℝ} {t : ℝ} (hX : ContDiffAt ℝ ∞ X t)
    (hU : ContDiffAt ℝ ∞ U t) : ContDiffAt ℝ ∞ (cornerPath ε η X U) t := by
  have hS : ContDiffAt ℝ ∞ (fun u => Real.smoothTransition (u / η)) t :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η)).contDiffAt
  exact (contDiffAt_const.add (hS.mul hX)).prodMk
    (contDiffAt_const.add ((contDiffAt_const.sub hS).mul hU))

/-- A corner of branches leaving the point on either side, the rising one the faster, is regular,
lies strictly between them and is not below the value at its end. -/
theorem cornerPath_spec {ε η : ℝ} (hη : 0 < η) {X U : ℝ → ℝ}
    (hX : ∀ t ∈ Icc 0 η, ContDiffAt ℝ ∞ X t) (hU : ∀ t ∈ Icc 0 η, ContDiffAt ℝ ∞ U t)
    (hX0 : X 0 = 0) (hU0 : U 0 = 0)
    (hd : ∀ t ∈ Icc 0 η, 0 < deriv X t ∧ deriv U t < 0 ∧ 0 < deriv X t + deriv U t) :
    (∀ t ∈ Icc 0 η, deriv (cornerPath ε η X U) t ≠ 0) ∧
      InjOn (cornerPath ε η X U) (Icc 0 η) ∧
      (∀ t ∈ Ioo 0 η, ε < (cornerPath ε η X U t).1 ∧ (cornerPath ε η X U t).2 < ε) ∧
      ∀ t ∈ Icc 0 η, (cornerPath ε η X U t).1 ∈ Icc ε (ε + X η) ∧
        (cornerPath ε η X U t).2 ∈ Icc (ε + U η) ε := by
  set S : ℝ → ℝ := fun u => Real.smoothTransition (u / η)
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp (contDiff_id.div_const η)
  have hSmono : Monotone S := fun u v huv =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right huv hη.le)
  have hXc : ContinuousOn X (Icc 0 η) := fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have hUc : ContinuousOn U (Icc 0 η) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hXm : StrictMonoOn X (Icc 0 η) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hXc
    fun t ht => (hd t (interior_subset ht)).1
  have hUm : StrictAntiOn U (Icc 0 η) := strictAntiOn_of_deriv_neg (convex_Icc _ _) hUc
    fun t ht => (hd t (interior_subset ht)).2.1
  have hsum : StrictMonoOn (fun t => X t + U t) (Icc 0 η) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hXc.add hUc) fun t ht => by
      rw [deriv_fun_add ((hX t (interior_subset ht)).differentiableAt (by simp))
        ((hU t (interior_subset ht)).differentiableAt (by simp))]
      exact (hd t (interior_subset ht)).2.2
  have h0 : (0 : ℝ) ∈ Icc 0 η := left_mem_Icc.2 hη.le
  have hη' : η ∈ Icc 0 η := right_mem_Icc.2 hη.le
  -- the difference of the coordinates increases
  set D : ℝ → ℝ := fun t => S t * X t - (1 - S t) * U t
  have hDd : ∀ t ∈ Icc 0 η, ∃ v : ℝ, 0 < v ∧ HasDerivAt D v t := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hd t ht
    refine ⟨deriv S t * X t + S t * deriv X t -
        (-deriv S t * U t + (1 - S t) * deriv U t), ?_, ?_⟩
    · have hS0 := Real.smoothTransition.nonneg (t / η)
      have hS1 := Real.smoothTransition.le_one (t / η)
      have hs' : 0 ≤ deriv S t := hSmono.deriv_nonneg
      have hsum0 : 0 ≤ X t + U t := by
        simpa [hX0, hU0] using hsum.monotoneOn h0 ht ht.1
      have hbr : 0 < S t * deriv X t - (1 - S t) * deriv U t := by
        rcases hS0.eq_or_lt with h | h
        · rw [show S t = 0 from h.symm]
          linarith
        · have : 0 < S t * deriv X t := mul_pos h h1
          nlinarith
      nlinarith [mul_nonneg hs' hsum0]
    · have hSd := (hS.differentiable (by simp) t).hasDerivAt
      exact (hSd.mul ((hX t ht).differentiableAt (by simp)).hasDerivAt).sub
        ((hSd.const_sub 1).mul ((hU t ht).differentiableAt (by simp)).hasDerivAt)
  have hDm : StrictMonoOn D (Icc 0 η) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hDd t ht).choose_spec.2.continuousAt.continuousWithinAt) fun t ht => by
      obtain ⟨v, hv, hv'⟩ := hDd t (interior_subset ht)
      rwa [hv'.deriv]
  have hdiff : ∀ t, (cornerPath ε η X U t).1 - (cornerPath ε η X U t).2 = D t := fun t => by
    simp only [cornerPath, D, S]
    ring
  refine ⟨fun t ht h => ?_, fun s hs t ht hst => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨v, hv, hv'⟩ := hDd t ht
    have hf := ((contDiffAt_cornerPath ε η (hX t ht) (hU t ht)).differentiableAt
      (by simp)).hasDerivAt
    rw [h] at hf
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ
      ℝ).hasFDerivAt.comp_hasDerivAt
      t hf
    have := h1.congr_of_eventuallyEq (f₁ := D) (Eventually.of_forall fun u => by
      simpa using (hdiff u).symm)
    simp only [map_zero] at this
    exact hv.ne' (hv'.unique this)
  · refine hDm.injOn hs ht ?_
    rw [← hdiff, ← hdiff, hst]
  · have htI := Ioo_subset_Icc_self ht
    have hSpos : 0 < S t := Real.smoothTransition.pos_of_pos (div_pos ht.1 hη)
    have hSlt : S t < 1 := Real.smoothTransition.lt_one_of_lt_one ((div_lt_one hη).2 ht.2)
    have hXt : 0 < X t := by simpa [hX0] using hXm h0 htI ht.1
    have hUt : U t < 0 := by simpa [hU0] using hUm h0 htI ht.1
    simp only [cornerPath]
    constructor
    · linarith [mul_pos hSpos hXt]
    · have : (1 - S t) * U t < 0 := mul_neg_of_pos_of_neg (by linarith) hUt
      linarith
  · have hS0 := Real.smoothTransition.nonneg (t / η)
    have hS1 := Real.smoothTransition.le_one (t / η)
    have hX1 : 0 ≤ X t := by simpa [hX0] using hXm.monotoneOn h0 ht ht.1
    have hX2 : X t ≤ X η := hXm.monotoneOn ht hη' ht.2
    have hU1 : U t ≤ 0 := by simpa [hU0] using hUm.antitoneOn h0 ht ht.1
    have hU2 : U η ≤ U t := hUm.antitoneOn ht hη' ht.2
    simp only [cornerPath, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

namespace Band.Tube

variable {a b : Band h} (Ta : a.Tube) (Tb : b.Tube)

/-- At a crossing of two cores the radius in the one tube is, on the strip of the other, a second
coordinate. -/
theorem exists_cornerBox [IsManifold (𝓡 3) ∞ N] (hab : a.IsTransverse b) {y w : ℝ}
    (heq : a.strip (0, y) = b.strip (0, w)) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), ((0 : ℝ), y) ∈ Φ.source ∧
      ((0 : ℝ), (0 : ℝ)) ∈ Φ.target ∧ Φ (0, y) = (0, 0) ∧
      (∀ p ∈ Φ.source, |p.1| < Ta.width ∧ a.strip p ∈ Tb.dom ∧
        Φ p = (p.1, Tb.radial (a.strip p))) ∧
      ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), w), |q.1| < Tb.width ∧ b.strip q ∈ Ta.dom ∧
        (Ta.radial (b.strip q), q.1) ∈ Φ.target ∧
        a.strip (Φ.symm (Ta.radial (b.strip q), q.1)) = b.strip q := by
  set p₀ : ℝ × ℝ := (0, y)
  have hp₀ : |p₀.1| < Ta.width := by simpa [p₀] using Ta.width_pos
  have hl : |p₀.1| < Real.log 2 := Ta.abs_lt_log hp₀
  have hw : |((0 : ℝ), w).1| < Tb.width := by simpa using Tb.width_pos
  have hdom : a.strip p₀ ∈ Tb.dom := heq ▸ (Tb.strip_mem hw).1
  set V : Set (ℝ × ℝ) := {p | |p.1| < Ta.width} ∩ a.strip ⁻¹' Tb.dom
  have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage (fun p hp =>
      (a.contMDiffAt_strip (Ta.abs_lt_log hp)).continuousAt.continuousWithinAt)
    (isOpen_lt continuous_fst.abs continuous_const) Tb.isOpen_dom
  set F : ℝ × ℝ → ℝ := fun p => Tb.radial (a.strip p)
  have hF : ∀ p ∈ V, ContDiffAt ℝ ∞ F p := fun p hp => contMDiffAt_iff_contDiffAt.1
    ((Tb.contMDiffAt_radial hp.2).comp p (a.contMDiffAt_strip (Ta.abs_lt_log hp.1)))
  set f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, F p)
  have hf : ∀ p ∈ V, ContDiffAt ℝ ∞ f p := fun p hp => contDiffAt_fst.prodMk (hF p hp)
  have hF0 : F p₀ = 0 := by
    show Tb.radial (a.strip p₀) = 0
    rw [heq, (Tb.strip_mem hw).2]
  set D := fderiv ℝ F p₀
  have hD : D (0, 1) ≠ 0 := by
    have hh := ((hF p₀ ⟨hp₀, hdom⟩).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq y ((hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y)) rfl
    rw [← hh.deriv]
    exact (Tb.deriv_radial_ne_zero hab.symm heq.symm).2
  have hi : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simpa using hv1) (by simp)
    have h3 : D v = 0 := hv2
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hD] at h3
    exact Prod.ext hv1 h3
  have hbij : Bijective (fderiv ℝ f p₀) := by
    rw [DifferentiableAt.fderiv_prodMk differentiableAt_fst
      ((hF p₀ ⟨hp₀, hdom⟩).differentiableAt (by simp)), fderiv_fst]
    exact ⟨hi, LinearMap.injective_iff_surjective.1
      (show Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D).toLinearMap from hi)⟩
  obtain ⟨d, hdp, hdf⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ)) (x := p₀))
    (eventually_of_mem (hV.mem_nhds ⟨hp₀, hdom⟩) fun p hp => (hf p hp).contMDiffAt)
    (by rw [mfderiv_eq_fderiv]; exact hbij)
  set Φ := d.toOpenPartialHomeomorph.restrOpen V hV
  have hΦ : ∀ p ∈ Φ.source, Φ p = f p := fun p hp => (hdf hp.1).symm
  have hmem : p₀ ∈ Φ.source := ⟨hdp, hp₀, hdom⟩
  have hzero : Φ p₀ = (0, 0) := (hΦ p₀ hmem).trans (Prod.ext rfl hF0)
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Φ.target := hzero ▸ Φ.map_source hmem
  refine ⟨Φ, hmem, h00, hzero, fun p hp => ⟨hp.2.1, hp.2.2, hΦ p hp⟩,
    (d.symm.contMDiffOn.mono fun x hx => hx.1).contDiffOn, ?_⟩
  have hbw : ContinuousAt b.strip (0, w) :=
    (b.contMDiffAt_strip (Tb.abs_lt_log hw)).continuousAt
  have hda : b.strip (0, w) ∈ Ta.dom := heq ▸ (Ta.strip_mem hp₀).1
  have hcoord : ContinuousAt (fun q => (Ta.radial (b.strip q), Ta.angle y (b.strip q))) (0, w) :=
    ((Ta.contMDiffAt_radial hda).continuousAt.comp hbw).prodMk
      (ContinuousAt.comp (g := Ta.angle y)
        (show ContinuousAt (Ta.angle y) (b.strip (0, w)) from
          heq ▸ (Ta.contMDiffAt_angle y).continuousAt) hbw)
  have hval : (Ta.radial (b.strip (0, w)), Ta.angle y (b.strip (0, w))) = p₀ := by
    rw [← heq, (Ta.strip_mem hp₀).2, Ta.angle_strip]
  filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hw,
    hbw.eventually_mem (Ta.isOpen_dom.mem_nhds hda),
    hcoord.eventually_mem (Φ.open_source.mem_nhds (hval.symm ▸ hmem))] with q hq hqd hqs
  set p := (Ta.radial (b.strip q), Ta.angle y (b.strip q))
  have hp : a.strip p = b.strip q :=
    Ta.strip_angle hqd (b.map_strip (Tb.abs_lt_log hq)) y
  have hΦp : Φ p = (Ta.radial (b.strip q), q.1) := by
    rw [hΦ p hqs]
    refine Prod.ext rfl ?_
    show Tb.radial (a.strip p) = q.1
    rw [hp, (Tb.strip_mem hq).2]
  refine ⟨hq, hqd, hΦp ▸ Φ.map_source hqs, ?_⟩
  rw [← hΦp, Φ.left_inv hqs, hp]

end Band.Tube

end WaldhausenSphere

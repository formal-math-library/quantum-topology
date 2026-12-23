/-
A positive plane at the crossing of a handle of the standard surface, and side charts over planes.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.SphereLevel
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscOrientation
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.BandSign
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleCrossing
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The crossing of a handle with its sign

Over the top of the circle round a hole the horizontal coordinates orient the standard surface.
The circle, run towards smaller abscissae, and the curve across the hole, run towards the axis,
are there the axes of an embedded plane, and this plane is positive.  Over a positive plane in the
surface of a setting the collar gives a chart of the sphere with the sides as half spaces.

## Main results

* `ConjectureProofs.Semiclassical.exists_positiveHandlePlane`: the plane.
* `ConjectureProofs.Semiclassical.exists_sideChart`: the chart.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace ConjectureProofs.Semiclassical

open Canon Canon.HandlebodyProfile Canon.StandardSurface Canon.RegularFunction
open Canon.Skein.Torus (planeOrientation planeManifoldOrientation preservesOrientation_of_det)

variable {g k : ℕ}

/-- A function with positive derivative at a point takes larger values after it, smaller ones
before. -/
theorem eventually_mul_pos {h : ℝ → ℝ} {d : ℝ} (hh : HasDerivAt h d 0) (hd : 0 < d) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < (h r - h 0) * r := by
  have := (hasDerivAt_iff_tendsto_slope.1 hh).eventually (eventually_gt_nhds hd)
  rw [eventually_nhdsWithin_iff] at this
  filter_upwards [this] with r hr hr0
  have h1 := hr hr0
  rw [slope_def_field, sub_zero] at h1
  have h2 : (h r - h 0) * r = (h r - h 0) / r * (r * r) := by field_simp
  rw [h2]
  exact mul_pos h1 (mul_self_pos.2 hr0)

/-- Over the band across a hole the horizontal coordinates preserve orientation where the band is
above the middle plane. -/
theorem preservesOrientationAt_plane_arcBand (hk : k < g) {t : ℝ}
    (hz : 0 < incl (arcBand g k true (t, 0)) 2) :
    PreservesOrientationAt (StandardCollar.orientation g) planeManifoldOrientation plane
      (arcBand g k true (t, 0)) := by
  set f : ℝ × ℝ → ℝ × ℝ := fun u => (arcAbscissa k u.2, arcMiddle g k (arcAbscissa k u.2) +
    arcRadius g k (arcAbscissa k u.2) * Real.cos (2 * Real.pi * u.1)) with hf
  have hb := isAnnularBand_arcBand (g := g) hk true
  have hfe : plane ∘ arcBand g k true = f := funext fun u => by
    simp [hf, plane, incl_arcBand hk, arcPoint, arcPlane, sign]
  have hfd : DifferentiableAt ℝ f (t, 0) := by
    rw [← hfe]
    exact ((contMDiff_plane.comp hb.contMDiff).contDiff.differentiable (by simp)) _
  set R := arcRadius g k (arcAbscissa k 0)
  have hsin : 0 < R * Real.sin (2 * Real.pi * t) := by
    simp [incl_arcBand hk, arcPoint] at hz
    exact pos_of_mul_pos_left hz (Real.sqrt_nonneg _)
  refine PreservesOrientationAt.of_comp_right (isOrientationPreserving_arcBand_true hk (t, 0)) ?_
    (contMDiff_plane.mdifferentiableAt (by simp)) (hb.contMDiff.mdifferentiableAt (by simp))
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
    planeOrientation planeOrientation
  rw [differential, mfderiv_eq_fderiv, hfe]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set L := fderiv ℝ f (t, 0)
  have hx : HasDerivAt (fun x : ℝ => f (x, 0)) (L (1, 0)) t :=
    hfd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
  have hx' : HasDerivAt (fun x : ℝ => f (x, 0))
      (0, -(R * Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t := by
    refine HasDerivAt.prodMk (hasDerivAt_const t (arcAbscissa k (0 : ℝ))) ?_
    refine (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos.const_mul
      R)).const_add (arcMiddle g k (arcAbscissa k (0 : ℝ)))).congr_deriv ?_
    ring
  have hy : (L (0, 1)).1 = 1 / Real.pi := by
    have h1 := (hasFDerivAt_fst (p := f (t, 0))).comp_hasDerivAt (0 : ℝ)
      (hfd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ))))
    exact h1.unique ((((Real.hasDerivAt_arctan 0).div_const Real.pi)).const_add _ |>.congr_deriv
      (by simp))
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hx.unique hx', hy]
  positivity

/-- The plane of space with centre `(c, y)` turned upside down and squeezed, bent along the circle
of radius `y` about `(c, 0)`. -/
def bentPlane (c y ε : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (c - ε * Real.arctan q.1,
    √(y ^ 2 - (ε * Real.arctan q.1) ^ 2) - ε * Real.arctan q.2)

theorem bentPlane_zero {c y ε : ℝ} (hy : 0 ≤ y) : bentPlane c y ε (0, 0) = (c, y) := by
  simp [bentPlane, Real.sqrt_sq hy]

theorem isOpenEmbedding_bentPlane (c y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsOpenEmbedding (bentPlane c y ε) := by
  let S : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (c - q.1, √(y ^ 2 - q.1 ^ 2) - q.2)
      invFun := fun q => (c - q.1, √(y ^ 2 - (c - q.1) ^ 2) - q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let M : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ ε hε.ne'
  have hA : IsOpenEmbedding fun x : ℝ => ε * Real.arctan x :=
    M.isOpenEmbedding.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding)
  exact S.isOpenEmbedding.comp (hA.prodMap hA)

/-- **The positive plane of a crossing.**  Where the circle round a hole meets the curve across
it, the two, read from there, run forwards along the axes of an open plane that is positive at
its centre. -/
theorem exists_positiveHandlePlane (hk : k < g)
    {γ η : SimpleClosedCurve (𝓡 2) (Surface g)} {u t : ℝ}
    (hγ : ∀ r, γ r = arcCurve g true hk (r + t))
    (hη : ∀ r, η r = rangeCurve g k.lt_succ_self hk (r + u)) (h0 : γ 0 = η 0) :
    ∃ f : ℝ × ℝ → Surface g, IsOpenEmbedding f ∧ f (0, 0) = γ 0 ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (0, 0) ∧
      PreservesOrientationAt planeManifoldOrientation (StandardCollar.orientation g) f (0, 0) ∧
      ∀ᶠ r : ℝ in 𝓝 0, r ≠ 0 →
        (∃ v : ℝ, 0 < v * r ∧ η r = f (v, 0)) ∧ ∃ v : ℝ, 0 < v * r ∧ γ r = f (0, v) := by
  set c : ℝ := holeAbscissa k
  set M := middleRadius k (k + 1)
  have hM : 0 < M :=
    lt_of_le_of_lt (abs_nonneg _) (abs_centreBetween_sub_lt le_rfl k.lt_succ_self)
  have hc : centreBetween k (k + 1) = c := by
    simp only [centreBetween, c, holeAbscissa]
    push_cast
    ring
  set R := arcRadius g k c
  set Y := arcMiddle g k c
  have habs : arcAbscissa k 0 = c := by simp [arcAbscissa, c]
  -- the coordinates of the two curves
  have hγi : ∀ r, incl (γ r) = arcPoint g k true (r + t, 0) := fun r => by
    rw [hγ]; exact incl_arcBand hk true _
  have hηi : ∀ r, incl (η r) = rangePoint g k (k + 1) (r + u) := fun r => by
    rw [hη]; exact incl_rangeCurve _ _ _
  have hγp : ∀ r, plane (γ r) = (c, Y + R * Real.cos (2 * Real.pi * (r + t))) := fun r => by
    simp [plane, hγi, arcPoint, arcPlane, habs, sign, Y, R]
  have hηp : ∀ r, plane (η r) = (c - M * Real.cos (2 * Real.pi * (r + u)),
      -(M * Real.sin (2 * Real.pi * (r + u)))) := fun r => by
    simp [plane, hηi, rangePoint, rangePlane, hc, M]
  have h0' : plane (γ 0) = plane (η 0) := by rw [h0]
  rw [hγp, hηp, Prod.mk.injEq] at h0'
  have hcos : Real.cos (2 * Real.pi * (0 + u)) = 0 := by
    have := h0'.1
    exact (mul_eq_zero.1 (by linarith)).resolve_left hM.ne'
  have hypos : 0 < Y + R * Real.cos (2 * Real.pi * (0 + t)) := by
    have := (arcPlane_mem hk ((0 + t, 0) : ℝ × ℝ)).2.1
    simpa [arcPlane, habs, Y, R] using this
  have hsu : Real.sin (2 * Real.pi * (0 + u)) = -1 := by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * (0 + u))
    rw [hcos] at h
    have h' : Real.sin (2 * Real.pi * (0 + u)) < 0 := by
      rw [h0'.2] at hypos
      nlinarith
    nlinarith
  have hy : Y + R * Real.cos (2 * Real.pi * (0 + t)) = M := by rw [h0'.2, hsu]; ring
  have hz : 0 < incl (γ 0) 2 := by
    rw [h0, hηi]
    simp [rangePoint, profile_rangePlane_pos k.lt_succ_self hk]
  have hst : 0 < R * Real.sin (2 * Real.pi * (0 + t)) := by
    have h := hz
    rw [hγi] at h
    simp [arcPoint, habs] at h ⊢
    exact pos_of_mul_pos_left h (Real.sqrt_nonneg _)
  -- a neighbourhood in the open region
  have hfac : ∀ j, 0 < factor g j !₂[c, M, 0] := by
    intro j
    have h := inRegion_plane (γ 0) j
    rw [hγp, hy] at h
    refine h.lt_of_ne fun e => ?_
    have h2 := sq_height (γ 0)
    have hp : profile g (incl (γ 0)) = profile g !₂[c, M, 0] := by
      have h3 := hγp 0
      simp only [plane, hy, Prod.mk.injEq] at h3
      exact profile_congr (by simp [h3.1]) (by simp [h3.2])
    rw [hp, profile_eq_zero (k := j) e.symm] at h2
    nlinarith
  set W : Set (ℝ × ℝ) := {w | ∀ j, 0 < factor g j !₂[w.1, w.2, 0]}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
    exact (contDiff_factor g j).continuous.comp (by fun_prop)
  have hWm : (c, M) ∈ W := hfac
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW _ hWm
  have hsq : ContinuousAt (fun x : ℝ => √(M ^ 2 - x ^ 2)) 0 := by fun_prop
  obtain ⟨δ', hδ', hnear⟩ := Metric.continuousAt_iff.1 hsq (δ / 4) (by positivity)
  set ε := min (min δ' (δ / 4)) M / 4
  have hε : 0 < ε := by positivity
  have hεa : ∀ x, |ε * Real.arctan x| < min (min δ' (δ / 4)) M := fun x => by
    have : |Real.arctan x| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four],
        by linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]⟩
    rw [abs_mul, abs_of_pos hε]
    have hm : 0 < min (min δ' (δ / 4)) M := by positivity
    have h2 := mul_lt_mul_of_pos_left this hε
    simp only [ε] at h2 ⊢
    linarith
  set P := bentPlane c M ε
  have hPW : ∀ q, P q ∈ W := fun q => hball <| by
    have h1 := (hεa q.1).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := (hεa q.2).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 := hnear (x := ε * Real.arctan q.1)
      (by
        rw [Real.dist_eq, sub_zero]
        exact (hεa q.1).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    simp [Real.dist_eq, Real.sqrt_sq hM.le] at h3
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [P, bentPlane, Real.dist_eq]
    constructor
    · rw [sub_sub_cancel_left, abs_neg]
      linarith
    · rw [sub_right_comm]
      exact (abs_sub _ _).trans_lt (by linarith)
  have hPR : ∀ q, InRegion g (P q) := fun q j => (hPW q j).le
  have hpos : ∀ q, 0 < profile g !₂[(P q).1, (P q).2, 0] := fun q =>
    profile_pos_iff.2 (hPW q)
  set f := fun q => lift g true (P q)
  have hfi : ∀ q, incl (f q) = !₂[(P q).1, (P q).2, √(profile g !₂[(P q).1, (P q).2, 0])] :=
    fun q => by simp [f, incl_lift true (hPR q), sign]
  have hfp : ∀ q, plane (f q) = P q := fun q => by simp [plane, hfi]
  have hfc : Continuous f := continuous_lift true
    ((isOpenEmbedding_bentPlane c M hε).continuous) hPR
  have hemb : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap hfc (fun a b e => ?_) fun O hO => ?_
    · exact (isOpenEmbedding_bentPlane c M hε).injective ((hfp a).symm.trans (e ▸ hfp b))
    · have e : f '' O = {p | 0 < incl p 2} ∩ plane ⁻¹' (P '' O) := by
        ext p
        refine ⟨?_, ?_⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨by simp [hfi, hpos q], ⟨q, hq, (hfp q).symm⟩⟩
        · rintro ⟨hp, q, hq, hqp⟩
          refine ⟨q, hq, ?_⟩
          show lift g true (P q) = p
          rw [hqp, lift_plane (by simpa [sign] using hp.le)]
      rw [e]
      exact (isOpen_lt continuous_const ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp
        isEmbedding_incl.continuous)).inter
          (((isOpenEmbedding_bentPlane c M hε).isOpenMap O hO).preimage continuous_plane)
  -- the plane is smooth and positive at the centre
  have hP0 : P (0, 0) = (c, M) := bentPlane_zero hM.le
  have hatn : ∀ {p : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ p → ContDiff ℝ ∞ fun q => ε * Real.arctan (p q) :=
    fun hp => contDiff_const.mul (Real.contDiff_arctan.comp hp)
  have hPd : ContDiff ℝ ∞ P := by
    refine (contDiff_const.sub (hatn contDiff_fst)).prodMk
      (ContDiff.sub (ContDiff.sqrt (contDiff_const.sub ((hatn contDiff_fst).pow 2)) fun q => ?_)
        (hatn contDiff_snd))
    refine (sub_pos.2 ?_).ne'
    have h := (hεa q.1).trans_le (min_le_right _ _)
    rw [← sq_abs (ε * Real.arctan q.1)]
    exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
  have hfd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (0, 0) := by
    refine (contMDiff_of_incl ?_).contMDiffAt
    have hspace : ∀ {a b d : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ d →
        ContDiff ℝ ∞ fun q => (!₂[a q, b q, d q] : Space) := fun ha hb hd =>
      contDiff_piLp' 2 fun l => by
        fin_cases l
        · simpa using ha
        · simpa using hb
        · simpa using hd
    have hprof : ContDiff ℝ ∞ (fun q => profile g !₂[(P q).1, (P q).2, 0]) :=
      (contDiff_profile g).comp (hspace hPd.fst hPd.snd contDiff_const)
    rw [show incl ∘ f = fun q => !₂[(P q).1, (P q).2, √(profile g !₂[(P q).1, (P q).2, 0])] from
      funext hfi]
    exact (hspace hPd.fst hPd.snd (hprof.sqrt fun q => (hpos q).ne')).contMDiff
  have hf0 : f (0, 0) = γ 0 := by
    show lift g true (P (0, 0)) = γ 0
    rw [hP0, show (c, M) = plane (γ 0) by rw [hγp, hy], lift_plane (by simpa [sign] using hz.le)]
  have hPD : HasFDerivAt P ((-ε) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) := by
    have ha : ∀ p : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun q => ε * Real.arctan (p q)) (ε • p) (0, 0) :=
      fun p => by
        have h := ((Real.hasDerivAt_arctan (p (0, 0))).comp_hasFDerivAt (0, 0)
          p.hasFDerivAt).const_mul ε
        simpa [Function.comp_def, Prod.mk_zero_zero] using h
    have h1 := ha (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h2 := ha (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have h3 : HasFDerivAt (fun q : ℝ × ℝ => √(M ^ 2 - (ε * Real.arctan q.1) ^ 2))
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
      have h := (((h1.pow 2).const_sub (M ^ 2)).sqrt (by simp [hM.ne']))
      simpa using h
    refine ((h1.const_sub c).prodMk (h3.sub h2)).congr_fderiv ?_
    ext <;> simp
  have hor : PreservesOrientationAt planeManifoldOrientation (StandardCollar.orientation g) f
      (0, 0) := by
    have hp : PreservesOrientationAt (StandardCollar.orientation g) planeManifoldOrientation plane
        (f (0, 0)) := by
      rw [hf0, hγ]
      refine preservesOrientationAt_plane_arcBand hk ?_
      have h := hz
      rw [hγ] at h
      exact h
    refine hp.of_comp_left ?_ (contMDiff_plane.mdifferentiableAt (by simp))
      (hfd.mdifferentiableAt (by simp))
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
      planeOrientation planeOrientation
    rw [differential, mfderiv_eq_fderiv, show plane ∘ f = P from funext hfp, hPD.fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp [hε.ne', sq_pos_iff]
  refine ⟨f, hemb, hf0, hfd.mdifferentiableAt (by simp), hor, ?_⟩
  -- the curves along the axes
  have hlin : ∀ a : ℝ, HasDerivAt (fun r : ℝ => 2 * Real.pi * (r + a)) (2 * Real.pi) 0 := fun a =>
    (((hasDerivAt_id (0 : ℝ)).add_const a).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
  have hηh : HasDerivAt (fun r => M * Real.cos (2 * Real.pi * (r + u))) (M * (2 * Real.pi)) 0 :=
    ((hlin u).cos.const_mul M).congr_deriv (by rw [hsu]; ring)
  have hγh : HasDerivAt (fun r => -(R * Real.cos (2 * Real.pi * (r + t))))
      (R * Real.sin (2 * Real.pi * (0 + t)) * (2 * Real.pi)) 0 :=
    ((hlin t).cos.const_mul R).neg.congr_deriv (by ring)
  have hsmall : ∀ {h : ℝ → ℝ}, ContinuousAt h 0 → h 0 = 0 → ∀ᶠ r in 𝓝 0, |h r / ε| < 1 :=
    fun {h} hh h0 => ((hh.div_const ε).abs).eventually (eventually_lt_nhds (by simp [h0]))
  have hsn : ∀ᶠ r in 𝓝 (0 : ℝ), Real.sin (2 * Real.pi * (r + u)) < 0 := by
    exact (show ContinuousAt (fun r => Real.sin (2 * Real.pi * (r + u))) 0 by fun_prop).tendsto
      |>.eventually (eventually_lt_nhds (by rw [hsu]; norm_num))
  have hzη : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < incl (η r) 2 ∧ 0 < incl (γ r) 2 := by
    have hc : ∀ δ : SimpleClosedCurve (𝓡 2) (Surface g),
        ContinuousAt (fun r => incl (δ r) 2) 0 := fun δ =>
      (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp isEmbedding_incl.continuous).comp
        δ.contMDiff_toFun.continuous).continuousAt
    exact ((hc η).eventually (eventually_gt_nhds (h0.symm ▸ hz : (0 : ℝ) < incl (η 0) 2))).and
      ((hc γ).eventually (eventually_gt_nhds hz))
  filter_upwards [eventually_mul_pos hηh (by positivity),
    eventually_mul_pos hγh (mul_pos hst (by positivity)), hsn, hzη,
    hsmall hηh.continuousAt (by rw [hcos, mul_zero]),
    hsmall (h := fun r => M - (Y + R * Real.cos (2 * Real.pi * (r + t))))
      (by fun_prop) (by rw [hy, sub_self])] with r h1 h2 hs hzr ha hb hr
  have hatan : ∀ {x : ℝ}, |x / ε| < 1 → ε * Real.arctan (Real.tan (x / ε)) = x := fun {x} hx => by
    obtain ⟨hl, hu⟩ := abs_lt.1 hx
    rw [Real.arctan_tan (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]
    field_simp
  have hsign : ∀ {x : ℝ}, |x / ε| < 1 → 0 < x * r → 0 < Real.tan (x / ε) * r := fun {x} hx h => by
    obtain ⟨hl, hu⟩ := abs_lt.1 hx
    rcases lt_or_gt_of_ne hr with hr' | hr'
    · refine mul_pos_of_neg_of_neg (Real.tan_neg_of_neg_of_pi_div_two_lt ?_
        (by linarith [Real.two_le_pi])) hr'
      exact div_neg_of_neg_of_pos (by nlinarith) hε
    · refine mul_pos (Real.tan_pos_of_pos_of_lt_pi_div_two ?_ (by linarith [Real.two_le_pi])) hr'
      exact div_pos (by nlinarith) hε
  have key : ∀ {δ : SimpleClosedCurve (𝓡 2) (Surface g)} {q : ℝ × ℝ}, 0 < incl (δ r) 2 →
      plane (δ r) = P q → δ r = f q := fun {δ} {q} h e => by
    show _ = lift g true (P q)
    rw [← e, lift_plane (by simpa [sign] using h.le)]
  constructor
  · refine ⟨_, hsign ha (by have := h1 hr; rwa [hcos, mul_zero, sub_zero] at this), key hzr.1 ?_⟩
    rw [hηp]
    simp only [P, bentPlane, hatan ha, Real.arctan_zero, mul_zero, sub_zero]
    have e : M ^ 2 - (M * Real.cos (2 * Real.pi * (r + u))) ^ 2 =
        (-(M * Real.sin (2 * Real.pi * (r + u)))) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (r + u))]
    rw [e, Real.sqrt_sq (by nlinarith)]
  · refine ⟨_, hsign hb (by
      have e := h2 hr
      rw [← hy]
      linarith), key hzr.2 ?_⟩
    rw [hγp]
    simp [P, bentPlane, hatan hb, Real.sqrt_sq hM.le]

/-- **A side chart over a positive plane.**  Over a plane in the surface of a setting that is
positive at a point the collar is a chart of the sphere that keeps orientation, with the lower
side as the lower half space. -/
theorem exists_sideChart (s : LayeredSetting g) {f : ℝ × ℝ → s.surface.carrier}
    (hf : IsOpenEmbedding f) (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (0, 0))
    (hpos : PreservesOrientationAt planeManifoldOrientation s.surface.orientation f (0, 0)) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → orientedSphereThree.carrier, IsOpenEmbedding φ ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) orientedSphereThree.orientation
        φ ∧
      φ ⁻¹' closure (sphereSide s) = {v | v 2 ≤ 0} ∧ φ ⁻¹' (sphereSide s)ᶜ = {v | 0 ≤ v 2} ∧
      ∀ a b, φ !₂[a, b, 0] = (levelHomeomorph s (f (a, b)) : SphereThree) := by
  have : IsManifold (𝓡 3) 1 orientedSphereThree.carrier := .of_le (n := ∞) (by simp)
  have hV := isSideCollar_sphereSide s
  set C : s.surface.carrier × ℝ → orientedSphereThree.carrier := toSphereThree ∘ s.collar.toFun
  have hC : IsOpenEmbedding C := IsLocalDiffeomorph.isOpenEmbedding hV.isLocalDiffeomorph
    hV.injective
  let toPlane : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).prod
      (EuclideanSpace.proj (2 : Fin 3))
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
    ({ toFun := toPlane
       invFun := fun q => !₂[q.1.1, q.1.2, q.2]
       map_add' := toPlane.map_add
       map_smul' := toPlane.map_smul
       left_inv := fun v => by ext i; fin_cases i <;> simp [toPlane]
       right_inv := fun q => by simp [toPlane] } :
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ).toContinuousLinearEquiv
  have hL0 : L 0 = ((0, 0), 0) := L.map_zero
  have hcomp : IsOpenEmbedding fun v => C (Prod.map f id (L v)) :=
    hC.comp ((hf.prodMap IsOpenEmbedding.id).comp L.toHomeomorph.isOpenEmbedding)
  have hCd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (f (0, 0), (0 : ℝ)) :=
    hV.isLocalDiffeomorph.mdifferentiable (by simp) _
  have hCo : PreservesOrientationAt (s.surface.orientation.prod ManifoldOrientation.real)
      orientedSphereThree.orientation C (f (0, 0), (0 : ℝ)) :=
    PreservesOrientationAt.comp (P := orientedSphereThree.carrier) (g := toSphereThree)
      (o' := standardOrientation 3)
      (preservesOrientationAt_toSphereThree _) (s.preservesOrientation _)
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (s.collar.isLocalDiffeomorph.mdifferentiable (by simp) _)
  have hLm : ∀ v, HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) L v
      (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ) := fun v => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact L.hasFDerivAt.hasMFDerivAt
  have hRm : ∀ q, HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) L.symm q
      (L.symm : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun q => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact L.symm.hasFDerivAt.hasMFDerivAt
  have hR : PreservesOrientationAt (planeManifoldOrientation.prod ManifoldOrientation.real)
      (standardOrientation 3) L.symm ((0, 0), (0 : ℝ)) := by
    show PreservesOrientation (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) L.symm
      ((0, 0), (0 : ℝ))).toLinearMap (prodOrientation planeOrientation realOrientation)
      (euclideanOrientation 3)
    rw [differential, (hRm _).mfderiv]
    refine preservesOrientation_of_det _ ?_
    simp [L, Matrix.det_fin_three]
  have hLo : PreservesOrientationAt (standardOrientation 3)
      (planeManifoldOrientation.prod ManifoldOrientation.real) L 0 := by
    refine PreservesOrientationAt.of_comp_left (g := L.symm) (by rw [hL0]; exact hR) ?_
      (hRm _).mdifferentiableAt (hLm _).mdifferentiableAt
    have e : (L.symm : _ → _) ∘ L = id := funext L.symm_apply_apply
    rw [e]
    exact preservesOrientationAt_id _
  have hprod : PreservesOrientationAt (planeManifoldOrientation.prod ManifoldOrientation.real)
      (s.surface.orientation.prod ManifoldOrientation.real) (Prod.map f id) (L 0) := by
    rw [hL0]
    exact hpos.prodMap (preservesOrientationAt_id _) hd mdifferentiableAt_id
  have hpd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map f id) (L 0) := by
    rw [hL0]
    exact hd.prodMap mdifferentiableAt_id
  have hin : PreservesOrientationAt (standardOrientation 3)
      (s.surface.orientation.prod ManifoldOrientation.real) (Prod.map f id ∘ L) 0 :=
    hprod.comp hLo hpd (hLm _).mdifferentiableAt
  have hind : MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map f id ∘ L) 0 :=
    hpd.comp 0 (hLm _).mdifferentiableAt
  have e0 : (Prod.map f id ∘ L) 0 = (f (0, 0), (0 : ℝ)) := by simp [hL0]
  have hφo : PreservesOrientationAt (standardOrientation 3) orientedSphereThree.orientation
      (C ∘ (Prod.map f id ∘ L)) 0 :=
    PreservesOrientationAt.comp (e0.symm ▸ hCo) hin (e0.symm ▸ hCd) hind
  refine ⟨C ∘ (Prod.map f id ∘ L), hcomp, ?_, ?_, ?_, fun a b => ?_⟩
  · exact isTopologicallyOrientationPreserving_of_at hcomp.continuous hcomp.injective
      (hφo.isTopologicallyOrientationPreservingAt hcomp.continuous
        ((e0.symm ▸ hCd).comp 0 hind) hφo.bijective)
  · ext v
    refine not_iff_not.1 ((hV.mem_compl_closure_iff (f ((L v).1)) (L v).2).trans ?_)
    exact not_le.symm
  · ext v
    refine (not_congr (hV.mem_iff (f ((L v).1)) (L v).2)).trans ?_
    exact not_lt
  · rw [coe_levelHomeomorph]
    rfl

end ConjectureProofs.Semiclassical

end

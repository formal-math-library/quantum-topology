/-
Existence of functions cutting out a slice disc.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.MeridianClass
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# Existence of cut functions

The class dual to the meridian in the first cohomology of the complement of the plane of a conical
tube is that of a smooth map to the circle; changed by the exponential of a real function near
the plane it becomes the direction of the fibre coordinate, and times a modulus it extends over
the plane.  Composed with a radial squeeze it is constant on the rays off a smaller ball.

## Main results

* `Knot.ConicalTube.nonempty_cutFunction`: cut functions exist.
-/

open Set Metric Function Filter CategoryTheory AlgebraicTopology SingularHomology
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Knot.ConicalTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : ConicalTube K)

theorem contDiffOn_symm :
    ContDiffOn ℝ ∞ T.openPartialHomeomorph.symm T.openPartialHomeomorph.target := by
  intro y hy
  set e := T.openPartialHomeomorph
  have hq : e.symm y ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) 1 := e.map_target hy
  have hd := (T.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hq))
  refine (e.contDiffAt_symm (f₀' := (LinearEquiv.ofBijective
    (fderiv ℝ T.toFun (e.symm y)).toLinearMap (T.bijective_fderiv _ hq)).toContinuousLinearEquiv)
    hy ?_ hd).contDiffWithinAt
  exact (hd.differentiableAt (by simp)).hasFDerivAt

/-- A closed tube is closed. -/
theorem isClosed_image_closedBall {r : ℝ} (hr : r < 1) :
    IsClosed (T.toFun '' (univ ×ˢ closedBall (0 : ℂ) r)) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have hcpt : IsCompact (T.toFun '' (closedBall (0 : ℂ) (‖y‖ + 2) ×ˢ closedBall (0 : ℂ) r)) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (T.contDiffOn.continuousOn.mono (prod_mono (subset_univ _) (closedBall_subset_ball hr)))
  refine image_mono (prod_mono (subset_univ _) subset_rfl) (hcpt.isClosed.closure_subset
    (closure_mono ?_ (mem_closure_iff_nhds.2 fun t ht => ?_ :
      y ∈ closure (T.toFun '' (univ ×ˢ closedBall (0 : ℂ) r) ∩ ball 0 (‖y‖ + 1)))))
  · rintro _ ⟨⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩, hy'⟩
    refine ⟨(z, w), ⟨mem_closedBall_zero_iff.2 ?_, hw⟩, rfl⟩
    rcases le_or_gt ‖z‖ 1 with h | h
    · linarith [norm_nonneg y]
    · have h' := mem_ball_zero_iff.1 hy'
      rw [T.norm_apply (by linarith [T.δ_pos]) ((mem_closedBall_zero_iff.1 hw).trans_lt hr)] at h'
      linarith
  · obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 hy _
      (inter_mem ht (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one ‖y‖))))
    exact ⟨x, hx1.1, hx2, hx1.2⟩

/-- The punctured tube, as a space. -/
abbrev PuncturedTube : Type := ↥{q : ℂ × ℂ | 0 < ‖q.2‖ ∧ ‖q.2‖ < 1}

/-- The direction of the fibre coordinate. -/
def tubeDirection : C(PuncturedTube, Circle) :=
  ⟨fun q => ⟨q.1.2 / (‖q.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self q.2.1.ne'])⟩,
    ((continuous_snd.comp continuous_subtype_val).div₀ (Complex.continuous_ofReal.comp
      (continuous_snd.comp continuous_subtype_val).norm)
        fun q => Complex.ofReal_ne_zero.2 q.2.1.ne').subtype_mk _⟩

theorem isOpen_puncturedTube : IsOpen {q : ℂ × ℂ | 0 < ‖q.2‖ ∧ ‖q.2‖ < 1} :=
  (isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- The punctured tube is homotopy equivalent to the circle of radius one quarter in one fibre. -/
def puncturedTubeEquiv : ContinuousMap.HomotopyEquiv PuncturedTube Circle where
  toFun := tubeDirection
  invFun := ⟨fun a => ⟨(0, (a : ℂ) / 4), by
    simp only [mem_ofPred_eq, norm_div, Circle.norm_coe]; norm_num⟩, by fun_prop⟩
  left_inv := ⟨
    { toFun := fun p => ⟨((p.1 : ℝ) • p.2.1.1,
          ((1 - (p.1 : ℝ)) / (4 * ‖p.2.1.2‖) + p.1) • p.2.1.2), by
        obtain ⟨t, ⟨⟨z, w⟩, hw0, hw1⟩⟩ := p
        have h0 := t.2.1
        have h1 := t.2.2
        have hn : ‖((1 - (t : ℝ)) / (4 * ‖w‖) + t) • w‖ = (1 - (t : ℝ)) / 4 + t * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by
            have : 0 ≤ (1 - (t : ℝ)) / (4 * ‖w‖) := div_nonneg (by linarith) (by positivity)
            linarith)]
          field_simp
        simp only [mem_ofPred_eq, hn]
        refine ⟨?_, ?_⟩
        · rcases h1.lt_or_eq with h | h
          · nlinarith
          · rw [h]; simpa using hw0
        · nlinarith⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
        exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div₀
          (continuous_const.mul (by fun_prop)) fun p =>
            mul_ne_zero four_ne_zero p.2.2.1.ne').add
              (continuous_subtype_val.comp continuous_fst)).smul (by fun_prop)
      map_zero_left := fun q => by
        refine Subtype.ext (Prod.ext (by simp) ?_)
        show ((1 - ((0 : unitInterval) : ℝ)) / (4 * ‖q.1.2‖) + ((0 : unitInterval) : ℝ)) • q.1.2 =
          (q.1.2 / (‖q.1.2‖ : ℂ)) / 4
        simp only [Icc.coe_zero, sub_zero, add_zero, Complex.real_smul]
        push_cast
        ring
      map_one_left := fun q => Subtype.ext (Prod.ext (by simp) (by simp)) }⟩
  right_inv := by
    have h : tubeDirection.comp ⟨fun a : Circle => (⟨(0, (a : ℂ) / 4), by
        simp only [mem_ofPred_eq, norm_div, Circle.norm_coe]; norm_num⟩ : PuncturedTube),
          by fun_prop⟩ = ContinuousMap.id Circle := by
      ext a
      show ((a : ℂ) / 4) / (‖(a : ℂ) / 4‖ : ℂ) = (a : ℂ)
      rw [norm_div, Circle.norm_coe]
      norm_num
      ring
    exact h ▸ ContinuousMap.Homotopic.refl _

/-- A continuous real logarithm of a smooth function of modulus one is smooth. -/
theorem contDiffAt_of_exp_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℂ}
    {g : V → ℝ} {x : V} (hf : ContDiffAt ℝ ∞ f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, f y = Complex.exp (2 * π * g y * Complex.I)) : ContDiffAt ℝ ∞ g x := by
  have hx : f x = Complex.exp (2 * π * g x * Complex.I) := h.self_of_nhds
  have hne : f x ≠ 0 := hx ▸ Complex.exp_ne_zero _
  have hdiv : ContDiffAt ℝ ∞ (fun y => f y / f x) x := by
    simpa only [div_eq_mul_inv] using hf.mul contDiffAt_const
  have hlog : ContDiffAt ℝ ∞ Complex.log (f x / f x) := by
    rw [div_self hne]
    exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  refine ((contDiffAt_const (c := g x)).add ((Complex.imCLM.contDiff.contDiffAt.comp x
    (ContDiffAt.comp x hlog hdiv)).div_const (2 * π))).congr_of_eventuallyEq ?_
  filter_upwards [h, hg.preimage_mem_nhds
    (ball_mem_nhds (g x) (show (0 : ℝ) < 1 / 2 by norm_num))] with y hy hy'
  rw [mem_preimage, mem_ball_iff_norm, Real.norm_eq_abs, abs_lt] at hy'
  have hq : f y / f x = Complex.exp (2 * π * (g y - g x : ℝ) * Complex.I) := by
    rw [hy, hx, ← Complex.exp_sub]
    push_cast
    ring_nf
  have him : (2 * π * (g y - g x : ℝ) * Complex.I : ℂ).im = 2 * π * (g y - g x) := by simp
  simp only [comp_apply, Complex.imCLM_apply]
  rw [hq, Complex.log_exp (by rw [him]; nlinarith [Real.pi_pos, hy'.1])
    (by rw [him]; nlinarith [Real.pi_pos, hy'.2]), him]
  field_simp
  ring

/-- The direction near the plane extends to a smooth phase on the complement of the plane. -/
theorem exists_phase : ∃ H : EuclideanSpace ℝ (Fin 4) → ℂ,
    ContDiffOn ℝ ∞ H (range T.plane)ᶜ ∧ (∀ y ∉ range T.plane, ‖H y‖ = 1) ∧
      ∀ z w, 0 < ‖w‖ → ‖w‖ ≤ 1 / 2 → H (T.toFun (z, w)) = w / (‖w‖ : ℂ) := by
  classical
  set e := T.openPartialHomeomorph
  set P : Set (ℂ × ℂ) := {q : ℂ × ℂ | 0 < ‖q.2‖ ∧ ‖q.2‖ < 1}
  let C : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
    ⟨(range T.plane)ᶜ, T.isClosedEmbedding_plane.isClosed_range.isOpen_compl⟩
  have hLPC : LocallyPathConnectedSpace ↥C :=
    C.isOpen.locallyPathConnectedSpace_of_chartedSpace (EuclideanSpace ℝ (Fin 4))
  have : LocallyCompactSpace ↥C := C.isOpen.locallyCompactSpace
  have : SigmaCompactSpace ↥C := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hPmem : ∀ q : PuncturedTube, T.toFun q.1 ∈ C := fun q h => by
    have := (T.apply_mem_range_plane_iff (z := q.1.1) q.2.2).1 h
    exact q.2.1.ne' (by rw [this, norm_zero])
  let pt : C(PuncturedTube, ↥C) := ⟨fun q => ⟨T.toFun q.1, hPmem q⟩,
    (T.contDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun q => ⟨mem_univ _, mem_ball_zero_iff.2 q.2.2⟩).subtype_mk _⟩
  -- a smooth map to the circle dual to the meridian
  obtain ⟨α₀, hα₀⟩ := exists_addEquiv_isWindingHom_circle
  let mer : integralH1 Circle ≃ₗ[ℤ] integralH1 ↥C :=
    LinearEquiv.ofBijective (integralH1.map T.meridian) T.bijective_map_meridian
  obtain ⟨F, hF, hFw⟩ := Manifold.exists_contMDiff_isWindingHom (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (M := ↥C) (α₀.toAddMonoidHom.comp mer.symm.toLinearMap.toAddMonoidHom)
  have hsurj : Surjective (integralH1.map puncturedTubeEquiv.invFun) :=
    integralH1.surjective_map_of_comp_homotopic_id puncturedTubeEquiv.left_inv
  have hclass : (α₀.toAddMonoidHom.comp mer.symm.toLinearMap.toAddMonoidHom).comp
      (HomologicalComplex.homologyMap (singularChainMap ℤ pt) 1).hom.toAddMonoidHom =
      α₀.toAddMonoidHom.comp
        (HomologicalComplex.homologyMap (singularChainMap ℤ tubeDirection) 1).hom.toAddMonoidHom :=
      by
    ext x
    obtain ⟨y, rfl⟩ := hsurj x
    show α₀ (mer.symm (integralH1.map pt (integralH1.map puncturedTubeEquiv.invFun y))) =
      α₀ (integralH1.map tubeDirection (integralH1.map puncturedTubeEquiv.invFun y))
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      show pt.comp puncturedTubeEquiv.invFun = T.meridian from rfl,
      show mer.symm (integralH1.map T.meridian y) = y from mer.symm_apply_apply y,
      show integralH1.map (tubeDirection.comp puncturedTubeEquiv.invFun) = _ from
        integralH1.map_eq_of_homotopic puncturedTubeEquiv.right_inv, integralH1.map_id,
      LinearMap.id_apply]
  have : PathConnectedSpace PuncturedTube := by
    have : PathConnectedSpace Circle := inferInstance
    exact puncturedTubeEquiv.pathConnectedSpace
  have : LocallyPathConnectedSpace PuncturedTube :=
    isOpen_puncturedTube.locallyPathConnectedSpace_of_chartedSpace (ℂ × ℂ)
  obtain ⟨g, hg⟩ := exists_real_lift_of_isWindingHom_eq
    (hclass ▸ hFw.comp_continuousMap pt) (hα₀.comp_continuousMap tubeDirection)
  -- the functions on four-space and on the tube
  let Fx : EuclideanSpace ℝ (Fin 4) → ℂ := fun y => if h : y ∈ C then F ⟨y, h⟩ else 0
  have hFx : ∀ y : ↥C, Fx y = F y := fun y => dif_pos y.2
  have hFs : ∀ y ∈ (C : Set (EuclideanSpace ℝ (Fin 4))), ContDiffAt ℝ ∞ Fx y := fun y hy =>
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1
      (show ContMDiffAt _ _ ∞ (fun y : ↥C => Fx y) ⟨y, hy⟩ by simpa only [hFx] using hF ⟨y, hy⟩))
  let gx : ℂ × ℂ → ℝ := fun q => if h : q ∈ P then g ⟨q, h⟩ else 0
  have hgs : ∀ q ∈ P, ContDiffAt ℝ ∞ gx q := fun q hq => by
    have hcont : ContinuousAt gx q := by
      refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
        (isOpen_puncturedTube.mem_nhds hq))
      exact g.continuous.congr fun q => (show gx q = g q from dif_pos q.2).symm
    have hq2 : q.2 ≠ 0 := norm_pos_iff.1 hq.1
    have hsm : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Fx (T.toFun p) / (p.2 / (‖p.2‖ : ℂ))) q := by
      have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Fx (T.toFun p)) q :=
        (hFs _ (hPmem ⟨q, hq⟩)).comp q (T.contDiffOn.contDiffAt ((isOpen_univ.prod
          isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_zero_iff.2 hq.2⟩))
      have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (‖p.2‖ : ℂ)) q :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp q
          ((contDiffAt_norm ℝ hq2).comp q contDiffAt_snd)
      have hn : (‖q.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.1.ne'
      simp only [div_eq_mul_inv]
      exact h1.mul ((contDiffAt_snd.mul (h2.inv hn)).inv (mul_ne_zero hq2 (inv_ne_zero hn)))
    refine contDiffAt_of_exp_eq hsm hcont ?_
    filter_upwards [isOpen_puncturedTube.mem_nhds hq] with p hp
    have h := hg ⟨p, hp⟩
    have hd : (tubeDirection ⟨p, hp⟩ : ℂ) = p.2 / (‖p.2‖ : ℂ) := rfl
    rw [show gx p = g ⟨p, hp⟩ from dif_pos hp, hFx ⟨_, hPmem ⟨p, hp⟩⟩,
      show F ⟨T.toFun p, hPmem ⟨p, hp⟩⟩ = _ from h, hd]
    field_simp [norm_pos_iff.1 hp.1, hp.1.ne']
  set χ : ℂ → ℝ := fun w => Real.smoothTransition ((49 / 64 - ‖w‖ ^ 2) / (24 / 64)) with hχdef
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  let κ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y =>
    if y ∈ e.target then χ (e.symm y).2 * gx (e.symm y) else 0
  have hκ : ∀ y ∈ (C : Set (EuclideanSpace ℝ (Fin 4))), ContDiffAt ℝ ∞ κ y := fun y hy => by
    by_cases hyt : y ∈ e.target
    · have hq : e.symm y ∈ P := by
        have h := e.map_target hyt
        refine ⟨norm_pos_iff.2 fun h0 => hy ?_, mem_ball_zero_iff.1 h.2⟩
        rw [← e.right_inv hyt]
        exact (T.apply_mem_range_plane_iff (z := (e.symm y).1) (mem_ball_zero_iff.1 h.2)).2 h0
      have hs := T.contDiffOn_symm.contDiffAt (e.open_target.mem_nhds hyt)
      refine (((hχs.comp contDiff_snd).contDiffAt.comp y hs).mul
        ((hgs _ hq).comp y hs)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hyt] with x hx
      exact if_pos hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(T.isClosed_image_closedBall (show (7 / 8 : ℝ) < 1 by norm_num)).isOpen_compl
        |>.mem_nhds (show y ∈ (T.toFun '' (univ ×ˢ closedBall (0 : ℂ) (7 / 8)))ᶜ from
          fun ⟨q, hq, hqy⟩ => hyt (hqy ▸ e.map_source ⟨mem_univ _,
            mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq.2).trans_lt (by norm_num))⟩))]
        with x hx
      simp only [κ]
      split_ifs with hxt
      · have hbig : 7 / 8 < ‖(e.symm x).2‖ := not_le.1 fun h => hx
          ⟨e.symm x, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, e.right_inv hxt⟩
        rw [show χ (e.symm x).2 = 0 from Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)), zero_mul]
      · rfl
  refine ⟨fun y => Fx y * Complex.exp (-(2 * π * κ y * Complex.I)), fun y hy =>
    ((hFs y hy).mul (((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y
      (hκ y hy))).mul contDiffAt_const).neg.cexp)).contDiffWithinAt, fun y hy => ?_,
    fun z w hw hw2 => ?_⟩
  · rw [norm_mul, hFx ⟨y, hy⟩, hFw.2.1, one_mul, Complex.norm_exp]
    simp
  · have hp : (z, w) ∈ P := ⟨hw, by show ‖w‖ < 1; linarith⟩
    have hsrc : (z, w) ∈ e.source := ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩
    have hκe : κ (T.toFun (z, w)) = g ⟨(z, w), hp⟩ := by
      rw [show κ (T.toFun (z, w)) = χ (e.symm (T.toFun (z, w))).2 * gx (e.symm (T.toFun (z, w)))
        from if_pos (e.map_source hsrc), show e.symm (T.toFun (z, w)) = (z, w) from e.left_inv hsrc,
        show gx (z, w) = g ⟨(z, w), hp⟩ from dif_pos hp,
        show χ w = 1 from Real.smoothTransition.one_of_one_le
          ((one_le_div (by norm_num)).2 (by nlinarith)), one_mul]
    have h := hg ⟨(z, w), hp⟩
    show Fx (T.toFun (z, w)) * _ = _
    rw [hκe, hFx ⟨_, hPmem ⟨(z, w), hp⟩⟩, show F ⟨T.toFun (z, w), hPmem ⟨(z, w), hp⟩⟩ = _ from h,
      mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rfl

/-- The fibre coordinate extends to a smooth function that is not small off the tube. -/
theorem exists_fibreFunction : ∃ f : EuclideanSpace ℝ (Fin 4) → ℂ, ContDiff ℝ ∞ f ∧
    (∀ z w, ‖w‖ ≤ 1 / 2 → f (T.toFun (z, w)) = w) ∧
      ∀ y, ‖f y‖ < 1 / 4 → ∃ z w, ‖w‖ < 1 / 4 ∧ T.toFun (z, w) = y := by
  classical
  obtain ⟨H, hH, hH1, hHd⟩ := T.exists_phase
  set e := T.openPartialHomeomorph
  set χ : ℂ → ℝ := fun w => Real.smoothTransition ((9 / 16 - ‖w‖ ^ 2) / (5 / 16)) with hχdef
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hχ1 : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → χ w = 1 := fun w hw =>
    Real.smoothTransition.one_of_one_le
      ((one_le_div (by norm_num)).2 (by nlinarith [norm_nonneg w]))
  let m : EuclideanSpace ℝ (Fin 4) → ℝ := fun y =>
    if y ∈ e.target then χ (e.symm y).2 * ‖(e.symm y).2‖ + (1 - χ (e.symm y).2) else 1
  have hm : ∀ z w, ‖w‖ < 1 → m (T.toFun (z, w)) = χ w * ‖w‖ + (1 - χ w) := fun z w hw => by
    have hsrc : (z, w) ∈ e.source := ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩
    rw [show m (T.toFun (z, w)) = _ from if_pos (e.map_source hsrc),
      show e.symm (T.toFun (z, w)) = (z, w) from e.left_inv hsrc]
  have hms : ∀ y ∉ range T.plane, ContDiffAt ℝ ∞ m y := fun y hy => by
    by_cases hyt : y ∈ e.target
    · have hs := T.contDiffOn_symm.contDiffAt (e.open_target.mem_nhds hyt)
      have h0 : (e.symm y).2 ≠ 0 := fun h0 => hy (by
        rw [← e.right_inv hyt]
        exact (T.apply_mem_range_plane_iff (z := (e.symm y).1)
          (mem_ball_zero_iff.1 (e.map_target hyt).2)).2 h0)
      have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => χ q.2 * ‖q.2‖ + (1 - χ q.2)) (e.symm y) :=
        ((hχs.comp contDiff_snd).contDiffAt.mul ((contDiffAt_norm ℝ h0).comp _ contDiffAt_snd)).add
          (contDiffAt_const.sub (hχs.comp contDiff_snd).contDiffAt)
      refine (h2.comp y hs).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hyt] with x hx
      exact if_pos hx
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(T.isClosed_image_closedBall (show (3 / 4 : ℝ) < 1 by norm_num)).isOpen_compl
        |>.mem_nhds (show y ∈ (T.toFun '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)))ᶜ from
          fun ⟨q, hq, hqy⟩ => hyt (hqy ▸ e.map_source ⟨mem_univ _,
            mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq.2).trans_lt (by norm_num))⟩))]
        with x hx
      simp only [m]
      split_ifs with hxt
      · have hbig : 3 / 4 < ‖(e.symm x).2‖ := not_le.1 fun h => hx
          ⟨e.symm x, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, e.right_inv hxt⟩
        rw [show χ (e.symm x).2 = 0 from Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)), zero_mul, zero_add,
          sub_zero]
      · rfl
  let f : EuclideanSpace ℝ (Fin 4) → ℂ := fun y =>
    if y ∈ range T.plane then 0 else (m y : ℂ) * H y
  have hfw : ∀ z w, ‖w‖ ≤ 1 / 2 → f (T.toFun (z, w)) = w := fun z w hw => by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact if_pos ((T.apply_mem_range_plane_iff (by simp)).2 rfl)
    · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
      rw [show f (T.toFun (z, w)) = _ from
        if_neg (mt (T.apply_mem_range_plane_iff (by linarith)).1 hw0), hm z w (by linarith),
        hχ1 w hw, hHd z w hn hw, one_mul, sub_self, add_zero]
      exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.2 hn.ne')
  refine ⟨f, contDiff_iff_contDiffAt.2 fun y => ?_, hfw, fun y hy => ?_⟩
  · by_cases hy : y ∈ range T.plane
    · obtain ⟨z, rfl⟩ := (T.mem_range_plane_iff).1 hy
      have hsrc : (z, (0 : ℂ)) ∈ e.source := ⟨mem_univ _, mem_ball_self one_pos⟩
      have hyt : T.toFun (z, 0) ∈ e.target := e.map_source hsrc
      have hs := T.contDiffOn_symm.contDiffAt (e.open_target.mem_nhds hyt)
      refine (contDiffAt_snd.comp (T.toFun (z, 0)) hs).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hyt,
        hs.continuousAt.preimage_mem_nhds (prod_mem_nhds univ_mem
          (ball_mem_nhds (e.symm (T.toFun (z, 0))).2 (show (0 : ℝ) < 1 / 2 by norm_num)))]
        with x hx hx'
      have h0 : (e.symm (T.toFun (z, 0))).2 = 0 := congrArg Prod.snd (e.left_inv hsrc)
      have hw : ‖(e.symm x).2‖ ≤ 1 / 2 := by
        have := hx'.2
        rw [h0, mem_ball_zero_iff] at this
        linarith
      show f x = (e.symm x).2
      conv_lhs => rw [← e.right_inv hx]
      exact hfw (e.symm x).1 _ hw
    · refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (hms y hy)).mul (hH.contDiffAt
        (T.isClosedEmbedding_plane.isClosed_range.isOpen_compl.mem_nhds hy))).congr_of_eventuallyEq
        ?_
      filter_upwards [T.isClosedEmbedding_plane.isClosed_range.isOpen_compl.mem_nhds hy] with x hx
      exact if_neg hx
  · by_cases hyp : y ∈ range T.plane
    · obtain ⟨z, hz⟩ := (T.mem_range_plane_iff).1 hyp
      exact ⟨z, 0, by simp, hz⟩
    · rw [show f y = _ from if_neg hyp, norm_mul, hH1 y hyp, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_lt] at hy
      by_cases hyt : y ∈ e.target
      · have hw := mem_ball_zero_iff.1 (e.map_target hyt).2
        refine ⟨(e.symm y).1, (e.symm y).2, ?_, e.right_inv hyt⟩
        have hle : ‖(e.symm y).2‖ ≤ m y := by
          rw [show m y = _ from if_pos hyt]
          have hle1 : χ (e.symm y).2 ≤ 1 := Real.smoothTransition.le_one _
          nlinarith [mul_nonneg (sub_nonneg.2 hle1) (sub_nonneg.2 hw.le)]
        linarith
      · rw [show m y = 1 from if_neg hyt] at hy
        linarith

/-- **Cut functions exist.** -/
theorem nonempty_cutFunction : Nonempty (CutFunction T) := by
  classical
  obtain ⟨f, hf, hfw, hfm⟩ := T.exists_fibreFunction
  have hδ := T.δ_pos
  have hδ1 := T.δ_lt_one
  set σ : ℝ → ℝ := fun s => Real.smoothTransition ((s - (1 - T.δ)) / (T.δ / 2)) with hσdef
  set η : ℝ → ℝ := fun s => s + σ s * (1 - 3 * T.δ / 4 - s) with hηdef
  have hη1 : ∀ s, s ≤ 1 - T.δ → η s = s := fun s hs => by
    simp only [hηdef, hσdef]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul, add_zero]
  have hη2 : ∀ s, 1 - T.δ / 2 ≤ s → η s = 1 - 3 * T.δ / 4 := fun s hs => by
    simp only [hηdef, hσdef]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), one_mul]
    ring
  have hη3 : ∀ s, 1 - T.δ < s → 1 - T.δ < η s := fun s hs => by
    have h0 : 0 ≤ σ s := Real.smoothTransition.nonneg _
    have h1 : σ s ≤ 1 := Real.smoothTransition.le_one _
    simp only [hηdef]
    rcases h1.lt_or_eq with h | h
    · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hs), mul_nonneg h0 hδ.le]
    · rw [h]; linarith
  let R : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y => (η ‖y‖ / ‖y‖) • y
  have hR0 : ∀ y, ‖y‖ ≤ 1 - T.δ → R y = y := fun y hy => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [R]
    · simp [R, hη1 _ hy, div_self (norm_ne_zero_iff.2 hy0)]
  have hRs : ContDiff ℝ ∞ R := contDiff_iff_contDiffAt.2 fun y => by
    rcases eq_or_ne y 0 with rfl | hy0
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
        (show 0 < 1 - T.δ by linarith)] with x hx
      exact hR0 x (mem_ball_zero_iff.1 hx).le
    · have h1 : ContDiffAt ℝ ∞ η ‖y‖ :=
        contDiffAt_id.add (((Real.smoothTransition.contDiff.comp
          ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt).mul
            (contDiffAt_const.sub contDiffAt_id))
      exact (((h1.comp y (contDiffAt_norm ℝ hy0)).div (contDiffAt_norm ℝ hy0)
        (norm_ne_zero_iff.2 hy0))).smul contDiffAt_id
  refine ⟨⟨fun y => f (R y), hf.comp hRs, fun z w hw => ?_, fun y hy => ?_, fun y hy => ?_⟩⟩
  · rcases le_or_gt ‖z‖ (1 - T.δ) with h | h
    · rw [hR0 _ (T.norm_le z w h (by linarith)), hfw z w hw.le]
    · have hz0 : 0 < ‖z‖ := by linarith
      have hpos : 0 < η ‖z‖ := by linarith [hη3 _ h]
      have hn : ‖(η ‖z‖ / ‖z‖) • z‖ = η ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz0.ne']
      have hRE : R (T.toFun (z, w)) = T.toFun ((η ‖z‖ / ‖z‖) • z, w) := by
        show (η ‖T.toFun (z, w)‖ / ‖T.toFun (z, w)‖) • T.toFun (z, w) = _
        rw [T.norm_apply h.le (by linarith), T.radial z w h.le (by linarith),
          T.radial ((η ‖z‖ / ‖z‖) • z) w (by rw [hn]; exact (hη3 _ h).le) (by linarith), hn,
          smul_smul, smul_smul, div_mul_cancel₀ _ hz0.ne']
        congr 3
        field_simp
      rw [hRE, hfw _ w hw.le]
  · obtain ⟨z, w, hw, hRy⟩ := hfm (R y) hy
    rcases le_or_gt ‖y‖ (1 - T.δ) with h | h
    · exact ⟨z, w, hw, by rw [hRy, hR0 y h]⟩
    · have hy0 : 0 < ‖y‖ := by linarith
      have hpos : 0 < η ‖y‖ := by linarith [hη3 _ h]
      have hn : ‖R y‖ = η ‖y‖ := by
        show ‖(η ‖y‖ / ‖y‖) • y‖ = _
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
      have hz : 1 - T.δ < ‖z‖ := not_le.1 fun hz => by
        have h' := T.norm_le z w hz (by linarith)
        rw [hRy, hn] at h'
        linarith [hη3 _ h]
      have hzn : ‖z‖ = η ‖y‖ := by rw [← T.norm_apply hz.le (by linarith : ‖w‖ < 1), hRy, hn]
      have hn' : ‖(‖y‖ / η ‖y‖) • z‖ = ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hzn, div_mul_cancel₀ _ hpos.ne']
      refine ⟨(‖y‖ / η ‖y‖) • z, w, hw, ?_⟩
      have hunit : (‖(‖y‖ / η ‖y‖) • z‖⁻¹) • (‖y‖ / η ‖y‖) • z = (η ‖y‖)⁻¹ • z := by
        rw [hn', smul_smul]
        congr 1
        field_simp
      have hz' := T.radial z w hz.le (by linarith)
      rw [hRy, hzn] at hz'
      rw [T.radial _ w (by rw [hn']; exact h.le) (by linarith), hunit, hn',
        show T.toFun ((η ‖y‖)⁻¹ • z, w) = (η ‖y‖)⁻¹ • R y by
          rw [hz', inv_smul_smul₀ hpos.ne']]
      show ‖y‖ • (η ‖y‖)⁻¹ • (η ‖y‖ / ‖y‖) • y = y
      rw [smul_smul, smul_smul]
      convert one_smul ℝ y using 2
      field_simp
  · have hy0 : 0 < ‖y‖ := by linarith
    have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
    show f ((η ‖‖y‖⁻¹ • y‖ / ‖‖y‖⁻¹ • y‖) • ‖y‖⁻¹ • y) = f ((η ‖y‖ / ‖y‖) • y)
    rw [hn, hη2 1 (by linarith), hη2 _ hy, smul_smul, div_one, ← div_eq_mul_inv]

end Knot.ConicalTube

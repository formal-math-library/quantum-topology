/-
The framed circles of the corners and the circles round the double points.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Loop

/-!
# The circles of the corners

Squeezed into a thin band the loop of a pair is a framed circle, the circle of the corner.  In the
first sheet the circle of radius twice the size of the corners round the double point crosses it
once, and there each is the other in coordinates turned by a quarter.

## Main results

* `DiscEmbedding.eventually_isTube_bandCircle`: periodic maps regular and injective along their
  line give framed circles.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.eventually_isTube`: the two families of circles.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_crossCircle_eq`: the crossing.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.eq_of_loop_line_eq_box`: the circle of a corner meets the
  box of a double point only in the sheets and in the corner.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- A periodic map which is regular along its line and injective there modulo turns gives framed
circles in all thin bands. -/
theorem eventually_isTube_bandCircle [T2Space M] [IsManifold J ∞ M] {R : ℂ × ℂ → M}
    (hper : ∀ p : ℂ × ℂ, ∀ n ∈ circlePeriods, R (p.1 + n, p.2) = R p)
    (hline : ∀ x : ℝ, ((x : ℂ), (0 : ℂ)) ∈ interior (regularSet J R))
    (hinj : ∀ x y : ℝ, R ((x : ℂ), 0) = R ((y : ℂ), 0) → ∃ m : ℤ, (m : ℝ) = y - x) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsTube J circlePeriods (bandCircle R η η) := by
  have hreg : ∀ q ∈ regularSet J R, ∀ n ∈ circlePeriods, (q.1 + n, q.2) ∈ regularSet J R :=
    fun q hq n hn => by
      have hg : R = R ∘ fun y => y - (n, 0) := funext fun y => by
        have := hper (y - (n, 0)) n hn
        simp only [Prod.fst_sub, Prod.snd_sub, sub_add_cancel, sub_zero] at this
        exact this
      have e : (q.1 + n, q.2) - (n, (0 : ℂ)) = q := Prod.ext (by simp) (by simp)
      have hd : ContDiff ℝ ∞ fun y : ℂ × ℂ => y - (n, 0) := contDiff_id.sub contDiff_const
      refine ⟨?_, ?_, ?_⟩
      · rw [hg]
        exact ContMDiffAt.comp (g := R) (q.1 + n, q.2) (e.symm ▸ hq.1) hd.contMDiff.contMDiffAt
      · rw [hg, mfderiv_comp (q.1 + n, q.2) (e.symm ▸ hq.1.mdifferentiableAt (by simp))
          (hd.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, fderiv_sub_const,
          fderiv_fun_id]
        exact (e.symm ▸ hq.2.1).comp bijective_id
      · rw [hper q n hn]
        exact hq.2.2
  have hperO : ∀ p ∈ interior (regularSet J R), ∀ n ∈ circlePeriods,
      (p.1 + n, p.2) ∈ interior (regularSet J R) := fun p hp n hn => by
    rw [mem_interior_iff_mem_nhds] at hp ⊢
    have hT : Tendsto (fun q : ℂ × ℂ => (q.1 - n, q.2)) (𝓝 (p.1 + n, p.2)) (𝓝 p) :=
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).tendsto' _ _ (by simp)
    filter_upwards [hT hp] with q hq
    have := hreg _ hq n hn
    rwa [sub_add_cancel] at this
  have hz : ∀ z : ℂ, z.im ∈ Icc (0 : ℝ) 0 → z = (z.re : ℂ) := fun z h =>
    Complex.ext (by simp) (by simp; linarith [h.1, h.2])
  obtain ⟨η₀, hη₀, hsub, heq⟩ := exists_band_injective (R := R) isOpen_interior
    (fun p hp => (interior_subset hp).1.contMDiffWithinAt) (fun p hp => (interior_subset hp).2.1)
    hperO hper (fun z h => hz z h ▸ hline z.re)
    (fun z z' h h' he => by
      rw [hz z h, hz z' h'] at he ⊢
      obtain ⟨m, hm⟩ := hinj _ _ he
      exact mem_circlePeriods.2 ⟨m, by exact_mod_cast hm⟩) le_rfl
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds hη₀).filter_mono nhdsWithin_le_nhds]
    with η hη hle
  have hband : ∀ p : ℂ × ℂ, |p.1.im| < η → ‖p.2‖ < η → p ∈ band 0 0 η₀ := fun p h1 h2 => by
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    exact ⟨⟨by linarith, by linarith⟩, h2.trans_le hle⟩
  exact isTube_bandCircle hη hη isOpen_interior
    (fun p hp => (interior_subset hp).1.contMDiffWithinAt) (fun p hp => (interior_subset hp).2.1)
    (fun p hp => (interior_subset hp).2.2) (fun p h1 h2 => hsub (hband p h1 h2))
    fun p q h1 h2 h3 h4 => heq p (hband p h1 h2) q (hband q h3 h4)

/-- A framed circle whose normal coordinate is turned as the offset varies is one. -/
theorem IsTube.turnAcross {R : ℂ × ℂ → M} (h : IsTube J circlePeriods R) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) :
    IsTube J circlePeriods fun p => R (p.1, circlePoint (θ p.1.im) * p.2) := by
  have hc : ContDiff ℝ ∞ circlePoint := by
    unfold circlePoint
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hu : ContDiff ℝ ∞ fun p : ℂ × ℂ => circlePoint (θ p.1.im) :=
    hc.comp (hθ.comp (imCLM.contDiff.comp contDiff_fst))
  refine isTube_comp (φ := fun p : ℂ × ℂ => (p.1, circlePoint (θ p.1.im) * p.2)) isOpen_univ
    h.contMDiff.contMDiffOn (fun p _ => h.bijective_mfderiv p) (fun p _ => h.mem_interior p)
    (contDiff_fst.prodMk (hu.mul contDiff_snd)) (fun p => ?_) (fun _ => mem_univ _) fun p q => ?_
  · refine ⟨_, (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
      (((((hc.comp (hθ.comp imCLM.contDiff)).differentiable (by simp)) p.1).hasFDerivAt.comp p
        (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))),
      (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    rw [Prod.ext_iff] at hv
    obtain ⟨h1, h2⟩ := hv
    have h1' : v.1 = 0 := h1
    simp [h1'] at h2
    exact Prod.ext h1' (h2.resolve_left (circlePoint_ne_zero _))
  · rw [h.eq_iff]
    refine and_congr_left fun hn => ?_
    obtain ⟨n, hn⟩ := mem_circlePeriods.1 hn
    have him := congrArg Complex.im hn
    simp at him
    rw [show q.1.im = p.1.im by linarith]
    exact (mul_right_injective₀ (circlePoint_ne_zero _)).eq_iff

namespace PlumbedDiscs.CornerPlan

variable {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)}

/-- The circle of the corner of a pair. -/
def circle (η : ℝ) (pq : (ι × ℂ) × (ι × ℂ)) : ℂ × ℂ → M := bandCircle (P.loop pq) η η

/-- The place in the plane of the first sheet of a point beside the circle round a double point. -/
def crossPlace (z : ℂ) : ℂ := polarPoint (2 * P.scale + z.im, z.re)

/-- The first sheet round a double point, along its circle. -/
def crossMap (pq : (ι × ℂ) × (ι × ℂ)) (p : ℂ × ℂ) : M :=
  C.toFun pq.1.1 ((pq.1.2, 0) +
    (P.crossPlace p.1, (starRingEnd ℂ) ((starRingEnd ℂ) cornerPhase * p.2)))

/-- The turn across the circle round a double point which follows `j` turns of the corner. -/
def crossTurn (η : ℝ) (j : ℤ) (h : ℝ) : ℝ :=
  (j : ℝ) * (OpenPartialHomeomorph.univBall (0 : ℝ) η h / (4 * P.scale))

/-- The circle round a double point, turned across with `j` turns of the corner. -/
def crossCircle (η : ℝ) (j : ℤ) (pq : (ι × ℂ) × (ι × ℂ)) (p : ℂ × ℂ) : M :=
  bandCircle (P.crossMap pq) η η (p.1, circlePoint (P.crossTurn η j p.1.im) * p.2)

theorem norm_crossPlace {z : ℂ} (hz : |z.im| < P.scale) :
    ‖P.crossPlace z‖ = 2 * P.scale + z.im ∧ P.scale < ‖P.crossPlace z‖ ∧
      ‖P.crossPlace z‖ < 3 * P.scale := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  have h : ‖P.crossPlace z‖ = 2 * P.scale + z.im :=
    norm_polarPoint (q := (_, _)) (by linarith)
  exact ⟨h, by linarith, by linarith⟩

theorem crossMap_add (p : ℂ × ℂ) {n : ℂ} (hn : n ∈ circlePeriods) :
    P.crossMap pq (p.1 + n, p.2) = P.crossMap pq p := by
  obtain ⟨m, rfl⟩ := mem_circlePeriods.1 hn
  simp [crossMap, crossPlace, polarPoint, circlePoint_add,
    (circlePoint_eq_one_iff (θ := (m : ℝ))).2 ⟨m, rfl⟩]

theorem mem_interior_regularSet_crossMap (h : pq ∈ C.pairs) (x : ℝ) :
    ((x : ℂ), (0 : ℂ)) ∈ interior (regularSet J (P.crossMap pq)) := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have ha := P.norm_crossPlace (z := (x : ℂ)) (by simpa using ht)
  have hq : ContDiff ℝ ∞ fun p : ℂ × ℂ => ((2 * P.scale + p.1.im, p.1.re) : ℝ × ℝ) :=
    (contDiff_const.add (imCLM.contDiff.comp contDiff_fst)).prodMk
      (reCLM.contDiff.comp contDiff_fst)
  refine mem_interior_regularSet (isOpen_ball.prod isOpen_ball) (C.contMDiffOn pq.1.1)
    (C.bijective_mfderiv pq.1.1) (C.mem_interior pq.1.1)
    (contDiff_const.add ((contDiff_polarPoint.comp hq).prodMk
      (Complex.conjCLE.contDiff.comp (contDiff_const.mul contDiff_snd)))) ?_ ?_ EventuallyEq.rfl
  · show (pq.1.2, (0 : ℂ)) + (P.crossPlace (x : ℂ),
      (starRingEnd ℂ) ((starRingEnd ℂ) cornerPhase * (0 : ℂ))) ∈ _
    rw [mul_zero, map_zero, Prod.mk_add_mk, add_zero]
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_self C.radius_pos⟩
    exact (mem_closedBall_zero_iff.1 (add_mem_closedBall_fst h (by linarith))).trans_lt one_lt_two
  · obtain ⟨L, hL, hinj⟩ := exists_hasFDerivAt_polarPoint (q := (2 * P.scale, x)) (by simp [ht.ne'])
    have hq' : HasFDerivAt (fun p : ℂ × ℂ => ((2 * P.scale + p.1.im, p.1.re) : ℝ × ℝ))
        ((imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
          (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) ((x : ℂ), 0) :=
      ((imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.const_add _).prodMk
        (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    have hall := (((show HasFDerivAt polarPoint L
        (2 * P.scale + ((((x : ℂ), (0 : ℂ)) : ℂ × ℂ)).1.im, ((((x : ℂ), (0 : ℂ)) : ℂ × ℂ)).1.re)
        by simpa using hL).comp (((x : ℂ), 0) : ℂ × ℂ) hq').prodMk
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (((x : ℂ), 0) : ℂ × ℂ))).const_mul
          ((starRingEnd ℂ) cornerPhase)))).const_add (pq.1.2, (0 : ℂ))
    have key : ∀ (f : ℂ × ℂ → ℂ × ℂ) (G : ℂ × ℂ →L[ℝ] ℂ × ℂ) (p : ℂ × ℂ), HasFDerivAt f G p →
        Injective G → Bijective (fderiv ℝ f p) := fun f G p hG hGi => by
      rw [hG.fderiv]
      exact ⟨hGi, (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ × ℂ)
        (f := (G : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hGi⟩
    refine key _ _ _ hall ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    rw [Prod.ext_iff] at hv
    obtain ⟨h1, h2⟩ := hv
    have h1' := hinj (h1.trans (map_zero L).symm)
    simp [Prod.ext_iff] at h1'
    exact Prod.ext (Complex.ext h1'.2 h1'.1)
      ((show cornerPhase = 0 ∨ v.2 = 0 by simpa using h2).resolve_left cornerPhase_ne_zero)

/-- The line of the circle round a double point is embedded. -/
theorem eq_of_crossMap_line (h : pq ∈ C.pairs) {x y : ℝ}
    (he : P.crossMap pq ((x : ℂ), 0) = P.crossMap pq ((y : ℂ), 0)) :
    ∃ m : ℤ, (m : ℝ) = y - x := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have hb : ∀ s : ℝ, ‖P.crossPlace (s : ℂ)‖ < C.radius := fun s => by
    linarith [(P.norm_crossPlace (z := (s : ℂ)) (by simpa using ht)).2.2]
  simp only [crossMap, mul_zero, map_zero, Prod.mk_add_mk, add_zero] at he
  have := injOn_box h
    (mk_mem_prod (by simpa [dist_eq_norm] using hb x) (mem_ball_self C.radius_pos))
    (mk_mem_prod (by simpa [dist_eq_norm] using hb y) (mem_ball_self C.radius_pos)) he
  simp [crossPlace] at this
  obtain ⟨-, m, hm⟩ := (polarPoint_eq_polarPoint_iff (q := (_, _)) (q' := (_, _))
    (by linarith) (by linarith)).1 this
  exact ⟨m, hm.symm⟩

/-- For all small widths both families are framed circles. -/
theorem eventually_isTube [T2Space M] [IsManifold J ∞ M] :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ pq ∈ C.pairs, IsTube J circlePeriods (P.circle η pq) ∧
      ∀ j, IsTube J circlePeriods (P.crossCircle η j pq) := by
  refine (Filter.eventually_all_finset _).2 fun pq h => ?_
  filter_upwards [eventually_isTube_bandCircle (fun p _ hn => P.loop_add p hn)
      (P.mem_interior_regularSet_loop h) fun x y he => (P.eq_of_loop_line h h he).2,
    eventually_isTube_bandCircle (fun p _ hn => P.crossMap_add p hn)
      (P.mem_interior_regularSet_crossMap h) fun x y he => P.eq_of_crossMap_line h he]
    with η h1 h2
  refine ⟨h1, fun j => h2.turnAcross ?_⟩
  exact contDiff_const.mul (OpenPartialHomeomorph.contDiff_univBall.div_const _)

theorem circle_line (η : ℝ) (x : ℝ) : P.circle η pq ((x : ℂ), 0) = P.loop pq ((x : ℂ), 0) := by
  simp [circle, bandCircle, OpenPartialHomeomorph.univBall_apply_zero]

theorem crossCircle_line (η : ℝ) (j : ℤ) (x : ℝ) :
    P.crossCircle η j pq ((x : ℂ), 0) = P.crossMap pq ((x : ℂ), 0) := by
  simp [crossCircle, bandCircle, OpenPartialHomeomorph.univBall_apply_zero]

/-- A point of a circle round a double point, read in the box. -/
theorem exists_crossCircle_box {η : ℝ} (hη : 0 < η) (hηt : η ≤ P.scale) (j : ℤ) (z w : ℂ) :
    ∃ a b : ℂ, P.crossCircle η j pq (z, w) = C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∧
      P.scale < ‖a‖ ∧ ‖a‖ < 3 * P.scale ∧ ‖b‖ < η ∧
      ‖b‖ = ‖OpenPartialHomeomorph.univBall (0 : ℂ) η
        (circlePoint (P.crossTurn η j z.im) * w)‖ ∧ (b = 0 ↔ w = 0) := by
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) η
    (circlePoint (P.crossTurn η j z.im) * w) with hv
  have hlt : ‖v‖ < η := by simpa using univBall_mem_ball (0 : ℂ) hη _
  have hu : |OpenPartialHomeomorph.univBall (0 : ℝ) η z.im| < η := by
    simpa using univBall_mem_ball (0 : ℝ) hη z.im
  obtain ⟨-, ha, ha'⟩ := P.norm_crossPlace
    (z := (z.re : ℂ) + OpenPartialHomeomorph.univBall (0 : ℝ) η z.im * I)
    (by simpa using hu.trans_le hηt)
  refine ⟨_, _, rfl, ha, ha', by rwa [norm_fibre], norm_fibre _, ?_⟩
  rw [map_eq_zero, mul_eq_zero, or_iff_right ((map_ne_zero _).2 cornerPhase_ne_zero)]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, mul_zero, OpenPartialHomeomorph.univBall_apply_zero]⟩
  have := univBall_injective (0 : ℂ) η
    (h0.trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm)
  exact (mul_eq_zero.1 this).resolve_left (circlePoint_ne_zero _)

/-- **The crossing.** Near its place `0` the turned circle of the corner runs across the circle
round the double point along the positive normal ray. -/
theorem exists_crossCircle_eq (h : pq ∈ C.pairs) {η : ℝ} (hη : 0 < η) (hηt : 4 * η ≤ P.scale)
    (j : ℤ) {s : ℝ} (hs : |4 * P.scale * s| < η) :
    ∃ t : ℝ, OpenPartialHomeomorph.univBall (0 : ℝ) η t = 4 * P.scale * s ∧
      ∀ ρ : ℂ, P.circle η pq ((s : ℂ), circlePoint ((j : ℝ) * s) * ρ) =
        P.crossCircle η j pq ((t : ℂ) * I, ρ) := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  set φ := OpenPartialHomeomorph.univBall (0 : ℝ) η with hφ
  refine ⟨φ.symm (4 * P.scale * s), φ.right_inv ?_, fun ρ => ?_⟩
  · rw [hφ, OpenPartialHomeomorph.univBall_target _ hη, mem_ball_zero_iff]
    exact hs
  have hu : φ (φ.symm (4 * P.scale * s)) = 4 * P.scale * s := φ.right_inv (by
    rw [hφ, OpenPartialHomeomorph.univBall_target _ hη, mem_ball_zero_iff]
    exact hs)
  have hs' : |s| < 1 / 16 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * P.scale)] at hs
    nlinarith
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs'
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) η (circlePoint ((j : ℝ) * s) * ρ) with hv
  have hA : P.circle η pq ((s : ℂ), circlePoint ((j : ℝ) * s) * ρ) =
      P.loop pq ((s : ℂ), v) := by
    simp [circle, bandCircle, hv, OpenPartialHomeomorph.univBall_apply_zero]
  rw [hA, P.loop_eq_row h (n := 0) (by constructor <;> simp <;> linarith) (by simpa using ht),
    rowParam, stripPos_of_le _ _ (by simp; linarith)]
  have hturn : P.crossTurn η j (φ.symm (4 * P.scale * s)) = (j : ℝ) * s := by
    rw [crossTurn, ← hφ, hu]
    field_simp
  simp only [crossCircle, bandCircle, crossMap, crossPlace, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, mul_one, mul_zero, zero_mul, add_zero, mul_re, sub_self, zero_add,
    ofReal_zero, Int.cast_zero, sub_zero, Prod.mk_add_mk, hturn, ← hφ, hu, ← hv]
  congr 2
  rw [P.move_fst pq h]
  · simp [polarPoint, (circlePoint_eq_one_iff (θ := 0)).2 ⟨0, by simp⟩]
    ring
  · rw [norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith

/-- The circle of a corner meets the part away from the centre of a box only on the first sheet,
in its own box, along the positive ray. -/
theorem eq_of_loop_line_eq_box (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) {x : ℝ} {a b : ℂ}
    (ha : P.scale < ‖a‖) (ha' : ‖a‖ < 8 * P.scale) (hb : ‖b‖ < 8 * P.scale)
    (he : P.loop pq ((x : ℂ), 0) = C.toFun pq'.1.1 ((pq'.1.2, 0) + (a, b))) :
    pq = pq' ∧ b = 0 ∧
      ((∃ n : ℤ, x - n ∈ Icc (0 : ℝ) (1 / 4) ∧ a = (stripPos P.scale P.len (x - n) : ℝ)) ∨
        ∃ n : ℤ, x - n ∈ Ioo (3 / 4 : ℝ) 1 ∧ a = ((P.scale * (4 * (x - n) - 2) : ℝ) : ℂ)) := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩] at he
    obtain ⟨hpq, ⟨hb0, ha0⟩ | ⟨ha0, -⟩⟩ := P.box_ne_row h h' (P.stripPos_mem hx) ha' hb he.symm
    · exact ⟨hpq, hb0, Or.inl ⟨n, hx, ha0⟩⟩
    · exact absurd ha (by simp [ha0, ht.le])
  · rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩] at he
    set τ := 4 * (x - n) - 2 with hτ
    obtain ⟨h1, h2⟩ := P.norm_box_lt (τ := τ)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [Prod.mk_add_mk, zero_add] at he
    obtain rfl : pq = pq' := by
      by_contra hne
      exact box_ne_box h h' hne (by linarith) (by linarith) (by linarith) (by linarith) he
    have he' := injOn_box h
      (mk_mem_prod (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
        (mem_ball_zero_iff.2 (by linarith)))
      (mk_mem_prod (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
        (mem_ball_zero_iff.2 (by linarith))) he
    simp only [Prod.mk.injEq, add_right_inj] at he'
    obtain ⟨e1, e2⟩ := he'
    rw [← e1, norm_real, Real.norm_of_nonneg (mul_nonneg ht.le (cornerFoot_nonneg τ))] at ha
    have hτ1 : 1 < τ := by
      by_contra hle
      rcases le_or_gt τ 0 with h0 | h0
      · rw [cornerFoot_of_nonpos h0] at ha; linarith
      · have : cornerFoot τ ≤ τ := mul_le_of_le_one_right h0.le (Real.smoothTransition.le_one _)
        nlinarith
    refine ⟨rfl, ?_, Or.inr ⟨n, ⟨by linarith, hx.2⟩, ?_⟩⟩
    · rw [← e2, cornerFoot_of_nonpos (by linarith), mul_zero, neg_zero, ofReal_zero]
    · rw [← e1, cornerFoot_of_le (by linarith)]

/-- The circle of a corner crosses its circle round the double point once, and no other. -/
theorem eq_of_loop_line_eq_crossMap (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) {x y : ℝ}
    (he : P.loop pq ((x : ℂ), 0) = P.crossMap pq' ((y : ℂ), 0)) :
    pq = pq' ∧ (∃ n : ℤ, x = n) ∧ ∃ m : ℤ, y = m := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  obtain ⟨hn, ha, ha'⟩ := P.norm_crossPlace (z := (y : ℂ)) (by simpa using ht)
  simp only [crossMap, mul_zero, map_zero] at he
  obtain ⟨hpq, -, hc⟩ := P.eq_of_loop_line_eq_box h h' ha (by linarith) (by simpa using ht) he
  have hy : ∀ σ : ℝ, 0 ≤ σ → P.crossPlace (y : ℂ) = (σ : ℂ) →
      σ = 2 * P.scale ∧ ∃ m : ℤ, y = m := fun σ hσ hp => by
    have hσ' : σ = 2 * P.scale := by
      rw [hp, norm_real, Real.norm_of_nonneg hσ] at hn
      simpa using hn
    refine ⟨hσ', circlePoint_eq_one_iff.1 ?_⟩
    simp [crossPlace, polarPoint, hσ'] at hp
    exact (mul_eq_left₀ (by simp [ht.ne'])).1 hp
  rcases hc with ⟨n, hx, hc⟩ | ⟨n, hx, hc⟩
  · have h2 := P.stripPos_mem hx
    obtain ⟨h1, hm⟩ := hy _ (by linarith [h2.1]) hc
    have h0 : stripPos P.scale P.len 0 = 2 * P.scale := by
      rw [stripPos_of_le _ _ (by norm_num)]; ring
    have := (strictMono_stripPos ht (by linarith : 5 * P.scale ≤ P.len)).injective
      (h1.trans h0.symm)
    exact ⟨hpq, ⟨n, by linarith⟩, hm⟩
  · obtain ⟨h1, -⟩ := hy _ (mul_nonneg ht.le (by linarith [hx.1])) hc
    exfalso
    have : P.scale * (4 * (x - n) - 2) < P.scale * 2 :=
      mul_lt_mul_of_pos_left (by linarith [hx.2]) ht
    linarith

end PlumbedDiscs.CornerPlan

end DiscEmbedding

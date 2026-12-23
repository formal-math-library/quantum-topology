/-
Derivatives at crossings of the cores of bands.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Coordinates
import Canon.Bridge.Proofs.Waldhausen.BandCircle
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction

/-!
# Crossings of cores

Where the core of one band crosses that of another, its radial coordinate in the tube of the
other has non-zero derivative.  In an oriented manifold the product of the two derivatives so
obtained at a crossing has the same sign at all crossings of the two cores, since the surface is
oriented by the height.

## Main results

* `WaldhausenSphere.Band.Tube.deriv_radial_ne_zero`: the derivative at a crossing.
* `WaldhausenSphere.Band.linearIndependent_of_mfderiv`: independence seen by a function.
* `WaldhausenSphere.Band.Tube.mul_deriv_radial_pos`: the sign of crossings.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- The velocity of a curve. -/
def curveVelocity (c : ℝ → N) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)

namespace Band

/-- Two curves through a point are independent there when some function is stationary along the
first, which does not rest, and not along the second. -/
theorem linearIndependent_of_mfderiv {c₁ c₂ : ℝ → N} {F : N → ℝ} {s t : ℝ} {v₁ v₂ : ℝ}
    (hc₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c₁ s) (hc₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c₂ t)
    (heq : c₁ s = c₂ t) (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (c₁ s))
    (h₁ : HasDerivAt (F ∘ c₁) v₁ s) (h₂ : HasDerivAt (F ∘ c₂) v₂ t) (hv₁ : v₁ = 0) (hv₂ : v₂ ≠ 0)
    (hne : curveVelocity c₁ s ≠ 0) :
    LinearIndependent ℝ ![curveVelocity c₁ s, curveVelocity c₂ t] := by
  have key : ∀ (c : ℝ → N) (u v : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c u → c u = c₁ s →
      HasDerivAt (F ∘ c) v u →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (c₁ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c u (1 : ℝ)) = (v : ℝ) := by
    intro c u v hc hcu hv
    have hFc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (c u) := hcu.symm ▸ hF
    have h3 := (hFc.hasMFDerivAt.comp u hc.hasMFDerivAt).mfderiv
    rw [mfderiv_eq_fderiv] at h3
    have h4 : (fderiv ℝ (F ∘ c) u) (1 : ℝ) = v := by
      rw [hv.hasFDerivAt.fderiv]
      simp
    rw [← hcu]
    exact ((DFunLike.congr_fun h3 (1 : ℝ)).symm.trans h4)
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (c₁ s)
  set w₁ := curveVelocity c₁ s
  set w₂ := curveVelocity c₂ t
  have e₁ : D w₁ = 0 := (key c₁ s v₁ hc₁ rfl h₁).trans hv₁
  have e₂ : D w₂ = v₂ := key c₂ t v₂ hc₂ heq.symm h₂
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have hy : y = 0 := by
    have := congrArg D hxy
    rw [map_add, map_smul, map_smul, e₁, e₂, map_zero] at this
    simpa [hv₂] using this
  rw [hy, zero_smul, add_zero] at hxy
  exact ⟨(smul_eq_zero.1 hxy).resolve_right hne, hy⟩

/-- The middle of the strip moves with the velocity of the band, stretched by a turn. -/
theorem curveVelocity_strip_zero (a : Band h) (y : ℝ) :
    curveVelocity (fun u : ℝ => a.strip (0, u)) y =
      (2 * π) • a.velocity (Complex.exp (2 * π * Complex.I * y)) := by
  have he : (fun u : ℝ => a.strip (0, u)) = a.circleCurve.toFun := funext fun u => by
    show a.strip (0, u) = a.toFun _
    rw [strip_zero, Circle.coe_exp]
    congr 2
    push_cast
    ring
  rw [curveVelocity, he]
  exact a.velocity_circleCurve y

/-- Velocities are independent exactly when the velocities of the middles of the strips are. -/
theorem IsTransverse.strip {a b : Band h} (hab : a.IsTransverse b) {y v : ℝ}
    (heq : a.strip (0, y) = b.strip (0, v)) :
    LinearIndependent ℝ ![curveVelocity (fun u : ℝ => a.strip (0, u)) y,
      curveVelocity (fun u : ℝ => b.strip (0, u)) v] := by
  rw [a.curveVelocity_strip_zero, b.curveVelocity_strip_zero]
  have hn : ∀ u : ℝ, ‖Complex.exp (2 * π * Complex.I * u)‖ = 1 := fun u => by
    simp [Complex.norm_exp]
  have he : ∀ (c : Band h) (u : ℝ),
      c.toFun (Complex.exp (2 * π * Complex.I * u)) = c.strip (0, u) :=
    fun c u => by
    rw [strip_zero, Circle.coe_exp]
    congr 2
    push_cast
    ring
  have hli := hab _ _ (hn y) (hn v) (by rw [he, he, heq])
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro x z hxz
  rw [smul_smul, smul_smul] at hxz
  obtain ⟨h1, h2⟩ := hli _ _ hxz
  exact ⟨by simpa [Real.pi_ne_zero] using h1, by simpa [Real.pi_ne_zero] using h2⟩

namespace Tube

variable {a b : Band h} (Ta : a.Tube)

/-- Near a crossing the angle of the first core read in its tube is its parameter. -/
theorem eventually_angle_strip (y : ℝ) :
    ∀ᶠ u in 𝓝 y, Ta.angle y (a.strip (0, u)) = u := by
  have h0 : |((0 : ℝ), y).1| < Ta.width := by simpa using Ta.width_pos
  have hc : ContinuousAt (fun u : ℝ => a.strip (0, u)) y :=
    (a.contMDiffAt_strip (Ta.abs_lt_log h0)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hang : ContinuousAt (fun u : ℝ => Ta.angle y (a.strip (0, u))) y :=
    ContinuousAt.comp (g := Ta.angle y) (f := fun u : ℝ => a.strip (0, u))
      (Ta.contMDiffAt_angle y).continuousAt hc
  have hev : ∀ᶠ u in 𝓝 y, |Ta.angle y (a.strip (0, u)) - u| < 1 := by
    have h := ((hang.sub continuousAt_id).abs).tendsto
    simp only [Pi.sub_apply, id_eq, Ta.angle_strip, sub_self, abs_zero] at h
    exact h.eventually_lt_const one_pos
  filter_upwards [hev] with u hu
  have hmem := Ta.strip_mem (p := (0, u)) (by simpa using Ta.width_pos)
  have h1 := Ta.strip_angle hmem.1
    (a.map_strip (p := (0, u)) (by simpa using Real.log_pos one_lt_two)) y
  rw [hmem.2] at h1
  obtain ⟨-, n, hn⟩ := (a.strip_eq_strip_iff (by simpa using Real.log_pos one_lt_two)
    (by simpa using Real.log_pos one_lt_two)).1 h1
  dsimp only at hn
  have h2 : |(n : ℝ)| < 1 := by rwa [hn, add_sub_cancel_left] at hu
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  simpa [h3] using hn

/-- Where the cores cross transversely the radius of the one changes along the other. -/
theorem deriv_radial_ne_zero [IsManifold (𝓡 3) ∞ N] (hab : a.IsTransverse b) {y v : ℝ}
    (heq : a.strip (0, y) = b.strip (0, v)) :
    DifferentiableAt ℝ (fun u => Ta.radial (b.strip (0, u))) v ∧
      deriv (fun u => Ta.radial (b.strip (0, u))) v ≠ 0 := by
  have hl : |((0 : ℝ), v).1| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hly : |((0 : ℝ), y).1| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have h0 : |((0 : ℝ), y).1| < Ta.width := by simpa using Ta.width_pos
  set γ : ℝ → N := fun u => b.strip (0, u)
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ v :=
    (b.contMDiffAt_strip hl).comp v (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hγv : γ v = a.strip (0, y) := heq.symm
  set c : ℝ → ℝ × ℝ := fun u => (Ta.radial (γ u), Ta.angle y (γ u))
  have hr : ContDiffAt ℝ ∞ (fun u => Ta.radial (γ u)) v := contMDiffAt_iff_contDiffAt.1
    ((Ta.contMDiffAt_radial (hγv ▸ (Ta.strip_mem h0).1)).comp v hγ)
  have hang : ContDiffAt ℝ ∞ (fun u => Ta.angle y (γ u)) v := contMDiffAt_iff_contDiffAt.1
    ((show ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Ta.angle y) (γ v) from hγv ▸ Ta.contMDiffAt_angle y).comp
      v hγ)
  refine ⟨hr.differentiableAt (by simp), fun hd => ?_⟩
  have hcv : c v = (0, y) := by
    show (Ta.radial (γ v), Ta.angle y (γ v)) = (0, y)
    rw [hγv, (Ta.strip_mem h0).2, Ta.angle_strip]
  have hev : γ =ᶠ[𝓝 v] a.strip ∘ c := by
    filter_upwards [hγ.continuousAt.eventually_mem
      (Ta.isOpen_dom.mem_nhds (hγv ▸ (Ta.strip_mem h0).1))] with u hu
    exact (Ta.strip_angle hu (b.map_strip (p := (0, u))
      (by simpa using Real.log_pos one_lt_two)) y).symm
  set f := deriv (fun u => Ta.angle y (γ u)) v
  have hc : HasDerivAt c ((0 : ℝ), f) v := by
    have h1 : HasDerivAt c
        (deriv (fun u => Ta.radial (γ u)) v, f) v :=
      (hr.differentiableAt (by simp)).hasDerivAt.prodMk (hang.differentiableAt (by simp)).hasDerivAt
    rwa [hd] at h1
  have hsd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a.strip (c v) := by
    rw [hcv]
    exact (a.contMDiffAt_strip hly).mdifferentiableAt (by simp)
  have hline : HasDerivAt (fun u : ℝ => ((0, u) : ℝ × ℝ)) (0, 1) y :=
    (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y)
  have hα := (((a.contMDiffAt_strip hly).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    hline.hasFDerivAt.hasMFDerivAt).mfderiv
  have hγ' := ((hsd.hasMFDerivAt.comp v hc.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
    hev).mfderiv
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a.strip (0, y) with hD
  have e1 : curveVelocity (fun u : ℝ => a.strip (0, u)) y = D (0, 1) := by
    refine (DFunLike.congr_fun hα (1 : ℝ)).trans ?_
    exact congrArg D (one_smul ℝ _)
  have e2 : curveVelocity γ v = D (0, f) := by
    refine (DFunLike.congr_fun hγ' (1 : ℝ)).trans ?_
    have key : ∀ q : ℝ × ℝ, q = (0, y) → mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a.strip q
        (ContinuousLinearMap.toSpanSingleton ℝ ((0, f) : ℝ × ℝ) 1) = D (0, f) := by
      rintro _ rfl
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      rfl
    exact key _ hcv
  have hli := hab.strip heq
  rw [e1, e2, show ((0, f) : ℝ × ℝ) = f • (0, 1) by simp, map_smul, LinearIndependent.pair_iff]
    at hli
  exact one_ne_zero (hli (-f) 1 (by rw [one_smul, neg_smul, neg_add_cancel])).2

/-- The point with given radius, angle and height. -/
def space (q : EuclideanSpace ℝ (Fin 3)) : N :=
  Ta.chart (Complex.exp (stripCoord (q 0, q 1)), q 2)

/-- The radius, the angle and the height of a point. -/
def coords (y : ℝ) (x : N) : EuclideanSpace ℝ (Fin 3) := !₂[Ta.radial x, Ta.angle y x, h x]

/-- The points that `space` sends into the tube. -/
def slab : Set (EuclideanSpace ℝ (Fin 3)) := {q | |q 0| < Ta.width ∧ |q 2| < Ta.height}

/-- The points sent into the tube form an open set. -/
theorem isOpen_slab : IsOpen Ta.slab :=
  (isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 2).abs continuous_const)

/-- The points sent into the tube form a connected set. -/
theorem isPreconnected_slab : IsPreconnected Ta.slab := by
  refine Convex.isPreconnected fun p hp q hq s t hs ht hst => ?_
  obtain ⟨hp0, hp2⟩ := hp
  obtain ⟨hq0, hq2⟩ := hq
  simp only [slab, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have key : ∀ {x z w : ℝ}, |x| < w → |z| < w → |s * x + t * z| < w := fun {x z w} hx hz => by
    obtain ⟨x1, x2⟩ := abs_lt.1 hx
    obtain ⟨z1, z2⟩ := abs_lt.1 hz
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have : t = 1 := by linarith
      subst this
      simpa using hz
    · rw [abs_lt]
      constructor <;> nlinarith
  exact ⟨key hp0 hq0, key hp2 hq2⟩

/-- A point of the slab goes to a point of the chart's source. -/
theorem space_source {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Ta.slab) :
    ((Complex.exp (stripCoord (q 0, q 1)), q 2) : ℂ × ℝ) ∈ Ta.chart.source := by
  rw [Ta.source_eq]
  obtain ⟨h1, h2⟩ := abs_lt.1 hq.1
  refine ⟨?_, hq.2⟩
  rw [Complex.norm_exp, stripCoord_re]
  exact ⟨Real.exp_lt_exp.2 h1, Real.exp_lt_exp.2 h2⟩

/-- The height of a point with coordinates in the slab is the third one. -/
theorem height_space {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Ta.slab) : h (Ta.space q) = q 2 :=
  Ta.height_eq _ (Ta.space_source hq)

/-- The point with given radius, angle and height depends smoothly on them inside the slab. -/
theorem contMDiffAt_space {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Ta.slab) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ta.space q := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (contDiff_euclidean.1 contDiff_id) i
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      ((Complex.exp (stripCoord (q 0, q 1)), q 2) : ℂ × ℝ) :=
    ((contDiff_stripCoord.comp ((hp 0).prodMk (hp 1))).cexp).prodMk (hp 2)
  exact (Ta.contMDiffOn_chart.contMDiffAt
    (Ta.chart.open_source.mem_nhds (Ta.space_source hq))).comp q h1.contMDiff.contMDiffAt

/-- The coordinates of a point of the tube give the point back. -/
theorem space_coords {x : N} (hx : x ∈ Ta.dom) (y : ℝ) : Ta.space (Ta.coords y x) = x := by
  have h2 : (Ta.chart.symm x).2 = h x := by
    rw [← Ta.height_eq _ (Ta.chart.map_target hx), Ta.chart.right_inv hx]
  show Ta.chart (Complex.exp (stripCoord (Ta.radial x, Ta.angle y x)), h x) = x
  rw [Ta.exp_stripCoord_angle hx, ← h2, Prod.mk.eta, Ta.chart.right_inv hx]

/-- The differential of `space` is bijective on the slab. -/
theorem bijective_mfderiv_space [IsManifold (𝓡 3) ∞ N] {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ Ta.slab) : Bijective (mfderiv (𝓡 3) (𝓡 3) Ta.space q) := by
  set c := Complex.exp (stripCoord (0, q 1))
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  set L : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[Real.log ‖p.1‖, q 1 + (Complex.log (p.1 / c)).im / (2 * π), p.2]
  set p₀ : ℂ × ℝ := (Complex.exp (stripCoord (q 0, q 1)), q 2)
  have hsrc := Ta.space_source hq
  have hdiv : p₀.1 / c = ((Real.exp (q 0) : ℝ) : ℂ) := by
    show Complex.exp _ / Complex.exp _ = _
    rw [← Complex.exp_sub, Complex.ofReal_exp]
    congr 1
    simp [stripCoord]
  have hslit : p₀.1 / c ∈ Complex.slitPlane := by
    rw [hdiv, Complex.ofReal_mem_slitPlane]
    exact Real.exp_pos _
  have hne : p₀.1 ≠ 0 := Complex.exp_ne_zero _
  have hL : ContDiffAt ℝ ∞ L p₀ := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((contDiffAt_norm ℝ hne).comp p₀ contDiffAt_fst).log (norm_ne_zero_iff.2 hne)
    · exact contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp p₀
        (ContDiffAt.comp (g := Complex.log) (f := fun p : ℂ × ℝ => p.1 / c) p₀
          ((Complex.contDiffAt_log (n := ∞) hslit).restrict_scalars ℝ)
          (contDiffAt_fst.div_const c))).div_const _)
    · exact contDiffAt_snd
  refine Canon.bijective_mfderiv_of_leftInverse rfl (L := L ∘ Ta.chart.symm)
    ((Ta.contMDiffAt_space hq).mdifferentiableAt (by simp))
    (ContMDiffAt.mdifferentiableAt ?_ (n := ∞) (by simp)) ?_
  · refine ContMDiffAt.comp _ ?_
      (Ta.contMDiffOn_symm.contMDiffAt (Ta.isOpen_dom.mem_nhds (Ta.chart.map_source hsrc)))
    show ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ L (Ta.chart.symm (Ta.chart p₀))
    rw [Ta.chart.left_inv hsrc]
    exact hL.contMDiffAt
  · have hev : ∀ᶠ u in 𝓝 q, u ∈ Ta.slab ∧ |2 * π * (u 1 - q 1)| < π := by
      refine Filter.Eventually.and (Ta.isOpen_slab.mem_nhds hq) ?_
      have h := ((continuous_const.mul (((PiLp.continuous_apply 2 _ 1).sub continuous_const))).abs
        ).tendsto' q (|2 * π * (q 1 - q 1)|) rfl (f := fun u : EuclideanSpace ℝ (Fin 3) =>
          |2 * π * (u 1 - q 1)|)
      exact h.eventually_lt_const (by simpa using Real.pi_pos)
    filter_upwards [hev] with u ⟨hu, hu'⟩
    show L (Ta.chart.symm (Ta.chart _)) = u
    rw [Ta.chart.left_inv (Ta.space_source hu)]
    obtain ⟨h1, h2⟩ := abs_lt.1 hu'
    have hlog : Complex.log (Complex.exp (stripCoord (u 0, u 1)) / c) =
        stripCoord (u 0, u 1) - stripCoord (0, q 1) := by
      show Complex.log (_ / Complex.exp _) = _
      rw [← Complex.exp_sub, Complex.log_exp] <;> simp <;> linarith
    ext i
    fin_cases i
    · simp [L, Complex.norm_exp]
    · have : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
      simp [L, hlog]
      field_simp
      ring
    · simp [L]

variable [IsManifold (𝓡 3) ∞ N]

/-- **The sign of crossings.**  In an oriented manifold the product of the derivatives of the two
radii along the two cores has the same sign at any two crossings of the cores. -/
theorem mul_deriv_radial_pos (o : Manifold.Orientation (𝓡 3) N) (Tb : b.Tube)
    (hab : a.IsTransverse b) {y₁ v₁ y₂ v₂ : ℝ} (h₁ : a.strip (0, y₁) = b.strip (0, v₁))
    (h₂ : a.strip (0, y₂) = b.strip (0, v₂)) :
    0 < deriv (fun u => Ta.radial (b.strip (0, u))) v₁ *
        deriv (fun u => Tb.radial (a.strip (0, u))) y₁ *
      (deriv (fun u => Ta.radial (b.strip (0, u))) v₂ *
        deriv (fun u => Tb.radial (a.strip (0, u))) y₂) := by
  set qa : ℝ → EuclideanSpace ℝ (Fin 3) := fun y => !₂[0, y, 0]
  have hqa : ∀ y, qa y ∈ Ta.slab := fun y => by simp [slab, qa, Ta.width_pos, Ta.height_pos]
  have hqb : ∀ v, qa v ∈ Tb.slab := fun v => by simp [slab, qa, Tb.width_pos, Tb.height_pos]
  have hspace : ∀ (c : Band h) (T : c.Tube) (y : ℝ), T.space (qa y) = c.strip (0, y) :=
    fun c T y => by
    have := (T.exp_stripCoord_mem (p := (0, y)) (by simpa using T.width_pos)).2
    simpa [space, qa] using this
  -- the orientation carried by the tube of `a`
  obtain ⟨σ, hσ⟩ : ∃ σ : Manifold.Orientation (𝓡 3) N, ∀ q ∈ Ta.slab,
      (Manifold.Orientation.euclidean 3).PreservesAt σ Ta.space q := by
    have prop : ∀ σ : Manifold.Orientation (𝓡 3) N,
        (Manifold.Orientation.euclidean 3).PreservesAt σ Ta.space (qa 0) →
        ∀ q ∈ Ta.slab, (Manifold.Orientation.euclidean 3).PreservesAt σ Ta.space q :=
      fun σ hσ q hq => Manifold.Orientation.PreservesAt.of_isPreconnected Ta.isPreconnected_slab
        (fun x hx => (Ta.contMDiffAt_space hx).of_le (by simp))
        (fun x hx => Ta.bijective_mfderiv_space hx) (hqa 0) hσ hq
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o
      (Ta.bijective_mfderiv_space (hqa 0)) with h | h
    · exact ⟨o, prop o h⟩
    · exact ⟨-o, prop _ h⟩
  -- one crossing
  have main : ∀ y v, a.strip (0, y) = b.strip (0, v) →
      deriv (fun u => Ta.radial (b.strip (0, u))) v *
        deriv (fun u => Tb.radial (a.strip (0, u))) y ≠ 0 ∧
      (deriv (fun u => Ta.radial (b.strip (0, u))) v *
        deriv (fun u => Tb.radial (a.strip (0, u))) y < 0 ↔
        (Manifold.Orientation.euclidean 3).PreservesAt σ Tb.space (qa v)) := by
    intro y v heq
    set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun q => Ta.coords y (Tb.space q)
    set φ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => Tb.coords v (a.strip (0, u))
    have hxa : Tb.space (qa v) = a.strip (0, y) := (hspace b Tb v).trans heq.symm
    have hdom : a.strip (0, y) ∈ Ta.dom :=
      (Ta.strip_mem (p := (0, y)) (by simpa using Ta.width_pos)).1
    have hdomb : a.strip (0, y) ∈ Tb.dom :=
      heq ▸ (Tb.strip_mem (p := (0, v)) (by simpa using Tb.width_pos)).1
    have hl : |((0 : ℝ), y).1| < Real.log 2 := by simpa using Real.log_pos one_lt_two
    have hh' : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ h (a.strip (0, y)) := by
      refine (contDiff_snd.contMDiff.contMDiffAt.comp _
        (Ta.contMDiffOn_symm.contMDiffAt (Ta.isOpen_dom.mem_nhds hdom))).congr_of_eventuallyEq ?_
      filter_upwards [Ta.isOpen_dom.mem_nhds hdom] with x hx
      show h x = (Ta.chart.symm x).2
      rw [← Ta.height_eq _ (Ta.chart.map_target hx), Ta.chart.right_inv hx]
    have hcoords : ∀ (c : Band h) (T : c.Tube) (w : ℝ), c.strip (0, w) = a.strip (0, y) →
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ (T.coords w) (a.strip (0, y)) := fun c T w hw => by
      have hd : a.strip (0, y) ∈ T.dom :=
        hw ▸ (T.strip_mem (p := (0, w)) (by simpa using T.width_pos)).1
      have key : ∀ i : Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => T.coords w x i)
          (a.strip (0, y)) := by
        intro i
        fin_cases i
        · exact T.contMDiffAt_radial hd
        · exact hw ▸ T.contMDiffAt_angle w
        · exact hh'
      exact ((PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 3 => ℝ)).contMDiff.contMDiffAt
        ).comp _ (contMDiffAt_pi_space.2 key)
    have hτs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ τ (qa v) :=
      (show ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Ta.coords y) (Tb.space (qa v)) from
        hxa ▸ hcoords a Ta y rfl).comp _ (Tb.contMDiffAt_space (hqb v))
    have hτv : τ (qa v) = qa y := by
      show Ta.coords y (Tb.space (qa v)) = _
      rw [hxa, coords, (Ta.strip_mem (p := (0, y)) (by simpa using Ta.width_pos)).2,
        Ta.angle_strip, a.map_strip hl]
    have hev : Ta.space ∘ τ =ᶠ[𝓝 (qa v)] Tb.space := by
      filter_upwards [(Tb.contMDiffAt_space (hqb v)).continuousAt.eventually_mem
        (Ta.isOpen_dom.mem_nhds (hxa.symm ▸ hdom))] with q hq
      exact Ta.space_coords hq y
    have hαs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun u : ℝ => a.strip (0, u)) y :=
      (a.contMDiffAt_strip hl).comp y (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    have hφm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ φ y :=
      ContMDiffAt.comp (g := Tb.coords v) y (hcoords b Tb v heq.symm) hαs
    have hφs : ContDiffAt ℝ ∞ φ y := contMDiffAt_iff_contDiffAt.1 hφm
    have hφy : φ y = qa v := by
      show Tb.coords v (a.strip (0, y)) = _
      rw [heq, coords, (Tb.strip_mem (p := (0, v)) (by simpa using Tb.width_pos)).2,
        Tb.angle_strip, b.map_strip (by simpa using Real.log_pos one_lt_two)]
    have hback : τ ∘ φ =ᶠ[𝓝 y] qa := by
      filter_upwards [Ta.eventually_angle_strip y,
        hαs.continuousAt.eventually_mem (Tb.isOpen_dom.mem_nhds hdomb)] with u hu hud
      show Ta.coords y (Tb.space (Tb.coords v (a.strip (0, u)))) = _
      rw [Tb.space_coords hud, coords,
        (Ta.strip_mem (p := (0, u)) (by simpa using Ta.width_pos)).2, hu,
        a.map_strip (by simpa using Real.log_pos one_lt_two)]
    have hτd : DifferentiableAt ℝ τ (qa v) :=
      (contMDiffAt_iff_contDiffAt.1 hτs).differentiableAt (by simp)
    set D := fderiv ℝ τ (qa v)
    set w := deriv φ y
    have hφd : HasDerivAt φ w y := (hφs.differentiableAt (by simp)).hasDerivAt
    -- the derivatives of the radii
    have he₁ : ∀ j : Fin 3, D (EuclideanSpace.single j 1) 2 = if j = 2 then 1 else 0 := fun j => by
      have h2 : (fun q => τ q 2) =ᶠ[𝓝 (qa v)] fun q => q 2 := by
        filter_upwards [Tb.isOpen_slab.mem_nhds (hqb v)] with q hq
        exact Tb.height_space hq
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (qa v)
        hτd.hasFDerivAt)
      have h4 := (h3.congr_of_eventuallyEq h2.symm).unique
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      have h5 := DFunLike.congr_fun h4 (EuclideanSpace.single j 1)
      simpa [eq_comm] using h5
    have hline : HasDerivAt qa (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) v := by
      have he : qa = fun u : ℝ => u • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := funext fun u =>
        by
        ext i; fin_cases i <;> simp [qa]
      rw [he]
      simpa using (hasDerivAt_id v).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    have hd : deriv (fun u => Ta.radial (b.strip (0, u))) v =
        D (EuclideanSpace.single 1 1) 0 := by
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt v
        (hτd.hasFDerivAt.comp_hasDerivAt v hline))
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).deriv
      show Ta.radial (b.strip (0, u)) = Ta.coords y (Tb.space (qa u)) 0
      rw [hspace]
      rfl
    have he : deriv (fun u => Tb.radial (a.strip (0, u))) y = w 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt y hφd).deriv
    have hw2 : w 2 = 0 := by
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt y hφd)
      refine h3.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => ?_))
      exact a.map_strip (p := (0, u)) (by simpa using Real.log_pos one_lt_two)
    have hDw : D w = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      have hline' : HasDerivAt qa (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) y := by
        have he : qa = fun u : ℝ => u • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
          funext fun u => by ext i; fin_cases i <;> simp [qa]
        rw [he]
        simpa using (hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      exact ((hτd.hasFDerivAt.comp_hasDerivAt_of_eq y hφd hφy.symm).congr_of_eventuallyEq
        hback.symm).unique hline'
    have hdecomp : w = w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        w 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hw2]
    set X₀ := D (EuclideanSpace.single 0 1) 0
    set Y₀ := D (EuclideanSpace.single 0 1) 1
    set X₁ := D (EuclideanSpace.single 1 1) 0
    set Y₁ := D (EuclideanSpace.single 1 1) 1
    set δ := X₀ * Y₁ - X₁ * Y₀
    have hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => D (EuclideanSpace.single j 1)) = δ := by
      rw [Module.Basis.det_apply, Matrix.det_fin_three]
      simp [Module.Basis.toMatrix_apply, he₁, δ, X₀, Y₀, X₁, Y₁]
    rw [hdecomp, map_add, map_smul, map_smul] at hDw
    have k0 : w 0 * X₀ + w 1 * X₁ = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hDw
    have k1 : w 0 * Y₀ + w 1 * Y₁ = 1 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hDw
    have hprod : w 0 * δ = -X₁ := by
      linear_combination Y₁ * k0 - X₁ * k1
    have hX₁ : X₁ ≠ 0 := by
      rw [← hd]
      exact (Ta.deriv_radial_ne_zero hab heq).2
    have hw0 : w 0 ≠ 0 := by
      rw [← he]
      exact (Tb.deriv_radial_ne_zero hab.symm heq.symm).2
    rw [hd, he]
    refine ⟨mul_ne_zero hX₁ hw0, ?_⟩
    have hσy : (Manifold.Orientation.euclidean 3).PreservesAt σ Ta.space (τ (qa v)) := by
      rw [hτv]
      exact hσ _ (hqa y)
    have hspd : MDifferentiableAt (𝓡 3) (𝓡 3) Ta.space (τ (qa v)) := by
      rw [hτv]
      exact (Ta.contMDiffAt_space (hqa y)).mdifferentiableAt (by simp)
    have hiff : 0 < δ ↔
        (Manifold.Orientation.euclidean 3).PreservesAt σ Tb.space (qa v) := by
      rw [← hdet]
      constructor
      · intro hpos
        exact (hσy.comp (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 hpos) hspd
          (hτs.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev
      · intro hP
        exact Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1
          (hσy.of_comp_left (hP.congr_of_eventuallyEq hev.symm) hspd
            (hτs.mdifferentiableAt (by simp)))
    rw [← hiff]
    have hδ : δ ≠ 0 := fun h => hX₁ (by rw [h, mul_zero] at hprod; linarith)
    have hneg : X₁ * w 0 * δ < 0 := by
      rw [mul_assoc, hprod]
      nlinarith [mul_self_pos.2 hX₁]
    constructor
    · intro hlt
      rcases hδ.lt_or_gt with h | h
      · nlinarith [mul_pos_of_neg_of_neg hlt h]
      · exact h
    · intro hpos
      rcases (mul_ne_zero hX₁ hw0).lt_or_gt with h | h
      · exact h
      · nlinarith [mul_pos h hpos]
  obtain ⟨n₁, i₁⟩ := main y₁ v₁ h₁
  obtain ⟨n₂, i₂⟩ := main y₂ v₂ h₂
  have hsame : (Manifold.Orientation.euclidean 3).PreservesAt σ Tb.space (qa v₁) ↔
      (Manifold.Orientation.euclidean 3).PreservesAt σ Tb.space (qa v₂) := by
    constructor <;> intro hP <;>
      exact Manifold.Orientation.PreservesAt.of_isPreconnected Tb.isPreconnected_slab
        (fun x hx => (Tb.contMDiffAt_space hx).of_le (by simp))
        (fun x hx => Tb.bijective_mfderiv_space hx) (hqb _) hP (hqb _)
  rcases n₁.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (i₂.2 (hsame.1 (i₁.1 h)))
  · rcases n₂.lt_or_gt with h' | h'
    · exact absurd (i₁.2 (hsame.2 (i₂.1 h'))) (not_lt.2 h.le)
    · exact mul_pos h h'

end Tube

end Band

end WaldhausenSphere

/-
A curve diagram on a surface with boundary: an arc of the closed half-plane.
-/
import Canon.Lemmas.CurveDiagram.LoopPieces
import Canon.Lemmas.CurveDiagram.ConvexDisc
import Canon.Lemmas.CurveDiagram.RimPoint
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Skein.HalfPlaneBand
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# An arc of the closed half-plane

The straight arc of the closed half-plane `EuclideanHalfSpace 2` from the boundary point
`(0, 0)` to the interior point `(1, 0)` is a curve diagram on a surface with boundary, with a
marked point on the boundary.  This file builds it, with two facts on closed discs.

* `CurveDiagram.norm_eq_one_of_re_eq_zero`: an embedded closed disc of a closed half-plane
  which is a neighbourhood of a point of the boundary line has this point on its rim.
* `CurveDiagram.exists_homotopy_ne_of_norm_eq_one`: in a closed disc two paths with the same
  ends which avoid a point of the rim are homotopic inside the disc away from this point.
* `CurveDiagram.halfPlaneArc`: the straight arc, with its one arc run forwards
  `CurveDiagram.halfPlaneSeg` and backwards `CurveDiagram.halfPlaneSegRev`; the half discs
  `CurveDiagram.halfPlaneDisc` round its boundary end are closed discs.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-! ### Discs around a point of the boundary line -/

section Rim

variable {X : Type*} [TopologicalSpace X]

/-- An embedded closed disc of a closed half-plane which is a neighbourhood of a point of the
boundary line has this point on its rim.  The half-plane is a space `X` with a continuous
map `φ` onto the complex numbers of real part `≥ 0` and its continuous inverse `ψ`.  A small
circle round a point inside the disc winds once round that point, but its image in the
half-plane can be contracted, away from the image of the point, to a point of the open
half-plane. -/
theorem norm_eq_one_of_re_eq_zero {φ : X → ℂ} {ψ : ℂ → X} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hψφ : ∀ x, ψ (φ x) = x) (hφψ : ∀ w : ℂ, 0 ≤ w.re → φ (ψ w) = w) (hre : ∀ x, 0 ≤ (φ x).re)
    {e : Metric.closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e) {z : Metric.closedBall (0 : ℂ) 1}
    (hz : (φ (e z)).re = 0) (hn : range e ∈ 𝓝 (e z)) : ‖(z : ℂ)‖ = 1 := by
  by_contra hne
  have hz1 : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hne
  -- the part of the half-plane near the point lies in the disc
  have hU : ψ ⁻¹' range e ∈ 𝓝 (φ (e z)) := hψ.continuousAt.preimage_mem_nhds (by rwa [hψφ])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  -- the disc near `z` is carried into that part
  have hf : Continuous fun w : Metric.closedBall (0 : ℂ) 1 ↦ φ (e w) := hφ.comp he.continuous
  obtain ⟨ε, hε, hcont⟩ := Metric.continuous_iff.1 hf z r hr
  set δ := min ε (1 - ‖(z : ℂ)‖) with hδ
  have hδ0 : 0 < δ := lt_min hε (sub_pos.2 hz1)
  have hmem : ∀ u : ℂ, ‖u - z‖ < δ → u ∈ Metric.closedBall (0 : ℂ) 1 := fun u hu ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 := norm_add_le (u - z) (z : ℂ)
    rw [sub_add_cancel] at h1
    linarith [min_le_right ε (1 - ‖(z : ℂ)‖)]
  have hnear : ∀ (u : ℂ) (hu : ‖u - z‖ < δ), dist (φ (e ⟨u, hmem u hu⟩)) (φ (e z)) < r :=
    fun u hu ↦ hcont _ (by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact hu.trans_le (min_le_left _ _))
  have hinj : ∀ a b : Metric.closedBall (0 : ℂ) 1, φ (e a) = φ (e b) → a = b := fun a b h ↦
    he.injective (by rw [← hψφ (e a), h, hψφ])
  -- a point near `z` which is carried into the open half-plane
  obtain ⟨c, hc, hcre⟩ : ∃ (c : ℂ) (hc : ‖c - z‖ < δ), 0 < (φ (e ⟨c, hmem c hc⟩)).re := by
    have hw : ∀ w : Circle, ‖(z + ((δ / 2 : ℝ) : ℂ) * (w : ℂ)) - z‖ < δ := fun w ↦ by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨w, hw'⟩ := exists_exp_pi_mul_eq
      (fun w ↦ (φ (e ⟨z + ((δ / 2 : ℝ) : ℂ) * (w : ℂ), hmem _ (hw w)⟩)).im)
      (Complex.continuous_im.comp (hf.comp (Continuous.subtype_mk (by fun_prop) _)))
    by_cases h1 : (φ (e ⟨z + ((δ / 2 : ℝ) : ℂ) * (w : ℂ), hmem _ (hw w)⟩)).re = 0
    · refine ⟨_, hw (Circle.exp Real.pi * w), lt_of_le_of_ne (hre _) fun h2 ↦ ?_⟩
      have h3 := congrArg Subtype.val (hinj _ _ (Complex.ext (h2.symm.trans h1.symm) hw'))
      simp only [coe_exp_pi_mul, mul_neg, add_right_inj] at h3
      have h4 : ((δ / 2 : ℝ) : ℂ) * (w : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h3
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact (div_pos hδ0 two_pos).ne' (Complex.ofReal_eq_zero.1 h5)
      · exact w.coe_ne_zero h5
    · exact ⟨_, hw w, lt_of_le_of_ne (hre _) (Ne.symm h1)⟩
  have hcz : c ≠ z := fun h ↦ hcre.ne'
    ((congrArg (fun a ↦ (φ (e a)).re)
      (Subtype.ext h : (⟨c, hmem c hc⟩ : Metric.closedBall (0 : ℂ) 1) = z)).trans hz)
  -- the circle round `z` through this point
  let γ : Path c c :=
    { toFun := fun t ↦ z + (c - z) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        simp only [Icc.coe_one, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.exp_two_pi_mul_I]
        ring }
  have hγ : ∀ t, γ t = z + (c - z) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) :=
    fun _ ↦ rfl
  have hγmem : ∀ t, ‖γ t - z‖ < δ := fun t ↦ by
    rwa [hγ, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hγne : ∀ t, γ t ≠ z := fun t h ↦ by
    rw [hγ, add_eq_left] at h
    exact mul_ne_zero (sub_ne_zero.2 hcz) (Complex.exp_ne_zero _) h
  have hwind : Winding.windAt z γ hγne = 2 * Real.pi * Complex.I := by
    rw [Winding.windAt_eq_of_lift z γ hγne
      (fun t ↦ Winding.logAt z c + ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) (by fun_prop)
      (fun t ↦ by rw [Complex.exp_add, Winding.exp_logAt hcz, hγ, add_sub_cancel_left]) (by simp)]
    simp
  -- its image is contracted inside the half-plane to the image of that point
  let H : unitInterval × unitInterval → ℂ := fun q ↦
    ((1 : ℝ) - (q.1 : ℝ)) • φ (e ⟨γ q.2, hmem _ (hγmem q.2)⟩) + (q.1 : ℝ) • φ (e ⟨c, hmem c hc⟩)
  have hH : ∀ q, H q = ((1 : ℝ) - (q.1 : ℝ)) • φ (e ⟨γ q.2, hmem _ (hγmem q.2)⟩) +
      (q.1 : ℝ) • φ (e ⟨c, hmem c hc⟩) := fun _ ↦ rfl
  have hHc : Continuous H := by
    have h1 : Continuous fun q : unitInterval × unitInterval ↦
        φ (e ⟨γ q.2, hmem _ (hγmem q.2)⟩) :=
      hf.comp (Continuous.subtype_mk (γ.continuous.comp continuous_snd) _)
    have h2 : Continuous fun q : unitInterval × unitInterval ↦ (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h2).smul h1).add (h2.smul continuous_const)
  have hHball : ∀ q, H q ∈ Metric.ball (φ (e z)) r := fun q ↦
    convex_ball _ _ (hnear _ (hγmem q.2)) (hnear c hc) (sub_nonneg.2 q.1.2.2) q.1.2.1
      (sub_add_cancel _ _)
  have hHre : ∀ q, 0 ≤ (H q).re := fun q ↦ by
    rw [hH, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) (hre _)) (mul_nonneg q.1.2.1 hcre.le)
  have hHne : ∀ q, H q ≠ φ (e z) := fun q h ↦ by
    rcases eq_or_lt_of_le q.1.2.1 with h0 | h0
    · rw [hH, ← h0, sub_zero, one_smul, zero_smul, add_zero] at h
      exact hγne q.2 (congrArg Subtype.val (hinj _ _ h))
    · have h1 : 0 < (H q).re := by
        rw [hH, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 q.1.2.2) (hre _))
          (mul_pos h0 hcre)
      rw [h, hz] at h1
      exact lt_irrefl _ h1
  have hHmem : ∀ q, ψ (H q) ∈ range e := fun q ↦ hball (hHball q)
  -- the contraction is carried back to the disc
  let g : range e ≃ₜ Metric.closedBall (0 : ℂ) 1 := he.toHomeomorph.symm
  have hge : ∀ w : range e, e (g w) = w := fun w ↦
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply w)
  let G : unitInterval × unitInterval → ℂ := fun q ↦ (g ⟨ψ (H q), hHmem q⟩ : ℂ)
  have hG : ∀ q, G q = (g ⟨ψ (H q), hHmem q⟩ : ℂ) := fun _ ↦ rfl
  have hGc : Continuous G :=
    continuous_subtype_val.comp (g.continuous.comp ((hψ.comp hHc).subtype_mk hHmem))
  have hGne : ∀ q, G q ≠ z := fun q h ↦ by
    have h1 : ψ (H q) = e z := by rw [← Subtype.ext h, hge]
    exact hHne q (by rw [← hφψ _ (hHre q), h1])
  have hGeq : ∀ (q) (a : Metric.closedBall (0 : ℂ) 1), H q = φ (e a) → G q = a := fun q a h ↦ by
    rw [hG]
    refine congrArg Subtype.val (he.injective ?_)
    rw [hge]
    simp only [h, hψφ]
  have hG0 : ∀ t, G (0, t) = γ t := fun t ↦
    hGeq (0, t) ⟨γ t, hmem _ (hγmem t)⟩ (by
      simp only [hH, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero])
  have hG1 : ∀ t, G (1, t) = c := fun t ↦
    hGeq (1, t) ⟨c, hmem c hc⟩ (by
      simp only [hH, Icc.coe_one, sub_self, zero_smul, one_smul, zero_add])
  have hGend : ∀ s t, γ t = c → G (s, t) = c := fun s t h ↦
    hGeq (s, t) ⟨c, hmem c hc⟩ (by
      rw [hH]
      simp only [h]
      rw [← add_smul, sub_add_cancel, one_smul])
  let F : Path.Homotopy γ (Path.refl c) :=
    { toFun := G
      continuous_toFun := hGc
      map_zero_left := fun t ↦ hG0 t
      map_one_left := fun t ↦ hG1 t
      prop' := fun s t ht ↦ by
        rcases ht with rfl | rfl
        · exact (hGend s 0 γ.source).trans γ.source.symm
        · exact (hGend s 1 γ.target).trans γ.target.symm }
  have h0 : Winding.windAt z (Path.refl c) (fun _ ↦ hcz) = 0 := by
    rw [Winding.windAt_eq_of_lift z (Path.refl c) (fun _ ↦ hcz) (fun _ ↦ Winding.logAt z c)
      continuous_const (fun _ ↦ Winding.exp_logAt hcz) rfl, sub_self]
  have h1 := Winding.windAt_eq_of_homotopy z F (fun q ↦ hGne q) hγne (fun _ ↦ hcz)
  rw [hwind, h0] at h1
  exact Complex.two_pi_I_ne_zero h1

end Rim

/-- In a closed disc two paths with the same ends which avoid a point of the rim are
homotopic, with fixed ends, inside the disc and away from this point: the closed unit disc
without a point of the unit circle is convex. -/
theorem exists_homotopy_ne_of_norm_eq_one {S : Type*} [TopologicalSpace S]
    {e : Metric.closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e) {z : Metric.closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) {x y : S} (p q : Path x y) (hp : ∀ t, p t ∈ range e \ {e z})
    (hq : ∀ t, q t ∈ range e \ {e z}) :
    ∃ F : Path.Homotopy p q, ∀ u, F u ∈ range e \ {e z} := by
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) 1 \ {(z : ℂ)}) := by
    intro a ha b hb s t hs ht hst
    refine ⟨convex_closedBall _ _ ha.1 hb.1 hs ht hst, fun h ↦ ?_⟩
    rw [mem_singleton_iff] at h
    rcases eq_or_lt_of_le hs with rfl | hs'
    · rw [zero_add] at hst
      rw [hst, zero_smul, one_smul, zero_add] at h
      exact hb.2 h
    rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [add_zero] at hst
      rw [hst, zero_smul, one_smul, add_zero] at h
      exact ha.2 h
    by_cases hab : a = b
    · rw [hab, ← add_smul, hst, one_smul] at h
      exact hb.2 h
    · have h1 := strictConvex_closedBall ℝ (0 : ℂ) 1 ha.1 hb.1 hab hs' ht' hst
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, h, hz] at h1
      exact lt_irrefl _ h1
  -- pull the two paths back to the unit disc of the plane
  let g : range e ≃ₜ Metric.closedBall (0 : ℂ) 1 := he.toHomeomorph.symm
  have hge : ∀ w : range e, e (g w) = w := fun w ↦
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply w)
  have hgne : ∀ w : range e, (w : S) ≠ e z → (g w : ℂ) ≠ z := fun w hw h ↦
    hw (by rw [← hge w, Subtype.ext h])
  let p₀ : Path (g ⟨x, p.source ▸ (hp 0).1⟩ : ℂ) (g ⟨y, p.target ▸ (hp 1).1⟩) :=
    { toFun := fun t ↦ g ⟨p t, (hp t).1⟩
      continuous_toFun := continuous_subtype_val.comp
        (g.continuous.comp (p.continuous.subtype_mk fun t ↦ (hp t).1))
      source' := by simp only [p.source]
      target' := by simp only [p.target] }
  let q₀ : Path (g ⟨x, p.source ▸ (hp 0).1⟩ : ℂ) (g ⟨y, p.target ▸ (hp 1).1⟩) :=
    { toFun := fun t ↦ g ⟨q t, (hq t).1⟩
      continuous_toFun := continuous_subtype_val.comp
        (g.continuous.comp (q.continuous.subtype_mk fun t ↦ (hq t).1))
      source' := by simp only [q.source]
      target' := by simp only [q.target] }
  obtain ⟨F₀, hF₀⟩ := exists_homotopy_of_convex hconv p₀ q₀
    (fun t ↦ ⟨(g ⟨p t, (hp t).1⟩).2, hgne _ (hp t).2⟩)
    fun t ↦ ⟨(g ⟨q t, (hq t).1⟩).2, hgne _ (hq t).2⟩
  refine ⟨{ toFun := fun u ↦ e ⟨F₀ u, (hF₀ u).1⟩
            continuous_toFun := he.continuous.comp (F₀.continuous.subtype_mk fun u ↦ (hF₀ u).1)
            map_zero_left := fun t ↦ ?_
            map_one_left := fun t ↦ ?_
            prop' := fun u t ht ↦ ?_ }, fun u ↦ ⟨mem_range_self _, fun h ↦ ?_⟩⟩
  · exact (congrArg e (Subtype.ext (F₀.apply_zero t))).trans (hge ⟨p t, (hp t).1⟩)
  · exact (congrArg e (Subtype.ext (F₀.apply_one t))).trans (hge ⟨q t, (hq t).1⟩)
  · exact (congrArg e (Subtype.ext (F₀.prop' u t ht))).trans (hge ⟨p t, (hp t).1⟩)
  · exact (hF₀ u).2 (congrArg Subtype.val (he.injective h))

/-! ### The closed half-plane -/

section HalfPlane

open Skein.HalfPlaneBand

/-- The point of the closed half-plane `EuclideanHalfSpace 2` with coordinates `(x₀, x₁)`, as
the complex number `x₀ + x₁ i`. -/
noncomputable def halfPlaneCoord (x : EuclideanHalfSpace 2) : ℂ :=
  ⟨x.val 0, x.val 1⟩

/-- The coordinates of the closed half-plane are continuous. -/
theorem continuous_halfPlaneCoord : Continuous halfPlaneCoord := by
  have h : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 ↦ x.val i := fun i ↦
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))

/-- The point `(max (re w) 0, im w)` of the closed half-plane depends continuously on `w`. -/
theorem continuous_pt_re_im : Continuous fun w : ℂ ↦ pt w.re w.im := by
  unfold pt
  refine (𝓡∂ 2).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-- A point of the closed half-plane is the point with its own two coordinates. -/
theorem pt_halfPlaneCoord (x : EuclideanHalfSpace 2) :
    pt (halfPlaneCoord x).re (halfPlaneCoord x).im = x := by
  apply EuclideanHalfSpace.ext
  rw [pt_val]
  change !₂[max (x.val 0) 0, x.val 1] = x.val
  rw [max_eq_left x.property]
  ext i
  fin_cases i <;> rfl

/-- The coordinates of the point `(a, b)` of the closed half-plane. -/
theorem halfPlaneCoord_pt {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : halfPlaneCoord (pt a b) = ⟨a, b⟩ := by
  rw [halfPlaneCoord, pt_val_zero, pt_val_one, max_eq_left ha]

/-- The first coordinate of a point of the closed half-plane is not negative. -/
theorem halfPlaneCoord_re_nonneg (x : EuclideanHalfSpace 2) : 0 ≤ (halfPlaneCoord x).re :=
  x.property

/-- The part of the closed half-plane at distance at most `r` from the point `(0, 0)` of the
boundary line. -/
def halfPlaneDisc (r : ℝ) : Set (EuclideanHalfSpace 2) :=
  halfPlaneCoord ⁻¹' Metric.closedBall 0 r

/-- A half disc of the closed half-plane round a point of the boundary line is a closed
disc. -/
theorem isClosedDisc_halfPlaneDisc {r : ℝ} (hr : 0 < r) :
    IsClosedDisc (EuclideanHalfSpace 2) (halfPlaneDisc r) := by
  have hint : (interior (Metric.closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.re})).Nonempty := by
    refine ⟨((r / 2 : ℝ) : ℂ), interior_maximal (fun w hw ↦ ?_) Metric.isOpen_ball
      (Metric.mem_ball_self (half_pos hr))⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · have h1 := norm_add_le (w - ((r / 2 : ℝ) : ℂ)) ((r / 2 : ℝ) : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le] at h1
      linarith
    · have h1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hw.le)).1
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      change 0 ≤ w.re
      linarith
  obtain ⟨e, he, hrange, -⟩ := exists_isEmbedding_range_eq_of_convex
    ((convex_closedBall (0 : ℂ) r).inter (convex_halfSpace_re_ge 0))
    ((isCompact_closedBall (0 : ℂ) r).inter_right
      (isClosed_le continuous_const Complex.continuous_re)) hint
  have hmem : ∀ z, e z ∈ Metric.closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.re} := fun z ↦
    hrange ▸ mem_range_self z
  have hcoord : ∀ z, halfPlaneCoord (pt (e z).re (e z).im) = e z := fun z ↦
    halfPlaneCoord_pt (hmem z).2 _
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : T2Space (EuclideanHalfSpace 2) :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : EuclideanHalfSpace 2 → _)).t2Space
  refine ⟨fun z ↦ pt (e z).re (e z).im,
    (Continuous.isClosedEmbedding (continuous_pt_re_im.comp he.continuous) fun a b h ↦
      he.injective ?_).isEmbedding, ?_⟩
  · rw [← hcoord a, ← hcoord b]
    exact congrArg halfPlaneCoord h
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      change halfPlaneCoord (pt (e z).re (e z).im) ∈ Metric.closedBall 0 r
      rw [hcoord]
      exact (hmem z).1
    · intro hx
      have h1 : halfPlaneCoord x ∈ range e := by
        rw [hrange]
        exact ⟨hx, halfPlaneCoord_re_nonneg x⟩
      obtain ⟨z, hz⟩ := h1
      exact ⟨z, by simp only [hz, pt_halfPlaneCoord]⟩

end HalfPlane

/-! ### The straight arc of the half-plane -/

section Arc

open Skein.HalfPlaneBand
open scoped EuclideanSpace

open Classical in
/-- The marked points of the straight arc of the closed half-plane: the point `(0, 0)` of the
boundary line and the point `(1, 0)`, a puncture. -/
noncomputable def halfPlaneMarks : Finset (EuclideanHalfSpace 2) :=
  {pt 0 0, pt 1 0}

/-- The marked points are `(0, 0)` and `(1, 0)`. -/
theorem mem_halfPlaneMarks {x : EuclideanHalfSpace 2} :
    x ∈ halfPlaneMarks ↔ x = pt 0 0 ∨ x = pt 1 0 := by
  classical
  rw [halfPlaneMarks, Finset.mem_insert, Finset.mem_singleton]

/-- Two interior points of the one-arc parameter space with the same image under
`s ↦ (s, 0)` are equal. -/
theorem eq_of_pt_eq (a b : (Fin 1 ⊕ Fin 0) × ℝ) (ha : a.2 ∈ openDom a.1)
    (hb : b.2 ∈ openDom b.1) (h : pt a.2 0 = pt b.2 0) : a = b := by
  obtain ⟨i | i, s⟩ := a
  · obtain ⟨j | j, t⟩ := b
    · obtain rfl := Subsingleton.elim i j
      have hs : 0 < s := ha.1
      have ht : 0 < t := hb.1
      rw [pt_eq_iff, max_eq_left hs.le, max_eq_left ht.le] at h
      rw [show s = t from h.1]
    · exact j.elim0
  · exact i.elim0

/-- The straight arc `s ↦ (s, 0)` of the closed half-plane from the point `(0, 0)` of the
boundary line to the puncture `(1, 0)`, a one-arc diagram on a surface with boundary. -/
noncomputable def halfPlaneArc : CurveDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) halfPlaneMarks where
  nA := 1
  nL := 0
  path _ s := pt s 0
  contMDiffOn c := by
    rcases c with i | j
    · exact contMDiffOn_pt contDiffOn_id contDiffOn_const fun s hs ↦ hs.1
    · exact j.elim0
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1)
        (π := fun y : EuclideanHalfSpace 2 ↦ y.val 0)
        (Manifold.mdifferentiableAt_halfSpace_coord 0 _)
        ((contMDiffOn_pt (E' := ℝ) (n := ∞) contDiffOn_id contDiffOn_const
          fun s hs ↦ hs.1).mdifferentiableOn (by simp) s hs')
        (uniqueDiffOn_Icc zero_lt_one s hs') ?_ one_ne_zero
      refine (hasDerivWithinAt_id s _).congr (fun t ht ↦ ?_) ?_
      · change (pt t 0).val 0 = t
        rw [pt_val_zero, max_eq_left ht.1]
      · change (pt s 0).val 0 = s
        rw [pt_val_zero, max_eq_left hs'.1]
    · exact j.elim0
  periodic j := j.elim0
  end_mem _ := ⟨mem_halfPlaneMarks.2 (.inl rfl), mem_halfPlaneMarks.2 (.inr rfl)⟩
  notMem c s hs := by
    rcases c with i | j
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      rw [mem_union, not_or, pt_mem_boundary_iff, Finset.mem_coe, mem_halfPlaneMarks, pt_eq_iff,
        pt_eq_iff]
      refine ⟨not_le.2 hs'.1, ?_⟩
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · rw [max_eq_left hs'.1.le, max_self] at h
        exact hs'.1.ne' h
      · rw [max_eq_left hs'.1.le, max_eq_left zero_le_one] at h
        exact hs'.2.ne h
    · exact j.elim0
  simple a b _ ha hb _ hab _ := Or.inl (eq_of_pt_eq a b ha hb hab)
  transverse a b ha hb hne hab := absurd (eq_of_pt_eq a b ha hb hab) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    hne (eq_of_pt_eq a b ha hb (hxa.trans hxb.symm))

/-- On `[0, 1]` the straight arc of the half-plane, as a continuous map, is `s ↦ (s, 0)`. -/
theorem curve_halfPlaneArc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 1) :
    halfPlaneArc.curve (.inl i) s = pt s 0 := by
  change halfPlaneArc.path (.inl i) (projIcc 0 1 zero_le_one s) = _
  rw [projIcc_of_mem _ hs]
  rfl

/-- The coordinates of the point of parameter `s` of the straight arc of the half-plane. -/
theorem halfPlaneCoord_curve_halfPlaneArc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 1) :
    halfPlaneCoord (halfPlaneArc.curve (.inl i) s) = s := by
  rw [curve_halfPlaneArc hs, halfPlaneCoord_pt hs.1]
  rfl

/-- The whole straight arc of the half-plane, run forwards from the boundary point to the
puncture. -/
noncomputable def halfPlaneSeg : halfPlaneArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 0, 1, left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, zero_ne_one,
    .inr ⟨rfl, .inl rfl⟩, .inr ⟨rfl, .inr rfl⟩⟩

/-- The whole straight arc of the half-plane, run backwards from the puncture to the boundary
point. -/
noncomputable def halfPlaneSegRev : halfPlaneArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 1, 0, right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one, one_ne_zero,
    .inr ⟨rfl, .inr rfl⟩, .inr ⟨rfl, .inl rfl⟩⟩

end Arc

/-! ### The points of the arc -/

section Points

open Skein.HalfPlaneBand
open scoped EuclideanSpace

/-- The boundary end of the straight arc of the half-plane is the point `(0, 0)`. -/
theorem curve_halfPlaneArc_zero : halfPlaneArc.curve (.inl (0 : Fin 1)) 0 = pt 0 0 :=
  curve_halfPlaneArc (left_mem_Icc.2 zero_le_one) 0

/-- The points of the straight arc of the half-plane of parameter at most `r` lie in the half
disc of radius `r`. -/
theorem curve_halfPlaneArc_mem_halfPlaneDisc {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) r) (hr : r ≤ 1) :
    halfPlaneArc.curve (.inl (0 : Fin 1)) s ∈ halfPlaneDisc r := by
  change halfPlaneCoord _ ∈ Metric.closedBall 0 r
  rw [halfPlaneCoord_curve_halfPlaneArc ⟨hs.1, hs.2.trans hr⟩, mem_closedBall_zero_iff,
    Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact hs.2

/-- The straight arc of the half-plane leaves its boundary end at once. -/
theorem curve_halfPlaneArc_ne {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    halfPlaneArc.curve (.inl (0 : Fin 1)) s ≠ pt 0 0 := fun h ↦ by
  rw [curve_halfPlaneArc ⟨hs.1.le, hs.2⟩, pt_eq_iff, max_eq_left hs.1.le, max_self] at h
  exact hs.1.ne' h.1

/-- The interior points of the straight arc of the half-plane are not marked. -/
theorem curve_halfPlaneArc_notMem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    halfPlaneArc.curve (.inl (0 : Fin 1)) s ∉ halfPlaneMarks := fun h ↦ by
  rcases mem_halfPlaneMarks.1 h with h | h
  · exact curve_halfPlaneArc_ne ⟨hs.1, hs.2.le⟩ h
  · rw [curve_halfPlaneArc ⟨hs.1.le, hs.2.le⟩, pt_eq_iff, max_eq_left hs.1.le,
      max_eq_left zero_le_one] at h
    exact hs.2.ne h.1

/-- A half disc of radius less than `1` round the boundary end of the straight arc contains no
other marked point. -/
theorem marks_inter_halfPlaneDisc {r : ℝ} (hr : r < 1) :
    ↑halfPlaneMarks ∩ halfPlaneDisc r ⊆ {pt 0 0} := by
  rintro x ⟨hx, hxr⟩
  rcases mem_halfPlaneMarks.1 hx with rfl | rfl
  · rfl
  · exfalso
    change halfPlaneCoord (pt 1 0) ∈ Metric.closedBall 0 r at hxr
    rw [halfPlaneCoord_pt zero_le_one, mem_closedBall_zero_iff,
      show (⟨1, 0⟩ : ℂ) = 1 from rfl, norm_one] at hxr
    linarith

end Points

end CurveDiagram

/-
The collapse of the torus onto the sphere.
-/
import Canon.Lemmas.Bordism.SphereTorus.Spherical
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The collapse of the torus onto the sphere

The map `BordismB.SphereTorus.collapse` sends the circle `t = 0` of the torus `ℝ² / ℤ²` to the
north pole of the sphere, and the rest of the torus diffeomorphically, preserving orientation,
onto the complement of the two poles; near the circle, the points with `t` slightly above `0`
go near the north pole and those with `t` slightly below `1` go near the south pole.  The
coordinates `BordismB.SphereTorus.polarTorus` are smooth coordinates of the torus around the
circle.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace BordismB.SphereTorus

/-- The representative in `[0, 1)²` of the class of a point of the plane has the fractional
parts of its coordinates. -/
theorem lift_proj_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    FlatTorus.lift (FlatTorus.proj z) i = Int.fract (z i) := by
  have h := AddCircle.coe_equivIco_mk_apply (1 : ℝ) (z i)
  simp only [div_one, mul_one] at h
  exact h

/-- The coordinates of the representative of a point of the torus lie in `[0, 1)`. -/
theorem lift_mem_Ico (y : FlatTorus 2) (i : Fin 2) : FlatTorus.lift y i ∈ Set.Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 (y i)).2
  exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩

/-- The collapse in the coordinates of the plane: spherical coordinates of the fractional part
of `t`. -/
theorem collapse_proj (z : EuclideanSpace ℝ (Fin 2)) :
    collapse (FlatTorus.proj z) = sphPt !₂[Int.fract (z 0), z 1] := by
  rw [collapse]
  refine sphPt_eq_of_sub_eq_intCast ?_ (-⌊z 1⌋) ?_
  · rw [lift_proj_apply]; rfl
  · rw [lift_proj_apply]
    change Int.fract (z 1) - z 1 = ((-⌊z 1⌋ : ℤ) : ℝ)
    rw [Int.fract]; push_cast; ring

/-- The circle `t = 0` of the torus is the image of the axis `r = 0` of the coordinates
`(r, θ)`. -/
theorem lift_fst_eq_zero_iff (y : FlatTorus 2) :
    FlatTorus.lift y 0 = 0 ↔ ∃ θ : ℝ, polarTorus (0, θ) = y := by
  constructor
  · intro h
    refine ⟨2 * Real.pi * FlatTorus.lift y 1, ?_⟩
    rw [polarTorus]
    conv_rhs => rw [← FlatTorus.proj_lift y]
    refine congrArg FlatTorus.proj ?_
    ext i
    fin_cases i
    · simp [h]
    · have hpi : (2 * Real.pi) ≠ 0 := by positivity
      simp [mul_div_cancel_left₀ _ hpi]
  · rintro ⟨θ, rfl⟩
    rw [polarTorus, lift_proj_apply]
    simp

/-- Two points of the axis `r = 0` give the same point of the torus exactly when their
coordinates `θ` differ by a multiple of `2 π`. -/
theorem polarTorus_zero_eq_iff (θ θ' : ℝ) :
    polarTorus (0, θ) = polarTorus (0, θ') ↔ ∃ n : ℤ, θ' - θ = n * (2 * Real.pi) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [polarTorus, polarTorus, FlatTorus.proj_eq_proj_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 1
    refine ⟨n, ?_⟩
    have hn' : θ' / (2 * Real.pi) - θ / (2 * Real.pi) = n := by simpa using hn
    field_simp at hn'
    linarith
  · rintro ⟨n, hn⟩ i
    fin_cases i
    · exact ⟨0, by simp⟩
    · refine ⟨n, ?_⟩
      change θ' / (2 * Real.pi) - θ / (2 * Real.pi) = n
      field_simp
      linarith

/-- The collapse sends the circle `t = 0` to the north pole. -/
theorem collapse_of_lift_fst_eq_zero {y : FlatTorus 2} (h : FlatTorus.lift y 0 = 0) :
    collapse y = north :=
  sphPt_of_fst_eq_zero h

/-- Off the circle `t = 0`, the first coordinate of the representative lies strictly between
`0` and `1`. -/
theorem lift_fst_mem_Ioo {y : FlatTorus 2} (h : FlatTorus.lift y 0 ≠ 0) :
    0 < FlatTorus.lift y 0 ∧ FlatTorus.lift y 0 < 1 :=
  ⟨lt_of_le_of_ne (lift_mem_Ico y 0).1 (Ne.symm h), (lift_mem_Ico y 0).2⟩

/-- The collapse is a bijection from the complement of the circle `t = 0` onto the complement
of the two poles. -/
theorem bijOn_collapse :
    Set.BijOn collapse {y | FlatTorus.lift y 0 ≠ 0} {north, south}ᶜ := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, fun x hx => ?_⟩
  · obtain ⟨h0, h1⟩ := lift_fst_mem_Ioo hy
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨sphPt_ne_north h0 h1, sphPt_ne_south h0 h1⟩
  · obtain ⟨h0, h1⟩ := lift_fst_mem_Ioo hy
    obtain ⟨h0', h1'⟩ := lift_fst_mem_Ioo hy'
    obtain ⟨e0, n, hn⟩ := eq_of_sphPt_eq h0 h1 h0' h1' h
    rw [← FlatTorus.proj_lift y, ← FlatTorus.proj_lift y', FlatTorus.proj_eq_proj_iff]
    intro i
    fin_cases i
    · exact ⟨0, by simp [e0]⟩
    · exact ⟨n, hn⟩
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    obtain ⟨z, h0, h1, rfl⟩ := exists_sphPt_eq x hx.1 hx.2
    have hf : Int.fract (z 0) = z 0 := Int.fract_eq_self.2 ⟨h0.le, h1⟩
    refine ⟨FlatTorus.proj z, ?_, ?_⟩
    · change FlatTorus.lift (FlatTorus.proj z) 0 ≠ 0
      rw [lift_proj_apply, hf]
      exact h0.ne'
    · rw [collapse_proj, hf]
      refine congrArg sphPt ?_
      ext i
      fin_cases i <;> rfl

/-- The first coordinate `(2 / π) arctan (r / 2)` of the coordinates `(r, θ)` lies strictly
between `-1` and `1`. -/
theorem abs_two_div_pi_mul_arctan_lt (r : ℝ) :
    -1 < 2 / Real.pi * Real.arctan (r / 2) ∧ 2 / Real.pi * Real.arctan (r / 2) < 1 := by
  have hpi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan (r / 2)
  have h2 := Real.arctan_lt_pi_div_two (r / 2)
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hpi]; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hpi]; linarith

/-- For `r > 0` the collapse of the point of coordinates `(r, θ)` has colatitude
`2 arctan (r / 2)` and longitude `θ`. -/
theorem collapse_polarTorus_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    collapse (polarTorus (r, θ)) =
      sphPt !₂[2 / Real.pi * Real.arctan (r / 2), θ / (2 * Real.pi)] := by
  have h0 : 0 < 2 / Real.pi * Real.arctan (r / 2) :=
    mul_pos (div_pos two_pos Real.pi_pos)
      (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono (half_pos hr))
  rw [polarTorus, collapse_proj]
  refine congrArg sphPt ?_
  ext i
  fin_cases i
  · exact Int.fract_eq_self.2 ⟨h0.le, (abs_two_div_pi_mul_arctan_lt r).2⟩
  · rfl

/-- For `r < 0` the collapse of the point of coordinates `(r, θ)` has colatitude
`π - 2 arctan (-r / 2)` and longitude `θ`. -/
theorem collapse_polarTorus_of_neg {r : ℝ} (hr : r < 0) (θ : ℝ) :
    collapse (polarTorus (r, θ)) =
      sphPt !₂[1 - 2 / Real.pi * Real.arctan (-r / 2), θ / (2 * Real.pi)] := by
  have h0 : 2 / Real.pi * Real.arctan (r / 2) < 0 :=
    mul_neg_of_pos_of_neg (div_pos two_pos Real.pi_pos)
      (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by linarith))
  rw [polarTorus, collapse_proj]
  refine congrArg sphPt ?_
  ext i
  fin_cases i
  · change Int.fract (2 / Real.pi * Real.arctan (r / 2)) =
      1 - 2 / Real.pi * Real.arctan (-r / 2)
    rw [neg_div, Real.arctan_neg, mul_neg, sub_neg_eq_add, Int.fract_eq_iff]
    refine ⟨by linarith [(abs_two_div_pi_mul_arctan_lt r).1], by linarith, -1, ?_⟩
    push_cast; ring
  · rfl

/-- A point of the plane depends continuously on its two coordinates. -/
theorem continuous_vecTwo {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => (!₂[a x, b x] : EuclideanSpace ℝ (Fin 2)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb

/-- A continuous map of the sphere which takes the same value at the two poles gives, after the
collapse, a continuous map of the torus. -/
theorem continuous_comp_collapse {X : Type*} [TopologicalSpace X]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hf : Continuous f)
    (h : f north = f south) : Continuous fun y => f (collapse y) := by
  refine FlatTorus.isQuotientMap_proj.continuous_iff.2 ?_
  have hF : Continuous (Function.uncurry fun (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) =>
      f (sphPt !₂[t, z 1])) :=
    hf.comp (contMDiff_sphPt.continuous.comp (continuous_vecTwo continuous_snd
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst)))
  have key := hF.continuousOn.comp_fract (s := fun z : EuclideanSpace ℝ (Fin 2) => z 0)
    (EuclideanSpace.proj (0 : Fin 2)).continuous (fun z => by
      change f (sphPt !₂[0, z 1]) = f (sphPt !₂[1, z 1])
      rw [sphPt_of_fst_eq_zero (z := !₂[0, z 1]) rfl, sphPt_of_fst_eq_one (z := !₂[1, z 1]) rfl,
        h])
  refine key.congr fun z => ?_
  change f (sphPt !₂[Int.fract (z 0), z 1]) = f (collapse (FlatTorus.proj z))
  rw [collapse_proj]

/-- Near a point of the open strip `0 < t < 1` of the plane, the collapse after the covering
projection is the map of spherical coordinates. -/
theorem collapse_comp_proj_eventuallyEq {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0)
    (h1 : z 0 < 1) : collapse ∘ FlatTorus.proj =ᶠ[nhds z] sphPt := by
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | 0 < w 0 ∧ w 0 < 1} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)
  filter_upwards [hopen.mem_nhds (show z ∈ {w : EuclideanSpace ℝ (Fin 2) | 0 < w 0 ∧ w 0 < 1}
    from ⟨h0, h1⟩)] with w hw
  rw [Function.comp_apply, collapse_proj, Int.fract_eq_self.2 ⟨hw.1.le, hw.2⟩]
  refine congrArg sphPt ?_
  ext i
  fin_cases i <;> rfl

/-- A map of the torus is smooth at the class of a point of the plane as soon as, near this
point, its composite with the covering projection is a smooth map. -/
theorem contMDiffAt_of_comp_proj_eventuallyEq
    {F : FlatTorus 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {G : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {z : EuclideanSpace ℝ (Fin 2)} (hG : ContMDiffAt (𝓡 2) (𝓡 2) ∞ G z)
    (h : F ∘ FlatTorus.proj =ᶠ[nhds z] G) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ F (FlatTorus.proj z) := by
  have hp : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (FlatTorus.proj : EuclideanSpace ℝ (Fin 2) → FlatTorus 2) z :=
    FlatTorus.isLocalDiffeomorph_proj ∞ z
  have hψz : hp.localInverse (FlatTorus.proj z) = z :=
    hp.localInverse_left_inv hp.localInverse_mem_target
  have hψc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ hp.localInverse (FlatTorus.proj z) :=
    hp.localInverse_contMDiffAt
  have hev : F =ᶠ[nhds (FlatTorus.proj z)] G ∘ hp.localInverse := by
    have h1 : ∀ᶠ q in nhds (FlatTorus.proj z),
        (F ∘ FlatTorus.proj) (hp.localInverse q) = G (hp.localInverse q) :=
      (hψc.continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds hψz))).eventually h
    filter_upwards [h1, hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source]
      with q hq hqs
    rw [Function.comp_apply, ← hq, Function.comp_apply, hp.localInverse_right_inv hqs]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  exact ContMDiffAt.comp (FlatTorus.proj z) (by rw [hψz]; exact hG) hψc

/-- The collapse is smooth at every point off the circle `t = 0`. -/
theorem contMDiffAt_collapse {y : FlatTorus 2} (h : FlatTorus.lift y 0 ≠ 0) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ collapse y := by
  obtain ⟨h0, h1⟩ := lift_fst_mem_Ioo h
  have key := contMDiffAt_of_comp_proj_eventuallyEq (contMDiff_sphPt (FlatTorus.lift y))
    (collapse_comp_proj_eventuallyEq h0 h1)
  rwa [FlatTorus.proj_lift] at key

/-- The collapse is smooth off the circle `t = 0`. -/
theorem contMDiffOn_collapse :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ collapse {y | FlatTorus.lift y 0 ≠ 0} :=
  fun _ hy => (contMDiffAt_collapse hy).contMDiffWithinAt

/-- Off the circle `t = 0`, the collapse preserves orientation, from the standard orientation of
the torus to the standard orientation of the sphere. -/
theorem preservesAt_collapse {y : FlatTorus 2} (h : FlatTorus.lift y 0 ≠ 0) :
    (FlatTorus.orientation 2).PreservesAt (sphereOrientation 2) collapse y := by
  obtain ⟨h0, h1⟩ := lift_fst_mem_Ioo h
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) collapse (FlatTorus.proj (FlatTorus.lift y)) := by
    rw [FlatTorus.proj_lift]
    exact (contMDiffAt_collapse h).mdifferentiableAt (by simp)
  have key := Orientation.PreservesAt.of_comp_right
    (FlatTorus.preserves_proj 2 (FlatTorus.lift y))
    ((preservesAt_sphPt h0 h1).congr_of_eventuallyEq
      (collapse_comp_proj_eventuallyEq h0 h1).symm)
    hd ((FlatTorus.contMDiff_proj 1 (FlatTorus.lift y)).mdifferentiableAt one_ne_zero)
  rwa [FlatTorus.proj_lift] at key

/-- The coordinates `(r, θ)` before the covering projection: the point
`((2 / π) arctan (r / 2), θ / 2π)` of the plane. -/
def polarPlane (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 / Real.pi * Real.arctan (x.1 / 2), x.2 / (2 * Real.pi)]

/-- The coordinates `(r, θ)` are the covering projection after `polarPlane`. -/
theorem polarTorus_eq : polarTorus = FlatTorus.proj ∘ polarPlane :=
  rfl

/-- The map `polarPlane` is smooth. -/
theorem contDiff_polarPlane : ContDiff ℝ ∞ polarPlane := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul (ContDiff.arctan (contDiff_fst.div_const 2))
  · exact contDiff_snd.div_const _

/-- The differential of `polarPlane` is injective at every point. -/
theorem injective_fderiv_polarPlane (x : ℝ × ℝ) :
    Function.Injective (fderiv ℝ polarPlane x) := by
  have hd : HasFDerivAt polarPlane (fderiv ℝ polarPlane x) x :=
    (contDiff_polarPlane.differentiable (by simp) x).hasFDerivAt
  have d0 : HasDerivAt (fun r : ℝ => 2 / Real.pi * Real.arctan (r / 2))
      (2 / Real.pi * (1 / (1 + (x.1 / 2) ^ 2) * (1 / 2))) x.1 :=
    (HasDerivAt.arctan ((hasDerivAt_id x.1).div_const 2)).const_mul (2 / Real.pi)
  have h0 : HasFDerivAt (fun p : ℝ × ℝ => 2 / Real.pi * Real.arctan (p.1 / 2))
      ((2 / Real.pi * (1 / (1 + (x.1 / 2) ^ 2) * (1 / 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ => 2 / Real.pi * Real.arctan (r / 2))
      (f := Prod.fst) x d0 hasFDerivAt_fst
  have d1 : HasDerivAt (fun θ : ℝ => θ / (2 * Real.pi)) (1 / (2 * Real.pi)) x.2 :=
    (hasDerivAt_id x.2).div_const (2 * Real.pi)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2 / (2 * Real.pi))
      ((1 / (2 * Real.pi)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun θ : ℝ => θ / (2 * Real.pi)) (f := Prod.snd) x d1
      hasFDerivAt_snd
  have hd' := hasFDerivWithinAt_euclidean.1 (hd.hasFDerivWithinAt (s := Set.univ))
  have e0 := (hasFDerivWithinAt_univ.1 (hd' 0)).unique h0
  have e1 := (hasFDerivWithinAt_univ.1 (hd' 1)).unique h1
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv0 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) e0
  have hv1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) e1
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hv0 hv1
  have hc0 : 2 / Real.pi * (1 / (1 + (x.1 / 2) ^ 2) * (1 / 2)) ≠ 0 := by positivity
  have hc1 : 1 / (2 * Real.pi) ≠ 0 := by positivity
  exact Prod.ext ((mul_eq_zero.1 hv0.symm).resolve_left hc0)
    ((mul_eq_zero.1 hv1.symm).resolve_left hc1)

/-- The map `polarPlane` is a local diffeomorphism at every point. -/
theorem isLocalDiffeomorphAt_polarPlane (x : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ polarPlane x := by
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ polarPlane := contDiff_polarPlane.contMDiff
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => hc y) ?_
  rw [mfderiv_eq_fderiv]
  have hinj := injective_fderiv_polarPlane x
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ polarPlane x : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (by simp)).1 hinj⟩

/-- The coordinates `(r, θ)` are a local diffeomorphism onto the torus at every point. -/
theorem isLocalDiffeomorphAt_polarTorus (x : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ polarTorus x :=
  (isLocalDiffeomorphAt_polarPlane x).comp (𝓡 2) (FlatTorus 2)
    (FlatTorus.isLocalDiffeomorph_proj ∞ (polarPlane x))

end BordismB.SphereTorus

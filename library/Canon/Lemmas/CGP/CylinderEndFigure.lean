/-
Ribbons that end on the incoming end of a cylinder: direction and framing read from the figure.
-/
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.RibbonGraph.Diagram

/-!
# Ribbons that end on the incoming end of a cylinder

Let a map `φ` of space into the cylinder over a surface `F` carry a curve `γ`, which ends
vertically on the bottom face of the cube, into the vertical segment over a point `pt` of `F`,
and let it be, on the vertical line through the end of `γ`, the collar of the incoming end over
`pt`.  This file reads the direction and the framing of `γ` from the tangent and framing
vectors of its image.

## Main results

* `CGP.mfderiv_cylinderHeight_vertical`, `CGP.mfderiv_cylinderProj_vertical`,
  `CGP.mfderiv_cylinderProj_horizontal`: the differentials of the height and of the projection
  of the cylinder on vertical and horizontal vectors.
* `CGP.mfderiv_slice_eq_comp`: the differential on horizontal vectors of a map of space which is
  a product on a horizontal slice.
* `CGP.dir_ne_of_vertical_image`: if the images of the velocities of `γ`, directed by `d`, are
  positive multiples of the upward vertical velocity of the cylinder, then `γ` is directed away
  from its end on the bottom face.
* `CGP.exists_mfderiv_eq_smul_neg_of_vertical_image`: if the images of the framing vectors of
  `γ` are positive multiples of the horizontal lift of `-vec`, up to vertical vectors, then the
  map to the surface sends the framing vector of the end to a positive multiple of `-vec`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter

noncomputable section

namespace CGP

variable (F : ClosedOrientedManifold 2)

/-- The height of the point of the cylinder at the height `t` of `[0, 1]`. -/
theorem cylinderHeight_cylinderPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : F.carrier) :
    cylinderHeight F (cylinderPoint F t x) = t := by
  rw [cylinderPoint, cylinderHeight_symm_apply, projIcc_of_mem _ ht]

/-- The projection of the cylinder onto the surface is smooth. -/
theorem contMDiff_cylinderProj : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞ (cylinderProj F) :=
  contMDiff_snd.comp (cylinderDiffeomorph F).contMDiff

/-- At a height strictly between `0` and `1`, the point of the cylinder over a given point of
the surface depends smoothly on the height. -/
theorem contMDiffAt_cylinderPoint_left {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : F.carrier) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun s => cylinderPoint F s x) t := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun s : ℝ => (s, x)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × F.carrier => cylinderPoint F p.1 p.2) (t, x) :=
    (contMDiffOn_cylinderPoint F).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have h3 := ContMDiffAt.comp t h2 h1
  exact h3

/-- The differential of the height of the cylinder is `1` on the velocity of a vertical
segment. -/
theorem mfderiv_cylinderHeight_vertical {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : F.carrier) :
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight F) (cylinderPoint F t x)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s x) t 1) = (1 : ℝ) := by
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight F) (cylinderPoint F t x) :=
    (contMDiff_cylinderHeight F).mdifferentiableAt (by simp)
  have h2 := (contMDiffAt_cylinderPoint_left F ht x).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp t h1 h2
  have he : (cylinderHeight F ∘ fun s => cylinderPoint F s x) =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact cylinderHeight_cylinderPoint F (Ioo_subset_Icc_self hs) x
  rw [he.mfderiv_eq, mfderiv_id] at h3
  have h4 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h3
  exact h4.symm

/-- The differential of the projection of the cylinder vanishes on the velocity of a vertical
segment. -/
theorem mfderiv_cylinderProj_vertical {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : F.carrier) :
    mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (cylinderProj F) (cylinderPoint F t x)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s x) t 1) =
      (0 : EuclideanSpace ℝ (Fin 2)) := by
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 2) (cylinderProj F) (cylinderPoint F t x) :=
    (contMDiff_cylinderProj F).mdifferentiableAt (by simp)
  have h2 := (contMDiffAt_cylinderPoint_left F ht x).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp t h1 h2
  have he : (cylinderProj F ∘ fun s => cylinderPoint F s x) = fun _ => x := by
    funext s
    exact cylinderProj_cylinderPoint F s x
  rw [he, mfderiv_const] at h3
  have h4 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h3
  exact h4.symm

/-- The differential of the projection of the cylinder undoes the lift of a vector of the
surface to a height strictly between `0` and `1`. -/
theorem mfderiv_cylinderProj_horizontal {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : F.carrier)
    (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (cylinderProj F) (cylinderPoint F t x)
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F t) x v) = (v : EuclideanSpace ℝ (Fin 2)) := by
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 2) (cylinderProj F) (cylinderPoint F t x) :=
    (contMDiff_cylinderProj F).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F t) x :=
    (contMDiff_cylinderPoint_right F ht).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp x h1 h2
  have he : (cylinderProj F ∘ cylinderPoint F t) = id := by
    funext y
    exact cylinderProj_cylinderPoint F t y
  rw [he, mfderiv_id] at h3
  have h4 := congrArg (fun L : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x => L v) h3
  exact h4.symm

/-- The differential of a map `φ` of space which on the horizontal slice at height `s` is, near
`a`, a map `c` of the surface after a map `g` to the surface: on horizontal vectors it is the
differential of `c` after that of `g`. -/
theorem mfderiv_slice_eq_comp {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {φ : ℝ × ℝ × ℝ → X} {c : F.carrier → X}
    {g : ℝ × ℝ → F.carrier} {U : Set (ℝ × ℝ)} {a : ℝ × ℝ} {s : ℝ} (hU : IsOpen U) (ha : a ∈ U)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1, a.2, s))
    (hc : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) c (g a))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a)
    (h : ∀ q ∈ U, φ (q.1, q.2, s) = c (g q)) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1, a.2, s) (v.1, v.2, 0) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) c (g a) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v) := by
  have hsl : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, s) : ℝ × ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) a :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const s a))
  have hsm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun q : ℝ × ℝ => ((q.1, q.2, s) : ℝ × ℝ × ℝ)) a :=
    hsl.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp a hφ hsm
  have h2 := mfderiv_comp a hc hg
  have he : (φ ∘ fun q : ℝ × ℝ => ((q.1, q.2, s) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 a] c ∘ g := by
    filter_upwards [hU.mem_nhds ha] with q hq
    exact h q hq
  have h3 := he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ (2 + 1))
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun q : ℝ × ℝ => ((q.1, q.2, s) : ℝ × ℝ × ℝ)) a v = (v.1, v.2, 0) := by
    rw [mfderiv_eq_fderiv, hsl.fderiv]
    rfl
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (φ ∘ fun q : ℝ × ℝ => ((q.1, q.2, s) : ℝ × ℝ × ℝ)) a v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1, a.2, s)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun q : ℝ × ℝ => ((q.1, q.2, s) : ℝ × ℝ × ℝ)) a v) :=
    congrArg (fun L => L v) h1
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (c ∘ g) a v =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) c (g a) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v) :=
    congrArg (fun L => L v) h2
  have e3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (φ ∘ fun q : ℝ × ℝ => ((q.1, q.2, s) : ℝ × ℝ × ℝ)) a v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (c ∘ g) a v :=
    congrArg (fun L => L v) h3
  rw [h4] at e1
  exact e1.symm.trans (e3.trans e2)

/-- Two points of a figure in a 3-manifold, with their tangent vectors, framing vectors and
colours, are equal only if their points, their vectors and their colours are equal. -/
theorem figurePoint_inj {C : Type*} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {x x' : X}
    {v v' w w' : EuclideanSpace ℝ (Fin (2 + 1))} {c c' : C}
    (h : (⟨x, (v, w, c)⟩ : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      C) = ⟨x', (v', w', c')⟩) :
    x = x' ∧ v = v' ∧ w = w' ∧ c = c' := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The parameter of a curve at the distance `τ` from its end `e`, inside `[0, 1]`. -/
def endParam (e : Bool) (τ : ℝ) : ℝ :=
  level e - outward e * τ

/-- At the distance `0` the parameter is that of the end. -/
theorem endParam_zero (e : Bool) : endParam e 0 = level e := by
  simp [endParam]

/-- At a distance strictly between `0` and `1` the parameter is strictly between `0` and `1`. -/
theorem endParam_mem_Ioo (e : Bool) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    endParam e τ ∈ Ioo (0 : ℝ) 1 := by
  cases e <;> simp only [endParam, level, outward] <;> constructor <;>
    simp <;> linarith [hτ.1, hτ.2]

/-- The parameter leaves the end at unit speed, into the interval. -/
theorem hasDerivAt_endParam (e : Bool) (τ : ℝ) : HasDerivAt (endParam e) (-outward e) τ := by
  have h := ((hasDerivAt_id τ).const_mul (outward e)).const_sub (level e)
  rw [mul_one] at h
  exact h

/-- The parameter depends continuously on the distance from the end. -/
theorem continuous_endParam (e : Bool) : Continuous (endParam e) := by
  unfold endParam
  fun_prop

/-- A curve which ends vertically on the bottom face is, near its end, the vertical segment over
the point of the end, with a constant horizontal framing vector. -/
theorem exists_vertical_of_isVerticalEnd {γ ν : ℝ → ℝ × ℝ × ℝ} {e : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd γ ν e false p v) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) ε,
      γ (endParam e τ) = (p.1, p.2, (γ (endParam e τ)).2.2) ∧
        ν (endParam e τ) = (v.1, v.2, 0) := by
  obtain ⟨-, hν, hnear⟩ := h
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun τ hτ => ?_⟩
  have hτε : τ < ε := lt_of_lt_of_le hτ.2 (min_le_left _ _)
  have hτ1 : τ < 1 := lt_of_lt_of_le hτ.2 (min_le_right _ _)
  have hmem : endParam e τ ∈ Metric.ball (level e) ε ∩ Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      have : endParam e τ - level e = -outward e * τ := by
        simp [endParam]
      rw [this]
      cases e <;> simp [outward, abs_of_nonneg hτ.1, hτε]
    · cases e <;> simp only [endParam, level, outward] <;> constructor <;>
        simp <;> linarith [hτ.1]
  obtain ⟨h1, h2, h3⟩ := hsub hmem
  refine ⟨?_, h3.trans hν⟩
  exact Prod.ext h1 (Prod.ext h2 rfl)

section Image

variable {F}
variable {γ ν : ℝ → ℝ × ℝ × ℝ} {e : Bool} {p v : ℝ × ℝ} {N : Set (ℝ × ℝ × ℝ)}
  {φ : ℝ × ℝ × ℝ → (BordismB.cylinder F).carrier} {k : ℝ → ℝ} {δ : ℝ}

/-- On a curve which ends vertically on the bottom face there are points, as near the end as
wanted, at a height `k u` of a height function `k` which tends to `0`, with `u` as small as
wanted. -/
theorem exists_endParam_eq (hγ : Continuous γ) (hend : IsVerticalEnd γ ν e false p v)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).2.2) (hδ : 0 < δ)
    (hk : ∀ u ∈ Ioo (0 : ℝ) δ, 0 < k u) (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0)) {τ₁ : ℝ}
    (hτ₁ : τ₁ ∈ Ioo (0 : ℝ) 1) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ u ∈ Ioo (0 : ℝ) δ, u < c₀ ∧ ∃ τ ∈ Ioo (0 : ℝ) τ₁, (γ (endParam e τ)).2.2 = k u := by
  have h0 : (γ (endParam e 0)).2.2 = 0 := by
    rw [endParam_zero, hend.1]
    simp [level]
  have h1 : 0 < (γ (endParam e τ₁)).2.2 := hpos _ (endParam_mem_Ioo e hτ₁)
  have hev1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), k u < (γ (endParam e τ₁)).2.2 := hk0.eventually_lt_const h1
  have hev2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) (min δ c₀) :=
    Ioo_mem_nhdsGT (lt_min hδ hc₀)
  obtain ⟨u, hu1, hu2⟩ := (hev1.and hev2).exists
  have huδ : u ∈ Ioo (0 : ℝ) δ := ⟨hu2.1, lt_of_lt_of_le hu2.2 (min_le_left _ _)⟩
  have hcont : ContinuousOn (fun τ => (γ (endParam e τ)).2.2) (Icc 0 τ₁) :=
    (continuous_snd.comp (continuous_snd.comp (hγ.comp (continuous_endParam e)))).continuousOn
  have hivt := intermediate_value_Ioo hτ₁.1.le hcont
  have hmem : k u ∈ Ioo ((γ (endParam e 0)).2.2) ((γ (endParam e τ₁)).2.2) := by
    rw [h0]
    exact ⟨hk u huδ, hu1⟩
  obtain ⟨τ, hτ, hτk⟩ := hivt hmem
  exact ⟨u, huδ, lt_of_lt_of_le hu2.2 (min_le_right _ _), τ, hτ, hτk⟩

/-- **Direction of a ribbon that ends on the incoming end of a cylinder.**  Let the curve `γ`
end vertically on the bottom face over the point `p`, and let the map `φ` into the cylinder be
the collar of the incoming end over the point `pt` on the vertical line over `p`.  If `φ`
carries the points of `γ` into the vertical segment over `pt` and the velocities of `γ`,
directed by `d`, to positive multiples of the upward velocity of that segment, then `γ` is
directed away from its end: `d ≠ e`. -/
theorem dir_ne_of_vertical_image {pt : F.carrier} (hγ : ContDiff ℝ ∞ γ)
    (hend : IsVerticalEnd γ ν e false p v)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).2.2)
    (hN : IsOpen N) (hγN : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ N)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hδ : 0 < δ) (hk : ∀ u ∈ Ioo (0 : ℝ) δ, 0 < k u) (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0))
    (hprod : ∀ u ∈ Ioo (0 : ℝ) δ, φ (p.1, p.2, k u) = cylinderPoint F (collarProfile u) pt)
    {d : Bool}
    (hfig : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ),
      φ (γ s) = cylinderPoint F t pt ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ s) (outward d • deriv γ s) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s pt) t 1) :
    d ≠ e := by
  rintro rfl
  obtain ⟨ε, hε, hvert⟩ := exists_vertical_of_isVerticalEnd hend
  set K : ℝ → ℝ := cylinderHeight F ∘ (φ ∘ (γ ∘ endParam d)) with hK
  -- the height of the image decreases when the parameter leaves the end
  have hder : ∀ τ ∈ Ioo (0 : ℝ) ε, ∃ a > (0 : ℝ), HasDerivAt K (-a) τ := by
    intro τ hτ
    have hs : endParam d τ ∈ Ioo (0 : ℝ) 1 :=
      endParam_mem_Ioo d ⟨hτ.1, lt_of_lt_of_le hτ.2 hε.2⟩
    obtain ⟨t, ht, a, ha, hpt, htan⟩ := hfig _ hs
    refine ⟨a, ha, ?_⟩
    have hγd : HasDerivAt γ (deriv γ (endParam d τ)) (endParam d τ) :=
      ((hγ.differentiable (by simp)) _).hasDerivAt
    have hc₁ : HasDerivAt (γ ∘ endParam d) (-outward d • deriv γ (endParam d τ)) τ :=
      hγd.scomp τ (hasDerivAt_endParam d τ)
    have hm₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (γ ∘ endParam d) τ :=
      hc₁.differentiableAt.mdifferentiableAt
    have hm₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ ((γ ∘ endParam d) τ) :=
      (hφ.contMDiffAt (hN.mem_nhds (hγN _ hs))).mdifferentiableAt (by simp)
    have hm₃ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight F)
        (φ ((γ ∘ endParam d) τ)) :=
      (contMDiff_cylinderHeight F).mdifferentiableAt (by simp)
    have hm₂₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (φ ∘ (γ ∘ endParam d)) τ :=
      hm₂.comp τ hm₁
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) K τ := hm₃.comp τ hm₂₁
    have e1 := mfderiv_comp τ hm₃ hm₂₁
    have e2 := mfderiv_comp τ hm₂ hm₁
    have e3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (γ ∘ endParam d) τ 1 =
        -outward d • deriv γ (endParam d τ) := by
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (γ ∘ endParam d) τ =
          fderiv ℝ (γ ∘ endParam d) τ := mfderiv_eq_fderiv
      have h2 : (fderiv ℝ (γ ∘ endParam d) τ : ℝ → ℝ × ℝ × ℝ) 1 = deriv (γ ∘ endParam d) τ :=
        fderiv_apply_one_eq_deriv
      exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ × ℝ => L 1) h1).trans (h2.trans hc₁.deriv)
    have key : ∀ z : (BordismB.cylinder F).carrier, z = cylinderPoint F t pt →
        ∀ w : EuclideanSpace ℝ (Fin (2 + 1)),
          (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight F) z w : ℝ) =
            mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight F) (cylinderPoint F t pt) w := by
      rintro z rfl w
      rfl
    have hval : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) K τ 1 : ℝ) = -a := by
      have e5 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) e1
      have e6 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1) e2
      set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ (endParam d τ)) with hL
      set H : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight F) (φ (γ (endParam d τ))) with hH
      have e7 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) K τ 1 : ℝ) =
          H (L (-outward d • deriv γ (endParam d τ))) := by
        refine e5.trans ?_
        show H (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (φ ∘ (γ ∘ endParam d)) τ 1) = _
        refine congrArg H (e6.trans ?_)
        show L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (γ ∘ endParam d) τ 1) = _
        exact congrArg L e3
      set V : EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s pt) t 1 with hV
      have e8 : L (outward d • deriv γ (endParam d τ)) = a • V := htan
      have e9 : H V = 1 := (key _ hpt _).trans (mfderiv_cylinderHeight_vertical F ht pt)
      have e10 : H (L (-outward d • deriv γ (endParam d τ))) = -a := by
        rw [neg_smul, map_neg, map_neg, e8, map_smul, e9, smul_eq_mul, mul_one]
      exact e7.trans e10
    have hdiff : DifferentiableAt ℝ K τ := mdifferentiableAt_iff_differentiableAt.1 hm
    have hderiv : deriv K τ = -a := by
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) K τ = fderiv ℝ K τ := mfderiv_eq_fderiv
      have h2 : (fderiv ℝ K τ : ℝ → ℝ) 1 = deriv K τ := fderiv_apply_one_eq_deriv
      exact h2.symm.trans ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1).symm.trans hval)
    exact hderiv ▸ hdiff.hasDerivAt
  have hanti : AntitoneOn K (Ioo 0 ε) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 ε) ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨a, -, h⟩ := hder τ hτ
      exact h.continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro τ hτ
      obtain ⟨a, -, h⟩ := hder τ hτ
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro τ hτ
      obtain ⟨a, ha, h⟩ := hder τ hτ
      rw [h.deriv]
      linarith
  have hτ₁ : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε.1, half_lt_self hε.1⟩
  have hτ₁' : ε / 2 ∈ Ioo (0 : ℝ) 1 := ⟨hτ₁.1, lt_of_lt_of_le hτ₁.2 hε.2⟩
  obtain ⟨t₁, ht₁, a₁, -, hpt₁, -⟩ := hfig _ (endParam_mem_Ioo d hτ₁')
  have hK₁ : K (ε / 2) = t₁ := by
    simp only [hK, Function.comp_apply]
    rw [hpt₁, cylinderHeight_cylinderPoint F (Ioo_subset_Icc_self ht₁)]
  obtain ⟨u, hu, huc, τ, hτ, hτk⟩ :=
    exists_endParam_eq hγ.continuous hend hpos hδ hk hk0 hτ₁' ht₁.1
  have hτε : τ ∈ Ioo (0 : ℝ) ε := ⟨hτ.1, hτ.2.trans hτ₁.2⟩
  have hγτ : γ (endParam d τ) = (p.1, p.2, k u) := by
    rw [(hvert τ ⟨hτ.1.le, hτε.2⟩).1, hτk]
  have hKτ : K τ = collarProfile u := by
    simp only [hK, Function.comp_apply]
    rw [hγτ, hprod u hu, cylinderHeight_cylinderPoint F
      ⟨collarProfile_nonneg hu.1.le, (collarProfile_lt_half hu.1.le).le.trans (by norm_num)⟩]
  have h1 : K (ε / 2) ≤ K τ := hanti hτε hτ₁ hτ.2.le
  have h2 : collarProfile u ≤ u := by
    unfold collarProfile
    exact div_le_self hu.1.le (by linarith [hu.1])
  linarith

/-- **Framing of a ribbon that ends on the incoming end of a cylinder.**  Let the curve `γ`,
with the framing `ν`, end vertically on the bottom face over the point `p`, with the framing
vector `v`, and let the map `φ` into the cylinder be, on the horizontal slices near `p`, the
collar of the incoming end after a map `g` to the surface, which sends `p` to `pt`.  If `φ`
carries the points of `γ` into the vertical segment over `pt` and the framing vectors of `γ` to
positive multiples of the lift of `-vec`, up to multiples of the vertical velocity, then the
differential of `g` sends `v` to a positive multiple of `-vec`. -/
theorem exists_mfderiv_eq_smul_neg_of_vertical_image (hγ : Continuous γ)
    (hend : IsVerticalEnd γ ν e false p v)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).2.2)
    (hN : IsOpen N) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hδ : 0 < δ) (hk : ∀ u ∈ Ioo (0 : ℝ) δ, 0 < k u) (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0))
    {g : ℝ × ℝ → F.carrier} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hpU : p ∈ U)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p)
    (hprod : ∀ q ∈ U, ∀ u ∈ Ioo (0 : ℝ) δ, (q.1, q.2, k u) ∈ N ∧
      φ (q.1, q.2, k u) = cylinderPoint F (collarProfile u) (g q))
    {pt : F.carrier} (hgp : g p = pt) (vec : TangentSpace (𝓡 2) pt)
    (hfig : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
      φ (γ s) = cylinderPoint F t pt ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ s) (ν s) : EuclideanSpace ℝ (Fin (2 + 1))) =
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F t) pt (-vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s pt) t 1) :
    ∃ b > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p v : EuclideanSpace ℝ (Fin 2)) =
      b • (-vec : EuclideanSpace ℝ (Fin 2)) := by
  subst hgp
  obtain ⟨ε, hε, hvert⟩ := exists_vertical_of_isVerticalEnd hend
  have hτ₁ : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε.1, half_lt_self hε.1⟩
  have hτ₁' : ε / 2 ∈ Ioo (0 : ℝ) 1 := ⟨hτ₁.1, lt_of_lt_of_le hτ₁.2 hε.2⟩
  obtain ⟨u, hu, -, τ, hτ, hτk⟩ :=
    exists_endParam_eq hγ hend hpos hδ hk hk0 hτ₁' one_pos
  have hτε : τ ∈ Ioo (0 : ℝ) ε := ⟨hτ.1, hτ.2.trans hτ₁.2⟩
  have hs : endParam e τ ∈ Ioo (0 : ℝ) 1 :=
    endParam_mem_Ioo e ⟨hτε.1, lt_of_lt_of_le hτε.2 hε.2⟩
  obtain ⟨hγτ', hντ⟩ := hvert τ ⟨hτ.1.le, hτε.2⟩
  have hγτ : γ (endParam e τ) = (p.1, p.2, k u) := by
    rw [hγτ', hτk]
  obtain ⟨t, ht, b, hb, c, hpt, hfr⟩ := hfig _ hs
  rw [hγτ] at hpt
  rw [hγτ, hντ] at hfr
  obtain ⟨hmem, hφu⟩ := hprod p hpU u hu
  have hcp : collarProfile u ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold collarProfile; exact div_pos hu.1 (by linarith [hu.1]),
      (collarProfile_lt_half hu.1.le).trans (by norm_num)⟩
  have htu : t = collarProfile u :=
    (cylinderPoint_inj F (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hcp)
      (hpt.symm.trans hφu)).1
  subst htu
  have hφat : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (p.1, p.2, k u) :=
    (hφ.contMDiffAt (hN.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F (collarProfile u)) (g p) :=
    (contMDiff_cylinderPoint_right F hcp).mdifferentiableAt (by simp)
  have hsl := mfderiv_slice_eq_comp (a := p) hU hpU hφat hc hg
    (fun q hq => (hprod q hq u hu).2) v
  have h3 : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F (collarProfile u)) (g p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p v) : EuclideanSpace ℝ (Fin (2 + 1))) =
      b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F (collarProfile u)) (g p) (-vec) +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s (g p))
          (collarProfile u) 1 :=
    hsl.symm.trans hfr
  have hX := mfderiv_cylinderProj_horizontal F hcp (g p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p v)
  have hY := mfderiv_cylinderProj_horizontal F hcp (g p) (-vec)
  have hZ := mfderiv_cylinderProj_vertical F hcp (g p)
  have h4 := congrArg (fun w : EuclideanSpace ℝ (Fin (2 + 1)) =>
    (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (cylinderProj F) (cylinderPoint F (collarProfile u) (g p)) w :
      EuclideanSpace ℝ (Fin 2))) h3
  simp only [map_add, map_smul] at h4
  rw [hX, hY, hZ] at h4
  have h5 : ∀ w : EuclideanSpace ℝ (Fin 2), b • w + c • (0 : EuclideanSpace ℝ (Fin 2)) = b • w :=
    fun w => by rw [smul_zero, add_zero]
  exact ⟨b, hb, h4.trans (h5 _)⟩

end Image

end CGP

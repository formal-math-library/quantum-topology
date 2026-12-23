/-
Small circles around the end points of a string link are meridians of its closure.
-/
import Canon.Lemmas.Checks.StringLinkClosure.Link
import Canon.Lemmas.InstantonFloer.MeridianFibre
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# Meridians of the closure of a string link

A disc in the bottom face of the cylinder whose centre is the end point of one string, and which
holds no other end point, is a meridian disc of the closure.  Its boundary, run through in the
positive sense, is a meridian by the right-hand rule.

## Main result

* `Checks.StringLinkClosure.isMeridian_circle`
-/

open Set Real DiscStringLink Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.StringLinkClosure

/-- The solid torus in the unit sphere of `ℝ⁴`, the height first. -/
def torus (q : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := point q.swap

theorem coe_torus : (fun q => (torus q : EuclideanSpace ℝ (Fin 4))) = coords :=
  funext fun q => coe_point q.swap

theorem contMDiff_torus : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ torus := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := (coe_torus ▸ contDiff_coords : ContDiff ℝ ∞ fun q =>
    (torus q : EuclideanSpace ℝ (Fin 4))).contMDiff
  exact h.codRestrict_sphere fun q => (torus q).2

/-- The solid torus is immersed. -/
theorem mfderiv_torus_injective (q : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) torus q) := by
  intro (v : ℝ × ℂ) (w : ℝ × ℂ) h
  have hd := contMDiff_torus.mdifferentiable (by simp) q
  refine injective_fderiv_coords q ?_
  rw [← coe_torus, Manifold.fderiv_coe_sphere_comp hd v, Manifold.fderiv_coe_sphere_comp hd w]
  exact congrArg _ h

variable {n : ℕ} {p : Fin n ↪ openDisc} {γ : DiscStringLink p} {j : Fin n} {v : ℂ}

/-- Near the parameter zero a component of the closure runs straight upwards. -/
theorem link_eventuallyEq (γ : DiscStringLink p) (j : Fin n) :
    link γ j =ᶠ[𝓝 0] fun θ => torus (θ / (2 * π), p j) := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  have h1 : ∀ᶠ θ : ℝ in 𝓝 0, θ / (2 * π) < ε :=
    (continuous_id.div_const (2 * π)).continuousAt.eventually_lt continuousAt_const (by simpa)
  filter_upwards [closedCurve_eventuallyEq γ j 0, h1] with θ h2 h3
  refine Subtype.ext (h2.trans ?_)
  rw [zero_div, Int.floor_zero, Int.cast_zero, sub_zero, ← coe_torus]
  obtain ⟨e1, e2⟩ := h j (θ / (2 * π)) (Or.inl h3.le)
  simp only [DiscStringLink.curve, e1, e2]
  rfl

/-- The differential of a disc in the bottom face. -/
theorem mfderiv_disk (z v w u : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => torus (0, z + v * w)) w : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) u =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) torus (0, z + v * w) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (0, v * u) := by
  have h1 : HasFDerivAt (fun w : ℂ => ((0 : ℝ), z + v * w)) _ w :=
    (hasFDerivAt_const (0 : ℝ) w).prodMk (((hasFDerivAt_id (𝕜 := ℝ) w).const_mul v).const_add z)
  have h2 := Knot.Link.mfderiv_comp_map_of_hasFDerivAt (f := torus) (w := w)
    (contMDiff_torus.mdifferentiable (by simp) _) h1
  exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) h2

/-- The velocity of a component of the closure at the parameter zero. -/
theorem mfderiv_link (γ : DiscStringLink p) (j : Fin n) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (link γ j) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) 1 =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) torus (0, p j) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (1 / (2 * π), 0) := by
  have h1 : HasFDerivAt (fun θ : ℝ => (θ / (2 * π), (p j : ℂ))) _ 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const (2 * π)).hasFDerivAt).prodMk (hasFDerivAt_const _ _)
  have h2 := Knot.Link.mfderiv_comp_map_of_hasFDerivAt (f := torus) (w := (0 : ℝ))
    (contMDiff_torus.mdifferentiable (by simp) _) h1
  have h3 := (link_eventuallyEq γ j).mfderiv_eq.trans h2
  let F : ℝ × ℂ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) torus
  refine (congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1) h3).trans ?_
  show F (0 / (2 * π), p j) ((1 : ℝ) • (1 / (2 * π)), 0) = F (0, p j) (1 / (2 * π), 0)
  rw [zero_div, one_smul]

/-- A disc in the bottom face around the end point of one string, as a meridian disc. -/
def meridianDisk (γ : DiscStringLink p) (j : Fin n) (hv : v ≠ 0)
    (hp : ∀ i, i ≠ j → (p i : ℂ) ∉ closedBall (p j : ℂ) ‖v‖) :
    SingularInstanton.MeridianDisk (link γ) j 0
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => torus (0, p j + v * w)) 0 (1 : ℂ)) where
  toFun w := torus (0, p j + v * w)
  contMDiff' := contMDiff_torus.comp (contDiff_const.prodMk (contDiff_const.add
    (contDiff_const.mul contDiff_id))).contMDiff
  mfderiv_injective' w hw := by
    intro (u : ℂ) (u' : ℂ) h
    have h1 := mfderiv_torus_injective _ ((mfderiv_disk _ _ _ _).symm.trans (h.trans
      (mfderiv_disk _ _ _ _)))
    exact mul_left_cancel₀ (M₀ := ℂ) hv (congrArg (Prod.snd : ℝ × ℂ → ℂ) h1)
  injOn' w _ w' _ h := by
    have h1 := (point_eq_iff.1 h).1
    exact mul_left_cancel₀ hv (add_left_cancel h1)
  apply_zero' := by
    rw [(link_eventuallyEq γ j).self_of_nhds]
    simp
  eq_zero_of_apply_eq' w hw i θ h := by
    obtain ⟨e1, m, e2⟩ := point_eq_iff.1 (h.trans (link_eq_point γ i θ))
    have h1 := height_fract_mem γ i (θ / (2 * π))
    have e3 : (0 : ℝ) = γ.height i (Int.fract (θ / (2 * π))) + m := e2
    have hm : m = 0 := by
      have h2 : (-1 : ℝ) < m := by linarith [h1.2]
      have h3 : (m : ℝ) ≤ 0 := by linarith [h1.1]
      have h4 : -1 < m := by exact_mod_cast h2
      have h5 : m ≤ 0 := by exact_mod_cast h3
      omega
    rw [hm, Int.cast_zero, add_zero] at e3
    have h2 : Int.fract (θ / (2 * π)) = 0 := by
      by_contra h
      exact (γ.height_mem_Ioo i (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h))
        (Int.fract_lt_one _)).1.ne e3
    have h3 : (p j : ℂ) + v * w = p i := e1.trans (by
      rw [h2]
      exact congrArg Prod.fst (γ.curve_zero i))
    obtain rfl : i = j := by
      by_contra hij
      refine hp i hij ?_
      rw [← h3, mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg v) hw
    simpa [hv] using h3
  mfderiv_ne' w h := by
    let F : ℝ × ℂ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) torus
    have h1 : F (0, p j + v * 0) (0, v * w) = F (0, p j) (1 / (2 * π), 0) :=
      Eq.trans (α := EuclideanSpace ℝ (Fin 3)) (mfderiv_disk (p j) v 0 w).symm
        (Eq.trans (α := EuclideanSpace ℝ (Fin 3)) h (mfderiv_link γ j))
    rw [mul_zero, add_zero] at h1
    have h2 : ((0, v * w) : ℝ × ℂ) = (1 / (2 * π), 0) := mfderiv_torus_injective (0, p j) h1
    exact absurd (congrArg Prod.fst h2) (by positivity)
  mfderiv_one' := rfl

/-- A disc in the bottom face around the end point of one string is a fibre disc of a tube that
preserves orientation. -/
theorem exists_tube (γ : DiscStringLink p) (j : Fin n) (hv : v ≠ 0)
    (hp : ∀ i, i ≠ j → (p i : ℂ) ∉ closedBall (p j : ℂ) ‖v‖) :
    ∃ T : Knot.Tube (link γ), T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → T j (0, w) = torus (0, p j + v * w) := by
  obtain ⟨T₀, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere (link γ) isOpen_univ
    (subset_univ _)
  obtain ⟨T, hT⟩ := (meridianDisk γ j hv hp).exists_tube_fibre (Manifold.sphereOrientation 3) T₀
  have hT' : ∀ w : ℂ, ‖w‖ ≤ 1 → T j (0, w) = torus (0, p j + v * w) := hT
  have hd := T.contMDiff_self j
  have hj : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (T j) := by
    refine T.preserves_of_preservesAt j (x₀ := (0, 0)) ?_
    rw [Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
      (hd.mdifferentiable (by simp) _)]
    let f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun q => T j q
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hf : HasFDerivAt f (fderiv ℝ f (0, 0)) (0, 0) :=
      ((contMDiff_coe_sphere.comp hd).contDiff.differentiable (by simp) _).hasFDerivAt
    have hc : ∀ q, HasFDerivAt coords (fderiv ℝ coords q) q := fun q =>
      (contDiff_coords.differentiable (by simp) q).hasFDerivAt
    have hD : ∀ w : ℂ, ‖w‖ ≤ 1 → f (0, w) = coords (0, p j + v * w) := fun w hw =>
      (congrArg Subtype.val (hT' w hw)).trans (coe_point _)
    have h0 : f (0, 0) = coords (0, p j) := by
      rw [hD 0 (by simp), mul_zero, add_zero]
    have h1 : ∀ u : ℂ, fderiv ℝ f (0, 0) (0, u) = fderiv ℝ coords (0, p j) (0, v * u) := fun u => by
      have e1 := hf.comp (0 : ℂ) (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℂ))
      have e2 := (hc (0, p j + v * 0)).comp (0 : ℂ) ((hasFDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk
        (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_mul v).const_add (p j : ℂ)))
      have e3 := e1.congr_of_eventuallyEq (f₁ := fun w => coords (0, p j + v * w)) (by
        filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
        exact (hD w (mem_closedBall_zero_iff.1 hw)).symm)
      have e4 := congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => φ u) (e3.unique e2)
      simpa using e4
    have h2 : fderiv ℝ f (0, 0) (1, 0) = fderiv ℝ coords (0, p j) (1 / (2 * π), 0) := by
      have e1 := HasFDerivAt.comp (0 : ℝ) (g := f) (f := fun t : ℝ => (t, (0 : ℂ))) hf
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (0 : ℂ))
      have e2 := (hc (0 / (2 * π), p j)).comp (0 : ℝ)
        ((((hasDerivAt_id (0 : ℝ)).div_const (2 * π)).hasFDerivAt).prodMk
          (hasFDerivAt_const (p j : ℂ) (0 : ℝ)))
      have e3 := e1.congr_of_eventuallyEq (f₁ := fun t => coords (t / (2 * π), p j)) (by
        filter_upwards [link_eventuallyEq γ j] with t ht
        exact ((congrArg Subtype.val ((T.core j t).trans ht)).trans (coe_point _)).symm)
      have e4 := congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => φ 1) (e3.unique e2)
      simpa using e4
    have h3 := det_coords_pos (0, p j) (show 0 < 1 / (2 * π) by positivity) hv
    rw [← h0, ← h2, ← h1, ← mul_one v, ← h1] at h3
    exact h3
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  refine ⟨T.conjOn (Function.update c j false), fun i => ?_, fun w hw => ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · have h : T.conjOn (Function.update c i false) i = T i := funext fun q => by
        rw [Knot.Tube.conjOn_apply, Function.update_self]
        rfl
      rw [h]
      exact hj
    · have h : T.conjOn (Function.update c j false) i = T.conjOn c i := funext fun q => by
        rw [Knot.Tube.conjOn_apply, Function.update_of_ne hij, Knot.Tube.conjOn_apply]
      rw [h]
      exact hc i
  · rw [Knot.Tube.conjOn_apply, Function.update_self]
    exact hT' w hw

/-- **The small circles around the end points are meridians.**  A circle in the bottom face around
the end point of one string, run through in the positive sense, is a meridian of the closure by the
right-hand rule if its disc holds no other end point. -/
theorem isMeridian_circle (γ : DiscStringLink p) (j : Fin n) (hv : v ≠ 0)
    (hp : ∀ i, i ≠ j → (p i : ℂ) ∉ closedBall (p j : ℂ) ‖v‖) {x y : (link γ).complement}
    (c : Path y y)
    (hc : ∀ s : I, (c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      point (p j + v * Circle.exp (2 * π * s), 0)) (δ : Path y x) :
    (link γ).IsMeridian j (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))) := by
  obtain ⟨T, hT, hTD⟩ := exists_tube γ j hv hp
  have h : ∀ s : I, ((T.torusLoop j 1 0 s : (link γ).complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = c s := fun s => by
    rw [Knot.Tube.coe_torusLoop_one_zero, hc, hTD _ (by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I])]
    simp [torus, Circle.coe_exp]
  obtain rfl : T.basePoint j = y := by
    have := h 0
    rw [Path.source, Path.source] at this
    exact Subtype.ext this
  obtain rfl : T.torusLoop j 1 0 = c := Path.ext (funext fun s => Subtype.ext (h s))
  exact ⟨T, hT, δ, rfl⟩

end Checks.StringLinkClosure

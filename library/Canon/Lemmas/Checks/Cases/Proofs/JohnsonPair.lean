/-
Johnson's bounding pairs on a decorated surface with an irrational class.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Lemmas.Checks.CGPState.Proofs.IrrationalGenus
import Canon.Lemmas.Checks.Cases.RoundHoles
import Canon.Lemmas.Surface.GenusThreePair
import Canon.Surface.Torelli

/-!
# A case of the theorem on Johnson's generators

The double of the unit disc with three round holes, of which two lie inside a circle, is a closed
surface of genus three.  The two curves over the circle are smooth and form a bounding pair of
genus one.  So the hypotheses of `CGP.johnson_generator_infinite_order` hold together, at every
level.

## Main statements

* `Checks.JohnsonPair.exists_isDehnTwist`: Dehn twists about smooth curves.
* `Checks.JohnsonPair.exists_johnsonPair`
-/

open Set Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.JohnsonPair

open Surface Surface.GenusThreePair RoundHoles

/-- The surface of genus three is a regular level set. -/
theorem isRegularLevelSet_carrier : IsRegularLevelSet carrier (defect height) := by
  have hn : ∀ a : ℝ, ‖planePoint a 0‖ = |a| := fun a => by
    rw [← Real.sqrt_sq (norm_nonneg (planePoint a 0)), norm_sq_fin_two, planePoint_zero,
      planePoint_one]
    norm_num [Real.sqrt_sq_eq_abs]
  have hd : ∀ a b : ℝ, dist (planePoint a 0) (planePoint b 0) = |a - b| := fun a b => by
    have e : planePoint a 0 - planePoint b 0 = planePoint (a - b) 0 := by
      ext i
      fin_cases i <;> simp [planePoint]
    rw [dist_eq_norm, e, hn]
  refine isRegularLevelSet_doubleSet contDiff_roundProfile fun w =>
    fderiv_roundProfile_ne_zero radii_pos (fun i => ?_) fun i j hij => ?_
  · fin_cases i <;> simp [centres, radii, hn] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [centres, radii, hd] at hij ⊢ <;> norm_num

/-- The surface of genus three as a closed oriented manifold. -/
def surface : BordismB.ClosedOrientedManifold 2 :=
  levelSurface isRegularLevelSet_carrier (isCompact_iff_compactSpace.2 inferInstance)

/-- The position on the seam on the sheet of sign `s` at the time `t`. -/
theorem seamMap_exp (s : ℝ) (hs : s * s = 1) (t : ℝ) :
    (seamMap s hs (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)) =
      point₃ (2 / 3 + Real.cos (2 * Real.pi * t) / 6) (Real.sin (2 * Real.pi * t) / 6)
        (s * √(height (planePoint (2 / 3 + Real.cos (2 * Real.pi * t) / 6)
          (Real.sin (2 * Real.pi * t) / 6)))) := by
  have hr : ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).re = Real.cos (2 * Real.pi * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hi : ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).im = Real.sin (2 * Real.pi * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simp only [seamMap, ContinuousMap.coe_mk, lift, circlePoint, planePoint_zero, planePoint_one, hr,
    hi]

/-- The seam runs smoothly in space. -/
theorem contDiff_seam (s : ℝ) (hs : s * s = 1) : ContDiff ℝ ∞ fun t : ℝ =>
    (seamMap s hs (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)) := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => 2 / 3 + Real.cos (2 * Real.pi * t) / 6 :=
    contDiff_const.add ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 6)
  have hsn : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * Real.pi * t) / 6 :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 6
  have hp : ContDiff ℝ ∞ fun t : ℝ => planePoint (2 / 3 + Real.cos (2 * Real.pi * t) / 6)
      (Real.sin (2 * Real.pi * t) / 6) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hc
    · exact hsn
  rw [funext (seamMap_exp s hs), contDiff_euclidean]
  intro i
  fin_cases i
  · exact hc
  · exact hsn
  · refine contDiff_const.mul ((contDiff_roundProfile.comp hp).sqrt fun t =>
      (height_pos_of_eq ?_).ne')
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp only [dist', planePoint_zero, planePoint_one]
    nlinarith

/-- The seam on the sheet of sign `s` as a smooth simple closed curve of the surface. -/
def seamCurve (s : ℝ) (hs : s * s = 1) : Canon.SimpleClosedCurve (𝓡 2) surface.carrier where
  toFun t := seamMap s hs (Circle.exp (2 * Real.pi * t))
  contMDiff_toFun := isRegularLevelSet_carrier.contMDiff_of_comp_val finrank_euclidean_three
    (contDiff_seam s hs).contMDiff
  periodic t := congrArg (seamMap s hs) (by
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
  injective_mod t u h := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((isEmbedding_seamMap s hs).injective h)
    refine ⟨-n, ?_⟩
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    push_cast
    apply mul_left_cancel₀ hpi
    linarith
  immersion t := by
    refine mfderiv_ne_zero_of_deriv isRegularLevelSet_carrier (contDiff_seam s hs) fun h0 => ?_
    have hd := ((contDiff_seam s hs).differentiable (by simp) t).hasDerivAt
    rw [h0] at hd
    have hi := fun i : Fin 3 =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd).deriv
    have h1 := hi 0
    have h2 := hi 1
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have e1 : deriv (fun t : ℝ => 2 / 3 + Real.cos (2 * Real.pi * t) / 6) t =
        -Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 6 :=
      ((hl.cos.div_const 6).const_add (2 / 3)).deriv
    have e2 : deriv (fun t : ℝ => Real.sin (2 * Real.pi * t) / 6) t =
        Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 6 := (hl.sin.div_const 6).deriv
    have f1 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ∘ fun t : ℝ =>
        (seamMap s hs (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3))) =
        fun t : ℝ => 2 / 3 + Real.cos (2 * Real.pi * t) / 6 := by
      funext t
      rw [Function.comp_apply, seamMap_exp]
      rfl
    have f2 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) ∘ fun t : ℝ =>
        (seamMap s hs (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3))) =
        fun t : ℝ => Real.sin (2 * Real.pi * t) / 6 := by
      funext t
      rw [Function.comp_apply, seamMap_exp]
      rfl
    rw [f1, e1, map_zero] at h1
    rw [f2, e2, map_zero] at h2
    have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have h4 : Real.sin (2 * Real.pi * t) = 0 := by simpa [Real.pi_ne_zero] using h1
    have h5 : Real.cos (2 * Real.pi * t) = 0 := by simpa [Real.pi_ne_zero] using h2
    rw [h4, h5] at h3
    norm_num at h3

/-- The points of the curve on the sheet of sign `s` are those of its seam. -/
theorem range_seamCurve (s : ℝ) (hs : s * s = 1) : range (seamCurve s hs) = seam s := by
  refine Eq.trans ?_ (range_seamMap s hs)
  refine (range_comp_subset_range _ (seamMap s hs)).antisymm ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), congrArg (seamMap s hs) ?_⟩
  change Circle.exp (2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi))) = z
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Circle.exp_arg]

/-- The two seams are a bounding pair of genus one. -/
theorem isGenusOneBoundingPair_seams : IsGenusOneBoundingPair (∅ : Set ↥carrier) (seam 1)
    (seam (-1)) :=
  ⟨⟨_, isEmbedding_seamMap 1 (one_mul 1), range_seamMap 1 (one_mul 1)⟩,
    ⟨_, isEmbedding_seamMap (-1) (by norm_num), range_seamMap (-1) (by norm_num)⟩,
    disjoint_seams, disjoint_empty _, disjoint_empty _,
    by rw [union_empty]; exact isConnected_compl_seam (one_mul 1),
    by rw [union_empty]; exact isConnected_compl_seam (by norm_num),
    exists_homologous_loops, outerSide, isCompact_outerSide,
    frontier_outerSide, isOfType_outerSide⟩

/-- A smooth simple closed curve of a closed oriented surface without marked points has a Dehn
twist. -/
theorem exists_isDehnTwist {F : BordismB.ClosedOrientedManifold 2} {P : Set F.carrier} (hP : P = ∅)
    (γ : Canon.SimpleClosedCurve (𝓡 2) F.carrier) :
    ∃ φ : Mod F.orientation P, IsDehnTwist F.orientation P (range γ) φ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hγ, hpos⟩ := γ.exists_band F.orientation.toOther Canon.Skein.Torus.planeOrientation
  have h := exists_isDehnTwist_of_band F.orientation he hpos (P := P) (by
    rw [hP]
    exact disjoint_empty _)
  rwa [show (fun x : ℝ => e (x, 0)) = γ from funext hγ] at h

/-- A bounding pair of smooth curves on a closed oriented surface gives decorated surfaces with an
irrational class, a bounding pair and Dehn twists about its curves. -/
theorem exists_of_curves (r : ℕ) {g : ℕ} {F : BordismB.ClosedOrientedManifold 2}
    (hF : IsOfType F.carrier g 0 0) (γ δ : Canon.SimpleClosedCurve (𝓡 2) F.carrier)
    (h : IsGenusOneBoundingPair ∅ (range γ) (range δ)) :
    ∃ (S : CGP.DecoratedSurface r) (a b : Set S.surface.carrier)
      (φa φb : Mod S.surface.orientation (CGP.MarkedPoint.pt '' S.marks)),
      IsOfType S.surface.carrier g 0 0 ∧ S.marks = ∅ ∧ S.IsIrrational ∧
        IsGenusOneBoundingPair (CGP.MarkedPoint.pt '' S.marks) a b ∧
        IsDehnTwist S.surface.orientation (CGP.MarkedPoint.pt '' S.marks) a φa ∧
        IsDehnTwist S.surface.orientation (CGP.MarkedPoint.pt '' S.marks) b φb := by
  obtain ⟨S, rfl, hm, hS⟩ := CGPState.exists_isIrrational_of_isOfType r hF
  have hP : CGP.MarkedPoint.pt '' S.marks = ∅ := by rw [hm, image_empty]
  obtain ⟨φa, ha⟩ := exists_isDehnTwist hP γ
  obtain ⟨φb, hb⟩ := exists_isDehnTwist hP δ
  exact ⟨S, range γ, range δ, φa, φb, hF, hm, hS, hP ▸ h, ha, hb⟩

/-- **The hypotheses on Johnson's generators hold together.**  At every level there is a decorated
surface of genus three without marked points, with an irrational class, a bounding pair of genus
one and Dehn twists about its two curves. -/
theorem exists_johnsonPair (r : ℕ) :
    ∃ (S : CGP.DecoratedSurface r) (a b : Set S.surface.carrier)
      (φa φb : Mod S.surface.orientation (CGP.MarkedPoint.pt '' S.marks)),
      IsOfType S.surface.carrier 3 0 0 ∧ S.marks = ∅ ∧ S.IsIrrational ∧
        IsGenusOneBoundingPair (CGP.MarkedPoint.pt '' S.marks) a b ∧
        IsDehnTwist S.surface.orientation (CGP.MarkedPoint.pt '' S.marks) a φa ∧
        IsDehnTwist S.surface.orientation (CGP.MarkedPoint.pt '' S.marks) b φb :=
  exists_of_curves r (F := surface) isOfType_carrier (seamCurve 1 (one_mul 1))
    (seamCurve (-1) (by norm_num)) (by
      rw [range_seamCurve, range_seamCurve]
      exact isGenusOneBoundingPair_seams)

end Checks.JohnsonPair

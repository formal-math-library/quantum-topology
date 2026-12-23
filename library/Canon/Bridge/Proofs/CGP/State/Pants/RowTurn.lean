/-
The map between the two spheres with rows of three points.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.Velocities
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection

/-!
# The map of the spheres that the moves of the pants give

The end of the family of the moves, seen in the mirror `y ↦ -y`, restricts to a diffeomorphism of
the unit sphere that reverses the orientation. It takes `(-1, 0, 0)`, `(0, 0, 1)` and `(1, 0, 0)`
to `(-4/5, 0, 3/5)`, `(0, 0, 1)` and `(4/5, 0, 3/5)` and the vectors of the marked spheres there
to those of the grading spheres, and it fixes the south pole.

## Main definitions

* `CGP.PantsMoves.rowTurn`.

## Main results

* `CGP.PantsMoves.isOrientationReversing_rowTurn`
* `CGP.PantsMoves.rowTurn_side`, `CGP.PantsMoves.rowTurn_top`, `CGP.PantsMoves.rowTurn_bottom`
* `CGP.PantsMoves.sphereIncl_differential_rowTurn`
-/

noncomputable section

open Set Metric Module Function Real Filter
open scoped Manifold ContDiff Topology

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩


/-- The mirror `y ↦ -y` as an isometry. -/
def secondMirrorIsometry : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem coe_secondMirrorIsometry : ⇑secondMirrorIsometry = secondMirror := by
  funext p
  ext i
  fin_cases i <;> simp [secondMirrorIsometry, secondMirror]

private theorem det_secondMirrorIsometry :
    LinearMap.det secondMirrorIsometry.toLinearEquiv.toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis secondMirrorIsometry.toLinearEquiv.toLinearMap =
      !![1, 0, 0; 0, -1, 0; 0, 0, 1] by
        ext i j
        rw [LinearMap.toMatrix_apply]
        fin_cases i <;> fin_cases j <;> simp [secondMirrorIsometry],
    Matrix.det_fin_three]
  simp

theorem norm_secondMirror (p : E3) : ‖secondMirror p‖ = ‖p‖ :=
  coe_secondMirrorIsometry ▸ secondMirrorIsometry.norm_map p

theorem secondMirror_secondMirror (p : E3) : secondMirror (secondMirror p) = p := by
  ext i
  fin_cases i <;> simp [secondMirror]

private theorem contMDiff_member {F : ℝ → E3 → E3}
    (hF : ∀ t p, p ≠ 0 → ContDiffAt ℝ ∞ (fun q : ℝ × E3 => F q.1 q.2) (t, p))
    (hn : ∀ t p, ‖F t p‖ = ‖p‖) :
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Canon.UnitSphere 2 =>
      (⟨F p.1 p.2.1, mem_sphere_zero_iff_norm.2 ((hn _ _).trans (norm_eq_of_mem_sphere p.2))⟩ :
        Canon.UnitSphere 2) := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞
      fun p : ℝ × Canon.UnitSphere 2 => F p.1 p.2.1 := fun p => by
    have h : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × E3) ∞
        (fun q : ℝ × Canon.UnitSphere 2 => ((q.1, q.2.1) : ℝ × E3)) p :=
      (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)) p
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × E3)) (g := fun q : ℝ × E3 => F q.1 q.2) p
      (hF _ _ (ne_zero_of_mem_unit_sphere p.2)).contMDiffAt h
  exact h1.codRestrict_sphere (n := 2) fun p =>
    mem_sphere_zero_iff_norm.2 ((hn _ _).trans (norm_eq_of_mem_sphere p.2))

/-- A member of the family on the unit sphere. -/
def sphereFamily (t : ℝ) : Canon.UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Canon.UnitSphere 2 where
  toFun x := ⟨turnFamily t x.1,
    mem_sphere_zero_iff_norm.2 ((norm_turnFamily t _).trans (norm_eq_of_mem_sphere x))⟩
  invFun x := ⟨turnFamilyInv t x.1,
    mem_sphere_zero_iff_norm.2 ((norm_turnFamilyInv t _).trans (norm_eq_of_mem_sphere x))⟩
  left_inv x := Subtype.ext (turnFamilyInv_turnFamily t x.1)
  right_inv x := Subtype.ext (turnFamily_turnFamilyInv t x.1)
  contMDiff_toFun :=
    (contMDiff_member (fun t p hp => contDiffAt_turnFamily t p hp) norm_turnFamily).comp
      (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun :=
    (contMDiff_member (fun t p hp => contDiffAt_turnFamilyInv t p hp) norm_turnFamilyInv).comp
      (contMDiff_const.prodMk contMDiff_id)

/-- The mirror on the unit sphere. -/
def sphereMirrorMap : Canon.UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Canon.UnitSphere 2 where
  toFun := Canon.sphereIsometryMap secondMirrorIsometry
  invFun := Canon.sphereIsometryMap secondMirrorIsometry
  left_inv x := Subtype.ext (by
    show secondMirrorIsometry (secondMirrorIsometry x.1) = x.1
    rw [coe_secondMirrorIsometry, secondMirror_secondMirror])
  right_inv x := Subtype.ext (by
    show secondMirrorIsometry (secondMirrorIsometry x.1) = x.1
    rw [coe_secondMirrorIsometry, secondMirror_secondMirror])
  contMDiff_toFun := Canon.contMDiff_sphereIsometryMap _
  contMDiff_invFun := Canon.contMDiff_sphereIsometryMap _

/-- The map of the spheres: the end of the family, then the mirror `y ↦ -y`. -/
def rowTurn : Canon.UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Canon.UnitSphere 2 :=
  (sphereFamily 1).trans sphereMirrorMap

theorem coe_rowTurn (x : Canon.UnitSphere 2) :
    (rowTurn x : E3) = secondMirror (turnFamily 1 x.1) :=
  congrFun coe_secondMirrorIsometry _

/-- The map reverses the orientation of the sphere. -/
theorem isOrientationReversing_rowTurn :
    Canon.IsOrientationReversing (Canon.ManifoldOrientation.sphere 2)
      (Canon.ManifoldOrientation.sphere 2) rowTurn := by
  have h : Canon.IsCompactlyIsotopicToId (𝓡 2) (sphereFamily 1) :=
    ⟨sphereFamily, contMDiff_member (fun t p hp => contDiffAt_turnFamily t p hp) norm_turnFamily,
      contMDiff_member (fun t p hp => contDiffAt_turnFamilyInv t p hp) norm_turnFamilyInv,
      fun x => Subtype.ext (turnFamily_zero x.1), rfl, univ, isCompact_univ,
      fun _ x hx => absurd (mem_univ x) hx⟩
  exact (Canon.isOrientationReversing_sphereIsometryMap _ det_secondMirrorIsometry).comp
    h.isOrientationPreserving ((Canon.contMDiff_sphereIsometryMap _).mdifferentiable (by simp))
    ((sphereFamily 1).mdifferentiable (by simp))

/-- The image in space of the image of a tangent vector under the map. -/
theorem sphereIncl_differential_rowTurn {x : Canon.UnitSphere 2}
    {v : EuclideanSpace ℝ (Fin 2)} {w : E3} {c : ℝ → E3}
    (hc : HasDerivAt c (Canon.sphereIncl x v) 0) (hc0 : c 0 = x.1)
    (hw : HasDerivAt (fun ε => secondMirror (turnFamily 1 (c ε))) w 0) :
    Canon.sphereIncl (rowTurn x) (Canon.differential (𝓡 2) (𝓡 2) rowTurn x v) = w := by
  set G : E3 → E3 := fun p => secondMirror (turnFamily 1 p) with hG
  have hx : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hGd : DifferentiableAt ℝ G x.1 := by
    have h1 : ContDiffAt ℝ ∞ (fun p => secondMirrorIsometry (turnFamily 1 p)) x.1 :=
      secondMirrorIsometry.toContinuousLinearEquiv.contDiff.contDiffAt.comp x.1
        (ContDiffAt.comp (f := fun p : E3 => ((1 : ℝ), p)) x.1 (contDiffAt_turnFamily 1 x.1 hx)
          (contDiffAt_const.prodMk contDiffAt_id))
    rw [coe_secondMirrorIsometry] at h1
    exact h1.differentiableAt (by simp)
  have hval : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : Canon.UnitSphere 2 → E3) :=
    contMDiff_coe_sphere
  have h := mfderiv_comp x ((hval (rowTurn x)).mdifferentiableAt (by simp))
    (rowTurn.mdifferentiable (by simp) x)
  have h' := mfderiv_comp x hGd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    ((hval x).mdifferentiableAt (by simp))
  rw [hGd.hasFDerivAt.hasMFDerivAt.mfderiv] at h'
  rw [show Subtype.val ∘ rowTurn = G ∘ Subtype.val from funext coe_rowTurn, h'] at h
  refine (DFunLike.congr_fun h v).symm.trans ?_
  exact (hGd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc hc0.symm).unique hw

/-- The images of the two points on the first axis. -/
theorem rowTurn_side {x : Canon.UnitSphere 2} {a : ℝ} (ha : a ^ 2 = 1)
    (hx : x.1 = !₂[a, 0, 0]) :
    (rowTurn x : E3) = !₂[a * (4 / 5), 0, 3 / 5] ∧
      HasDerivAt (fun ε : ℝ => secondMirror (turnFamily 1 (x.1 + ε • EuclideanSpace.single 1 1)))
        !₂[-(a * (24 / 25)), 0, 32 / 25] 0 := by
  have h25 : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [sqrt_eq_iff_eq_sq] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [coe_rowTurn, hx, turnFamily_side 1 ha 0]
    simp only [smoothTransition.one]
    ext i
    fin_cases i <;> simp [secondMirror, h25]
  · have h := hasDerivAt_turnFamily_side 1 ha
    simp only [smoothTransition.one] at h
    have h' := (secondMirrorIsometry.toContinuousLinearEquiv.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h
    rw [show (fun ε : ℝ => secondMirror (turnFamily 1 (x.1 + ε • EuclideanSpace.single 1 1))) =
        secondMirrorIsometry.toContinuousLinearEquiv ∘ fun ε : ℝ => turnFamily 1 !₂[a, ε, 0] by
      funext ε
      rw [comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, coe_secondMirrorIsometry, hx]
      congr 2
      ext i
      fin_cases i <;> simp]
    refine h'.congr_deriv ?_
    show secondMirrorIsometry _ = _
    rw [coe_secondMirrorIsometry]
    ext i
    fin_cases i <;> simp [secondMirror, h25] <;> ring

/-- The top is fixed, and the vector there is doubled and laid along the first axis. -/
theorem rowTurn_top {x : Canon.UnitSphere 2} (hx : x.1 = !₂[0, 0, 1]) :
    (rowTurn x : E3) = !₂[0, 0, 1] ∧
      HasDerivAt (fun ε : ℝ => secondMirror (turnFamily 1 (x.1 + ε • EuclideanSpace.single 1 1)))
        !₂[2, 0, 0] 0 := by
  have h25 : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [sqrt_eq_iff_eq_sq] <;> norm_num
  have hk : stretchFactor 1 = 1 / 8 := by
    rw [stretchFactor, smoothTransition.one]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [coe_rowTurn, hx, turnFamily_top 1 0]
    simp only [smoothTransition.one, hk]
    have hs : √((1 + 1 : ℝ) ^ 2 * (1 / 8) ^ 2) = 1 / 4 := by
      rw [sqrt_eq_iff_eq_sq] <;> norm_num
    ext i
    fin_cases i <;> simp [secondMirror] at hs ⊢
    rw [hs]
    norm_num
  · have h := hasDerivAt_turnFamily_top 1
    simp only [smoothTransition.one, hk] at h
    have h' := (secondMirrorIsometry.toContinuousLinearEquiv.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h
    rw [show (fun ε : ℝ => secondMirror (turnFamily 1 (x.1 + ε • EuclideanSpace.single 1 1))) =
        secondMirrorIsometry.toContinuousLinearEquiv ∘ fun ε : ℝ => turnFamily 1 !₂[0, ε, 1] by
      funext ε
      rw [comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, coe_secondMirrorIsometry, hx]
      congr 2
      ext i
      fin_cases i <;> simp]
    refine h'.congr_deriv ?_
    show secondMirrorIsometry _ = _
    rw [coe_secondMirrorIsometry]
    ext i
    fin_cases i <;> simp [secondMirror, h25]
    norm_num

/-- The south pole is fixed. -/
theorem rowTurn_bottom {x : Canon.UnitSphere 2} (hx : x.1 = !₂[0, 0, -1]) : rowTurn x = x := by
  refine Subtype.ext ?_
  have hm : secondMirror (!₂[0, 0, -1] : E3) = !₂[0, 0, -1] := by
    ext i
    fin_cases i <;> simp [secondMirror]
  have ht : topStretch (!₂[0, 0, -1] : E3) = !₂[0, 0, -1] := by
    rw [topStretch, show verticalScale (1 / 8) (!₂[0, 0, -1] : E3) =
        (1 / 8 : ℝ) • !₂[0, 0, -1] by
      ext i
      fin_cases i <;> simp [verticalScale], norm_smul,
      SphereAdaptor.norm_eq_one_iff.2 (show _ = (1 : ℝ) by simp), mul_one, smul_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), inv_mul_cancel₀ (by norm_num : (1 / 8 : ℝ) ≠ 0),
      one_smul]
  rw [coe_rowTurn, secondMirror_turnFamily_one (norm_eq_of_mem_sphere x), hx, ht, hm,
    SphereAdaptor.spaceTurn_bottom]
  ext i
  fin_cases i <;> simp [Canon.rotateVertical]

end CGP.PantsMoves

end

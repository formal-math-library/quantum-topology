/-
The volume form of the three-torus.
-/
import Canon.Lemmas.ChernSimons.TorusCube
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.Geometry.Manifold.ChainFibreIntegral
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.Geometry.Manifold.SmoothHomology
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# The volume form of the three-torus

The constant multiple `a dx ∧ dy ∧ dz` integrates to `a` over every fundamental cycle.

## Main definitions

* `ChernSimons.ThreeLattice.det`: the determinant of three vectors of space.
* `ChernSimons.ThreeLattice.volume`: the form `a dx ∧ dy ∧ dz`.

## Main results

* `ChernSimons.ThreeLattice.chainIntegral_volume`: its integral over a fundamental cycle.
-/

open Bundle MulOpposite Manifold AlgebraicTopology
open scoped Manifold ContDiff
open ChernSimons.CircleTorus (area squareChain)

noncomputable section

namespace ChernSimons.ThreeLattice

/-- The determinant of three vectors of space, as a continuous alternating form. -/
def det : Space [⋀^Fin 3]→L[ℝ] ℝ :=
  { (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det with
    cont := by
      show Continuous fun v => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v
      simp only [Module.Basis.det_apply]
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_apply j) }

/-- The determinant of the standard frame is one. -/
theorem det_frame : det ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 2 1] = 1 := by
  have h : (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] :
      Fin 3 → Space) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext i
    fin_cases i <;> simp
  rw [h]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_self

/-- The constant multiple `a dx ∧ dy ∧ dz` of the volume form of the torus. -/
def volume (a : ℝ) (q : FlatTorus 3) : TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] ℝ := a • det

/-- The volume form is smooth. -/
theorem isSmoothForm_volume (a : ℝ) : Manifold.IsSmoothForm (𝓡 3) (volume a) := by
  refine (FlatTorus.isSmoothForm_iff _).2 ?_
  have h : FlatTorus.pullback (volume a) = fun _ => a • det := rfl
  rw [h]
  exact contDiff_const

/-- The volume form is closed, there being no four-forms on the torus. -/
theorem extDeriv_volume (a : ℝ) : Manifold.extDeriv (𝓡 3) (volume a) = 0 :=
  Manifold.eq_zero_of_finrank_lt (by simp) _

/-- The differential of the map is `join`. -/
theorem mfderiv_sweep (t : ℝ) (x : FlatTorus 2) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) sweep (t, x) v : Space) = join v := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map id FlatTorus.proj : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × FlatTorus 2) :=
    contMDiff_id.prodMap (FlatTorus.contMDiff_proj ∞)
  have hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (join : ℝ × EuclideanSpace ℝ (Fin 2) → Space) :=
    by
      have h := join.contDiff.contMDiff (n := (∞ : WithTop ℕ∞))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact h
  have hd : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3)
      (join : ℝ × EuclideanSpace ℝ (Fin 2) → Space) (t, z) = join := by
    have h := (join.hasFDerivAt (x := (t, z))).hasMFDerivAt.mfderiv
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  have h1 := mfderiv_comp (t, z) (f := Prod.map id FlatTorus.proj)
    (contMDiff_sweep.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (t, z) ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp))
  have e : sweep ∘ Prod.map id FlatTorus.proj = FlatTorus.proj ∘ join :=
    funext fun p => sweep_proj p.1 p.2
  rw [e, h2, FlatTorus.mfderiv_proj, hd, mfderiv_prodMap mdifferentiableAt_id
    ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp)), mfderiv_id,
    FlatTorus.mfderiv_proj] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The volume form at the first axis and two vectors of the plane is the area. -/
theorem det_join (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    det (Matrix.vecCons (join (1, 0)) fun i => join (0, u i)) = area u := by
  show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det _ = _
  rw [Module.Basis.det_apply, Matrix.det_fin_three, CircleTorus.area_apply]
  simp only [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis_repr_apply]
  have h1 : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), join p 1 = p.2 0 := fun p => join_succ p 0
  have h2 : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), join p 2 = p.2 1 := fun p => join_succ p 1
  simp [join_zero, h1, h2]

/-- The contraction of the volume form along the map is the area form. -/
theorem sliceContraction_sweep (a t : ℝ) :
    Manifold.sliceContraction (Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) sweep (volume a)) t =
      fun x => show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from a • area := by
  funext x
  refine ContinuousAlternatingMap.ext fun u => ?_
  show a * det _ = a * area u
  congr 1
  refine Eq.trans ?_ (det_join u)
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact mfderiv_sweep t x _
  · exact mfderiv_sweep t x _

/-- The integral of the form over a fundamental cycle of the torus is `a`. -/
theorem chainIntegral_volume (a : ℝ) (x : SmoothFundamentalCycle (FlatTorus.orientation 3) 3) :
    chainIntegral (𝓡 3) (volume a) x.chain = a := by
  have hstokes : ∀ B, chainIntegral (𝓡 3) (volume a) (chainBoundary 3 B) = 0 := fun B =>
    chainIntegral_chainBoundary_eq_zero (isSmoothForm_volume a) (extDeriv_volume a) B
  have : IsManifold (𝓡 3) 1 (FlatTorus 3) := IsManifold.of_le (n := ∞) (by decide)
  have : Nonempty (FlatTorus 3) := ⟨0⟩
  obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ :=
    exists_smooth_retraction (n := 3) (M := FlatTorus 3)
  obtain ⟨w, hw⟩ := isFundamentalCycle_sweepCycle.exists_boundary_eq_sub x.isFundamentalCycle
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι
    (hw.trans (map_sub (toSingularChain 3) _ _).symm)
  rw [← sub_add_cancel x.chain sweepCycle, ← hv, map_add, hstokes, zero_add, sweepCycle,
    chainIntegral_pushChain, chainIntegral_crossOne_two (by simp)
      ((isSmoothForm_volume a).pullback contMDiff_sweep) _ CircleTorus.chainBoundary_squareChain]
  simp only [sliceContraction_sweep, CircleTorus.chainIntegral_squareChain,
    SmoothSimplex.unitPath_vertex_zero, SmoothSimplex.unitPath_vertex_one,
    intervalIntegral.integral_const, sub_zero, one_smul]

end ChernSimons.ThreeLattice

end

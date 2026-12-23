import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Manifold3.OrientedSurgery

/-!
# The tube of the lift of a knot given by a zero-framed chart

A zero-framed tube `ν` about the lift of a knot gives, on spreading the disc of radius one half
over the plane, a tube of the lift in the sense of `Knot.Tube`; it preserves orientation.

## Main definitions and results

* `Knot.IsZeroSurgeryOfLift.IsZeroFramedTube.liftLink`: the lift, parametrised as the knot.
* `Knot.IsZeroSurgeryOfLift.IsZeroFramedTube.halfTube`: the tube.
* `Knot.IsZeroSurgeryOfLift.IsZeroFramedTube.preservesOrientation_halfTube`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module

noncomputable section

namespace Knot

namespace IsZeroSurgeryOfLift.IsZeroFramedTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}

omit [T2Space M] in
/-- The point of the chart over a disc coordinate shrunk by `4`. -/
theorem shrink_mem_source (hν : IsZeroFramedTube K o p ν) (u : Circle) (w : ℂ) :
    (u, radialShrink 4 w) ∈ ν.source := by
  refine hν.1.symm.subset ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
  have h := mul_normSq_radialShrink_lt (s := 4) (by norm_num) w
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (radialShrink 4 w)]

/-- The parametrisation of the half tube. -/
def halfTubeMap (ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞) :
    ℝ × ℂ → M :=
  fun q => ν (Circle.exp q.1, radialShrink 4 q.2)

omit [T2Space M] in
/-- The half tube is smooth, with bijective differential. -/
theorem contMDiff_halfTubeMap (hν : IsZeroFramedTube K o p ν) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (halfTubeMap ν) ∧
      ∀ q, Function.Injective
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (halfTubeMap ν) q) := by
  have hR : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp (radialShrink 4)) :=
    contMDiff_circleExp.prodMap
      (contDiff_radialShrink (g := fun _ : ℂ => (4 : ℝ)) contDiff_const contDiff_id
        fun _ => by norm_num).contMDiff
  refine ⟨ν.contMDiffOn_toFun.comp_contMDiff hR fun q => hν.shrink_mem_source _ _, fun q => ?_⟩
  have hsh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (radialShrink 4) q.2 :=
    ((contDiff_radialShrink (g := fun _ : ℂ => (4 : ℝ)) contDiff_const contDiff_id
      fun _ => by norm_num).differentiable (by simp) _).mdifferentiableAt
  have hν' : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ ν
      (Circle.exp q.1, radialShrink 4 q.2) :=
    ⟨ν, hν.shrink_mem_source _ _, fun _ _ => rfl⟩
  rw [show halfTubeMap ν = ν ∘ Prod.map Circle.exp (radialShrink 4) from rfl,
    mfderiv_comp q (hν'.mdifferentiableAt (by simp)) (hR.mdifferentiable (by simp) _),
    mfderiv_prodMap (contMDiff_circleExp.mdifferentiable (n := ∞) (by simp) _) hsh]
  refine (hν'.bijective_mfderiv (by simp)).injective.comp (Function.Injective.prodMap ?_ ?_)
  · exact ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) _).bijective_mfderiv
      (by simp)).injective
  · rw [mfderiv_eq_fderiv]
    exact fderiv_radialShrink_injective (by norm_num) _

omit [T2Space M] in
/-- The half tube is injective up to the period. -/
theorem halfTubeMap_injective (hν : IsZeroFramedTube K o p ν) {s t : ℝ} {w w' : ℂ}
    (h : halfTubeMap ν (s, w) = halfTubeMap ν (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1
    (ν.injOn (hν.shrink_mem_source _ _) (hν.shrink_mem_source _ _) h)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
  exact ⟨radialShrink_injective (by norm_num) h2, k, by linarith⟩

/-- The lift of the knot, parametrised by the parameter of the knot. -/
def liftLink (hν : IsZeroFramedTube K o p ν) : Link (𝓡 3) M 1 where
  toFun _ s := ν (Circle.exp s, 0)
  contMDiff' _ := by
    refine ν.contMDiffOn_toFun.comp_contMDiff
      (contMDiff_circleExp.prodMk contMDiff_const) fun s => ?_
    exact hν.1.symm.subset ⟨mem_univ _, mem_ball_self one_pos⟩
  periodic' _ s := congrArg (fun u => ν (u, (0 : ℂ)))
    (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
  mfderiv_ne_zero' _ s h0 := by
    obtain ⟨hT, hinj⟩ := hν.contMDiff_halfTubeMap
    have h1 : (fun r : ℝ => ν (Circle.exp r, (0 : ℂ))) = halfTubeMap ν ∘ fun r => (r, (0 : ℂ)) :=
      funext fun r => by simp [halfTubeMap]
    have h2 := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) s
      ((hT (s, (0 : ℂ))).mdifferentiableAt (by simp)).hasMFDerivAt
      ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk (hasMFDerivAt_const (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) s))
    have h3 := DFunLike.congr_fun
      ((h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq h1)).mfderiv.symm.trans h0) (1 : ℝ)
    exact one_ne_zero (congrArg Prod.fst (hinj _ (a₁ := ((1 : ℝ), (0 : ℂ))) (a₂ := 0)
      (h3.trans (map_zero _).symm)))
  injective' i j s t h := ⟨Subsingleton.elim i j,
    (hν.halfTubeMap_injective (w := 0) (w' := 0)
      (by simpa [halfTubeMap] using h)).2⟩

/-- The half tube, as a tube of the lift. -/
def halfTube (hν : IsZeroFramedTube K o p ν) : Tube hν.liftLink where
  toFun _ := halfTubeMap ν
  contMDiff' _ := hν.contMDiff_halfTubeMap.1
  periodic' _ s w := congrArg (fun u => ν (u, radialShrink 4 w))
    (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
  mfderiv_injective' _ := hν.contMDiff_halfTubeMap.2
  injective' i j _ _ _ _ h := ⟨Subsingleton.elim i j, hν.halfTubeMap_injective h⟩
  core' _ s := by simp [halfTubeMap]; rfl

/-- The coordinates of space as a line and a plane. -/
def lineDiscCoord : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 0, (y 1 : ℂ) + y 2 * Complex.I)
      map_add' := fun y y' => Prod.ext (by simp) (by simp; ring)
      map_smul' := fun c y => Prod.ext (by simp) (by simp; ring)
      invFun := fun q => !₂[q.1, q.2.re, q.2.im]
      left_inv := fun y => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext <;> simp }

/-- Line and plane have the orientation of space. -/
theorem preserves_lineDiscCoord : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      lineDiscCoord := by
  refine fun x => Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    finrank_euclideanSpace_fin Manifold3.finrank_real_prod_complex
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.realComplexBasis
    (Module.Basis.orientation_reindex _ _).symm Manifold3.stdOrientationRealComplex_eq ?_
  have e : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) lineDiscCoord x
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      fun i => lineDiscCoord ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := funext fun i => by
    rw [mfderiv_eq_fderiv, lineDiscCoord.fderiv]
    rfl
  have key : 0 < Manifold3.realComplexBasis.det
      fun i => lineDiscCoord ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [lineDiscCoord, Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
  exact e ▸ key

/-- **The half tube preserves orientation.** -/
theorem preservesOrientation_halfTube (hν : IsZeroFramedTube K o p ν) :
    hν.halfTube.PreservesOrientation o := by
  intro i
  have hmem : ((Circle.exp 0, (0 : ℂ)) : Circle × ℂ) ∈ ν.source :=
    hν.1.symm.subset ⟨mem_univ _, mem_ball_self one_pos⟩
  let P : ℝ × ℂ → M := fun q => ν (Circle.exp q.1, q.2)
  have hPd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P (0, 0) := by
    have h' : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) P (0, 0) :=
      ((ν.contMDiffOn_toFun.contMDiffAt (ν.open_source.mem_nhds hmem)).comp ((0 : ℝ), (0 : ℂ))
        (contMDiff_circleExp.prodMap contMDiff_id).contMDiffAt).mdifferentiableAt (by simp)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
    exact h'
  have hσ : lineDiscCoord (0 : EuclideanSpace ℝ (Fin 3)) = ((0 : ℝ), (0 : ℂ)) := map_zero _
  -- the chart read in the coordinates of space
  have h0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o P (0, 0) := by
    rw [← hσ] at hPd ⊢
    refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_lineDiscCoord _) ?_ hPd
      lineDiscCoord.differentiableAt.mdifferentiableAt
    have h := hν.2.2.1 0
    rw [show EuclideanSpace.single (0 : Fin 3) (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin 3)) by simp]
      at h
    exact h
  -- shrinking is tangent to the identity on the core
  let R : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, radialShrink 4 q.2)
  have hsh : HasFDerivAt (radialShrink 4) (ContinuousLinearMap.id ℝ ℂ)
      (((0 : ℝ), (0 : ℂ))).2 := hasFDerivAt_radialShrink_zero 4
  have hR : HasFDerivAt R (ContinuousLinearMap.id ℝ (ℝ × ℂ)) ((0 : ℝ), (0 : ℂ)) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℂ)))).prodMk
      (hsh.comp ((0 : ℝ), (0 : ℂ))
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℂ)))))).congr_fderiv (by ext <;> simp)
  have hR0 : R ((0 : ℝ), (0 : ℂ)) = ((0 : ℝ), (0 : ℂ)) := by simp [R]
  refine hν.halfTube.preserves_of_preservesAt i (x₀ := ((0 : ℝ), (0 : ℂ))) ?_
  refine Manifold.Orientation.PreservesAt.comp (g := P) (f := R) (hR0.symm ▸ h0) ?_
    (hR0.symm ▸ hPd) hR.differentiableAt.mdifferentiableAt
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, hR.fderiv]
    rfl
  · exact (congrArg (_root_.Orientation.reindex ℝ (ℝ × ℂ) (finCongr _))
      (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := ℝ × ℂ)
        (Fin (finrank ℝ (ℝ × ℂ)))) Manifold3.stdOrientationRealComplex)).trans (by simp; rfl)

end IsZeroSurgeryOfLift.IsZeroFramedTube

end Knot

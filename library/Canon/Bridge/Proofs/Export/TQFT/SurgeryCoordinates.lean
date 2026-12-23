/-
Solid tori on `ℝ × ℂ` with closed discs and open tubes on `S¹ × ℂ`.
-/
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Coordinates of solid tori

A solid torus on `ℝ × ℂ` of period `2π` in the angle, with the plane squeezed into
the disc of radius one half, is a tube on `S¹ × ℂ`; the orientations of the two coordinate systems
agree.

## Main definitions

* `Export.openTube`: the tube of the open solid torus.

## Main results

* `Export.preservesAt_openTube_solidTorusCoord`
* `Export.preservesAt_comp_cover`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Export

open Canon (solidTorusCoord)
open Canon.BorromeanTubes (squeeze squeezeCoord)
open Canon.UnknotTube (splitEquiv)

/-- The orientation of the coordinates `(t, x + i y)`. -/
abbrev coverOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

/-- The basis of `ℝ³` is carried to that of `ℝ × ℂ`. -/
theorem splitEquiv_basisFun (i : Fin 3) :
    splitEquiv ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) = Manifold3.realComplexBasis i := by
  fin_cases i <;> simp [splitEquiv, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, Complex.ext_iff]

/-- The identification of `ℝ³` with `ℝ × ℂ` preserves orientation. -/
theorem preservesAt_splitEquiv (v : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt coverOrientation splitEquiv v := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    Manifold3.realComplexBasis (Module.Basis.orientation_reindex _ _).symm
    Manifold3.stdOrientationRealComplex_eq ?_
  have e : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) splitEquiv v
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = Manifold3.realComplexBasis := by
    funext i
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    exact splitEquiv_basisFun i
  exact lt_of_lt_of_eq one_pos ((Manifold3.realComplexBasis.det_self).symm.trans
    (congrArg Manifold3.realComplexBasis.det e).symm)

/-- The identification of `ℝ × ℂ` with `ℝ³` preserves orientation. -/
theorem preservesAt_splitEquiv_symm (q : ℝ × ℂ) :
    coverOrientation.PreservesAt (Manifold.Orientation.euclidean 3) splitEquiv.symm q := by
  obtain ⟨v, rfl⟩ := splitEquiv.surjective q
  refine (preservesAt_splitEquiv v).of_comp_right ?_
    splitEquiv.symm.differentiableAt.mdifferentiableAt splitEquiv.differentiableAt.mdifferentiableAt
  exact ((Manifold.Orientation.euclidean 3).preservesAt_id v).congr_of_eventuallyEq
    (Eventually.of_forall fun w => (splitEquiv.symm_apply_apply w).symm)

/-- Running backwards with the disc conjugated. -/
def cylinderFlip : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr Complex.conjCLE

/-- Running backwards with the disc conjugated preserves orientation. -/
theorem preservesAt_cylinderFlip (q : ℝ × ℂ) :
    coverOrientation.PreservesAt coverOrientation cylinderFlip q := by
  have hdet : 0 < LinearMap.det (cylinderFlip.toLinearEquiv : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) := by
    have h : (cylinderFlip.toLinearEquiv : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) =
        LinearMap.prodMap (-LinearMap.id) Complex.conjAe.toLinearEquiv.toLinearMap := rfl
    rw [h, LinearMap.det_prodMap, Complex.det_conjAe, ← neg_one_smul ℝ LinearMap.id,
      LinearMap.det_smul, LinearMap.det_id]
    norm_num
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv cylinderFlip
    Manifold3.stdOrientationRealComplex q
  rwa [(_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hdet] at h

variable {P : Type*} [TopologicalSpace P]

/-- The open solid torus of radius one half of a map on `ℝ × ℂ` as a tube on `S¹ × ℂ`. -/
def openTube (g : ℝ × ℂ → P) (p : Circle × ℂ) : P :=
  g (Complex.arg (p.1 : ℂ), squeeze (1 / 2) p.2)

omit [TopologicalSpace P] in
/-- The disc coordinate of a tube lies in the open disc. -/
theorem norm_squeeze_lt_one (x : ℂ) : ‖squeeze (1 / 2) x‖ < 1 :=
  (Canon.BorromeanTubes.norm_squeeze_lt one_half_pos x).trans one_half_lt_one

omit [TopologicalSpace P] in
/-- The point at the angle `t` of a squeezed disc coordinate lies in the open solid torus. -/
theorem squeeze_mem_ball (t : ℝ) (x : ℂ) :
    (t, squeeze (1 / 2) x) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 :=
  ⟨trivial, mem_ball_zero_iff.2 (norm_squeeze_lt_one x)⟩

omit [TopologicalSpace P] in
/-- A periodic map at an angle is its tube at that angle. -/
theorem openTube_exp {g : ℝ × ℂ → P} (hg : ∀ (t t' : ℝ) (w : ℂ), ‖w‖ < 1 →
      Circle.exp t = Circle.exp t' → g (t, w) = g (t', w)) (t : ℝ) (x : ℂ) :
    openTube g (Circle.exp t, x) = g (t, squeeze (1 / 2) x) :=
  hg _ _ _ (norm_squeeze_lt_one x) (Circle.exp_arg _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [ChartedSpace H P]

/-- The tube of a local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorph_openTube {g : ℝ × ℂ → P}
    (hg : ∀ (t t' : ℝ) (w : ℂ), ‖w‖ < 1 → Circle.exp t = Circle.exp t' → g (t, w) = g (t', w))
    (hd : ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ g q) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ (openTube g) := by
  rintro ⟨z, x⟩
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp id) (t, x) :=
    (Knot.isLocalDiffeomorphAt_circleExp t).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph x)
  have hsq : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id (squeeze (1 / 2))) (t, x) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
      (Canon.BorromeanTubes.isLocalDiffeomorph_squeeze one_half_pos.ne' x)
  have hd' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J ∞ g (t, squeeze (1 / 2) x) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hd _ (squeeze_mem_ball t x)
  exact hj.of_comp_right ((hsq.comp _ _ hd').congr_of_eventuallyEq
    (Eventually.of_forall fun y => openTube_exp hg y.1 y.2))

variable [IsManifold J 1 P] {o : Manifold.Orientation J P}

/-- An oriented solid torus gives an oriented tube. -/
theorem preservesAt_openTube_solidTorusCoord {g : ℝ × ℂ → P}
    (hg : ∀ (t t' : ℝ) (w : ℂ), ‖w‖ < 1 → Circle.exp t = Circle.exp t' → g (t, w) = g (t', w))
    (hd : ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ g q)
    (ho : ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, coverOrientation.PreservesAt o g q)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt o (openTube g ∘ solidTorusCoord) v := by
  have hl : IsLocalDiffeomorph (𝓡 3) J ∞ (openTube g ∘ solidTorusCoord) := fun w =>
    (Canon.TubeGluing.isLocalDiffeomorph_solidTorusCoord w).comp _ _
      (isLocalDiffeomorph_openTube hg hd _)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) isPreconnected_univ (fun w _ => hl w) (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) ?_
    (mem_univ v)
  have hz : squeezeCoord (1 / 2) (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i; fin_cases i <;> simp [squeezeCoord]
  have hS : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (squeezeCoord (1 / 2)) 0 := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Module.Basis.orientation_reindex _ _).symm
      (Module.Basis.orientation_reindex _ _).symm ?_
    have e : (fun i => mfderiv (𝓡 3) (𝓡 3) (squeezeCoord (1 / 2)) (0 : EuclideanSpace ℝ (Fin 3))
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
        fun i => (![1, 1 / 2, 1 / 2] i : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i := by
      funext i
      rw [mfderiv_eq_fderiv, (Canon.BorromeanTubes.hasFDerivAt_squeezeCoord (1 / 2)).fderiv]
      refine (show Canon.BorromeanTubes.diagonal (1 / 2)
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) =
          (![1, 1 / 2, 1 / 2] i : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i from ?_)
      ext j
      fin_cases i <;> fin_cases j <;> simp [Canon.BorromeanTubes.diagonal]
    refine lt_of_lt_of_eq ?_ (congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det e).symm
    rw [AlternatingMap.map_smul_univ, Module.Basis.det_self]
    simp [Fin.prod_univ_three]
  have h0 : splitEquiv (squeezeCoord (1 / 2) 0) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := by
    rw [hz, map_zero]
    exact ⟨trivial, Metric.mem_ball_self one_pos⟩
  have hS' : MDifferentiableAt (𝓡 3) (𝓡 3) (squeezeCoord (1 / 2)) (0 : EuclideanSpace ℝ (Fin 3)) :=
    ((Canon.BorromeanTubes.contDiff_squeezeCoord (1 / 2)).differentiable
      (by simp) 0).mdifferentiableAt
  have h2 : coverOrientation.PreservesAt o g (splitEquiv (squeezeCoord (1 / 2) 0)) := ho _ h0
  have key := Manifold.Orientation.PreservesAt.comp (g := g)
      (f := splitEquiv ∘ squeezeCoord (1 / 2)) h2 ((preservesAt_splitEquiv _).comp hS
      splitEquiv.differentiableAt.mdifferentiableAt hS')
    ((hd _ h0).mdifferentiableAt (by simp))
    (splitEquiv.differentiableAt.mdifferentiableAt.comp
      (0 : EuclideanSpace ℝ (Fin 3)) hS')
  refine key.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  show g (splitEquiv (squeezeCoord (1 / 2) w)) = openTube g (solidTorusCoord w)
  symm
  refine (openTube_exp hg (w 0) ⟨w 1, w 2⟩).trans (congrArg g (Prod.ext ?_ ?_))
  · simp [splitEquiv, squeezeCoord]
  · have hn : ‖(⟨w 1, w 2⟩ : ℂ)‖ ^ 2 = w 1 ^ 2 + w 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    apply Complex.ext <;>
      simp [splitEquiv, squeezeCoord, squeeze, OpenPartialHomeomorph.univUnitBall_apply, hn]

omit [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P] in
/-- The cover of the solid torus is the coordinate map after the identification with `ℝ³`. -/
theorem cover_eq_solidTorusCoord (q : ℝ × ℂ) :
    (Circle.exp q.1, q.2) = solidTorusCoord (splitEquiv.symm q) := by
  conv_lhs => rw [← splitEquiv.apply_symm_apply q]
  rfl

/-- An oriented tube gives an oriented solid torus. -/
theorem preservesAt_comp_cover {g : Circle × ℂ → P}
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ g)
    (ho : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt o (g ∘ solidTorusCoord) v)
    (q : ℝ × ℂ) :
    coverOrientation.PreservesAt o (fun x : ℝ × ℂ => g (Circle.exp x.1, x.2)) q := by
  refine ((ho _).comp (preservesAt_splitEquiv_symm q) ?_
    splitEquiv.symm.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (congrArg g (cover_eq_solidTorusCoord x)).symm)
  exact ((Canon.TubeGluing.isLocalDiffeomorph_solidTorusCoord _).comp _ _
    (hl _)).mdifferentiableAt (by simp)

end Export

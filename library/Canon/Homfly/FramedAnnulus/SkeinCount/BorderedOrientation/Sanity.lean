import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Tests for the complex orientation of a Riemann surface with boundary

The complex coordinates of a surface carry its orientation to that of `1, i`, and no other
orientation has this property.  Biholomorphisms preserve orientation, the reflection of the
half-plane reverses it.  At the boundary an outward vector followed by a direction in which the
surface lies on the left is positive.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinCount.BorderedOrientationSanity

/-- The orientation of `ℂ` by `1, i`. -/
def plane : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  .ofModel 𝓘(ℝ, ℂ) (Complex.basisOneI.reindex
    (finCongr Complex.finrank_real_complex.symm)).orientation

/-- The complex coordinate of the half-plane. -/
theorem toComplex_eq (v : EuclideanHalfSpace 2) :
    EuclideanHalfSpace.toComplex v = v.val 1 + v.val 0 * Complex.I :=
  Complex.mk_eq_add_mul_I _ _

/-- In the complex coordinate the basis of the half-plane is `1, i`. -/
theorem orientation_planeBasis (h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ ℂ) :
    Orientation.reindex ℝ ℂ (finCongr h) (planeBasis.map planeEquiv.toLinearEquiv).orientation =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation := by
  rw [← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = finCongr Complex.finrank_real_complex.symm j :=
    ⟨finCongr Complex.finrank_real_complex i, by simp⟩
  rw [Basis.reindex_apply, Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply]
  fin_cases j <;> apply Complex.ext <;>
    simp [planeBasis, planeEquiv_apply, Complex.coe_basisOneI]

/-- An outward vector followed by a positive one along the boundary is a positive basis. -/
theorem orientation_eq_of_signs
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : b ⟨0, by simp⟩ 0 < 0) (h1 : b ⟨1, by simp⟩ 0 = 0) (h2 : 0 < b ⟨1, by simp⟩ 1) :
    b.orientation = planeBasis.orientation := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    ← Matrix.det_reindex_self (finCongr finrank_euclideanSpace_fin), Matrix.det_fin_two]
  have e := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have h1' : b (Fin.cast e.symm 1) 0 = 0 := h1
  have h : b (Fin.cast e.symm 1) 1 * b (Fin.cast e.symm 0) 0 < 0 := mul_neg_of_pos_of_neg h2 h0
  simpa [planeBasis, Basis.toMatrix_apply, h1'] using h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The complex coordinate of every chart preserves orientation, at boundary points, too. -/
theorem preservesAt_chart (x p : S) (hp : p ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    (BorderedRiemannSurface.orientation S).PreservesAt plane
      (EuclideanHalfSpace.toComplex ∘ chartAt (EuclideanHalfSpace 2) x) p := by
  let B := Manifold.coordChangeEquiv (I := 𝓡∂ 2) (mem_chart_source _ p) hp
  have hB : Orientation.map _ B planeBasis.orientation = planeBasis.orientation :=
    (Orientation.map_eq_iff_det_pos planeBasis.orientation _ (by simp)).2
      (det_tangentCoordChange_pos (mem_chart_source _ p) hp)
  refine ⟨B.trans planeEquiv.toLinearEquiv, fun v => ?_, ?_⟩
  · have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) p :=
      mdifferentiableAt_extChartAt hp
    have h := planeEquiv.hasFDerivAt.hasMFDerivAt.comp p hd.hasMFDerivAt
    rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hp] at h
    exact (DFunLike.congr_fun h.mfderiv v).symm
  · have e : Orientation.map _ (B.trans planeEquiv.toLinearEquiv) planeBasis.orientation =
        (planeBasis.map planeEquiv.toLinearEquiv).orientation := by
      rw [Basis.orientation_map]
      conv_rhs => rw [← hB]
      rfl
    exact (congrArg _ e).trans (orientation_planeBasis _)

/-- The complex coordinates of the charts preserve no other orientation. -/
theorem eq_orientation {o : Manifold.Orientation (𝓡∂ 2) S}
    (ho : ∀ p, o.PreservesAt plane
      (EuclideanHalfSpace.toComplex ∘ chartAt (EuclideanHalfSpace 2) p) p) :
    o = BorderedRiemannSurface.orientation S := by
  refine Manifold.Orientation.ext fun p => ?_
  obtain ⟨A, hA, h⟩ := ho p
  obtain ⟨B, hB, h'⟩ := preservesAt_chart p p (mem_chart_source _ p)
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact (Orientation.map _ A).injective ((Orientation.reindex ℝ _ _).injective (h.trans h'.symm))

/-- Biholomorphisms preserve orientation, at boundary points, too. -/
theorem preserves_of_isBiholomorphism {S T : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T]
    {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (he : BorderedRiemannSurface.IsBiholomorphism e) :
    (BorderedRiemannSurface.orientation S).Preserves (BorderedRiemannSurface.orientation T) e :=
  preserves_orientation he

/-- The closed upper half-plane has the orientation of `ℂ`. -/
theorem preserves_toComplex :
    (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2)).Preserves plane
      EuclideanHalfSpace.toComplex :=
  fun p => preservesAt_chart p p (mem_chart_source _ p)

/-- The reflection `z ↦ -z̄` of the closed upper half-plane reverses its orientation. -/
theorem reverses_reflection :
    (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2)).Reverses
      (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
      fun v => EuclideanHalfSpace.ofComplex (-conj (EuclideanHalfSpace.toComplex v)) := by
  intro p
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis !![1, 0; 0, -1]
  have hdet : LinearMap.det L < 0 := by
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]
    norm_num
  have hL : ∀ v : EuclideanSpace ℝ (Fin 2), L v = !₂[v 0, -v 1] := fun v => by
    ext i
    fin_cases i <;> simp [L, Matrix.toLin_apply, Matrix.mulVec, dotProduct]
  have h0 : ∀ v : EuclideanHalfSpace 2, 0 ≤ L v.val 0 := fun v => by
    rw [hL]
    exact v.2
  have hd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2)
      (fun v => EuclideanHalfSpace.ofComplex (-conj (EuclideanHalfSpace.toComplex v))) p
      L.toContinuousLinearMap := by
    refine ((Manifold.HalfSpace.hasMFDerivWithinAt_symm_comp (s := univ)
      (L.toContinuousLinearMap.hasMFDerivAt.comp p (𝓡∂ 2).hasMFDerivAt).hasMFDerivWithinAt
      (h0 p) fun v _ => h0 v).hasMFDerivAt Filter.univ_mem).congr_of_eventuallyEq
        (.of_forall fun v => congrArg (𝓡∂ 2).symm ?_)
    refine Eq.trans ?_ (hL v.val).symm
    ext i
    fin_cases i <;> simp [EuclideanHalfSpace.toComplex]
  let A := LinearMap.equivOfDetNeZero L hdet.ne
  exact ⟨A, fun v => by rw [hd.mfderiv]; rfl,
    (Manifold.Orientation.reindex_finCongr_self A.finrank_eq _).trans
      ((Orientation.map_eq_neg_iff_det_neg _ A (Fintype.card_fin _)).2 hdet)⟩

/-- At the boundary the orientation follows the rule "outward vector first" for the direction in
which the surface lies on the left. -/
theorem orientation_boundary {γ : ℝ → S} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)
    (ht : 0 < BorderedRiemannSurface.boundarySpeed γ univ t)
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) (γ t))}
    (h0 : Manifold.IsOutwardPointing (𝓡∂ 2) (γ t) (b ⟨0, by simp⟩))
    (h1 : b ⟨1, by simp⟩ = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) :
    b.orientation = (BorderedRiemannSurface.orientation S).toFun (γ t) := by
  obtain ⟨hb, hneg⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h0
  have hz := Manifold.mfderiv_apply_zero_eq_zero hγ BoundarylessManifold.isInteriorPoint hb (1 : ℝ)
  have hd : DifferentiableAt ℝ (extChartAt (𝓡∂ 2) (γ t) ∘ γ) t := by
    have h := ((mdifferentiableAt_iff _ _).1 hγ).2
    rwa [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at h
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) = deriv (extChartAt (𝓡∂ 2) (γ t) ∘ γ) t := by
    rw [hγ.mfderiv, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := extChartAt (𝓡∂ 2) (γ t) ∘ γ)
  have hpos : 0 < @id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) 1 := by
    have h := ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    rw [BorderedRiemannSurface.boundarySpeed, derivWithin_univ] at ht
    rw [hm]
    exact lt_of_lt_of_eq ht h
  exact orientation_eq_of_signs b hneg (h1 ▸ hz) (h1 ▸ hpos)

end SkeinCount.BorderedOrientationSanity

end

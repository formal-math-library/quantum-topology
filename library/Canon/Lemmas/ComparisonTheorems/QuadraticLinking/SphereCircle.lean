/-
The fillings of the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.TwoFillings
import Canon.Lemmas.CGP.QuadraticLinking
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.StandardFraming.Smoothing
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ConjugateSquare
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Products

/-!
# The products on the fillings of `S² × S¹`

The product of the 2-sphere and the circle has a positive frame and bounds `S² × D²`, whose products
are known.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_isPositiveFrame_sphereCircle`: the frame.
* `ComparisonTheorems.QuadraticLinking.exists_filling_sphereCircle`: the products of `S² × D²`.
-/

open Metric Set Function Module AlgebraicTopology BordismB FloerAnalysis Kirby.UnknotZeroTrace
open FurtherNotions FurtherNotions.SphereDisc
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- The imaginary part of the quaternion `n̄ w`. -/
private def imagMul (n w : R4) : EuclideanSpace ℝ (Fin 3) :=
  !₂[n 0 * w 1 - n 1 * w 0 - n 2 * w 3 + n 3 * w 2,
    n 0 * w 2 - n 2 * w 0 - n 3 * w 1 + n 1 * w 3, n 0 * w 3 - n 3 * w 0 - n 1 * w 2 + n 2 * w 1]

/-- It is continuous. -/
private theorem continuous_imagMul : Continuous fun q : R4 × R4 => imagMul q.1 q.2 := by
  unfold imagMul
  fun_prop

/-- It is zero for the multiples of `n` alone. -/
private theorem smul_eq_of_imagMul_eq_zero {n w : R4} (h : imagMul n w = 0) :
    ‖n‖ ^ 2 • w = inner ℝ n w • n := by
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [imagMul] at e0 e1 e2
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  ext i
  fin_cases i <;> simp
  · linear_combination -n 1 * e0 - n 2 * e1 - n 3 * e2
  · linear_combination n 0 * e0 + n 2 * e2 - n 3 * e1
  · linear_combination n 0 * e1 - n 1 * e2 + n 3 * e0
  · linear_combination n 0 * e2 + n 1 * e1 - n 2 * e0

/-- The product of the 2-sphere and the circle is connected. -/
theorem connectedSpace_sphereCircle : ConnectedSpace SphereCircle.Carrier := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  exact SphereCircle.prod.symm.toHomeomorph.surjective.connectedSpace
    SphereCircle.prod.symm.continuous

/-- The product of the 2-sphere and the circle has a positive frame. -/
theorem exists_isPositiveFrame_sphereCircle :
    ∃ e, IsPositiveFrame SphereCircle.manifold.orientation e := by
  let f : SphereCircle.Carrier → R4 := fun p => place (boundaryIncl p)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, R4) ∞ f := contMDiff_place.comp contMDiff_boundaryIncl
  let ν : SphereCircle.Carrier → R4 := fun p =>
    fderiv ℝ germVec (0, (SphereCircle.prod p).1.1, (SphereCircle.prod p).2) (1, 0, 0)
  have hν : Continuous ν := by
    have h1 : Continuous fun p => (SphereCircle.prod p).1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp SphereCircle.prod.continuous)
    have h2 : Continuous fun p => ((SphereCircle.prod p).2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp SphereCircle.prod.continuous)
    simp only [ν, fderiv_germVec]
    fun_prop
  have hc : Continuous fun v : TangentBundle (𝓡 3) SphereCircle.Carrier =>
      (mvfderiv (𝓡 3) f v.proj v.2 : R4) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, R4)).continuous.comp
      (hf.continuous_tangentMap (by simp)))
  let A : ∀ p : SphereCircle.Carrier, TangentSpace (𝓡 3) p →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun p => {
      toFun := fun v => imagMul (ν p) (mvfderiv (𝓡 3) f p v)
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp [imagMul] <;> ring
      map_smul' := fun c w => by
        ext i
        fin_cases i <;> simp [imagMul] <;> ring }
  have hA : ∀ p, Injective (A p) := fun p => by
    refine (injective_iff_map_eq_zero (A p)).2 fun v hv => ?_
    set w : R4 := mvfderiv (𝓡 3) f p v with hw
    have h1 : fderiv ℝ depth (f p) w = 0 := by
      have e := ((differentiable_depth (f p)).hasFDerivAt.hasMFDerivAt.comp p
        (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [show depth ∘ f = fun _ => 0 from funext depth_place_boundaryIncl, mfderiv_const] at e
      exact (congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) e).symm
    have h2 : fderiv ℝ depth (f p) (ν p) < 0 := by
      rw [show f p = _ from place_boundaryIncl_eq_germVec p]
      exact fderiv_depth_neg (mem_sphere_zero_iff_norm.1 (SphereCircle.prod p).1.2) _
    have h3 := smul_eq_of_imagMul_eq_zero hv
    have h4 : w = 0 := by
      have e := congrArg (fderiv ℝ depth (f p)) h3
      rw [map_smul, map_smul, h1, smul_zero, smul_eq_mul, eq_comm, mul_eq_zero,
        or_iff_left h2.ne] at e
      rw [e, zero_smul, smul_eq_zero, or_iff_right] at h3
      · exact h3
      · refine pow_ne_zero _ (norm_ne_zero_iff.2 fun h0 => h2.ne ?_)
        rw [h0, map_zero]
    have h5 : mfderiv (𝓡∂ 4) (𝓡 4) place (boundaryIncl p)
        (mfderiv (𝓡 3) (𝓡∂ 4) boundaryIncl p v) = 0 :=
      (congrArg (fun D => D v) (mfderiv_comp p (contMDiff_place.mdifferentiableAt (by simp))
        (contMDiff_boundaryIncl.mdifferentiableAt (by simp)))).symm.trans h4
    exact isBoundary.2.2.2.1 p ((mfderiv_place_bijective _).1 (h5.trans (map_zero _).symm) |>.trans
      (map_zero _).symm)
  have hcA : Continuous fun v : TangentBundle (𝓡 3) SphereCircle.Carrier => A v.proj v.2 := by
    have h1 : Continuous fun v : TangentBundle (𝓡 3) SphereCircle.Carrier => ν v.proj :=
      hν.comp (FiberBundle.continuous_proj _ _)
    exact continuous_imagMul.comp (h1.prodMk hc)
  have (p : SphereCircle.Carrier) : FiniteDimensional ℝ (TangentSpace (𝓡 3) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have := connectedSpace_sphereCircle
  obtain ⟨σ, hσ, hpos⟩ := Manifold.exists_smooth_positive_frame SphereCircle.manifold.orientation A
    (fun p => ⟨hA p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 (hA p)⟩) hcA
  let b : ∀ x, Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)
  have hb : ∀ i x, b x i = σ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := fun i x => by simp [b]
  have he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => b x i) univ :=
    ⟨fun {x} _ => (b x).linearIndependent, fun {x} _ => (b x).span_eq.ge, fun i => by
      simp only [hb]
      exact (hσ _).contMDiffOn⟩
  refine ⟨_, isPositiveFrame_frameMap ⟨_, he, fun x => ?_⟩⟩
  rw [← hpos x, show he.toBasisAt (mem_univ x) = b x from Basis.eq_of_apply_eq fun i => by simp]
  rw [show (b x).reindex (finCongr finrank_euclideanSpace_fin.symm) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).map (σ x) from
    Basis.eq_of_apply_eq fun i => by simp [b], Basis.orientation_map]
  exact congrArg _ (Basis.orientation_reindex _ _)

/-- The product of the 2-sphere and the disc, as a filling of `S² × S¹`. -/
theorem exists_filling_sphereCircle (t : ℂ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W (2 + 2))
      (j : C(SphereCircle.Carrier, W)) (S : AlmostComplexPair oW)
      (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2)
      (x : CGP.IsQuadraticLinkingValue.SecondHomology SphereCircle.Carrier
        (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
      (y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2),
      Manifold.IsFundamentalCycle oW z ∧ SphereCircle.manifold.orientation.IsBoundary j oW ∧
        RestrictsTo (-SphereCircle.manifold.orientation) j S.spinC
          (SmoothEulerStructure.mk _ isRelativeVectorField_neg_circleField) ∧
        S.IsChernClass (Submodule.Quotient.mk c) ∧
        CGP.IsQuadraticLinkingValue.IsPoincareDual SphereCircle.manifold.orientation
          (circleClass 1 t) x ∧ IsConnectingLift j (circleClass 1 t) y ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 y.1) z = 0 ∧
        Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 fun s => ((c.1 s : ℤ) : ℂ)) z = 2 * t := by
  obtain ⟨-, S, c, y, z, -, hj, hS, hc, hy, hz, hp, hr⟩ := exists_products 1 t
  obtain ⟨x, hx⟩ := CGP.IsQuadraticLinkingValue.exists_isPoincareDual (I := 𝓡 3) (by simp)
    SphereCircle.manifold.orientation (circleClass 1 t)
  exact ⟨Filling, _, inferInstanceAs (T2Space Space), inferInstanceAs (CompactSpace Space), _,
    inferInstance, _, z, _, S, c, x, y, hz, hj, hS, hc, hx, hy, hp.symm, hr.symm⟩

/-- The same filling with the conjugate complex spin structure, which restricts to the same class
for the opposite orientation of the boundary. -/
theorem exists_conjugate_filling_sphereCircle (t : ℂ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W (2 + 2))
      (j : C(SphereCircle.Carrier, W)) (S : AlmostComplexPair oW)
      (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2)
      (x : CGP.IsQuadraticLinkingValue.SecondHomology SphereCircle.Carrier
        (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
      (y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2),
      Manifold.IsFundamentalCycle oW z ∧ SphereCircle.manifold.orientation.IsBoundary j oW ∧
        RestrictsTo SphereCircle.manifold.orientation j S.spinC
          (SmoothEulerStructure.mk _ isRelativeVectorField_neg_circleField) ∧
        S.IsChernClass (Submodule.Quotient.mk c) ∧
        CGP.IsQuadraticLinkingValue.IsPoincareDual SphereCircle.manifold.orientation
          (circleClass 1 t) x ∧ IsConnectingLift j (circleClass 1 t) y ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 y.1) z = 0 ∧
        Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 fun s => ((c.1 s : ℤ) : ℂ)) z = -(2 * t) := by
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, x, y, hz, hj, hS, hc, hx, hy, hp, hr⟩ :=
    exists_filling_sphereCircle t
  refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S.conjugate, -c, x, y, hz, hj,
    Manifold.Orientation.neg_neg SphereCircle.manifold.orientation ▸ hS.conjugate, hc.conjugate, hx,
    hy, hp, ?_⟩
  rw [show (fun s => (((-c).1 s : ℤ) : ℂ)) = -fun s => ((c.1 s : ℤ) : ℂ) from
    funext fun s => Int.cast_neg _, map_neg, ← hr]
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

/-- Half of the dual of the class with the value `t` on the circles. -/
theorem isPoincareDual_halfHomology_circleClass {t : ℂ}
    {x : CGP.IsQuadraticLinkingValue.SecondHomology SphereCircle.Carrier
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))}
    (hx : CGP.IsQuadraticLinkingValue.IsPoincareDual SphereCircle.manifold.orientation
      (circleClass 2 t) x) :
    CGP.IsQuadraticLinkingValue.IsPoincareDual SphereCircle.manifold.orientation
      (circleClass 1 (t * (1 / 2)))
      (CGP.IsQuadraticLinkingValue.halfHomology SphereCircle.Carrier x) := by
  obtain ⟨u, hu, hd⟩ := CGP.IsQuadraticLinkingValue.exists_isPoincareDual_halfHomology hx
  have e : u = circleClass 1 (t * (1 / 2)) := sub_eq_zero.1 <|
    singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ _ _ fun y γ => by
      rw [map_sub, hu, sub_eq_zero]
      exact (evalLoop_circleClass_map (a := 2) (t := t)
        (f := CGP.IsQuadraticLinkingValue.half) rfl γ).symm
  exact e ▸ hd

end ComparisonTheorems.QuadraticLinking

end

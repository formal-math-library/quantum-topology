/-
The product of the 2-sphere and the disc with the circles of the boundary reflected.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.SphereCircle
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.HeegaardFloer.Reversal.Restriction
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold3.MappingTorus.Thickening

/-!
# `S² × D²` as a filling of `S² × S¹` with the opposite orientation

The reflection `(y, z) ↦ (y, z⁻¹)` of `S² × S¹` reverses the orientation and the velocity of the
circles.  So `S² × D²` also bounds `S² × S¹` with the opposite orientation.

## Main results

* `ComparisonTheorems.QuadraticLinking.isBoundary_reflectedIncl`: the boundary.
* `ComparisonTheorems.QuadraticLinking.exists_reflected_filling`: the products.
-/

open Metric Set Function Module AlgebraicTopology BordismB FloerAnalysis Kirby.UnknotZeroTrace
open FurtherNotions FurtherNotions.SphereDisc FurtherNotions.QuadraticCorrection
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- The reflection of the circles of `S² × S¹`. -/
def circleReflection : SphereCircle.Carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircle.Carrier :=
  (SphereCircle.prod.trans ((Diffeomorph.refl (𝓡 2) _ ∞).prodCongr Manifold.circleInversion)).trans
    SphereCircle.prod.symm

/-- The reflection in coordinates. -/
theorem prod_circleReflection (p : SphereCircle.Carrier) :
    SphereCircle.prod (circleReflection p) = ((SphereCircle.prod p).1, (SphereCircle.prod p).2⁻¹) :=
  SphereCircle.prod.apply_symm_apply _

/-- The reflection of the circles reverses the orientation. -/
theorem reverses_circleReflection :
    SphereCircle.manifold.orientation.Reverses SphereCircle.manifold.orientation
      circleReflection := by
  have h1 : ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).Preserves
      (-(Manifold.sphereOrientation 2).prod Surface.circleOrientation)
      ((Diffeomorph.refl (𝓡 2) _ ∞).prodCongr Manifold.circleInversion) := by
    rw [← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.Preserves.prodMap (fun x => Manifold.Orientation.preservesAt_id _ x)
      Surface.reverses_circleOrientation_inv mdifferentiable_id
      ((contMDiff_inv (𝓡 1) ∞).mdifferentiable (by simp))
  exact Manifold.Orientation.Preserves.diffeomorph_trans
    (Manifold.Orientation.Preserves.diffeomorph_trans SphereCircle.preserves_prod h1)
    (Manifold.Orientation.preserves_neg_neg_iff.2 SphereCircle.preserves_prod.diffeomorph_symm)

/-- The reflection turns the circles around. -/
theorem circleReflection_turn (p : SphereCircle.Carrier) (t : ℝ) :
    circleReflection (turn p t) = turn (circleReflection p) (-t) := by
  refine SphereCircle.prod.injective (Eq.trans (prod_circleReflection _) ?_)
  refine Eq.trans ?_ (SphereCircle.prod.apply_symm_apply _).symm
  rw [prod_circleReflection, turn, SphereCircle.prod.apply_symm_apply, mul_inv, Circle.exp_neg]

/-- The reflection reverses the velocity of the circles. -/
theorem mfderiv_circleReflection_circleField (p : SphereCircle.Carrier) :
    mfderiv (𝓡 3) (𝓡 3) circleReflection p (circleField p) =
      -circleField (circleReflection p) := by
  have hd : ∀ (q : SphereCircle.Carrier) t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (turn q) t :=
    fun q t => (contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have h1 : ∀ q, q = p → (mfderiv (𝓡 3) (𝓡 3) circleReflection q :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (circleField p) =
        mfderiv (𝓡 3) (𝓡 3) circleReflection p (circleField p) := by
    rintro _ rfl
    rfl
  have h2 : ∀ t : ℝ, t = 0 → (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (turn (circleReflection p)) t :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (-1) = -circleField (circleReflection p) := by
    rintro _ rfl
    exact map_neg _ _
  have h3 := (circleReflection.mdifferentiable (by simp) (turn p 0)).hasMFDerivAt.comp (0 : ℝ)
    (hd p 0).hasMFDerivAt
  rw [show ⇑circleReflection ∘ turn p = turn (circleReflection p) ∘ fun t : ℝ => -t from
    funext (circleReflection_turn p)] at h3
  have h4 := HasMFDerivAt.comp (f := fun t : ℝ => -t) (0 : ℝ)
    (hd (circleReflection p) _).hasMFDerivAt (hasFDerivAt_id (0 : ℝ)).neg.hasMFDerivAt
  exact (h1 _ (turn_zero p)).symm.trans ((congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D 1)
    (h3.mfderiv.symm.trans h4.mfderiv)).trans (h2 _ neg_zero))

/-- The boundary of `S² × D²` with the circles reflected. -/
def reflectedIncl : C(SphereCircle.Carrier, Filling) :=
  boundaryIncl.comp ⟨circleReflection, circleReflection.continuous⟩

/-- So `S² × D²` also bounds `S² × S¹` with the opposite orientation. -/
theorem isBoundary_reflectedIncl :
    (-SphereCircle.manifold.orientation).IsBoundary reflectedIncl orientation :=
  isBoundary.comp_of_preserves (circleReflection.contMDiff.of_le (by simp))
    circleReflection.toHomeomorph.isEmbedding circleReflection.surjective
    (Manifold.Orientation.neg_preserves_iff.2 reverses_circleReflection)

/-- The differential of the boundary with the circles reflected. -/
theorem mfderiv_reflectedIncl_circleField (p : SphereCircle.Carrier) :
    mfderiv (𝓡 3) (𝓡∂ 4) reflectedIncl p (circleField p) =
      mfderiv (𝓡 3) (𝓡∂ 4) boundaryIncl (circleReflection p)
        (-circleField (circleReflection p)) := by
  rw [← mfderiv_circleReflection_circleField]
  exact congrArg (fun D => D (circleField p)) (mfderiv_comp p
    (contMDiff_boundaryIncl.mdifferentiableAt (by simp))
    (circleReflection.mdifferentiable (by simp) p))

/-- The restriction of the left multiplication by the point of the sphere to the boundary with the
circles reflected. -/
theorem restrictsTo_reflectedIncl {S : AlmostComplexPair orientation} (hS : IsTurning S) :
    RestrictsTo SphereCircle.manifold.orientation reflectedIncl S.spinC
      (Manifold.VectorFieldClass.mk _ isRelativeVectorField_circleField) := by
  have h := isBoundary_reflectedIncl
  have h1 := isPositiveNormal_of_isOutwardPointing h S (v := circleField) fun p => by
    rw [mfderiv_reflectedIncl_circleField]
    set q := circleReflection p
    have h1 : (toFilling.symm (boundaryIncl q)).1 = (SphereCircle.prod q).1 :=
      congrArg Prod.fst (toFilling.symm_apply_apply _)
    refine isOutwardPointing_of_mfderiv_place (p := q) ((hS.2 (boundaryIncl q) _).trans ?_)
    rw [map_neg, map_neg, mfderiv_place_circleField, h1]
    exact mulUnit_neg_fderiv_germVec (mem_sphere_zero_iff_norm.1 (SphereCircle.prod q).1.2) _
  rw [Manifold.Orientation.neg_neg] at h1
  exact ⟨⟨contMDiff_boundaryIncl.comp circleReflection.contMDiff,
    reflectedIncl.continuous.isClosedEmbedding h.2.1.injective, h.2.2.2.1,
    fun p => h.2.2.1.le (mem_range_self p)⟩, S, rfl, _, _, h1, rfl⟩

/-- A lift along a map of the boundary, composed with a map to the boundary. -/
theorem IsConnectingLift.comp {M N W : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] {j : C(M, W)} {a : ℂ}
    {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2} (h : IsConnectingLift j u x) (f : C(N, M)) :
    IsConnectingLift (j.comp f) (singularCohomologyB.map ℤ _ 1 f u) x := by
  obtain ⟨b, v, hb, rfl, hx⟩ := h
  exact ⟨b, singularCocycleMap ℤ _ 1 f v, congrArg (singularCochainMap ℤ _ 1 f) hb,
    (singularCohomologyB.map_mk ℤ _ 1 f v).symm, hx⟩

/-- The reflection changes the sign of the values on the circles. -/
theorem map_circleReflection_circleClass (a t : ℂ) :
    singularCohomologyB.map ℤ _ 1 (⟨circleReflection, circleReflection.continuous⟩ : C(_, _))
      (circleClass a (-t)) = circleClass a t := by
  have h : angle.comp (⟨circleReflection, circleReflection.continuous⟩ : C(_, _)) =
      (Circle.zpowMap (-1)).comp angle := ContinuousMap.ext fun p =>
    (congrArg Prod.snd (prod_circleReflection p)).trans (zpow_neg_one _).symm
  have h1 : singularCohomologyB.map ℤ _ 1 (Circle.zpowMap (-1))
      ((singularCohomologyOneCircle ℤ (ℂ ⧸ AddSubgroup.zmultiples a)).symm (-t : ℂ)) =
        (singularCohomologyOneCircle ℤ (ℂ ⧸ AddSubgroup.zmultiples a)).symm t := by
    rw [LinearEquiv.eq_symm_apply, singularCohomologyOneCircle_map_zpow,
      LinearEquiv.apply_symm_apply, neg_one_zsmul, ← QuotientAddGroup.mk_neg, neg_neg]
  rw [circleClass, circleClass, ← h1, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h,
    singularCohomologyB.map_comp, LinearMap.comp_apply]

/-- **The product of the 2-sphere and the disc, as a filling of `S² × S¹` with the opposite
orientation.** -/
theorem exists_reflected_filling (t : ℂ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W (2 + 2))
      (j : C(SphereCircle.Carrier, W)) (S : AlmostComplexPair oW)
      (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2)
      (x : CGP.IsQuadraticLinkingValue.SecondHomology SphereCircle.Carrier
        (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
      (y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2),
      Manifold.IsFundamentalCycle oW z ∧ (-SphereCircle.manifold.orientation).IsBoundary j oW ∧
        RestrictsTo (-SphereCircle.manifold.orientation) j S.spinC
          (SmoothEulerStructure.mk _ isRelativeVectorField_neg_circleField) ∧
        S.IsChernClass (Submodule.Quotient.mk c) ∧
        CGP.IsQuadraticLinkingValue.IsPoincareDual SphereCircle.manifold.orientation
          (circleClass 1 t) x ∧ IsConnectingLift j (circleClass 1 t) y ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 y.1) z = 0 ∧
        Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 fun s => ((c.1 s : ℤ) : ℂ)) z = -(2 * t) := by
  obtain ⟨S, hS⟩ := exists_isTurning
  obtain ⟨c, hc⟩ := exists_isChernClass S
  have : T2Space Filling := inferInstanceAs (T2Space Space)
  have : CompactSpace Filling := inferInstanceAs (CompactSpace Space)
  obtain ⟨z, hz⟩ := @Manifold.exists_isFundamentalCycle_halfSpace 3 Filling _ _
    (inferInstanceAs (IsManifold (𝓡∂ 4) ∞ Filling)) _ _ orientation
  obtain ⟨x, hx⟩ := CGP.IsQuadraticLinkingValue.exists_isPoincareDual (I := 𝓡 3) (by simp)
    SphereCircle.manifold.orientation (circleClass 1 t)
  obtain ⟨y, hy, hcross⟩ := exists_lift 1 (-t)
  have := Manifold.metrizableSpace (𝓡 3) SphereCircle.Carrier
  have hT := Knot.SphereTube.preservesOrientation_tube 0
  refine ⟨Filling, _, ‹_›, ‹_›, _, inferInstance, orientation, z, reflectedIncl, S, c, x, y, hz,
    isBoundary_reflectedIncl, SmoothEulerStructure.conj_mk_eq_mk_neg
      isRelativeVectorField_circleField ▸ (restrictsTo_reflectedIncl hS).neg, hc, hx,
    map_circleReflection_circleClass 1 t ▸ IsConnectingLift.comp hy _, ?_, ?_⟩
  · rw [linearCombination_cochainCup_self hT isTwoHandlebodyData hz]
    simp [Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  · rw [linearCombination_cochainCup_intCast hT isTwoHandlebodyData hz _
      (mem_relativeCocycles_iff.1 c.2).2]
    simp only [hcross, Fin.sum_univ_one]
    rw [capValue_eq_two hS hc]
    simp

end ComparisonTheorems.QuadraticLinking

end

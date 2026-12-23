/-
The Pontryagin form represents the relative first Pontryagin class.
-/
import Canon.Lemmas.Bordism.P1.BoundingDensity
import Canon.Lemmas.Bordism.P1.IntegralConnection
import Canon.Lemmas.Bordism.P1.ParallelFraming
import Canon.Lemmas.Bordism.P1.TwistDefect
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CoframeClass
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CommonCoframes
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ConnectionChange
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FormDegree
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SmoothPontryagin
import Canon.FurtherNotions.FramingNumber.RepresentsClass

/-!
# The Pontryagin form represents the relative first Pontryagin class

Let `W` be a compact oriented four-manifold bounded by `M`, and `τ` a framing of `M`.  For a smooth
connection on the tangent bundle of `W` for which the outward normal and `τ` are parallel near the
boundary, the form `-tr (R ∧ R) / 8π²` represents the first Pontryagin class relative to this frame.

## Main results

* `ComparisonTheorems.FramingNumber.representsClass_pontryaginForm`.
-/

open AlgebraicTopology BordismB Bundle Filter KTheory Manifold Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {W : Bounding (𝓡 3) M o} {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}

/-- The integrals of the Pontryagin form of a complex connection whose imaginary part is zero near
the boundary are those of its real part. -/
theorem chainIntegral_complexPontryaginForm_of_zero
    {B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
      TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {U : Set W.carrier} (hU : IsOpen U) (hb : boundingCorners.boundary W.carrier ⊆ U)
    (h : ∀ x ∈ U, B x = 0) {z : SmoothSimplex boundingCorners W.carrier 4 →₀ ℤ}
    (hz : singularChainBoundary W.carrier 4 (toSingularChain 4 z) ∈
      singularChainsIn W.carrier (boundingCorners.boundary W.carrier) 3) :
    chainIntegral boundingCorners (complexPontryaginForm cov B) z =
      chainIntegral boundingCorners (pontryaginForm cov) z := by
  have key : ∀ {B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
      TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}
      (_ : IsSmoothBilinear B) (_ : ∀ x ∈ U, B x = 0),
      chainIntegral boundingCorners (pontryaginForm (addBilinear cov B)) z =
        chainIntegral boundingCorners (pontryaginForm cov) z := fun {B} hB h => by
    refine chainIntegral_pontryaginForm_eq_of_boundary_subset hcov
      (contMDiffCovariantDerivative_addBilinear hcov hB) hU hb (fun c x hx hxU => ?_) hz
    refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
    rw [connectionForm_addBilinear, Pi.add_apply, add_apply, add_apply, bilinearForm_eq hx, h x hxU]
    exact (congrArg (_ + ·) (map_zero (tangentCoordChange boundingCorners x c x))).trans
      (add_zero _)
  have hs := isSmoothForm_pontryaginForm hcov
  have hs₁ := isSmoothForm_pontryaginForm (contMDiffCovariantDerivative_addBilinear hcov hB)
  have hs₂ := isSmoothForm_pontryaginForm (contMDiffCovariantDerivative_addBilinear hcov hB.neg)
  have he : complexPontryaginForm cov B = (2 : ℝ) • pontryaginForm cov +
      (-(1 / 2 : ℝ)) • (pontryaginForm (addBilinear cov B) +
        pontryaginForm (addBilinear cov (-B))) := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => (complexPontryaginForm_eq hcov hB x v).trans ?_
    rw [sub_eq_add_neg, ← neg_mul]
    rfl
  rw [he, chainIntegral_add (hs.const_smul _) ((hs₁.add hs₂).const_smul _),
    chainIntegral_const_smul, chainIntegral_const_smul, chainIntegral_add hs₁ hs₂, key hB h,
    key hB.neg fun x hx => by rw [Pi.neg_apply, h x hx, neg_zero]]
  ring

/-- A function that goes from zero near the boundary and off one open set to one off another. -/
theorem exists_weight {O O' : Set W.carrier} (hO : IsOpen O) (hO' : IsOpen O')
    (hcover : O ∪ O' = univ) {ε : ℝ} (hε : 0 < ε) (hc : ∀ p, p.1.1 0 < ε → W.collar p ∈ O) :
    ∃ l : W.carrier → ℝ, ContMDiff boundingCorners 𝓘(ℝ) ∞ l ∧ tsupport (fun x => 1 - l x) ⊆ O ∧
      tsupport l ⊆ O' ∧ ∀ p, p.1.1 0 < ε / 2 → ∀ᶠ y in 𝓝 (W.collar p), l y = 0 := by
  have := W.compactSpace_boundary
  set K := W.collar '' {p | halfLineCoord p.1 ≤ ε / 2}
  have hK : IsClosed K :=
    isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_collar.contMDiff.continuous _
  have hKO : K ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact hc p (lt_of_le_of_lt hp (half_lt_self hε))
  obtain ⟨l, hl0, hl1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) boundingCorners
    (hO'.isClosed_compl.union hK) hO.isClosed_compl (disjoint_compl_right_iff_subset.2 (union_subset
      (fun x hx => (hcover ▸ mem_univ x : x ∈ O ∪ O').resolve_right hx) hKO))
  refine ⟨l, l.contMDiff, fun x hx => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · by_contra hxO
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    exact (hl1.filter_mono (nhds_le_nhdsSet hxO)).mono fun y hy => by simp [hy]
  · by_contra hxO
    exact notMem_tsupport_iff_eventuallyEq.2
      (hl0.filter_mono (nhds_le_nhdsSet (mem_union_left _ hxO))) hx
  · have hp' : W.collar p ∈ K := ⟨p, le_of_lt hp, rfl⟩
    exact hl0.filter_mono (nhds_le_nhdsSet (mem_union_right _ hp'))

/-- **The integrals of the Pontryagin form from two coframes.**  Let `T` and `T'` be coframes with
equal determinants and the last two forms in common, which consist of independent forms on the open
sets `O` and `O'`, and let `T` be the trivialisation by the outward normal and the framing near the
boundary.  The integrals of the Pontryagin form over relative cycles are minus the values of a class
relative to `O` which on `O'` is given by the coefficients of the second form. -/
theorem chainIntegral_pontryaginForm_eq_neg_evalChain (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hp : IsParallelNearBoundary W τ cov) {T T' : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ)}
    (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x) {O O' : TopologicalSpace.Opens W.carrier}
    (hcover : (O : Set W.carrier) ∪ O' = univ)
    (h0 : ∀ x ∈ O, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (h0' : ∀ x ∈ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0)
    (hd : ∀ x ∈ O ⊓ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det =
      (Matrix.of fun i j => T x (boundingBasis j) i).det)
    (h2 : ∀ x v, T' x v 2 = T x v 2) (h3 : ∀ x v, T' x v 3 = T x v 3) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ p, p.1.1 0 < ε → W.collar p ∈ O ∧
      ∀ w, T (W.collar p) w = collarValue W (P1Lift.ofFraming hτ) p w)
    {z : SmoothSimplex boundingCorners W.carrier 4 →₀ ℤ}
    (hz : singularChainBoundary W.carrier 4 (toSingularChain 4 z) ∈
      singularChainsIn W.carrier (boundingCorners.boundary W.carrier) 3)
    (hzO : singularChainBoundary W.carrier 4 (toSingularChain 4 z) ∈
      singularChainsIn W.carrier O 3)
    {e : relativeCohomology ℤ W.carrier ℤ (O : Set W.carrier) 4} {f : C(O', Fin 2 → ℂ)}
    (hf : ∀ x, f x = secondRow T T' x) (hfO : MapsTo f (opensIncl O' ⁻¹' O) {0}ᶜ)
    (he : relativeCohomology.map ℤ ℤ 4 (opensIncl O') (mapsTo_preimage (opensIncl O') O) e =
      relativeCohomology.map ℤ ℤ 4 f hfO (relativeCohomology.complexGenerator 2)) :
    chainIntegral boundingCorners (pontryaginForm cov) z =
      -(relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 z) hzO e : ℤ) := by
  have := W.compactSpace_boundary
  obtain ⟨l, hl, hlO, hlO', hlc⟩ := exists_weight O.isOpen O'.isOpen hcover hε fun p hp =>
    (hc p hp).1
  have hu : ∀ x ∈ tsupport (fun x => 1 - l x), IsUnit (coframeEnd (T x)) := fun x hx =>
    (inverse_matrixEnd (h0 x (hlO hx))).1
  have hu' : ∀ x ∈ tsupport l, IsUnit (coframeEnd (T' x)) := fun x hx =>
    (inverse_matrixEnd (h0' x (hlO' hx))).1
  have hcov' := (blendData hT hT' hl hu hu').contMDiffCovariantDerivative_connection
  have hB : IsSmoothBilinear (turnField (blendData hT hT' hl hu hu') mulIBoth) :=
    isSmoothBilinear_turnField
  obtain ⟨hp', ε₁, hε₁, hB0⟩ := (isParallelP1_ofFraming_iff hτ hsmooth).1
    (isParallelP1_blend hT hT' hl hu hu' (half_pos hε) fun p hp =>
      ⟨(hlc p hp).self_of_nhds, (hc p (hp.trans (half_lt_self hε))).2⟩)
  obtain ⟨ε₂, hε₂, hnear⟩ := connectionForm_eq_of_isParallelNearBoundary W hsmooth hp' hp
  rw [chainIntegral_pontryaginForm_eq_of_boundary_subset hcov' hcov (isOpen_collarNhd W ε₂)
      (boundary_subset_collarNhd W hε₂) hnear hz,
    ← chainIntegral_complexPontryaginForm_of_zero hcov' hB (isOpen_collarNhd W ε₁)
      (boundary_subset_collarNhd W hε₁) (by
        rintro _ ⟨p, hp, rfl⟩
        exact hB0 p hp) hz]
  exact chainIntegral_complexPontryaginForm_eq hcov' hB hT hT' hl rfl hlO hlO' h0 h0' hd h2 h3
    (complexForm_blend hT hT' hl hu hu') (S := boundingCorners.boundary W.carrier)
    (fun x hx => by
      obtain ⟨p, rfl⟩ := exists_collar_zero hx
      exact hlc _ (by simpa [halfLineMk] using hε)) hz hzO hf hfO he

/-- **The Pontryagin form represents the relative first Pontryagin class.**  The first Pontryagin
class of the bundle over `W/M` is minus the second Chern class of its complexification. -/
theorem representsClass_pontryaginForm (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hp : IsParallelNearBoundary W τ cov) (X : CollapsedTangentBundle W τ)
    {e : relativeCohomology ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4}
    (he : IsChernClass (Complexified (EuclideanSpace ℝ (Fin 4))) (fun y => Complexified (X.E y)) 2
      (-relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4 e)) :
    RepresentsClass boundingCorners (pontryaginForm cov)
      (relativeCohomology.map ℤ ℤ 4 (collapse W) (fun _ hx => collapseIncl_of_mem hx) e) := by
  refine ⟨isSmoothForm_pontryaginForm hcov, fun z hz => ?_⟩
  have hβ : IsSmoothP1 (P1Lift.ofFraming hτ) := isSmoothP1_twist hsmooth (g := fun _ => 1)
    contMDiff_const fun x v => funext fun i =>
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w i : ℂ)) ((τ x).symm_apply_apply v)
  obtain ⟨ν, hν0, hν, hνβ⟩ := exists_boundingDensity W hβ
  obtain ⟨T, T', O, O', hO, hO', hcover, hT, hT', hTT, hd, hd', ε, hε, hc⟩ :=
    exists_bounding_coframe_pair W hβ (ν := fun x => (ν x : ℂ)) (fun x => by
      refine (Complex.ofRealCLM.contDiff.comp_contMDiffAt (hν x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      simp) (fun x => Complex.ofReal_ne_zero.2 (hν0 x)) hνβ
  have h0 : ∀ x ∈ O, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0 := fun x hx => by
    rw [hd x hx]
    exact Complex.ofReal_ne_zero.2 (hν0 x)
  have h0' : ∀ x ∈ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0 := fun x hx => by
    rw [hd' x hx]
    exact Complex.ofReal_ne_zero.2 (hν0 x)
  have hε' : ∀ p : M, (halfLineMk 0, p).1.1 0 < ε := fun p => by simpa [halfLineMk] using hε
  have hM : boundingCorners.boundary W.carrier ⊆ O := fun x hx => by
    obtain ⟨p, rfl⟩ := exists_collar_zero hx
    exact (hc _ (hε' p)).1
  have h2 : ∀ x v, T' x v 2 = T x v 2 := fun x v => (hTT x v).1.symm
  have h3 : ∀ x v, T' x v 3 = T x v 3 := fun x v => (hTT x v).2.symm
  obtain ⟨e₁, he₁, h⟩ := exists_relative_chernClass_coframes X (e₀ := -e) (by rwa [map_neg])
    hT hT' h2 h3 h0 h0' hcover hM (c := fun i => Pi.single i 1) fun p i =>
      ((hc _ (hε' p)).2 _).trans (collarValue_boundaryFrame hτ p i)
  let V' : TopologicalSpace.Opens W.carrier := ⟨O', hO'⟩
  let f : C(V', Fin 2 → ℂ) := ⟨fun x => secondRow T T' x, continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun y : V' => (y : W.carrier))
      (contMDiff_secondRow hT hT' h0' x x.2).continuousAt continuous_subtype_val.continuousAt⟩
  have hfO : MapsTo f (opensIncl V' ⁻¹' O) {0}ᶜ := fun x hx =>
    secondRow_ne_zero (h0 x hx) (h0' x x.2) (h2 x) (h3 x)
  have hzO := singularChainsIn_mono hM 3 hz
  rw [chainIntegral_pontryaginForm_eq_neg_evalChain hτ hsmooth hcov hp hT hT' (O := ⟨O, hO⟩)
    (O' := V') hcover h0 h0' (fun x hx => (hd' x hx.2).trans (hd x hx.1).symm) h2 h3 hε hc hz hzO
    (fun x => rfl) hfO (h (mapsTo_preimage (opensIncl V') O) f (fun x => rfl) hfO)]
  have h4 : relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 z) hz
      (relativeCohomology.map ℤ ℤ 4 (ContinuousMap.id W.carrier) hM e₁) =
        relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 z) hzO e₁ := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ e₁
    rfl
  rw [← h4, he₁, map_neg, map_neg, Int.cast_neg, neg_neg]

end ComparisonTheorems.FramingNumber

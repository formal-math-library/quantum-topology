/-
The relative first Pontryagin number of a smooth p₁-structure as an integral.
-/
import Canon.Lemmas.Bordism.P1.RelativeCoframes
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginPeriods

/-!
# The relative first Pontryagin number as an integral

Let `W` be a compact oriented four-manifold bounded by `M`, and `β` a smooth p₁-structure on `M`.
There is a connection `∇ + i B` on the complexified tangent bundle of `W` for which the
trivialisation by the outward normal and `β` is parallel near the boundary, and for which the
integral of the form `-tr (F ∧ F) / 8π²` is the first Pontryagin number of `W` relative to `β`.

## Main result

* `BordismB.exists_isParallelP1_relativeIntegral_eq`.
-/

open AlgebraicTopology Filter KTheory Manifold Module Set TopologicalSpace
open ComparisonTheorems.FramingNumber
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The relative first Pontryagin number as an integral.** -/
theorem exists_isParallelP1_relativeIntegral_eq (W : Bounding (𝓡 3) M o) {β : P1Lift o 0}
    (hβ : IsSmoothP1 β) [MeasurableSpace BoundingModel] [BorelSpace BoundingModel] :
    ∃ (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
        (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x))
      (B : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x →ₗ[ℝ]
        TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x →ₗ[ℝ] TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ IsSmoothBilinear B ∧
      IsParallelP1 W β cov B ∧ ∀ n : ℤ, IsRelativeP1Number W β n →
        integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation (complexPontryaginForm cov B) = n := by
  have := W.compactSpace_boundary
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
  have h2 : ∀ x v, T' x v 2 = T x v 2 := fun x v => (hTT x v).1.symm
  have h3 : ∀ x v, T' x v 3 = T x v 3 := fun x v => (hTT x v).2.symm
  have hε' : ∀ p : M, (halfLineMk 0, p).1.1 0 < ε := fun p => by simpa [halfLineMk] using hε
  have hM : boundingCorners.boundary W.carrier ⊆ O := fun x hx => by
    obtain ⟨p, rfl⟩ := exists_collar_zero hx
    exact (hc _ (hε' p)).1
  let V : Opens W.carrier := ⟨O, hO⟩
  let V' : Opens W.carrier := ⟨O', hO'⟩
  have hdd : ∀ x ∈ V ⊓ V', (Matrix.of fun i j => T' x (boundingBasis j) i).det =
      (Matrix.of fun i j => T x (boundingBasis j) i).det := fun x hx =>
    (hd' x hx.2).trans (hd x hx.1).symm
  obtain ⟨l, hl, hlO, hlO', hlc⟩ := exists_weight hO hO' hcover hε fun p hp => (hc p hp).1
  have hu : ∀ x ∈ tsupport (fun x => 1 - l x), IsUnit (coframeEnd (T x)) := fun x hx =>
    (inverse_matrixEnd (h0 x (hlO hx))).1
  have hu' : ∀ x ∈ tsupport l, IsUnit (coframeEnd (T' x)) := fun x hx =>
    (inverse_matrixEnd (h0' x (hlO' hx))).1
  have hcov := (blendData hT hT' hl hu hu').contMDiffCovariantDerivative_connection
  have hB : IsSmoothBilinear (turnField (blendData hT hT' hl hu hu') mulIBoth) :=
    isSmoothBilinear_turnField
  have hform := complexForm_blend hT hT' hl hu hu'
  have hl0 : ∀ x ∈ boundingCorners.boundary W.carrier, ∀ᶠ y in 𝓝 x, l y = 0 := fun x hx => by
    obtain ⟨p, rfl⟩ := exists_collar_zero hx
    exact hlc _ (by simpa [halfLineMk] using hε)
  refine ⟨_, _, hcov, hB, isParallelP1_blend hT hT' hl hu hu' (half_pos hε) fun p hp =>
    ⟨(hlc p hp).self_of_nhds, (hc p (hp.trans (half_lt_self hε))).2⟩, ?_⟩
  rintro n ⟨c, z, hz, ⟨X, e, he, rfl⟩, rfl⟩
  obtain ⟨e₁, he₁, h⟩ := X.exists_relative_chernClass (e₀ := -e) (by rwa [map_neg]) hT hT' h2 h3 h0
    h0' hcover hM fun p w => (hc _ (hε' p)).2 w
  let f : C(V', Fin 2 → ℂ) := ⟨fun x => secondRow T T' x, continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun y : V' => (y : W.carrier))
      (contMDiff_secondRow hT hT' h0' x x.2).continuousAt continuous_subtype_val.continuousAt⟩
  have hfO : MapsTo f (opensIncl V' ⁻¹' O) {0}ᶜ := fun x hx =>
    secondRow_ne_zero (h0 x hx) (h0' x x.2) (h2 x) (h3 x)
  obtain ⟨-, -, hsmooth, -, -⟩ := exists_complexPontryaginForm_eq_extDeriv hcov hB hT hT' hl
    (O := V) (O' := V') rfl hlO hlO' h0 h0' hdd hform
  refine integral_eq_evalChain W hsmooth (fun x hx => ?_) (fun z' hz' => ?_) hz
  · filter_upwards [hO.mem_nhds (hM hx), (hl0 x hx).eventually_nhds] with y hy hly
    refine complexPontryaginForm_one_frame hcov hB (hT y) (inverse_matrixEnd (h0 y hy)).1 ?_
    have h1 := continuousAt_extChartAt_symm (I := boundingCorners) y
    rw [ContinuousAt, (extChartAt boundingCorners y).left_inv (mem_extChartAt_source y)] at h1
    filter_upwards [hform y, nhdsWithin_le_nhds (h1.eventually hly)] with q hq hq0 w
    rw [hq w, hq0]
    simp
  · have hzO := singularChainsIn_mono hM 3 hz'
    rw [chainIntegral_complexPontryaginForm_eq hcov hB hT hT' hl (O := V) (O' := V') rfl hlO hlO' h0
      h0' hdd h2 h3 hform hl0 hz' hzO (f := f) (fun x => rfl) hfO
      (h (mapsTo_preimage (opensIncl V') O) f (fun x => rfl) hfO)]
    have h4 : relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 z') hz'
        (relativeCohomology.map ℤ ℤ 4 (ContinuousMap.id W.carrier) hM e₁) =
          relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 z') hzO e₁ := by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ e₁
      rfl
    rw [← h4, he₁, map_neg, map_neg, Int.cast_neg, neg_neg]

end BordismB

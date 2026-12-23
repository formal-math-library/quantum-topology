/-
Pontryagin numbers of connections between two complex frames.
-/
import Canon.Lemmas.Bordism.P1.FrameTransition
import Canon.Lemmas.Bordism.P1.OverlapIntegral

/-!
# Integrality of relative Pontryagin numbers

Two open sets cover a compact four-manifold with boundary, and on each of them there is a complex
coframe, with the same determinant.  The connection which a function interpolates between the two
coframes has an integral first Pontryagin number, if it is the one of the first coframe near the
boundary.

## Main results

* `BordismB.exists_int_integral_complexPontryaginForm`.
-/

open Set Filter Module Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {o : Manifold.Orientation (𝓡 3) P} {W : Bounding (𝓡 3) P o}
  [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}
  {B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
    TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}

/-- **Integrality.**  Let `T` and `T'` be coframes of the bounding manifold `W`, invertible on the
open sets `O` and `O'` and of equal determinants on `O ∩ O'`, and let `l` be a function with support
in `O'`, equal to one off a closed subset of `O` and to zero near the boundary.  The connection
`(1 - l) T⁻¹ dT + l T'⁻¹ dT'` has an integral first Pontryagin number. -/
theorem exists_int_integral_complexPontryaginForm
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {T T' : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ)}
    (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x)
    {l : W.carrier → ℝ} (hl : ContMDiff boundingCorners 𝓘(ℝ, ℝ) ∞ l)
    {O O' : Set W.carrier} (hO : IsOpen O) (hO' : IsOpen O')
    (hlO : tsupport (fun x => 1 - l x) ⊆ O) (hlO' : tsupport l ⊆ O')
    (hb : ∀ x ∈ boundingCorners.boundary W.carrier, ∀ᶠ y in 𝓝 x, l y = 0)
    (h0 : ∀ x ∈ O, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (h0' : ∀ x ∈ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0)
    (hd : ∀ x ∈ O ∩ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det =
      (Matrix.of fun i j => T x (boundingBasis j) i).det)
    (hform : ∀ x, ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners x x), ∀ w,
      complexForm cov B x y w =
        (1 - l ((extChartAt boundingCorners x).symm y)) •
            frameForm (chartCoframe T x) (range boundingCorners) y w +
          l ((extChartAt boundingCorners x).symm y) •
            frameForm (chartCoframe T' x) (range boundingCorners) y w) :
    ∃ k : ℤ, integral boundingCorners W.orientation (complexPontryaginForm cov B) = k := by
  set η := complexPontryaginForm cov B
  have hl0 : ∀ x ∉ O', ∀ᶠ y in 𝓝 x, l y = 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hlO' h)
  have hl1 : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, l y = 1 := fun x hx =>
    (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hlO h)).mono fun _ hy =>
      (sub_eq_zero.1 hy).symm
  have hcover : ∀ x, x ∈ O ∨ x ∈ O' := fun x => by
    by_contra! h
    have h0 := (hl0 x h.2).self_of_nhds
    rw [(hl1 x h.1).self_of_nhds] at h0
    exact one_ne_zero h0
  have hbO : boundingCorners.boundary W.carrier ⊆ O := fun x hx => by
    by_contra h
    have h0 := (hb x hx).self_of_nhds
    rw [(hl1 x h).self_of_nhds] at h0
    exact one_ne_zero h0
  have hu : ∀ x ∈ O, IsUnit (coframeEnd (T x)) := fun x hx => (inverse_matrixEnd (h0 x hx)).1
  have hu' : ∀ x ∈ O', IsUnit (coframeEnd (T' x)) := fun x hx => (inverse_matrixEnd (h0' x hx)).1
  -- the Pontryagin form vanishes where the connection is the one of a single frame
  have hc : ∀ (x : W.carrier) (r : ℝ), (∀ᶠ y in 𝓝 x, l y = r) →
      ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners x x),
        l ((extChartAt boundingCorners x).symm y) = r := fun x r h => by
    have h1 := continuousAt_extChartAt_symm (I := boundingCorners) x
    rw [ContinuousAt, (extChartAt boundingCorners x).left_inv (mem_extChartAt_source x)] at h1
    exact nhdsWithin_le_nhds (h1.eventually h)
  have hV : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (a b : V),
      (1 - (0 : ℝ)) • a + (0 : ℝ) • b = a ∧ (1 - (1 : ℝ)) • a + (1 : ℝ) • b = b := fun a b => by
    simp
  have hT0 : ∀ x ∈ O, (∀ᶠ y in 𝓝 x, l y = 0) → η x = 0 := fun x hx hlx => by
    refine complexPontryaginForm_one_frame hcov hB (hT x) (hu x hx) ?_
    filter_upwards [hform x, hc x 0 hlx] with y hy h0 w
    rw [hy w, h0]
    exact (hV _ _).1
  have hT1 : ∀ x ∈ O', (∀ᶠ y in 𝓝 x, l y = 1) → η x = 0 := fun x hx hlx => by
    refine complexPontryaginForm_one_frame hcov hB (hT' x) (hu' x hx) ?_
    filter_upwards [hform x, hc x 1 hlx] with y hy h0 w
    rw [hy w, h0]
    exact (hV _ _).2
  let U : Opens W.carrier := ⟨O ∩ O', hO.inter hO'⟩
  have hη0 : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, η y = 0 := fun x hx => by
    by_cases hxO : x ∈ O
    · have hxO' : x ∉ O' := fun h => hx ⟨hxO, h⟩
      filter_upwards [hO.mem_nhds hxO, (hl0 x hxO').eventually_nhds] with y hy hly
      exact hT0 y hy hly
    · filter_upwards [hO'.mem_nhds ((hcover x).resolve_left hxO), (hl1 x hxO).eventually_nhds]
        with y hy hly
      exact hT1 y hy hly
  obtain ⟨g, hg⟩ := exists_frameTransition (T := T) (T' := T') (U := U) (fun x _ => hT x)
    (fun x _ => hT' x) (fun x hx => h0 x hx.1) hd
  have h : ∀ x : U, pullback boundingCorners boundingCorners (Subtype.val : U → W.carrier) η x =
      extDeriv boundingCorners
        (fun y : U => transitionFunction (l y) • Gauge.realCubicForm Complex.reCLM g y) x :=
    fun x => pullback_eq_extDeriv_realCubicForm hg hl fun v =>
      complexPontryaginForm_two_frames hcov hB (hT x) (hu x x.2.1) (hT' x) (hu' x x.2.2)
        ((hl x.1).mdifferentiableAt (by simp)) (hform x) v
  have hΦ : ContDiff ℝ ∞ transitionFunction := by
    unfold transitionFunction
    fun_prop
  have hη : IsSmoothForm boundingCorners η := by
    refine isSmoothForm_iff_forall_restrict.2 fun x => ?_
    by_cases hx : x ∈ U
    · refine ⟨U, hx, ?_⟩
      rw [funext h]
      exact ((Gauge.isSmoothForm_realCubicForm _ g).real_fun_smul
        ⟨fun y : U => transitionFunction (l y),
          hΦ.contMDiff.comp (hl.comp contMDiff_subtype_val)⟩).extDeriv
    · obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hη0 x hx)
      refine ⟨⟨V, hVo⟩, hxV, ?_⟩
      have h0 : pullback boundingCorners boundingCorners
          (Subtype.val : (⟨V, hVo⟩ : Opens W.carrier) → W.carrier) η = 0 :=
        funext fun y => (pullback_subtypeVal_apply _ η y).trans (hV y y.2)
      rw [h0]
      exact isSmoothForm_zero
  obtain ⟨k, hk⟩ := W.exists_int_integral_eq (O := ⟨O, hO⟩) (O' := ⟨O', hO'⟩) (U := U)
    (eq_univ_of_forall hcover) rfl g hbO hl hl0 hl1 hb hΦ hη h fun x hx => (hη0 x hx).self_of_nhds
  refine ⟨k, hk.trans ?_⟩
  have hpi := Real.pi_ne_zero
  rw [transitionFunction, transitionFunction]
  field_simp
  ring

end BordismB
end

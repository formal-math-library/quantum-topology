/-
Fields of tangent vectors of a holomorphic curve solve its linearised equation up to such fields.
-/
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Fields tangent to a holomorphic curve

A holomorphic curve in another parametrisation is holomorphic.  So the linearised equation along a
field that is tangent to the curve is tangent to it, and operators on normal fields do not depend on
the choice of the normal planes.

## Main definition

* `BareCurves.fieldEquation`: the change of the complex structure of a surface along a vector field.
  It is for lemmas only.

## Main results

* `BareCurves.linearisedEquation_mem_range`: tangent fields of immersed curves.
* `BareCurves.linearisedEquation_curveDeriv`: vector fields of the surface.
-/

open Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

section Calculus

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function with values in the images of injective maps that depend differentiably on the point
is the image of a differentiable function. -/
private theorem exists_eq_apply {H : Set V} {z : V} {G : V → V →L[ℝ] E} {s : V → E}
    (hG : DifferentiableWithinAt ℝ G H z) (hs : DifferentiableWithinAt ℝ s H z)
    (hi : Function.Injective (G z)) (h : ∀ᶠ y in 𝓝[H] z, s y ∈ range (G y)) :
    ∃ ξ : V → V, DifferentiableWithinAt ℝ ξ H z ∧ ∀ᶠ y in 𝓝[H] z, s y = G y (ξ y) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨Λ, hΛ⟩ := (G z).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let A : E →L[ℝ] V := Λ.toContinuousLinearMap
  have hA : A.comp (G z) = ContinuousLinearEquiv.refl ℝ V :=
    ContinuousLinearMap.ext fun y => DFunLike.congr_fun hΛ y
  have hP : DifferentiableWithinAt ℝ (fun y => A.comp (G y)) H z :=
    (ContinuousLinearMap.compL ℝ V E V A).differentiableAt.comp_differentiableWithinAt z hG
  have hI : DifferentiableAt ℝ ContinuousLinearMap.inverse (A.comp (G z)) := by
    rw [hA]
    exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (.refl ℝ V)).differentiableAt (by simp)
  refine ⟨fun y => (A.comp (G y)).inverse (A (s y)), (hI.comp_differentiableWithinAt z hP).clm_apply
    (A.differentiableAt.comp_differentiableWithinAt z hs), ?_⟩
  have hu : ∀ᶠ y in 𝓝[H] z, (A.comp (G y)).IsInvertible :=
    hP.continuousWithinAt.eventually (show ∀ᶠ P in 𝓝 (A.comp (G z)), P.IsInvertible from
      hA ▸ ContinuousLinearEquiv.nhds (.refl ℝ V))
  filter_upwards [h, hu] with y ⟨a, ha⟩ h2
  rw [← ha]
  exact congrArg (G y) (h2.inverse_apply_self a).symm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
/-- The linearised equation along a tangent field, in coordinates. -/
private theorem add_eq_apply {H : Set V} {z : V} (hH : UniqueDiffOn ℝ H)
    (hz : z ∈ H) (hz' : z ∈ closure (interior H)) {f s : V → E} (hf : ContDiffWithinAt ℝ ∞ f H z)
    {N : E → E →L[ℝ] E} (hN : DifferentiableAt ℝ N (f z)) {j : V →L[ℝ] V} (hj : ∀ v, j (j v) = -v)
    (h1 : ∀ᶠ y in 𝓝[H] z, ∀ a, N (f y) (fderivWithin ℝ f H y a) = fderivWithin ℝ f H y (j a))
    {ξ : V → V} (hξ : DifferentiableWithinAt ℝ ξ H z)
    (h3 : ∀ᶠ y in 𝓝[H] z, s y = fderivWithin ℝ f H y (ξ y)) (v : V) :
    fderivWithin ℝ s H z v + N (f z) (fderivWithin ℝ s H z (j v)) +
      fderiv ℝ N (f z) (s z) (fderivWithin ℝ f H z (j v)) =
        fderivWithin ℝ f H z (fderivWithin ℝ ξ H z v + j (fderivWithin ℝ ξ H z (j v))) := by
  have hG := (hf.fderivWithin_right (m := 1) hH (by norm_cast) hz).differentiableWithinAt
    (by norm_num)
  have h4 := hG.hasFDerivWithinAt
  have h5 := (h4.clm_apply hξ.hasFDerivWithinAt).congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin hz)
  have h6 (a : V) := ((hN.hasFDerivAt.comp_hasFDerivWithinAt z
    (hf.differentiableWithinAt (by simp)).hasFDerivWithinAt).clm_apply
      (h4.clm_apply (hasFDerivWithinAt_const a z H)))
  have h7 (a : V) := (hH z hz).eq (h6 a) ((h4.clm_apply
    (hasFDerivWithinAt_const (j a) z H)).congr_of_eventuallyEq (h1.mono fun y hy => hy a)
      (h1.self_of_nhdsWithin hz a))
  have h0 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have h8 := hf.isSymmSndFDerivWithinAt (by simpa [minSmoothness_of_isRCLikeNormedField] using h0)
    hH hz' hz
  have h9 := congrArg (fun L : V →L[ℝ] E => L (ξ z)) (h7 (j v))
  have h10 := h1.self_of_nhdsWithin hz
  have h11 := h3.self_of_nhdsWithin hz
  rw [h5.fderivWithin (hH z hz)]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_zero, zero_add, add_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hj, map_neg, ← h11] at h9
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    h10, h8.eq v, h8.eq (j v)]
  linear_combination (norm := module) h9

end Calculus

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X} {w : S → E}

/-- The differential of a curve in charts. -/
private theorem eventually_fderivWithin_eq (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (p : S) :
    let φ := extChartAt (𝓡∂ 2) p
    ∀ᶠ z in 𝓝[range (𝓡∂ 2)] (φ p), φ.symm z ∈ φ.source ∧
      u (φ.symm z) ∈ (extChartAt 𝓘(ℝ, E) (u p)).source ∧
      ∀ a, fderivWithin ℝ (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, E) p u) (range (𝓡∂ 2)) z a =
        tangentCoordChange 𝓘(ℝ, E) (u (φ.symm z)) (u p) (u (φ.symm z)) (curveDeriv u (φ.symm z)
          (tangentCoordChange (𝓡∂ 2) p (φ.symm z) (φ.symm z) a)) := by
  intro φ
  have h0 : ∀ᶠ z in 𝓝[range (𝓡∂ 2)] (φ p), u (φ.symm z) ∈ (extChartAt 𝓘(ℝ, E) (u p)).source := by
    have h : ContinuousWithinAt (u ∘ φ.symm) (range (𝓡∂ 2)) (φ p) :=
      ContinuousAt.comp_continuousWithinAt (by
        rw [extChartAt_to_inv]
        exact (hu p).continuousAt) (continuousAt_extChartAt_symm p).continuousWithinAt
    refine h.eventually ((isOpen_extChartAt_source _).mem_nhds ?_)
    rw [Function.comp_apply, extChartAt_to_inv]
    exact mem_extChartAt_source (u p)
  filter_upwards [extChartAt_target_mem_nhdsWithin p, h0] with z hz hz'
  exact ⟨φ.map_target hz, hz', fun a => congrArg (fun L : _ →L[ℝ] E => L a)
    (Manifold.fderivWithin_writtenInExtChartAt hz hz' ((hu _).mdifferentiableAt (by simp)))⟩

/-- The linearised equation along a tangent field, in charts. -/
private theorem linearisedEquation_eq (hJ : IsAlmostComplexStructure J) {p : S}
    (hu : ∀ᶠ p in 𝓝 p, ∀ v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hw : IsSmoothAlong u w) {ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hξ : DifferentiableWithinAt ℝ ξ (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p))
    (hwξ : ∀ᶠ z in 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) p p),
      let q := (extChartAt (𝓡∂ 2) p).symm z
      tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q) =
        fderivWithin ℝ (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, E) p u) (range (𝓡∂ 2)) z (ξ z))
    (v : EuclideanSpace ℝ (Fin 2)) :
    let D := fderivWithin ℝ ξ (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p)
    linearisedEquation J u w p v = curveDeriv u p (D v + turn (D (turn v))) := by
  intro D
  set φ := extChartAt (𝓡∂ 2) p
  set f := writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, E) p u
  let s (q : S) : E := tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q)
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  have hus (q : S) := (contMDiff_field_iff.1 hw q).1
  have h1 : curveDeriv (E := E) u p = fderivWithin ℝ f (range (𝓡∂ 2)) (φ p) :=
    ((hus p).mdifferentiableAt (by simp)).mfderiv
  have h2 := (contMDiff_field_iff.1 hw p).2
  have h3 : alongDeriv u w p = fderivWithin ℝ (s ∘ φ.symm) (range (𝓡∂ 2)) (φ p) :=
    (h2.mdifferentiableAt (by simp)).mfderiv
  have h4 : f (φ p) = extChartAt 𝓘(ℝ, E) (u p) (u p) :=
    congrArg (fun q => extChartAt 𝓘(ℝ, E) (u p) (u q)) (extChartAt_to_inv p)
  have h5 : (s ∘ φ.symm) (φ p) = w p := by
    simp only [s, φ, Function.comp_apply, extChartAt_to_inv, tangentCoordChange_self hx]
  have hz : φ p ∈ range (𝓡∂ 2) := extChartAt_target_subset_range p (mem_extChartAt_target p)
  have hN (x : X) : structureInChart J x (extChartAt 𝓘(ℝ, E) x x) = structureAt J x := by
    refine ContinuousLinearMap.ext fun a => ?_
    simp only [structureInChart, extChartAt_to_inv, ContinuousLinearMap.comp_apply,
      tangentCoordChange_self (mem_extChartAt_source x)]
  have h7 : ∀ᶠ z in 𝓝[range (𝓡∂ 2)] (φ p), ∀ a, structureInChart J (u p) (f z)
      (fderivWithin ℝ f (range (𝓡∂ 2)) z a) = fderivWithin ℝ f (range (𝓡∂ 2)) z (turn a) := by
    have h8 := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).mono_left
      (nhdsWithin_le_nhds (s := range (𝓡∂ 2)))
    rw [extChartAt_to_inv] at h8
    filter_upwards [eventually_fderivWithin_eq hus p, h8.eventually hu] with z ⟨hz, hz', hz''⟩ h8 a
    rw [hz'', hz'', tangentCoordChange_turn hz (mem_extChartAt_source _), h8, ← hN]
    exact structureInChart_tangentCoordChange (mem_extChartAt_source _) hz' _
  have h9 : DifferentiableAt ℝ (structureInChart J (u p)) (f (φ p)) :=
    h4 ▸ (contDiffAt_structureInChart hJ hx).differentiableAt (by simp)
  have h10 := add_eq_apply (𝓡∂ 2).uniqueDiffOn hz ((𝓡∂ 2).range_subset_closure_interior hz)
    (f := f) (contMDiffAt_iff.1 (hus p)).2 h9 turn_turn h7 hξ (s := s ∘ φ.symm) hwξ v
  rw [h5, h4, hN, ← h1] at h10
  rw [linearisedEquation, h3]
  exact h10

end Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}

/-- **Fields tangent to the curve.** The linearised equation of an immersed holomorphic curve along
a field that is tangent to it is tangent to it. -/
theorem linearisedEquation_mem_range [FiniteDimensional ℝ E] {w : S → E}
    (hJ : IsAlmostComplexStructure J)
    (hu : ∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hi : ∀ p, Function.Injective (curveDeriv (E := E) u p)) (hw : IsSmoothAlong u w)
    (ht : ∀ p, w p ∈ range (curveDeriv (E := E) u p)) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation J u w p v ∈ range (curveDeriv (E := E) u p) := by
  set φ := extChartAt (𝓡∂ 2) p
  set f := writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, E) p u
  let s (q : S) : E := tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q)
  have hus (q : S) := (contMDiff_field_iff.1 hw q).1
  have hz : φ p ∈ range (𝓡∂ 2) := extChartAt_target_subset_range p (mem_extChartAt_target p)
  have h1 : curveDeriv (E := E) u p = fderivWithin ℝ f (range (𝓡∂ 2)) (φ p) :=
    ((hus p).mdifferentiableAt (by simp)).mfderiv
  have h2 : ∀ᶠ z in 𝓝[range (𝓡∂ 2)] (φ p), (s ∘ φ.symm) z ∈
      range (fderivWithin ℝ f (range (𝓡∂ 2)) z) := by
    filter_upwards [eventually_fderivWithin_eq hus p] with z ⟨hz, hz', hz''⟩
    obtain ⟨a, ha⟩ := ht (φ.symm z)
    refine ⟨tangentCoordChange (𝓡∂ 2) (φ.symm z) p (φ.symm z) a, ?_⟩
    have h := mem_extChartAt_source (I := 𝓡∂ 2) (φ.symm z)
    rw [hz'', tangentCoordChange_comp ⟨⟨h, hz⟩, h⟩, tangentCoordChange_self h, ha]
    rfl
  obtain ⟨ξ, hξ, h3⟩ := exists_eq_apply (((contMDiffAt_iff.1 (hus p)).2.fderivWithin_right (m := 1)
    (𝓡∂ 2).uniqueDiffOn (by norm_cast) hz).differentiableWithinAt (by norm_num))
    ((contMDiffAt_iff.1 (contMDiff_field_iff.1 hw p).2).2.differentiableWithinAt (by simp))
    (h1 ▸ hi p) h2
  exact ⟨_, (linearisedEquation_eq hJ (.of_forall hu) hw hξ h3 v).symm⟩

/-- The form `∂̄ η` of the vector field `η` of a surface: the change of the complex structure along
the field. -/
def fieldEquation (η : S → EuclideanSpace ℝ (Fin 2)) (p : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun q => tangentCoordChange (𝓡∂ 2) q p q (η q)) p
  D + turn.comp (D.comp turn)

/-- The linearised equation of a map that is holomorphic near a point, along a field of its
surface. -/
theorem linearisedEquation_curveDeriv_of_eventually (hJ : IsAlmostComplexStructure J)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p : S}
    (hJu : ∀ᶠ p in 𝓝 p, ∀ v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    {η : S → EuclideanSpace ℝ (Fin 2)} (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) S)) (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation J u (fun q => curveDeriv u q (η q)) p v =
      curveDeriv u p (fieldEquation η p v) := by
  have hη' : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q => tangentCoordChange (𝓡∂ 2) q p q (η q)) p :=
    (Bundle.contMDiffAt_totalSpace.1 (hη p)).2
  have hw : IsSmoothAlong u fun q => curveDeriv (E := E) u q (η q) :=
    (hu.contMDiff_tangentMap (m := ∞) (by simp)).comp hη
  refine (linearisedEquation_eq hJ hJu hw
    (ξ := (fun q => tangentCoordChange (𝓡∂ 2) q p q (η q)) ∘ (extChartAt (𝓡∂ 2) p).symm)
    ((contMDiffAt_iff.1 hη').2.differentiableWithinAt (by simp)) ?_ v).trans ?_
  · filter_upwards [eventually_fderivWithin_eq hu p] with z ⟨hz, hz', hz''⟩
    have h := mem_extChartAt_source (I := 𝓡∂ 2) ((extChartAt (𝓡∂ 2) p).symm z)
    rw [hz'', Function.comp_apply, tangentCoordChange_comp ⟨⟨h, hz⟩, h⟩, tangentCoordChange_self h]
  · rw [fieldEquation, (hη'.mdifferentiableAt (by simp)).mfderiv]
    rfl

/-- The linearised equation of a holomorphic curve along a field of its surface. -/
theorem linearisedEquation_curveDeriv (hJ : IsAlmostComplexStructure J)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hJu : ∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    {η : S → EuclideanSpace ℝ (Fin 2)} (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) S)) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation J u (fun q => curveDeriv u q (η q)) p v =
      curveDeriv u p (fieldEquation η p v) :=
  linearisedEquation_curveDeriv_of_eventually hJ hu (.of_forall hJu) hη v

end BareCurves

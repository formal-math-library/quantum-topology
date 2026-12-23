/-
Numbers that measure how holomorphic curves move.
-/
import Canon.Lemmas.BareCurves.ChartVelocities
import Canon.Lemmas.BareCurves.Freezing.Maximum

/-!
# Peaks of functions on a curve

If a function on the manifold is largest on a curve at one point only, then its largest values on
the curves nearby measure how the curve moves there.  These numbers depend on the images of the
curves only, and are differentiable along charts.

## Main definitions

* `BareCurves.IsPeak`: functions that are largest at given points of a curve.
* `BareCurves.peakDeriv`: their derivatives along a field.
* `BareCurves.peakChange`: the changes of their largest values.
* `BareCurves.IsRigidFor`: rigid curves for structures that depend on the curve.

## Main results

* `BareCurves.IsChart.existsUnique_velocity`: solutions of the linearised equation are velocities.
* `BareCurves.IsChart.exists_hasStrictFDerivAt`: the largest values along a chart.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Peaks

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {ι : Type}

/-- **Peaks**: the function `f j` on `X` is largest on the curve `u` at the inner point `q j`, and
at no other point. -/
structure IsPeak (u : S → X) (f : ι → X → ℝ) (q : ι → S) : Prop where
  contMDiff : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f j)
  mem_interior : ∀ j, q j ∈ (𝓡∂ 2).interior S
  lt : ∀ j, ∀ p ≠ q j, f j (u p) < f j (u (q j))

/-- The derivatives of the functions `f` at the points `q`, along the field `ξ`. -/
def peakDeriv (u : S → X) (f : ι → X → ℝ) (q : ι → S) (ξ : S → E) (j : ι) : ℝ :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f j) (u (q j)) : E →L[ℝ] ℝ) (ξ (q j))

/-- How much larger the functions `f` become on `v` than on `u`. -/
def peakChange {L : Set X} (f : ι → X → ℝ) (u v : BareMap L) (j : ι) : ℝ :=
  maxValue (f j) v - maxValue (f j) u

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Where a function is largest on a curve, its derivative vanishes along the curve. -/
theorem mfderiv_curveDeriv_eq_zero {u : S → X} {f : X → ℝ} {q : S} (hq : q ∈ (𝓡∂ 2).interior S)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (u q)) (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u q)
    (h : ∀ p, f (u p) ≤ f (u q)) (b : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (u q) : E →L[ℝ] ℝ) (curveDeriv (E := E) u q b) = 0 := by
  have h1 := (hf.hasMFDerivAt.comp q hu.hasMFDerivAt).2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hq)
  have h2 : IsLocalMax (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) q (f ∘ u)) (extChartAt (𝓡∂ 2) q q) :=
    .of_forall fun z => by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
      exact h _
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L b) (h2.hasFDerivAt_eq_zero h1)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Peaks do not move along fields that are tangent to the curve. -/
theorem IsPeak.peakDeriv_eq_zero {u : S → X} {f : ι → X → ℝ} {q : ι → S}
    (h : IsPeak (E := E) u f q) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {ξ : S → E}
    (hξ : ∀ p, ξ p ∈ range (curveDeriv (E := E) u p)) : peakDeriv u f q ξ = 0 :=
  funext fun j => by
    obtain ⟨b, hb⟩ := hξ (q j)
    rw [peakDeriv, ← hb]
    refine mfderiv_curveDeriv_eq_zero (h.mem_interior j) ((h.contMDiff j).mdifferentiable
      (by simp) _) (hu.mdifferentiable (by simp) _) (fun p => ?_) b
    obtain rfl | hp := eq_or_ne p (q j)
    exacts [le_rfl, (h.lt j p hp).le]

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Isomorphic maps have the same largest values. -/
theorem peakChange_eq_of_isIsomorphic {L : Set X} {f : ι → X → ℝ} {u v v' : BareMap L}
    (h : v.IsIsomorphic v') : peakChange f u v = peakChange f u v' := by
  obtain ⟨e, -, he⟩ := h
  refine funext fun j => congrArg (· - _) ?_
  rw [maxValue, ← he]
  exact e.surjective.iSup_comp fun p => f j (v'.toFun p)

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The largest values depend continuously on the curve. -/
theorem tendsto_peakChange {L : Set X} {f : ι → X → ℝ} (hf : ∀ j, Continuous (f j))
    (u v : BareMap L) (P : Finset v.carrier) :
    Tendsto (fun q => peakChange f u q.1) (v.exactApproach P) (𝓝 (peakChange f u v)) :=
  tendsto_pi_nhds.2 fun j => (tendsto_maxValue (hf j) v P).sub_const _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Rigid curves** for structures `J'` whose parameter depends on the curve, near `e`, with the
derivative `B`: the solutions of the linearised equation are tangent to the curve. -/
def IsRigidFor (i : M → X) (J' : P → EndoField E X) (e : P) (u : S → X) (B : (S → E) → P) : Prop :=
  ∀ ξ ∈ bundleSections i u fun _ => .id ℝ E,
    (∀ p b, sheetEquation (fun e _ => J' e) e u (B ξ) ξ p b ∈ range (curveDeriv (E := E) u p)) →
      ∀ p, ξ p ∈ range (curveDeriv (E := E) u p)

end Peaks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

section Comp

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {J : EndoField E X} {u : T → X} {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}

/-- Immersed holomorphic curves in another parametrisation. -/
theorem IsBorderedCurve.comp (hu : IsBorderedCurve J i u) (he : IsBiholomorphism e) :
    IsBorderedCurve J i (u ∘ e) where
  __ := hu
  contMDiff := hu.contMDiff.comp e.contMDiff
  isHolomorphic p a := by
    rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      surfaceDeriv_turn he, hu.isHolomorphic]
    rfl
  injective p := by
    rw [curveDeriv_comp]
    exact (hu.injective _).comp (LeftInverse.injective (g := surfaceDeriv e.symm (e p))
      (DFunLike.congr_fun (surfaceDeriv_symm_comp e p)))
  mapsTo p hp := hu.mapsTo ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)

end Comp

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {u : BareMap (range i)} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

/-- **Solutions of the linearised equation** are velocities of the chart, up to tangent fields. -/
theorem IsChart.existsUnique_velocity [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M]
    {J' : P → EndoField E X} (h : IsChart i u (fun e _ => J' e) r y v θ)
    (hu : IsBorderedCurve (J' 0) i u.toFun) (c : P) {ξ : u.carrier → E}
    (hξ : ξ ∈ bundleSections i u.toFun fun _ => .id ℝ E)
    (h' : ∀ p b, sheetEquation (fun e _ => J' e) 0 u.toFun c ξ p b ∈
      range (curveDeriv (E := E) u.toFun p)) :
    ∃! a, fderiv ℝ y 0 a = c ∧ ∀ p,
      ξ p - familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∈
        range (curveDeriv (E := E) u.toFun p) := by
  obtain ⟨hy, he, heu⟩ := h.apply_zero
  obtain ⟨ξ, rfl⟩ : ∃ ξ' : (v 0).carrier → E, ξ = ξ' ∘ θ 0 :=
    ⟨ξ ∘ (θ 0).symm, funext fun p => by simp⟩
  have hv := hu.comp he.symm
  rw [← heu, show ((v 0).toFun ∘ θ 0) ∘ (θ 0).symm = (v 0).toFun from funext fun q => by simp]
    at hv
  rw [← heu, comp_mem_bundleSections_iff] at hξ
  refine (existsUnique_congr fun a => and_congr Iff.rfl ?_).1
    (h.existsUnique_field (mem_ball_self h.pos) (J := J' 0) (by simp [hy]) hv c hξ ?_)
  · let D (p : u.carrier) : V →L[ℝ] E :=
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) 0
    refine (θ 0).surjective.forall.trans (forall_congr' fun p => ?_)
    change ξ (θ 0 p) - D ((θ 0).symm (θ 0 p)) a ∈ range (curveDeriv (v 0).toFun (θ 0 p)) ↔ _
    rw [(θ 0).symm_apply_apply, ← heu, range_curveDeriv_comp]
    rfl
  · rw [(θ 0).surjective.forall]
    intro p b
    obtain ⟨b, rfl⟩ : ∃ b', surfaceDeriv (θ 0) p b' = b :=
      ((θ 0).mfderivToContinuousLinearEquiv (by simp) p).surjective b
    have h1 := h' p b
    rw [← heu, range_curveDeriv_comp, sheetEquation, show ξ ∘ θ 0 = fun p => ξ (θ 0 p) from rfl,
      linearisedEquation_comp he, curveDeriv_comp] at h1
    simp only [ContinuousLinearMap.comp_apply, surfaceDeriv_turn he] at h1
    rw [hy]
    exact h1

/-- **The largest values** of functions with peaks are differentiable along a chart. -/
theorem IsChart.exists_hasStrictFDerivAt {J' : P → u.carrier → EndoField E X}
    (h : IsChart i u J' r y v θ) {ι : Type} {f : ι → X → ℝ} {q : ι → u.carrier}
    (hq : IsPeak (E := E) u.toFun f q) :
    ∃ A : V →L[ℝ] ι → ℝ, HasStrictFDerivAt (fun z => peakChange f u (v z)) A 0 ∧
      ∀ a, A a = peakDeriv u.toFun f q (familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a) := by
  obtain ⟨-, -, heu⟩ := h.apply_zero
  have h0 : ball (0 : V) r ∈ 𝓝 0 := ball_mem_nhds 0 h.pos
  have hw (z : V) (hz : z ∈ ball 0 r) (p : u.carrier) :
      ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
        (fun x : V × u.carrier => (v x.1).toFun (θ x.1 x.2)) (z, p) :=
    h.contMDiffOn.contMDiffAt (prod_mem_nhds (isOpen_ball.mem_nhds hz) univ_mem)
  let g (j : ι) (z : V) (p : u.carrier) : ℝ := f j ((v z).toFun (θ z p))
  have hg (j) (z : V) (hz : z ∈ ball 0 r) (p : u.carrier) :
      ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ (fun x : V × u.carrier => g j x.1 x.2) (z, p) :=
    (hq.contMDiff j).contMDiffAt.comp (z, p) (hw z hz p)
  let A (j : ι) : V →L[ℝ] ℝ := fderiv ℝ (fun z => g j z (q j)) 0
  have hA (j) : HasStrictFDerivAt (fun z => ⨆ p, g j z p) (A j) 0 := by
    refine hasStrictFDerivAt_iSup (g' := fun z p => fderiv ℝ (fun z => g j z p) z) h0
      (fun x hx => (hg j x.1 hx.1 x.2).continuousAt.continuousWithinAt) ?_ ?_ fun p hp => ?_
    · filter_upwards [prod_mem_nhds h0 univ_mem] with x hx
      exact (((hg j x.1 hx.1 x.2).comp x.1 (f := fun z => (z, x.2)) (contMDiffAt_id.prodMk
        contMDiffAt_const)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    · have h1 : ContMDiffAt ((𝓘(ℝ, V).prod (𝓡∂ 2)).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞
          (uncurry fun (x : V × u.carrier) z => g j z x.2) ((0, q j), 0) :=
        (hg j 0 (mem_ball_self h.pos) (q j)).comp ((0, q j), 0)
          (f := fun x : (V × u.carrier) × V => (x.2, x.1.2))
            (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
      have h2 := ContMDiffAt.mfderiv (m := 0) (x₀ := ((0 : V), q j)) _ Prod.fst h1 contMDiffAt_fst
        (by simp)
      simp only [mfderiv_eq_fderiv] at h2
      exact h2.continuousAt.congr (.of_forall (congrFun (inTangentCoordinates_model_space
        (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, ℝ)) _ _ _ _)))
    · have h1 := hq.lt j p hp
      rw [← heu] at h1
      exact h1
  have h1 (z : V) (j : ι) : peakChange f u (v z) j = (⨆ p, g j z p) - maxValue (f j) u :=
    congrArg (· - _) ((θ z).toEquiv.iSup_comp (g := fun p => f j ((v z).toFun p))).symm
  refine ⟨.pi A, hasStrictFDerivAt_pi.2 fun j => ?_, fun a => funext fun j => ?_⟩
  · simp only [h1]
    exact (hA j).sub_const _
  · have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun z => g j z (q j)) 0 = _ :=
      mfderiv_comp (I' := 𝓘(ℝ, E)) (g := f j) (f := fun z => (v z).toFun (θ z (q j))) (0 : V)
        ((hq.contMDiff j).mdifferentiable (by simp) _) (((hw 0 (mem_ball_self h.pos) (q j)).comp 0
          (f := fun z => (z, q j)) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
            (by simp))
    rw [mfderiv_eq_fderiv] at h2
    rw [peakDeriv, ← congrFun heu (q j)]
    exact congrArg (fun L : V →L[ℝ] ℝ => L a) h2

end BareCurves

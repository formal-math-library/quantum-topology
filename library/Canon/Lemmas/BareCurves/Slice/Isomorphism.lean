/-
Surfaces near a surface of a slice are in the slice.
-/
import Canon.Lemmas.BareCurves.MapFamily.Evaluation
import Canon.Lemmas.BareCurves.MapFamily.Existence
import Canon.Lemmas.BareCurves.Slice.Basic
import Canon.Lemmas.BareCurves.Slice.HolomorphicMaps
import Canon.Lemmas.BareCurves.Slice.NearDiffeomorph

/-!
# Surfaces near a surface of a slice

The isomorphisms of surfaces with boundary are holomorphic maps to the double of the surface.  So a
surface near one of a family of complex structures is isomorphic to one of the family, by a map with
given values, if the linearised equation for such maps has exactly one solution that vanishes at the
given points.

## Main result

* `BareCurves.Double.exists_isomorphism`
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open StatementNotions.OpenModuli (toComplex)
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- A diffeomorphism that is the inverse of a holomorphic map to the double is an isomorphism. -/
private theorem mfderiv_eq_of_isMapSolution {R : Type} [TopologicalSpace R]
    [ChartedSpace (EuclideanHalfSpace 2) R]
    {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {i : R → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {w : R → Double S}
    (hw : IsMapSolution (seam S) (fun _ => upperStructure j) i w) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ R)
    (he : ∀ p, w (e p) = upper p) (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) e p (j p b) = i (e p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p b) := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) e p
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) w (e p)
  have h1 (v : EuclideanSpace ℝ (Fin 2)) : B (A v) = toComplex v := by
    have h2 := (hw.contMDiff.mdifferentiable (by simp) (e p)).hasMFDerivAt.comp p
      (e.mdifferentiable (by simp) p).hasMFDerivAt
    rw [show w ∘ e = upper from funext he] at h2
    exact congrArg (· v) (hasMFDerivAt_unique h2 (hasMFDerivAt_upper p))
  have h2 : Injective A := fun v v' h => toComplex.injective
    ((h1 v).symm.trans ((congrArg B h).trans (h1 v')))
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := A.toLinearMap) h2 (i (e p) (A b))
  have h3 : B (i (e p) (A b)) = structureAt (upperStructure j) (w (e p)) (B (A b)) :=
    hw.isHolomorphic (e p) (A b)
  rw [h1, he] at h3
  have h4 : toComplex v = toComplex (j p b) := by
    rw [← h1]
    refine (congrArg B hv).trans (h3.trans ((upperStructure_upper j p _).trans ?_))
    rw [toComplex.symm_apply_apply]
  rw [← toComplex.injective h4]
  exact hv

variable [CompactSpace S] [FiniteDimensional ℝ V]
  (hj : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
    fun x : V × TangentBundle (𝓡∂ 2) S =>
      (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S))
  (hj' : ∀ m p b, j m p (j m p b) = -b)
  (hb : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ m, j m p = turn)
  {Q : Set S} (hQ : Q.Finite) (hQ' : Q ⊆ (𝓡∂ 2).interior S)
include hj hj' hb hQ hQ'

/-- **Surfaces near one of the slice are in the slice.** -/
theorem exists_isomorphism {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanHalfSpace 2) R]
    [BorderedRiemannSurface R] {m₀ : V} (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ R) (hθ : Straightens (j m₀) θ)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {i : P → R → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hi : IsSurfaceFamily i)
    (hE : IsExactAt (fun _ => {e : ℂ | e.im = 0}) (fun q _ => upperStructure (j (m₀ + q.2)))
      (fun q : P × V => i q.1) (θ '' Q) 0 (fun p => upper (θ.symm p))) {O : Set V} (hO : O ∈ 𝓝 m₀)
    {D : Set (S × S)} (hD : D ∈ 𝓝ˢ (diagonal S)) :
    ∃ O' ∈ 𝓝 (0 : P), ∃ D' ∈ 𝓝ˢ (diagonal S), ∀ f ∈ O', ∀ t : S → R,
      (∀ q ∈ Q, (q, θ.symm (t q)) ∈ D') → ∃ m ∈ O, ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ R,
        (∀ p b, mfderiv (𝓡∂ 2) (𝓡∂ 2) e p (j m p b) =
          i f (e p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p b)) ∧
        (∀ q ∈ Q, e q = t q) ∧ ∀ p, (p, θ.symm (e p)) ∈ D := by
  have : CompactSpace R := θ.toHomeomorph.compactSpace
  have hL : IsFlatSet (seam S) fun _ => {e : ℂ | e.im = 0} := isFlatSet_seam
  have hJ : IsSheetFamily (fun (q : P × V) (_ : R) => upperStructure (j (m₀ + q.2))) 0
      fun p => upper (θ.symm p) := by
    refine ⟨fun _ => isSmoothFamily_upperStructure (j := fun q : P × V => j (m₀ + q.2)) ?_
      (fun q => hj' _) (hb.mono fun p hp q => hp _) 0, fun p => .of_forall fun q => rfl⟩
    exact hj.comp (((contDiff_const.add contDiff_snd).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hi' : IsSurfaceFamily fun q : P × V => i q.1 := by
    obtain ⟨h1, O, hO, h2, h3⟩ := hi
    refine ⟨h1, Prod.fst ⁻¹' O, continuous_fst.continuousAt.preimage_mem_nhds hO,
      fun q hq => h2 q.1 hq, ?_⟩
    exact h3.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun x hx => hx
  have hu : IsMapSolution (seam S) (fun _ => upperStructure (j (m₀ + (0 : P × V).2)))
      (i (0 : P × V).1) fun p => upper (θ.symm p) := by
    refine isMapSolution_upper θ.symm fun p b => ?_
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) θ (θ.symm p)
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) θ.symm p
    have h1 (v : EuclideanSpace ℝ (Fin 2)) : A (B v) = v := by
      have h2 := (θ.mdifferentiable (by simp) (θ.symm p)).hasMFDerivAt.comp p
        (θ.symm.mdifferentiable (by simp) p).hasMFDerivAt
      rw [show θ ∘ θ.symm = id from funext θ.apply_symm_apply] at h2
      exact congrArg (· v) (hasMFDerivAt_unique h2 (hasMFDerivAt_id p))
    have h2 : Injective A := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).2
      fun v => ⟨B v, h1 v⟩
    refine h2 ((h1 _).trans ?_)
    rw [Prod.snd_zero, add_zero, Prod.fst_zero, hi.apply_zero]
    exact (congrArg turn (h1 b)).symm.trans (hθ _ _).symm
  obtain ⟨d, r, y, w, h⟩ := exists_isSolutionFamily hL hJ hi' hu
    (fun p hp e => existsUnique_real (hb.self_of_nhdsSet (θ.symm p)
      (((θ.symm.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).1 hp) _) e)
    fun f hf hf' => let ⟨⟨c, ξ⟩, ⟨h1, _, h2⟩, _⟩ := hE f hf hf'
      ⟨c, ξ, h1, h2⟩
  let O₁ : Set (P × (Fin d → ℝ)) := {x | x ∈ ball 0 r ∧ m₀ + y x ∈ O ∧
    ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ R, (∀ p, w x (e p) = upper p) ∧ ∀ p, (p, θ.symm (e p)) ∈ D}
  have hO₁ : O₁ ∈ 𝓝 0 := by
    have h1 : ContinuousAt (fun x => m₀ + y x) 0 := continuousAt_const.add
      (h.contDiffOn.contDiffAt (ball_mem_nhds 0 h.pos)).continuousAt
    have h2 := h1.preimage_mem_nhds (show O ∈ 𝓝 (m₀ + y 0) by rwa [h.apply_zero.1, add_zero])
    have h3 := eventually_exists_diffeomorph h.pos h.contMDiffOn
      (fun x hx => (h.isMapSolution x hx).mapsTo) θ (fun p => (congrFun h.apply_zero.2 (θ p)).trans
        (congrArg upper (θ.symm_apply_apply p))) hD
    filter_upwards [ball_mem_nhds 0 h.pos, h2, h3] with x h4 h5 h6 using ⟨h4, h5, h6⟩
  have hQR : θ '' Q ⊆ (𝓡∂ 2).interior R := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((θ.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).1 (hQ' hq)
  obtain ⟨O', hO', D₁, hD₁, h1⟩ :=
    h.exists_apply_eq hL hJ hi.apply_zero (hQ.image θ) hQR hE hO₁
  refine ⟨O', hO', {x | (θ x.1, θ x.2) ∈ D₁}, ?_, fun f hf t ht => ?_⟩
  · have h2 : Continuous fun x : S × S => (θ x.1, θ x.2) :=
      (θ.continuous.comp continuous_fst).prodMk (θ.continuous.comp continuous_snd)
    exact h2.tendsto_nhdsSet (fun x (hx : x.1 = x.2) => congrArg θ hx) hD₁
  · obtain ⟨a, ⟨h2, h3, e, he, heD⟩, h4⟩ := h1 f hf (fun p => t (θ.symm p)) <| by
      rintro _ ⟨q, hq, rfl⟩
      have h2 : (θ q, θ (θ.symm (t q))) ∈ D₁ := ht q hq
      rw [θ.apply_symm_apply] at h2
      rwa [θ.symm_apply_apply]
    refine ⟨_, h3, e, mfderiv_eq_of_isMapSolution (h.isMapSolution _ h2) e he, fun q hq => ?_, heD⟩
    have h5 := h4 (θ q) ⟨q, hq, rfl⟩
    rw [θ.symm_apply_apply, ← e.apply_symm_apply (t q), he] at h5
    exact (congrArg e (isClosedEmbedding_upper.injective h5)).symm.trans (e.apply_symm_apply _)

end BareCurves.Double

/-
Variations of connections on a surface bundle and the variations of families of connections.
-/
import Canon.Lemmas.ChernSimons.VariationFamilies
import Canon.Lemmas.Gauge.FormInChart
import Canon.Lemmas.Gauge.TrivializationForm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Variations of connections

A variation of the connections on a surface bundle is a smooth one-form on the total space with
values in the Lie algebra that is equivariant and vanishes on vertical vectors, and every such
form is one as soon as there is a connection. The derivatives of a smooth family of connections
are variations, depend linearly on the direction and form a smooth family.

## Main results

* `ChernSimons.SurfaceBundle.variation_contMDiff`, `variation_equivariant`, `variation_vertical`.
* `ChernSimons.SurfaceBundle.mem_direction_of_contMDiff`: the converse.
* `ChernSimons.SurfaceBundle.exists_hasVariation`: the variations of a smooth family.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A variation is zero or the difference of two connections. -/
theorem variation_eq_sub (a : P.Variation) :
    a.1 = 0 ∨ ∃ A A' : P.Connection, a.1 = A'.1 - A.1 := by
  rcases Set.eq_empty_or_nonempty
      (P.bundle.connections I P.IQ P.isSmooth : Set (∀ p : P.bundle.E,
        TangentSpace P.IQ p →L[ℝ] GroupLieAlgebra I G)) with h | h
  · have ha := a.2
    simp only [(AffineSubspace.coe_eq_bot_iff _).1 h, AffineSubspace.direction_bot] at ha
    exact Or.inl ((Submodule.mem_bot ℝ).1 ha)
  · obtain ⟨Θ₁, h₁, Θ₂, h₂, hΘ⟩ := (AffineSubspace.mem_direction_iff_eq_vsub h a.1).1 a.2
    exact Or.inr ⟨⟨Θ₂, h₂⟩, ⟨Θ₁, h₁⟩, hΘ⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A variation is smooth. -/
theorem variation_contMDiff (a : P.Variation) :
    ContMDiff P.IQ.tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle P.IQ P.bundle.E => @id E (a.1 v.1 v.2) := by
  obtain h | ⟨A, A', h⟩ := variation_eq_sub a
  · simp only [h]
    exact contMDiff_const
  · simp only [h]
    exact A'.2.contMDiff.sub A.2.contMDiff

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A variation is equivariant. -/
theorem variation_equivariant (a : P.Variation) (g : G) (q : P.bundle.E)
    (u : TangentSpace P.IQ q) :
    a.1 (op g • q) (mfderiv P.IQ P.IQ (fun r : P.bundle.E => op g • r) q u) =
      LieGroup.adjoint I G g⁻¹ (a.1 q u) := by
  obtain h | ⟨A, A', h⟩ := variation_eq_sub a
  · rw [h]
    exact (map_zero (LieGroup.adjoint I G g⁻¹)).symm
  · rw [h]
    show A'.1 _ _ - A.1 _ _ = LieGroup.adjoint I G g⁻¹ (A'.1 q u - A.1 q u)
    rw [A'.2.equivariant, A.2.equivariant, map_sub]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A variation vanishes on vertical vectors. -/
theorem variation_vertical (a : P.Variation) (q : P.bundle.E) (η : GroupLieAlgebra I G) :
    a.1 q (mfderiv I P.IQ (fun g : G => op g • q) 1 η) = 0 := by
  obtain h | ⟨A, A', h⟩ := variation_eq_sub a
  · rw [h]
    rfl
  · rw [h]
    show A'.1 q _ - A.1 q _ = 0
    rw [A'.2.vertical, A.2.vertical, sub_self]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A smooth equivariant form that vanishes on vertical vectors is a variation, if there is a
connection. -/
theorem mem_direction_of_contMDiff (A : P.Connection)
    {η : ∀ q : P.bundle.E, TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G}
    (hs : ContMDiff P.IQ.tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle P.IQ P.bundle.E => @id E (η v.1 v.2))
    (he : ∀ (g : G) (q : P.bundle.E) (u : TangentSpace P.IQ q),
      η (op g • q) (mfderiv P.IQ P.IQ (fun r : P.bundle.E => op g • r) q u) =
        LieGroup.adjoint I G g⁻¹ (η q u))
    (hv : ∀ (q : P.bundle.E) (ζ : GroupLieAlgebra I G),
      η q (mfderiv I P.IQ (fun g : G => op g • q) 1 ζ) = 0) :
    η ∈ (P.bundle.connections I P.IQ P.isSmooth).direction := by
  have h : (η + A.1) ∈ P.bundle.connections I P.IQ P.isSmooth := by
    refine ⟨hs.add A.2.contMDiff, fun g q u => ?_, fun q ζ => ?_⟩
    · show η _ _ + A.1 _ _ = LieGroup.adjoint I G g⁻¹ (η q u + A.1 q u)
      rw [he, A.2.equivariant, map_add]
    · show η q _ + A.1 q _ = ζ
      rw [hv, A.2.vertical, zero_add]
  have h' := AffineSubspace.vsub_mem_direction h A.2
  rwa [vsub_eq_sub, add_sub_cancel_right] at h'

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The derivative of a family of connections along a direction is unique. -/
theorem HasVariation.unique {γ : V → P.Connection} {v u : V} {a b : P.Variation}
    (ha : P.HasVariation γ v u a) (hb : P.HasVariation γ v u b) : a = b :=
  Subtype.ext (funext fun q => ContinuousLinearMap.ext fun w => (ha q w).unique (hb q w))

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The value of a family of connections on a fixed tangent vector is smooth in the parameter. -/
theorem IsSmoothFamily.contDiff_apply {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    (p : TangentBundle P.IQ P.bundle.E) :
    ContDiff ℝ ∞ fun v => @id E ((γ v).1 p.1 p.2) :=
  (ContMDiff.comp hγ (contMDiff_id.prodMk contMDiff_const)).contDiff

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The derivative in the parameter of a family of connections is smooth in the parameter and
the tangent vector together. -/
theorem IsSmoothFamily.contMDiff_fderiv {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) :
    ContMDiff (𝓘(ℝ, V).prod P.IQ.tangent) 𝓘(ℝ, V →L[ℝ] E) ∞
      fun z : V × TangentBundle P.IQ P.bundle.E =>
        fderiv ℝ (fun v => @id E ((γ v).1 z.2.1 z.2.2)) z.1 := by
  intro z₀
  have hf : ContMDiffAt ((𝓘(ℝ, V).prod P.IQ.tangent).prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞
      (Function.uncurry fun (z : V × TangentBundle P.IQ P.bundle.E) (v : V) =>
        @id E ((γ v).1 z.2.1 z.2.2)) (z₀, z₀.1) :=
    (ContMDiff.comp hγ
      (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))).contMDiffAt
  have h := ContMDiffAt.mfderiv (fun (z : V × TangentBundle P.IQ P.bundle.E) (v : V) =>
    @id E ((γ v).1 z.2.1 z.2.2)) Prod.fst hf contMDiffAt_fst (m := ∞) (by simp)
  erw [inTangentCoordinates_model_space] at h
  simpa only [mfderiv_eq_fderiv] using h

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- **The variations of a smooth family of connections.** They exist, are linear in the
direction and form a smooth family. -/
theorem exists_hasVariation {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) :
    ∃ d : V → V →ₗ[ℝ] P.Variation, (∀ v u, P.HasVariation γ v u (d v u)) ∧
      ∀ u, P.IsSmoothVariationFamily fun v => d v u := by
  have hdiff : ∀ p : TangentBundle P.IQ P.bundle.E,
      Differentiable ℝ fun v => @id E ((γ v).1 p.1 p.2) := fun p =>
    (hγ.contDiff_apply p).differentiable (by simp)
  let D (v : V) (q : P.bundle.E) (w : TangentSpace P.IQ q) : V →L[ℝ] E :=
    fderiv ℝ (fun v' => @id E ((γ v').1 q w)) v
  have hadd : ∀ v q (w w' : TangentSpace P.IQ q), D v q (w + w') = D v q w + D v q w' :=
    fun v q w w' => by
      simp only [D]
      rw [← fderiv_add (hdiff ⟨q, w⟩ v) (hdiff ⟨q, w'⟩ v)]
      congr 1
      funext v'
      exact map_add ((γ v').1 q) w w'
  have hsmul : ∀ v q (c : ℝ) (w : TangentSpace P.IQ q), D v q (c • w) = c • D v q w :=
    fun v q c w => by
      simp only [D]
      rw [← fderiv_const_smul (hdiff ⟨q, w⟩ v)]
      congr 1
      funext v'
      exact map_smul ((γ v').1 q) c w
  have hsm : ∀ u : V, ContMDiff (𝓘(ℝ, V).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
      fun z : V × TangentBundle P.IQ P.bundle.E => D z.1 z.2.1 z.2.2 u :=
    fun u => hγ.contMDiff_fderiv.clm_apply contMDiff_const
  let η (v u : V) (q : P.bundle.E) : TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G :=
    { toFun := fun w => @id (GroupLieAlgebra I G) (D v q w u)
      map_add' := fun w w' => by
        rw [hadd]
        rfl
      map_smul' := fun c w => by
        rw [hsmul]
        rfl
      cont := ((hsm u).continuous.comp ((continuous_const (y := v)).prodMk
        (FiberBundle.continuous_totalSpaceMk P.EQ (TangentSpace P.IQ) q)) :) }
  have hη : ∀ v u, η v u ∈ (P.bundle.connections I P.IQ P.isSmooth).direction := fun v u => by
    refine mem_direction_of_contMDiff (γ v) ?_ (fun g q w => ?_) fun q ζ => ?_
    · exact (hsm u).comp (contMDiff_const.prodMk contMDiff_id)
    · show D v (op g • q) _ u = (show E →L[ℝ] E from LieGroup.adjoint I G g⁻¹) (D v q w u)
      refine (congrArg (fun L : V →L[ℝ] E => L u) ?_).trans
        (ContinuousLinearMap.comp_apply (show E →L[ℝ] E from LieGroup.adjoint I G g⁻¹)
          (D v q w) u)
      refine HasFDerivAt.fderiv ?_
      have h := (show E →L[ℝ] E from LieGroup.adjoint I G g⁻¹).hasFDerivAt.comp v
        (hdiff ⟨q, w⟩ v).hasFDerivAt
      exact h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v' => (γ v').2.equivariant g q w)
    · show D v q (mfderiv I P.IQ (fun g : G => op g • q) 1 ζ) u = (0 : E)
      have h : (fun v' => @id E ((γ v').1 q (mfderiv I P.IQ (fun g : G => op g • q) 1 ζ))) =
          fun _ => @id E ζ := funext fun v' => (γ v').2.vertical q ζ
      simp only [D, h, fderiv_fun_const, Pi.zero_apply, zero_apply]
  refine ⟨fun v => { toFun := fun u => ⟨η v u, hη v u⟩
                     map_add' := fun u u' => ?_
                     map_smul' := fun c u => ?_ }, fun v u q w => ?_, fun u => hsm u⟩
  · exact Subtype.ext (funext fun q => ContinuousLinearMap.ext fun w => map_add (D v q w) u u')
  · exact Subtype.ext (funext fun q => ContinuousLinearMap.ext fun w => map_smul (D v q w) c u)
  · exact ((hdiff ⟨q, w⟩ v).hasFDerivAt.hasLineDerivAt u :)

end ChernSimons.SurfaceBundle

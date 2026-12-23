/-
Germs of fields along a curve.
-/
import Canon.Lemmas.BareCurves.Linear.BundleFunctions
import Canon.Lemmas.BareCurves.Linear.Leibniz
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.Manifold.Pontryagin.Cutoff

/-!
# Germs of fields along a curve

## Main results

* `BareCurves.exists_fieldCutoff`: fields that are smooth off a closed set, cut off near it.
* `BareCurves.bundleForms_eq_zero`: forms that vanish off finitely many points are zero.
* `BareCurves.exists_functional_eq_one`: functionals with the value one on a given function.
-/

open Filter Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X} {w w' : S → E}
  {p : S}

/-- The linearised equation at a point depends on the field near the point. -/
theorem linearisedEquation_congr (h : w =ᶠ[𝓝 p] w') :
    linearisedEquation J u w p = linearisedEquation J u w' p := by
  have h1 : alongDeriv u w p = alongDeriv u w' p :=
    EventuallyEq.mfderiv_eq (h.mono fun q hq => by simp only [hq])
  rw [linearisedEquation, linearisedEquation, h1, h.self_of_nhds]

/-- Fields that agree near a point are both smooth there. -/
theorem contMDiffAt_field_congr (h : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p) (h' : w' =ᶠ[𝓝 p] w) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, w' q⟩ : TangentBundle 𝓘(ℝ, E) X)) p :=
  h.congr_of_eventuallyEq (h'.mono fun q hq =>
    congrArg (fun e : E => (⟨u q, e⟩ : TangentBundle 𝓘(ℝ, E) X)) hq)

/-- Fields that are smooth off a closed set become smooth when one cuts them off. -/
theorem exists_fieldCutoff [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {P : Set S} (hP : IsClosed P) (hp : p ∉ P) :
    ∃ f : S → ℝ, f =ᶠ[𝓝 p] 1 ∧ (∀ q ∈ P, f q = 0) ∧ ∀ w : S → E,
      (∀ q ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q) →
          IsSmoothAlong u fun q => f q • w q := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) p).mem_iff.1
    (hP.isOpen_compl.mem_nhds hp)
  refine ⟨f, f.eventuallyEq_one, fun q hq => image_eq_zero_of_notMem_tsupport fun h => hf h hq,
    fun w hw => contMDiff_field_iff.2 fun q => ⟨hu q, ?_⟩⟩
  simp only [map_smul]
  exact contMDiffAt_smul_of_tsupport f.contMDiffAt fun hq =>
    (contMDiffAt_field_iff.1 (hw q (hf hq))).2

/-- A field is not zero near a point where it is smooth and not zero. -/
theorem eventually_field_ne_zero (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p) (h : w p ≠ 0) : ∀ᶠ q in 𝓝 p, w q ≠ 0 := by
  have h1 : tangentCoordChange 𝓘(ℝ, E) (u p) (u p) (u p) (w p) ≠ 0 := by
    rwa [tangentCoordChange_self (mem_extChartAt_source _)]
  filter_upwards [(contMDiffAt_field_iff.1 hw).2.continuousAt.eventually_ne h1] with q hq h
  exact hq (by rw [h, map_zero])

/-- A form that vanishes off finitely many points is zero. -/
theorem bundleForms_eq_zero [BorderedRiemannSurface S] {π : S → E →L[ℝ] E}
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : f ∈ bundleForms J u π) {P : Set S}
    (hP : P.Finite) (h : ∀ p ∉ P, f p = 0) : f = 0 := by
  refine funext fun p => ContinuousLinearMap.ext fun v => ?_
  have := BorderedFloer.CurvePunctures.neBot_punctured (X := S)
  have h1 : Dense {q : TangentBundle (𝓡∂ 2) S | q.1 ∉ P} :=
    (compl_eq_univ_sdiff P ▸ dense_univ.sdiff_finite hP : Dense Pᶜ).preimage
      (FiberBundle.isOpenMap_proj _ _)
  have h2 := (contMDiff_field_iff.1 hf.1 ⟨p, v⟩).2.continuousAt
  have h3 := tendsto_nhds_unique_of_frequently_eq h2 (continuousAt_const (y := (0 : E)))
    ((mem_closure_iff_frequently.1 (h1 ⟨p, v⟩)).mono fun q hq => by
      rw [h q.1 hq]
      exact map_zero _)
  exact (tangentCoordChange_self (mem_extChartAt_source _)).symm.trans h3

/-- Products of forms and functions. -/
theorem smul_mem_bundleForms [BorderedRiemannSurface S] {π : S → E →L[ℝ] E}
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : f ∈ bundleForms J u π) {χ : S → ℝ}
    (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ) : (fun p => χ p • f p) ∈ bundleForms J u π := by
  refine ⟨contMDiff_field_iff.2 fun v => ⟨(contMDiff_field_iff.1 hf.1 v).1,
    (((hχ.comp (Bundle.contMDiff_proj _)) v).smul
      (contMDiff_field_iff.1 hf.1 v).2).congr_of_eventuallyEq (.of_forall fun _ => map_smul _ _ _)⟩,
    fun p v => ⟨?_, ?_⟩⟩
  · rw [smul_apply, map_smul, (hf.2 p v).1]
  · rw [smul_apply, smul_apply, map_smul, (hf.2 p v).2, smul_neg]

/-- Functions without zeros on a closed set have values one for smooth fields of functionals. -/
theorem exists_functional_eq_one [CompactSpace S] [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set S} (hK : IsClosed K)
    {z : S → V} (hz : ∀ p ∈ K, (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, V) ∞ z q) ∧ z p ≠ 0) :
    ∃ θ : S → V →L[ℝ] ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ θ ∧ ∀ p ∈ K, θ p (z p) = 1 := by
  let t (p : S) : Set (V →L[ℝ] ℝ) := {θ | p ∈ K → θ (z p) = 1}
  have ht (p : S) : Convex ℝ (t p) := fun θ h θ' h' a b _ _ hab hp => by
    rw [add_apply, smul_apply, smul_apply, h hp, h' hp, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      hab]
  obtain ⟨θ, hθ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡∂ 2) (n := ⊤) ht fun p => by
    by_cases hp : p ∈ K
    · obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (hz p hp).2
      have h1 := ℓ.continuous.continuousAt.comp (hz p hp).1.self_of_nhds.continuousAt
      refine ⟨_, (hz p hp).1.and (h1.eventually_ne hℓ), fun q => (ℓ (z q))⁻¹ • ℓ, fun q hq => ?_,
        fun q hq _ => inv_mul_cancel₀ hq.2⟩
      exact (((contDiffAt_inv ℝ hq.2).contMDiffAt.comp q (ℓ.contMDiff.contMDiffAt.comp q
        hq.1)).smul contMDiffAt_const).contMDiffWithinAt
    · exact ⟨Kᶜ, hK.isOpen_compl.mem_nhds hp, fun _ => 0, contMDiffOn_const, fun q hq h =>
        absurd h hq⟩
  exact ⟨θ, θ.contMDiff, fun p hp => hθ p hp⟩

/-- The operators of a bundle are linear on smooth fields. -/
theorem bundleOperator_add_smul {π : S → E →L[ℝ] E}
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hw : IsSmoothAlong u w)
    (hw' : IsSmoothAlong u w') (c : ℝ) (p : S) : bundleOperator J u π A (w + c • w') p =
      bundleOperator J u π A w p + c • bundleOperator J u π A w' p := by
  have h1 : IsSmoothAlong u (c • w') := contMDiff_field_smul c hw'
  rw [bundleOperator, linearisedEquation_add hw h1, linearisedEquation_smul hw']
  simp only [bundleOperator, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, smul_add]
  abel

end BareCurves

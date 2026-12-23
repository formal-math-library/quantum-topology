/-
Positive orthonormal frames of a four-manifold with quaternions as coordinates.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Basic
import Canon.Lemmas.Manifold.SpincFour.Existence.PositiveFrame

/-!
# Quaternion frames

Near every point of an oriented Riemannian four-manifold there is a positive orthonormal frame with
quaternions as coordinates.

## Main results

* `FloerAnalysis.exists_isQuaternionFrame`: frames exist near every point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Filter Set Module

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {U V : Set X}
  {A : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x}

/-- A sum of continuous vector fields with coefficients from another space is continuous. -/
theorem continuousOn_sum_smul {Y ι : Type*} [TopologicalSpace Y] [Fintype ι]
    {e : ι → ∀ x : X, TangentSpace (𝓡∂ 4) x} {c : ι → Y → ℝ} (hc : ∀ k, Continuous (c k))
    (he : ∀ k, ContinuousOn (fun x => (⟨x, e k x⟩ : TangentBundle (𝓡∂ 4) X)) U) :
    ContinuousOn (fun p : X × Y => (⟨p.1, ∑ k, c k p.2 • e k p.1⟩ : TangentBundle (𝓡∂ 4) X))
      (U ×ˢ univ) := by
  rintro ⟨x₀, y₀⟩ ⟨hx₀, -⟩
  let T := trivializationAt (EuclideanSpace ℝ (Fin 4)) (fun x : X => TangentSpace (𝓡∂ 4) x) x₀
  rw [FiberBundle.continuousWithinAt_totalSpace]
  refine ⟨continuous_fst.continuousWithinAt, ?_⟩
  have h₀ : ∀ᶠ p : X × Y in 𝓝[U ×ˢ univ] (x₀, y₀), p.1 ∈ T.baseSet :=
    nhdsWithin_le_nhds (continuous_fst.continuousAt
      (T.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)))
  have h₁ : ∀ p : X × Y, p.1 ∈ T.baseSet → (T ⟨p.1, ∑ k, c k p.2 • e k p.1⟩).2 =
      ∑ k, c k p.2 • (T ⟨p.1, e k p.1⟩).2 := fun p hp => by
    have h := congrFun (T.coe_linearMapAt_of_mem (R := ℝ) hp)
    rw [← h, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (h _))
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (h₀.mono h₁)
    (h₁ _ (FiberBundle.mem_baseSet_trivializationAt' x₀))
  refine tendsto_finsetSum _ fun k _ => ((hc k).comp continuous_snd).continuousWithinAt.smul ?_
  have h := (FiberBundle.continuousWithinAt_totalSpace _ _).1 (he k x₀ hx₀)
  exact ContinuousWithinAt.comp (x := (x₀, y₀)) (f := Prod.fst) h.2
    continuous_fst.continuousWithinAt fun p hp => hp.1

variable (g oX) in
/-- **Frames exist** near every point. -/
theorem exists_isQuaternionFrame (x₀ : X) :
    ∃ U A, IsOpen U ∧ x₀ ∈ U ∧ IsQuaternionFrame g oX U A := by
  obtain ⟨U, e, hU, hx₀, he⟩ :=
    Manifold.SpincStructureFour.Existence.exists_isPositiveFrame g oX x₀
  let L : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := Quaternion.linearIsometryEquivTuple
  let A : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x := fun x =>
    ∑ k, ((EuclideanSpace.proj k).comp (L : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4))).smulRight (e k x)
  have hA : ∀ x q, A x q = ∑ k, L q k • e k x := fun x q => by simp [A]
  refine ⟨U, A, hU, hx₀, ?_, fun x hx v w => ?_, fun x hx b hb => ?_⟩
  · simp only [hA]
    exact continuousOn_sum_smul (fun k => (PiLp.continuous_apply 2 _ k).comp L.continuous)
      fun k => (he.smooth k).continuousOn
  · rw [hA, hA, ← L.inner_map_map, PiLp.inner_apply]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, he.ortho x hx]
    simp [mul_comm]
  · obtain ⟨b', hb', hp⟩ := he.positive x hx
    obtain rfl : b = b' := Basis.eq_of_apply_eq fun l => by
      have hL : ∀ k, L (quaternionUnit l) k = if k = l then 1 else 0 := fun k => by
        fin_cases l <;> fin_cases k <;> rfl
      simp [hb, hb', hA, hL]
    exact hp

namespace IsQuaternionFrame

/-- A frame stays one on a smaller set. -/
theorem mono (hA : IsQuaternionFrame g oX V A) (hU : U ⊆ V) : IsQuaternionFrame g oX U A :=
  ⟨hA.continuousOn.mono (prod_mono_left hU), fun x hx => hA.inner_apply x (hU hx),
    fun x hx => hA.positive x (hU hx)⟩

/-- The quaternions are coordinates of the tangent vectors. -/
theorem bijective (hA : IsQuaternionFrame g oX V A) {x : X} (hx : x ∈ V) :
    Function.Bijective (A x) := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  have h : Function.Injective (A x) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h := hA.inner_apply x hx v v
    rw [hv, map_zero, eq_comm] at h
    exact inner_self_eq_zero.1 h
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A x : ℍ[ℝ] →ₗ[ℝ] TangentSpace (𝓡∂ 4) x)) ?_).1 h⟩
  exact Quaternion.finrank_eq_four.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm

end IsQuaternionFrame

end FloerAnalysis

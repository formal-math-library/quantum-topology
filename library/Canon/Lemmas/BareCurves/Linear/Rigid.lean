/-
Rigid holomorphic curves with boundary on a threefold.
-/
import Canon.Lemmas.BareCurves.Linear.NormalBundle
import Canon.Lemmas.BareCurves.Linear.Summand
import Canon.Lemmas.BareCurves.Linear.TangentFields

/-!
# Rigid curves

A holomorphic curve with boundary is rigid when the linearised equation has no solutions but the
fields tangent to the curve.

## Main definition

* `BareCurves.IsRigid J i u`: rigid curves.

## Main results

* `BareCurves.exists_tangent_lift`: the sections of a bundle along a curve lift to fields that are
  tangent to the threefold at the boundary.
* `BareCurves.IsRigid.eq_zero`: the normal equation of a rigid curve has no solution but zero.
-/

open SkeinCount Set
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The holomorphic curve `u` is **rigid**: a field along `u` that is tangent to the threefold at
the boundary and solves the linearised equation up to tangent vectors of `u` is tangent to `u`. -/
def IsRigid (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X)
    (u : S → X) : Prop :=
  ∀ w : S → E, IsSmoothAlong u w →
    (∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w p = threefoldDeriv i m v) →
    (∀ p v, linearisedEquation J u w p v ∈ range (curveDeriv (E := E) u p)) →
    ∀ p, w p ∈ range (curveDeriv (E := E) u p)

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  [BorderedRiemannSurface S] [CompactSpace S] [FiniteDimensional ℝ E] {π I : S → E →L[ℝ] E}
  {w : S → E}

/-- **Lifts.**  The sections of a bundle along a curve are the projections of fields that are
tangent to the threefold at the boundary. -/
theorem exists_tangent_lift (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hw : w ∈ bundleSections i u π) : ∃ w', IsSmoothAlong u w' ∧ (∀ p, π p (w' p) = w p) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w' p = threefoldDeriv i m v := by
  obtain ⟨n, s, a, b, ⟨hs, hsb, hb⟩, ha, -, hab, -, hr⟩ := exists_isSummand_fields hu hπ
  refine ⟨fun p => ∑ k, ((a p (w p) k).re • s k p + (a p (w p) k).im • structureAt J (u p) (s k p)),
    ?_, fun p => ?_, fun p hp => ?_⟩
  · have h1 := contMDiff_pi_space.1 (ha w hw.1)
    have h2 (k : Fin n) : IsSmoothAlong u fun p => (a p (w p) k).re • s k p +
        (a p (w p) k).im • structureAt J (u p) (s k p) :=
      contMDiff_field_add
        (isSmoothAlong_smul (Complex.reCLM.contDiff.contMDiff.comp (h1 k)) (hs k))
        (isSmoothAlong_smul (Complex.imCLM.contDiff.contMDiff.comp (h1 k))
          (isSmoothAlong_structureAt hu (hs k)))
    exact contMDiff_field_iff.2 fun p => ⟨hu.contMDiff p, (contMDiffAt_finsetSum fun k _ =>
      (contMDiff_field_iff.1 (h2 k) p).2).congr_of_eventuallyEq (.of_forall fun q => map_sum _ _ _)⟩
  · rw [← hb, (hab p _).1, hw.2.1]
  · obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
    have h1 (k : Fin n) : ∃ v, s k p = threefoldDeriv i m v := by
      obtain ⟨m', hm', v', hv'⟩ := hsb k p hp
      obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
      exact ⟨v', hv'⟩
    choose v' hv' using h1
    refine ⟨m, hm, ∑ k, (a p (w p) k).re • v' k, ?_⟩
    simp only [hv, (hab p _).2.1, hv', (hr p hp m hm).1, zero_smul, add_zero, map_sum, map_smul]

/-- The normal equation of a rigid curve has no solution but zero. -/
theorem IsRigid.eq_zero (hr : IsRigid J i u) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hw : w ∈ normalSections u i I)
    (h : normalOperator J u I 0 w = 0) : w = 0 := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  obtain ⟨w', hw', hwp, hb⟩ := exists_tangent_lift hu hπ (hsec ▸ hw)
  have h1 (p : S) (e : E) : e ∈ range (curveDeriv (E := E) u p) ↔ I p (I p e) = 0 := by
    rw [← (hI.2 p e).1]
    refine ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
    rw [← neg_eq_zero, ← (hI.2 p e).2.1, h, map_zero]
  have hd : IsSmoothAlong u (w' + (-1 : ℝ) • w) :=
    contMDiff_field_add hw' (contMDiff_field_smul _ hw.1)
  have h2 (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      linearisedEquation J u w' p v ∈ range (curveDeriv (E := E) u p) := by
    have h3 := linearisedEquation_mem_range hu.isAlmostComplexStructure hu.isHolomorphic
      hu.injective hd (fun q => (h1 q _).2 ?_) p v
    · have h4 : I p (I p (linearisedEquation J u w p v)) = 0 := by
        simpa [normalOperator] using congrArg (fun f => f p v) h
      have h5 : w' = w + (w' + (-1 : ℝ) • w) := by module
      rw [h5, linearisedEquation_add hw.1 hd, h1, add_apply, map_add, map_add, h4, (h1 p _).1 h3,
        add_zero]
    · have h3 : I q (I q (w' q)) = -w q := neg_eq_iff_eq_neg.1 (hwp q)
      simp [h3, hw.2.1 q]
  refine funext fun p => ?_
  rw [← hwp p]
  simp [(h1 p _).1 (hr w' hw' hb h2 p)]

end BareCurves

end

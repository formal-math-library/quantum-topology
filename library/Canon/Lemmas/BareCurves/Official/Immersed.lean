/-
Holomorphic curves with a normal rotation are immersed.
-/
import Canon.Lemmas.BareCurves.CriticalPoints
import Canon.Lemmas.BareCurves.Linear.Fields

/-!
# Curves with a normal rotation are immersed

The sign of a holomorphic curve is defined by a rotation of its normal planes.  At a critical point
there is no normal plane, so a curve with a sign has no critical points.

## Main result

* `BareCurves.injective_curveDeriv_of_isNormalRotation`: such a curve is immersed.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **A holomorphic curve with a normal rotation is immersed** in the interior. -/
theorem injective_curveDeriv_of_isNormalRotation {L : Set X} {u : BareMap L} {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) (hu : u.IsHolomorphic fun _ => J)
    {I : u.carrier → E →L[ℝ] E} (hI : IsNormalRotation J u.toFun I) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).interior u.carrier) : Injective (curveDeriv (E := E) u.toFun p) := by
  by_contra h
  have h0 : curveDeriv (E := E) u.toFun p = 0 := by_contra fun h' =>
    h (injective_curveDeriv_of_isHolomorphic hu (hJ.comp_self _) h')
  have h1 := eventually_injective_curveDeriv_of_isHolomorphic (J' := fun _ => J)
    (fun q a => congrArg (fun T => T a) (hJ.comp_self (u.toFun q))) (hJ.contMDiff.comp hu.1) hu hp
  have h2 : Injective (I p) := (injective_iff_map_eq_zero _).2 fun e he => by
    obtain ⟨v, rfl⟩ := (hI.2 p e).1.1 he
    rw [h0, zero_apply]
  have h3 := (contMDiffAt_inChart hu.1 hI.1 p).continuousAt
  have := FiniteDimensional.complete ℝ E
  have hself {q : u.carrier} := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u.toFun q)
  have h4 : IsUnit ((tangentCoordChange 𝓘(ℝ, E) (u.toFun p) (u.toFun p) (u.toFun p)).comp
      ((I p).comp (tangentCoordChange 𝓘(ℝ, E) (u.toFun p) (u.toFun p) (u.toFun p)))) := by
    refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
    have h5 : Injective ((tangentCoordChange 𝓘(ℝ, E) (u.toFun p) (u.toFun p) (u.toFun p)).comp
        ((I p).comp (tangentCoordChange 𝓘(ℝ, E) (u.toFun p) (u.toFun p) (u.toFun p)))) :=
      fun a b hab => h2 (by
        simpa only [ContinuousLinearMap.comp_apply, tangentCoordChange_self hself] using hab)
    exact ⟨h5, LinearMap.surjective_of_injective (f := ContinuousLinearMap.toLinearMap _) h5⟩
  have := u.neBot_punctured p
  obtain ⟨q, ⟨hq, hqs⟩, hq'⟩ := (((h3.eventually (Units.isOpen.mem_nhds h4)).and
    (u.continuous_toFun.continuousAt.eventually
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u.toFun p)))).filter_mono
        nhdsWithin_le_nhds |>.and h1).exists
  set e : E := curveDeriv (E := E) u.toFun q (EuclideanSpace.single 1 1)
  have h5 : I q e = 0 := (hI.2 q e).1.2 ⟨_, rfl⟩
  have h6 : tangentCoordChange 𝓘(ℝ, E) (u.toFun p) (u.toFun q) (u.toFun q)
      (tangentCoordChange 𝓘(ℝ, E) (u.toFun q) (u.toFun p) (u.toFun q) e) = e := by
    rw [tangentCoordChange_comp ⟨⟨hself, hqs⟩, hself⟩, tangentCoordChange_self hself]
  have h7 := (ContinuousLinearMap.isUnit_iff_bijective.1 hq).1
    (a₁ := tangentCoordChange 𝓘(ℝ, E) (u.toFun q) (u.toFun p) (u.toFun q) e) (a₂ := 0) (by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h6, h5, map_zero,
        map_zero])
  rw [h7, map_zero] at h6
  have h8 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 := hq' (h6.symm.trans (map_zero _).symm)
  simp at h8

end BareCurves

end

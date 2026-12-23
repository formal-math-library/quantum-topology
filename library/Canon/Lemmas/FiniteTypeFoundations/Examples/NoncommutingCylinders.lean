/-
Two mapping cylinders in genus one which do not commute.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.TunnelCube

/-!
# Cylinders which do not commute

In genus one the twist of the handle and the turn of its band do not commute in first homology, so
their two composed cylinders are not equivalent.

## Main results

* `FiniteTypeFoundations.exists_cylinders_not_commute`: the two homeomorphisms.
-/

noncomputable section

namespace FiniteTypeFoundations

open Cobordism Windings

/-- **Two cylinders in genus one whose composites in the two orders differ.** -/
theorem exists_cylinders_not_commute :
    ∃ (φ ψ : standardSurface 1 ≃ₜ standardSurface 1) (hφ : FixesRim φ) (hψ : FixesRim ψ),
      ¬ (mappingCylinder (φ.trans ψ) (hφ.trans hψ)).Equivalent
        (mappingCylinder (ψ.trans φ) (hψ.trans hφ)) := by
  obtain ⟨B, hoff, hband⟩ := exists_bandTurn 1
  have hB : FixesRim B := fun x hx => hoff x (rim_mem_offBand hx)
  refine ⟨B, handleTwist 0, hB, fixesRim_handleTwist 0, fun h => ?_⟩
  set T := firstHomologyMap (handleTwist (0 : Fin 1) : C(standardSurface 1, standardSurface 1))
  set R := firstHomologyMap (B : C(standardSurface 1, standardSurface 1))
  have hmap : ∀ (u v : standardSurface 1 ≃ₜ standardSurface 1) x,
      firstHomologyMap ((u.trans v : standardSurface 1 ≃ₜ standardSurface 1) :
        C(standardSurface 1, standardSurface 1)) x =
      firstHomologyMap (v : C(standardSurface 1, standardSurface 1))
        (firstHomologyMap (u : C(standardSurface 1, standardSurface 1)) x) := fun u v x =>
    SingularHomology.integralH1.map_comp_apply (v : C(standardSurface 1, standardSurface 1))
      (u : C(standardSurface 1, standardSurface 1)) x
  have hcomm : ∀ x, T (R x) = R (T x) := fun x => by
    rw [← hmap B (handleTwist 0) x, ← hmap (handleTwist 0) B x,
      h.firstHomologyMap_eq]
  have hgen : ∀ {n : ℕ} (i : Fin n) x, winding (alongMap i)
      (firstHomologyMap (handleTwist i : C(standardSurface n, standardSurface n)) x) =
        winding (alongMap i) x := fun {n} i x => by
    have e : (alongMap i).comp (handleTwist i : C(standardSurface n, standardSurface n)) =
        alongMap i := ContinuousMap.ext (alongMap_handleTwist i i)
    rw [← winding_comp_apply, e]
  have halong : ∀ x, winding (alongMap (0 : Fin 1)) (T x) = winding (alongMap 0) x := hgen 0
  set a := T (parallelClass 0) - parallelClass 0 with ha
  have ha0 : winding (alongMap (0 : Fin 1)) a = 0 := by rw [ha, map_sub, halong, sub_self]
  have hRa : winding (alongMap (0 : Fin 1)) (R a) = 0 := by
    rw [ha, map_sub, ← hcomm, map_sub, halong, sub_self]
  have e : a = winding (HandleTwist.angleMap (0 : Fin 1)) a • meridianClass 0 := by
    have := eq_winding_combination a
    simpa [ha0] using this
  rw [e, map_zsmul, map_zsmul, ← winding_comp_apply,
    winding_bandTurn_meridianClass 0 hoff hband] at hRa
  rw [show winding (HandleTwist.angleMap (0 : Fin 1)) a = 0 by simpa using hRa] at e
  refine HandleTwist.angleMap_moves (0 : Fin 1) (congrArg _ ?_)
  exact sub_eq_zero.1 (e.trans (zero_zsmul _))

end FiniteTypeFoundations

end

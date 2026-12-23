/-
The body of a disjoint union of two extended surfaces with parametrised boundary circles.
-/
import Canon.FurtherNotions.SurfaceUnion

/-!
# The body of a disjoint union of surfaces with parametrised boundary

A surface with boundary circles is stored through the closed surface obtained by capping the
circles, in which it is the body.  The body of a disjoint union consists of the two bodies.

## Main results

* `BordismPresentation.ModularFunctor.inl_mem_body_surfaceSum`, `inr_mem_body_surfaceSum`.
-/

open BordismB FurtherNotions Set

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface}

/-- The discs of two surfaces side by side, over a set of parameters. -/
theorem iUnion_surfaceSum_disc (A : Set ℂ) :
    (⋃ j, (surfaceSum S T).disc j '' A) =
      (Sum.inl '' (⋃ i, S.disc i '' A) ∪ Sum.inr '' (⋃ i, T.disc i '' A) :
        Set (surfaceSum S T).surface.carrier) := by
  exact iUnion_sum.trans (congrArg₂ _
    ((iUnion_congr fun i => image_comp Sum.inl (S.disc i) A).trans image_iUnion.symm)
    ((iUnion_congr fun i => image_comp Sum.inr (T.disc i) A).trans image_iUnion.symm))

theorem inl_mem_body_surfaceSum {x : S.surface.carrier} :
    (Sum.inl x : (surfaceSum S T).surface.carrier) ∈ (surfaceSum S T).body ↔ x ∈ S.body := by
  refine not_congr ?_
  rw [iUnion_surfaceSum_disc]
  exact ⟨fun h => h.elim (fun ⟨y, hy, e⟩ => Sum.inl_injective e ▸ hy)
    fun ⟨y, _, e⟩ => absurd e Sum.inr_ne_inl, fun h => Or.inl (mem_image_of_mem _ h)⟩

theorem inr_mem_body_surfaceSum {y : T.surface.carrier} :
    (Sum.inr y : (surfaceSum S T).surface.carrier) ∈ (surfaceSum S T).body ↔ y ∈ T.body := by
  refine not_congr ?_
  rw [iUnion_surfaceSum_disc]
  exact ⟨fun h => h.elim (fun ⟨y, _, e⟩ => absurd e Sum.inl_ne_inr)
    fun ⟨y, hy, e⟩ => Sum.inr_injective e ▸ hy, fun h => Or.inr (mem_image_of_mem _ h)⟩

end BordismPresentation.ModularFunctor

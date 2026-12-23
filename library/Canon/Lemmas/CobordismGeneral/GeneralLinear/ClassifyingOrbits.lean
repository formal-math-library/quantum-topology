import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Canon.Lemmas.HigherCat.UniversalSpaceFiller
import Canon.Lemmas.SSet.NormalisedLifts

/-!
# The orbits of the universal space of a simplicial group

The universal space of a simplicial group fills boundaries, so it is a Kan complex.  Its orbits
form a Kan complex too, as an orbit has one member with the unit at a given vertex.

## Main results

* `CobordismGeneral.kanComplex_universalSpace`: the universal space is a Kan complex.
* `CobordismGeneral.kanComplex_orbit_universalSpace`: so are its orbits, the classifying space.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite Limits HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismGeneral

open homotopyFixedPoints (universalSpace)

variable (G : SSet.{u}) [GrpObj G]

/-- The universal space of a simplicial group is a Kan complex. -/
theorem kanComplex_universalSpace : SSet.KanComplex (universalSpace G) :=
  SSet.kanComplex_of_trivialFibrations_toUnit
    ((SSet.trivialFibrations_toUnit_iff_boundary _).2 (exists_universalSpace_boundary_filler G))

/-- An orbit of the universal space has exactly one member with a given entry equal to the
unit. -/
theorem eq_of_orbitRel_of_apply_eq_one {c : SimplexCategoryᵒᵖ}
    {e e' : (universalSpace G).obj c} (t : Fin (c.unop.len + 1)) (he : e t = oneApp G c)
    (he' : e' t = oneApp G c) (h : orbitRel G (universalSpace G) c e e') : e = e' := by
  obtain ⟨g, rfl⟩ := h
  have hg : g = oneApp G c := by
    rw [smulApp_universalSpace_apply, he, mulApp_oneApp] at he'
    exact he'
  rw [hg, oneApp_smulApp]

/-- Every orbit of the universal space has a member with a given entry equal to the unit. -/
theorem exists_orbit_apply_eq_one {c : SimplexCategoryᵒᵖ}
    (x : (orbitSSet G (universalSpace G)).obj c) (t : Fin (c.unop.len + 1)) :
    ∃ e : (universalSpace G).obj c,
      Quot.mk (orbitRel G (universalSpace G) c) e = x ∧ e t = oneApp G c := by
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  refine ⟨smulApp G _ (invApp G (e t)) e, (Quot.sound ⟨_, rfl⟩).symm, ?_⟩
  rw [smulApp_universalSpace_apply, invApp_mulApp]

/-- **The orbits of the universal space of a simplicial group form a Kan complex.** -/
theorem kanComplex_orbit_universalSpace : SSet.KanComplex (orbitSSet G (universalSpace G)) := by
  have := kanComplex_universalSpace G
  refine SSet.kanComplex_of_normalised
    { app := fun c => ↾Quot.mk (orbitRel G (universalSpace G) c), naturality := fun _ _ _ => rfl }
    (fun {n} e t => e t = oneApp G (op ⦋n⦌)) (exists_orbit_apply_eq_one G)
    (fun h he he' => eq_of_orbitRel_of_apply_eq_one G _ he he' (orbitRel_of_mk_eq h)) ?_
  intro n e j k he
  rw [universalSpace_δ_apply, he]
  exact map_oneApp G _

end CobordismGeneral

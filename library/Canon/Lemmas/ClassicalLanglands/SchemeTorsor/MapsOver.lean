/-
Maps of torsors over a map of their bases.
-/
import Canon.ClassicalLanglands.MapOver
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Maps of torsors over a map of the bases

An equivariant square of torsors is cartesian, so a map of torsors over `f` is the same as an
equivariant map of total spaces over `f`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.existsUnique_mapOver_iff`: maps of torsors over `f` are the
  equivariant maps over `f`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- **The maps of torsors over `f` are the equivariant maps over `f`**: a map of total spaces is the
map of exactly one of them if it commutes with the projections and with the actions, and of none
otherwise. -/
theorem existsUnique_mapOver_iff {f : Y' ⟶ Y} {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y}
    {h : Q.tot ⟶ P.tot} :
    (∃! m : MapOver f Q P, m.hom = h) ↔ h ≫ P.proj = Q.proj ≫ f ∧
      Q.act ≫ h = lift (fst Q.tot G ≫ h) (snd Q.tot G) ≫ P.act :=
  ⟨fun ⟨m, hm, _⟩ ↦ hm ▸ ⟨m.isPullback.w, m.act_hom⟩, fun ⟨hw, ha⟩ ↦
    ⟨⟨h, isPullback_of_equivariant h hw ha, ha⟩, rfl, fun _ hm ↦ MapOver.ext hm⟩⟩

end AlgebraicGeometry.SchemeTorsor

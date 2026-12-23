/-
Oriented planar arc diagrams: the radial diagrams are units for placing diagrams into holes.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.RegionSubstUnit

/-!
# The radial diagrams are units for placing oriented diagrams into holes

Placing an oriented planar arc diagram into the hole of a radial diagram gives the diagram back,
and so does placing radial diagrams into all the holes of an oriented planar arc diagram: the
regions are glued as for the diagrams without directions, and the closed arcs keep their
directions.

## Main results

* `BarNatan.OrientedPlanarArcDiagram.isSubst_radial`: an oriented planar arc diagram placed into
  the hole of a radial diagram is given back.
* `BarNatan.OrientedPlanarArcDiagram.isSubst_radial_right`: an oriented planar arc diagram with
  radial diagrams placed into all its holes is given back.
-/

namespace BarNatan

namespace OrientedPlanarArcCode

section RadialOutside

variable {s : List Bool} {κ : Type} [Fintype κ] [DecidableEq κ] {ts : κ → List Bool}

/-- Placing an oriented diagram into the hole of the radial diagram gives the diagram back, its
closed arcs keeping their directions. -/
theorem isSubst_radial (R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s)
    (hR : R.toPlanarArcCode.toArcDiagram = ArcDiagram.radial s.length)
    (E : OrientedPlanarArcCode κ ts s) :
    R.IsSubst (fun _ => E) (Equiv.uniqueSigma fun _ : Fin 1 => κ) E := by
  have hl : R.toPlanarArcCode.toArcDiagram.loops = 0 := congrArg ArcDiagram.loops hR
  refine ⟨?_, _, PlanarArcCode.isGluing_radialOutGlue R.toPlanarArcCode E.toPlanarArcCode hR,
    fun e r => ⟨?_, ?_⟩⟩
  · rw [hR]
    exact (ArcDiagram.reindex_radial_subst E.toPlanarArcCode.toArcDiagram).symm
  · rintro ⟨l, rfl, rfl⟩
    exact Or.inr (Or.inl ⟨0, l, congrFun Sym2.map_id' (E.toPlanarArcCode.sides l), rfl⟩)
  · rintro (⟨l, -⟩ | ⟨i, l, rfl, rfl⟩ | ⟨i, p, h, -⟩)
    · exact absurd l.2 (by omega)
    · exact ⟨l, (congrFun Sym2.map_id' (E.toPlanarArcCode.sides l)).symm, rfl⟩
    · rw [hR] at h
      exact absurd h
        (PlanarArcCode.not_onSubstLoop_radial_left E.toPlanarArcCode.toArcDiagram i p)

end RadialOutside

section RadialInside

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- Placing radial diagrams into all the holes of an oriented diagram gives the diagram back,
its closed arcs keeping their directions. -/
theorem isSubst_radial_right (D : OrientedPlanarArcCode ι ss s)
    (R : ∀ i, OrientedPlanarArcCode (Fin 1) (fun _ => ss i) (ss i))
    (hR : ∀ i, (R i).toPlanarArcCode.toArcDiagram = ArcDiagram.radial (ss i).length) :
    D.IsSubst R (Equiv.sigmaUnique ι fun _ => Fin 1) D := by
  refine ⟨?_, _, PlanarArcCode.isGluing_radialInGlue D.toPlanarArcCode
    (fun i => (R i).toPlanarArcCode) hR, fun e r => ⟨?_, ?_⟩⟩
  · rw [show (fun i => (R i).toPlanarArcCode.toArcDiagram) =
      fun i => ArcDiagram.radial (ss i).length from funext hR]
    exact (ArcDiagram.reindex_subst_radial D.toPlanarArcCode.toArcDiagram).symm
  · rintro ⟨l, rfl, rfl⟩
    exact Or.inl ⟨l, congrFun Sym2.map_id' (D.toPlanarArcCode.sides l), rfl⟩
  · rintro (⟨l, rfl, rfl⟩ | ⟨i, l, -⟩ | ⟨i, p, h, -⟩)
    · exact ⟨l, (congrFun Sym2.map_id' (D.toPlanarArcCode.sides l)).symm, rfl⟩
    · have hl : (R i).toPlanarArcCode.toArcDiagram.loops = 0 :=
        congrArg ArcDiagram.loops (hR i)
      exact absurd l.2 (by omega)
    · rw [show (fun i => (R i).toPlanarArcCode.toArcDiagram) =
        fun i => ArcDiagram.radial (ss i).length from funext hR] at h
      exact absurd h
        (PlanarArcCode.not_onSubstLoop_radial_right D.toPlanarArcCode.toArcDiagram i p)

end RadialInside

end OrientedPlanarArcCode

namespace OrientedPlanarArcDiagram

section RadialOutside

variable {s : List Bool} {κ : Type} [Fintype κ] [DecidableEq κ] {ts : κ → List Bool}

/-- Placing an oriented planar arc diagram into the hole of the radial diagram gives the
diagram back: the radial diagram is a unit for placing oriented diagrams into holes. -/
theorem isSubst_radial (R : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s)
    (hR : R.toArcDiagram = ArcDiagram.radial s.length) (D : OrientedPlanarArcDiagram κ ts s) :
    R.IsSubst (fun _ => D) (Equiv.uniqueSigma fun _ : Fin 1 => κ) D := by
  obtain ⟨r, rfl⟩ := R.exists_mk
  obtain ⟨d, rfl⟩ := D.exists_mk
  exact ⟨r, fun _ => d, d, rfl, fun _ => rfl, rfl, OrientedPlanarArcCode.isSubst_radial r hR d⟩

end RadialOutside

section RadialInside

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- Placing radial diagrams into all the holes of an oriented planar arc diagram gives the
diagram back: the radial diagrams are units for placing oriented diagrams into holes. -/
theorem isSubst_radial_right (D : OrientedPlanarArcDiagram ι ss s)
    (R : ∀ i, OrientedPlanarArcDiagram (Fin 1) (fun _ => ss i) (ss i))
    (hR : ∀ i, (R i).toArcDiagram = ArcDiagram.radial (ss i).length) :
    D.IsSubst R (Equiv.sigmaUnique ι fun _ => Fin 1) D := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  choose r hr using fun i => (R i).exists_mk
  obtain rfl : (fun i => OrientedPlanarArcDiagram.mk (r i)) = R := funext hr
  exact ⟨d, r, d, rfl, fun _ => rfl, rfl, OrientedPlanarArcCode.isSubst_radial_right d r hR⟩

end RadialInside

end OrientedPlanarArcDiagram

end BarNatan

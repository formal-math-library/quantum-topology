import Canon.CobordismSingularities.Cone
import Canon.Lemmas.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple

/-!
# A wall with a smoothed frame

The datum of domain walls has one kind of singular point, with two points as link.  The standard
frame there carries the smoothing by the coordinates of the cone on the link.  Its fibre and the
strata and the wall of the cone at it are non-empty, in every dimension.

## Main results

* `CobordismSingularities.WallExample.cone_eq`: the cone is the image of the cone on the link.
* `CobordismSingularities.WallExample.cone_top_nonempty`: the cone has a singular point.
* `CobordismSingularities.WallExample.cone_wall_nonempty`: the wall of the cone over it has points.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities.WallExample

variable (d : ℕ)

/-- The standard frame at the wall with the smoothing of the cone on the link. -/
noncomputable abbrev smoothFrame : (wallDatum d).toStructured.smoothFrames _⦋0⦌ :=
  (wallDatum d).linkFrame PUnit.unit

/-- The link of the wall has a point. -/
theorem link_nonempty : ((wallDatum d).link 0 PUnit.unit 0).Nonempty := by
  obtain ⟨⟨t, u⟩, ht, -⟩ := exists_linkTime (d + 1) 0
  obtain rfl : u = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  obtain ⟨z, hz, -⟩ := wallDatum_exists_point true ht 0
  exact ⟨z, hz⟩

/-- The cone at the smoothed frame is the image of the cone on the link. -/
theorem cone_eq :
    (wallDatum d).toStructured.cone (smoothFrame d) =
      (wallDatum d).toStructuredTuple ((wallDatum d).cone PUnit.unit) :=
  ((wallDatum d).toStructuredTuple_cone PUnit.unit).symm

/-- The cone at the smoothed frame has a singular point. -/
theorem cone_top_nonempty :
    (((wallDatum d).toStructured.cone (smoothFrame d)).1.2.1
      (Fin.last 1) (0 : Fin 1)).Nonempty := by
  rw [cone_eq]
  refine ⟨((((0 : ℕ → ℝ), ((fun _ => 1 / 2 : Fin (d + 1) → ℝ), ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (0 : Fin (d + 1) → ℝ))),
    ⟨WithTopology.toTopology ⊥ PUnit.unit, vertexFrame (wallDatum d).length_le 0⟩),
    ((wallDatum d).coneGraphs_last PUnit.unit (0 : Fin 1)).symm.subset
      ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩⟩
  rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
  exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The cone at the smoothed frame has the half-interval times the points beside it. -/
theorem cone_bulk_nonempty :
    (((wallDatum d).toStructured.cone (smoothFrame d)).1.2.1 0 (0 : Fin 1)).Nonempty := by
  rw [cone_eq]
  obtain ⟨z, hz⟩ := link_nonempty d
  exact ⟨_, ((wallDatum d).coneGraphs_castSucc PUnit.unit 0 (0 : Fin 1)).symm.subset
    ⟨0, ⟨le_rfl, by norm_num⟩, linkGraph 0 0 z, ⟨z, hz, rfl⟩, rfl⟩⟩

/-- The cone at the smoothed frame has a wall at its singular point. -/
theorem cone_wall_nonempty :
    (((wallDatum d).toStructured.cone (smoothFrame d)).1.2.2 0 0 (0 : Fin 1)).Nonempty := by
  rw [cone_eq]
  obtain ⟨⟨t, u⟩, ht, -⟩ := exists_linkTime (d + 1) 0
  obtain rfl : u = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  obtain ⟨zE, hE, -, -, hv, -⟩ := wallDatum_exists_point true ht (linkDirection (d + 1) 0 0 0)
  let zS : (wallDatum d).toShape.Graph (Fin.last 1) 0 :=
    (((0, ((fun _ => 1 / 2), ExtSimplex.vertex 0)), (0, 0)),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, vertexFrame (wallDatum d).length_le 0⟩)
  have hS : zS ∈ ((wallDatum d).cone PUnit.unit).1.2 (Fin.last 1) 0 := by
    refine (Set.ext_iff.1 ((wallDatum d).coneGraphs_last PUnit.unit 0) zS).2 ?_
    refine ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩
    rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  exact ⟨((zS.1, (zE.1.1.1, zE.1.2.1)),
      productPoint 1 0 (zS.1.1.1, zS.1.2.1) (zE.1.1.1, zE.1.2.1)),
    SingularityShape.mem_productWalls.2 ⟨⟨zS, hS,
      (((zE.1.1.1, zE.1.2.1), (0, ⟨WithTopology.toTopology ⊥ PUnit.unit,
        (0 : EuclideanSpace ℝ (Fin (d + 1 - (0 + 1))))⟩)), zE.2),
      ⟨zE, hE, rfl, hv, rfl⟩, rfl, rfl⟩, rfl⟩⟩

end CobordismSingularities.WallExample

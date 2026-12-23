/-
The action of planar arc diagrams on the spaces of tangle diagrams and of tangles: values.
-/
import Canon.BarNatan.TangleSpaceAct
import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.TangleActRadial
import Canon.Lemmas.BarNatan.TangleSpaceMk

/-!
# The action of planar arc diagrams on the tangle spaces: values

The map `BarNatan.TangleSpace.act` that a planar arc diagram determines on the spaces of tangle
diagrams and of tangles is defined through chosen diagrams and a chosen record.  This file
proves that nothing depends on the choices: on the points drawn by given diagrams, for a given
record of the planar arc diagram, the value is drawn by any result of placing the diagrams into
the holes of the record.

## Main results

* `BarNatan.TangleSpace.act_inl_mk`: the value of the map of a planar arc diagram without
  directions on the points drawn by tangle diagrams, for diagrams and for tangles.
* `BarNatan.TangleSpace.act_inr_mk`: the value of the map of an oriented planar arc diagram on
  the points drawn by oriented tangle diagrams, for diagrams and for tangles.
* `BarNatan.TangleSpace.act_inl_radial`, `BarNatan.TangleSpace.act_inr_radial`: the radial
  diagrams act as identities.
* `BarNatan.TangleSpace.act_inl_mk_toTangleDiagram`: forgetting the directions carries the map of
  an oriented planar arc diagram to the map of the diagram without directions.
-/

namespace BarNatan

namespace TangleSpace

variable {moves : Bool} {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- On a planar arc diagram without directions the action is the map `actPlain`. -/
theorem act_inl (D : PlanarArcDiagram (Fin d) ks k) (x : ∀ i, TangleSpace moves (Sum.inl (ks i))) :
    act moves (Sum.inl ⟨ks, k, D⟩) x = actPlain moves D x :=
  rfl

/-- On an oriented planar arc diagram the action is the map `actOriented`. -/
theorem act_inr (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (x : ∀ i, TangleSpace moves (Sum.inr (ss i))) :
    act moves (Sum.inr ⟨ss, s, D⟩) x = actOriented moves D x :=
  rfl

/-- The map of an oriented planar arc diagram with a record `D`, on the points drawn by oriented
tangle diagrams `T i`, has as its value the point drawn by any result of placing the `T i` into
the holes of `D`: the value does not depend on the record, the diagrams and the numbering
chosen.  This holds for the spaces of diagrams and for the spaces of tangles. -/
theorem act_inr_mk {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) :
    act moves (Sum.inr ⟨ss, s, OrientedPlanarArcDiagram.mk D⟩)
        (fun i => mkOriented moves (T i)) = mkOriented moves U :=
  mkOriented_eq_of_isActOriented
    ((OrientedPlanarArcCode.isActOriented_composite _ _).of_iso
      (OrientedPlanarArcDiagram.mk_eq_mk_iff.1 (Quot.out_eq _))) h fun _ => Quot.out_eq _

/-- The map of a planar arc diagram with a record `D`, on the points drawn by tangle diagrams
`T i`, has as its value the point drawn by any result of placing the `T i` into the holes of
`D`: the value does not depend on the record and the diagrams chosen.  This holds for the spaces
of diagrams and for the spaces of tangles. -/
theorem act_inl_mk {D : PlanarArcCode (Fin d) ks k} {T : ∀ i, TangleDiagram (ks i)}
    {U : TangleDiagram k} (h : D.IsPlacement T U) :
    act moves (Sum.inl ⟨ks, k, PlanarArcDiagram.mk D⟩) (fun i => mk moves (T i)) = mk moves U :=
  mk_eq_of_isPlacement
    ((Classical.choose_spec (PlanarArcCode.exists_isPlacement (Quot.out (PlanarArcDiagram.mk D))
      fun i => Quot.out (mk moves (T i)))).of_iso
      (PlanarArcDiagram.mk_eq_mk_iff.1 (Quot.out_eq _))) h fun _ => Quot.out_eq _

/-- The oriented radial diagrams act as identities, on diagrams and on tangles. -/
theorem act_inr_radial (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s)
    (hD : D.toArcDiagram = ArcDiagram.radial s.length) (x : TangleSpace moves (Sum.inr s)) :
    act moves (Sum.inr ⟨fun _ => s, s, D⟩) (fun _ => x) = x := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨T, rfl⟩ := exists_mkOriented_eq x
  obtain ⟨U, hU⟩ := D.exists_isActOriented fun _ => T
  exact (act_inr_mk hU).trans (mkOriented_eq_of_iso (hU.radial hD))

/-- The radial diagrams act as identities, on diagrams and on tangles. -/
theorem act_inl_radial (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) (x : TangleSpace moves (Sum.inl k)) :
    act moves (Sum.inl ⟨fun _ => k, k, D⟩) (fun _ => x) = x := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨T, rfl⟩ := exists_mk_eq x
  obtain ⟨U, hU⟩ := D.exists_isPlacement fun _ => T
  exact (act_inl_mk hU).trans (mk_eq_mk_of_iso (hU.radial hD))

/-- Forgetting the directions: if `U` is a result of placing oriented tangle diagrams `T i` into
the holes of an oriented planar arc diagram with a record `D`, then the planar arc diagram
without directions sends the diagrams without directions to the diagram of `U` without
directions. -/
theorem act_inl_mk_toTangleDiagram {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) :
    act moves (Sum.inl ⟨_, _, PlanarArcDiagram.mk D.toPlanarArcCode⟩)
        (fun i => mk moves (T i).toTangleDiagram) =
      mk moves U.toTangleDiagram :=
  act_inl_mk h.isPlacement

end TangleSpace

end BarNatan

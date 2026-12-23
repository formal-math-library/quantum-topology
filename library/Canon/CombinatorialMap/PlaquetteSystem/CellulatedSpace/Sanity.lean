/-
Tests for the space cellulated by a plaquette system.
-/
import Canon.CombinatorialMap.PlaquetteSystem.CellulatedSpace
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemSheets
import Canon.Lemmas.CombinatorialMap.ThetaCellulation

/-!
# Tests for cellulated spaces

* The boundaries of the faces of the theta graph cellulate the three-sphere
  (`nonempty_homeomorph_sphere`).
* In this cellulation the corners of two tetrahedra are the same point exactly when the flags
  have the same vertex, edge, disc or ball there (`mk_corner_eq_iff`): the subdivision has two,
  three, three and two vertices of the four kinds.
* Where both sheets of an edge, or a corner, carry several points, the neighbours are those
  of the order round the edge and along the loops (`change_sheetsSystem`,
  `change_doubleLinkedSystem`).
* The cellulated space is compact (`compactSpace_cellulatedSpace`), and empty without plaquettes
  (`isEmpty_cellulatedSpace`).
-/

namespace CombinatorialMapB

namespace CellulatedSpaceTest

open PlaquetteSystem ThetaSphere

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : Γ.PlaquetteSystem P)

/-- Property: there are finitely many tetrahedra, so the space is compact. -/
theorem compactSpace_cellulatedSpace : CompactSpace L.cellulatedSpace :=
  Quot.compactSpace

/-- Non-example: without plaquettes there is no tetrahedron. -/
theorem isEmpty_cellulatedSpace [IsEmpty P] : IsEmpty L.cellulatedSpace :=
  ⟨fun q => Quot.inductionOn (motive := fun _ => False) q fun a =>
    (L.cover a.1.1.1).exists.elim fun p _ => isEmptyElim p⟩

/-- In coordinates the changes of a flag of the theta cellulation are those of its vertex, of the
two sides next to a side of the hexagon, and of its ball. -/
theorem flagEquiv_change (i : Fin 4) (f : facialSystem.Flag) :
    flagEquiv (facialSystem.change i f) = flagChange i (flagEquiv f) := by
  have hE : ∀ g : facialSystem.Flag, facialSystem.otherEdge g =
      if h : (facialSystem.chord g.1.1).2.1 = false
      then (⟨facialSystem.chord g.1.1, h⟩, !g.2) else g := by
    intro g
    have hid : facialSystem.cornerStep = id := by
      funext y
      obtain ⟨⟨d, _ | _, top, j⟩, s⟩ := y
      · rfl
      · exact j.elim0
    have key : ∀ y : thetaSphere.SidePoint facialSystem.mid facialSystem.corner × Bool,
        y = (facialSystem.chord g.1.1, !g.2) →
          (if h : y.1.2.1 = false then ((⟨y.1, h⟩, y.2) : facialSystem.Flag) else g) =
            if h : (facialSystem.chord g.1.1).2.1 = false
            then (⟨facialSystem.chord g.1.1, h⟩, !g.2) else g := by
      rintro _ rfl
      rfl
    exact key _ (by rw [hid, Function.iterate_id]; rfl)
  fin_cases i
  · revert f; decide +kernel
  · change flagEquiv (facialSystem.otherEdge f) = _
    rw [hE]
    revert f; decide +kernel
  · revert f; decide +kernel
  · revert f; decide +kernel

/-- The point of a tetrahedron of the theta cellulation given in coordinates. -/
def point (x : FlagCoord) (t : stdSimplex ℝ (Fin 4)) : facialSystem.cellulatedSpace :=
  facialSystem.toCellulatedSpace (flagEquiv.symm x) t

/-- The point of a flag and coordinates. -/
theorem point_flagEquiv (f : facialSystem.Flag) (t : stdSimplex ℝ (Fin 4)) :
    point (flagEquiv f) t = Quot.mk _ ⟨f, t⟩ :=
  congrArg (fun x : facialSystem.Flag => Quot.mk _ (Sigma.mk x t)) (flagEquiv.symm_apply_apply f)

/-- Points on a facet are identified across it. -/
theorem point_flagChange {i : Fin 4} {t : stdSimplex ℝ (Fin 4)} (h : (t : Fin 4 → ℝ) i = 0)
    (x : FlagCoord) : point x t = point (flagChange i x) t :=
  Quot.sound ⟨i, flagEquiv.injective (by
    rw [flagEquiv_change, Equiv.apply_symm_apply, Equiv.apply_symm_apply]), rfl, h⟩

/-- The projection to the sphere. -/
noncomputable def toSphere :
    facialSystem.cellulatedSpace → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quot.lift (fun a => spherePosition (flagEquiv a.1) a.2) (by
    rintro ⟨f, s⟩ ⟨g, t⟩ ⟨i, rfl, rfl, h⟩
    change spherePosition (flagEquiv f) s = spherePosition (flagEquiv (facialSystem.change i f)) s
    rw [flagEquiv_change, spherePosition_flagChange h])

/-- The projection to the sphere is bijective. -/
theorem bijective_toSphere : Function.Bijective toSphere := by
  refine ⟨?_, fun p => ?_⟩
  · intro a b
    refine Quot.induction_on₂ a b ?_
    rintro ⟨f, s⟩ ⟨g, t⟩ h
    obtain ⟨rfl, hc⟩ := eq_of_spherePosition_eq (A := facialSystem.cellulatedSpace) h
    have := hc (fun x => point x s) fun i z hi => point_flagChange hi z
    exact (point_flagEquiv f s).symm.trans (this.trans (point_flagEquiv g s))
  · obtain ⟨x, t, h⟩ := exists_spherePosition_eq p
    exact ⟨point x t, (congrArg (spherePosition · t) (flagEquiv.apply_symm_apply x)).trans h⟩

/-- Example: the boundaries of the faces of the theta graph cellulate the three-sphere. -/
theorem nonempty_homeomorph_sphere :
    Nonempty (facialSystem.cellulatedSpace ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := compactSpace_cellulatedSpace facialSystem
  have hc : Continuous toSphere :=
    continuous_quot_lift _ (continuous_sigma fun f => continuous_spherePosition (flagEquiv f))
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_toSphere)⟩

/-- Value: the corners numbered `i` of two tetrahedra of the theta cellulation are the same point
exactly when their flags have the same entry `i`. -/
theorem mk_corner_eq_iff (i : Fin 4) (f g : facialSystem.Flag) :
    facialSystem.toCellulatedSpace f (tetrahedronCorner i) =
        facialSystem.toCellulatedSpace g (tetrahedronCorner i) ↔
      flagEntry i (flagEquiv f) = flagEntry i (flagEquiv g) := by
  classical
  constructor
  · intro h
    have h' := congrArg (Quot.lift (fun a : Σ _ : facialSystem.Flag, stdSimplex ℝ (Fin 4) =>
      if a.2 = tetrahedronCorner i then flagEntry i (flagEquiv a.1) else 0) ?_) h
    · simpa [toCellulatedSpace] using h'
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨j, rfl, rfl, hj⟩
    dsimp only
    split_ifs with hs
    · subst hs
      have hji : j ≠ i := fun e => by simp [e, tetrahedronCorner_apply_self] at hj
      rw [flagEquiv_change, flagEntry_flagChange j i hji]
    · rfl
  · intro h
    refine bijective_toSphere.1 (Subtype.ext ?_)
    simp only [toSphere, toCellulatedSpace, spherePosition, position_tetrahedronCorner, h]

/-- Value: where a loop passes a corner from the top to the bottom sheet, the flag along it at
the other edge keeps its side. -/
theorem change_linkedSystem (s : Bool) :
    linkedSystem.change 1 (⟨⟨0, false, true, ⟨0, Nat.one_pos⟩⟩, rfl⟩, s) =
      (⟨⟨1, false, false, ⟨0, Nat.one_pos⟩⟩, rfl⟩, s) := by
  change linkedSystem.otherEdge _ = _
  simp only [otherEdge]
  generalize hn : Nat.card (thetaSphere.SidePoint linkedSystem.mid linkedSystem.corner) = n
  obtain rfl : 8 = n := by
    rw [← hn, Nat.card_eq_fintype_card]
    decide +kernel
  revert s
  decide +kernel

/-- Value: round an edge with points on both sheets the last point of the top sheet is followed by
the last of the bottom sheet, and the first is preceded by the first. -/
theorem change_sheetsSystem :
    sheetsSystem.change 2 (⟨⟨0, false, true, ⟨0, Nat.one_pos⟩⟩, rfl⟩, true) =
        (⟨⟨0, false, false, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, true) ∧
      sheetsSystem.change 2 (⟨⟨0, false, true, ⟨0, Nat.one_pos⟩⟩, rfl⟩, false) =
        (⟨⟨0, false, false, ⟨0, Nat.two_pos⟩⟩, rfl⟩, false) := by
  constructor <;> rfl

/-- Value: two loops that pass a corner together keep their order there, so the first point of
the edge above is joined to the first of the edge below. -/
theorem change_doubleLinkedSystem (s : Bool) (i : Fin 2) :
    doubleLinkedSystem.change 1 (⟨⟨0, false, true, i⟩, rfl⟩, s) =
      (⟨⟨1, false, false, i⟩, rfl⟩, s) := by
  change doubleLinkedSystem.otherEdge _ = _
  simp only [otherEdge]
  generalize hn : Nat.card (thetaSphere.SidePoint doubleLinkedSystem.mid doubleLinkedSystem.corner) = n
  obtain rfl : 16 = n := by
    rw [← hn, Nat.card_eq_fintype_card]
    decide +kernel
  revert s i
  decide +kernel

end CellulatedSpaceTest

end CombinatorialMapB

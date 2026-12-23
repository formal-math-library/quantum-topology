/-
Surroundings that add nothing to a tangle diagram.
-/
import Canon.BarNatan.TangleIsotopy
import Canon.Lemmas.BarNatan.Assembly.Radial
import Canon.Lemmas.BarNatan.Assembly.Renaming

/-!
# Surroundings that add nothing

A planar arc diagram whose arcs run from its only hole to the boundary of the disk gives back every
tangle diagram that is placed into the hole.

## Main results

* `BarNatan.TangleContext.exists_trivial`: surroundings that add nothing.
-/

namespace BarNatan

/-- A planar arc diagram with one hole, for another name of the string along the hole. -/
theorem OrientedPlanarArcCode.exists_assembly {s s' : List Bool}
    (D : OrientedPlanarArcCode (Fin 1) (fun _ => s) s') {ss : Fin 1 → List Bool}
    (h : ss = fun _ => s) : ∃ D' : OrientedPlanarArcCode (Fin 1) ss s',
      ∀ (T : ∀ i, OrientedTangleDiagram (ss i)) (X : OrientedTangleDiagram s)
        (U : OrientedTangleDiagram s'), HEq (T 0) X → D'.Assembly T U →
          Nonempty (D.Assembly (fun _ => X) U) := by
  subst h
  refine ⟨D, fun T X U hX A => ?_⟩
  obtain rfl : T = fun _ => X := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact eq_of_heq hX
  exact ⟨A⟩

/-- **Surroundings that add nothing**: arcs run from the free hole to the boundary of the disk, and
every tangle diagram comes back, with its record relabelled. -/
theorem TangleContext.exists_trivial (s : List Bool) : ∃ E : TangleContext s s, E.holes = 0 ∧
    ∀ X : OrientedTangleDiagram s, ∃ e r π, X.IsRelabelling (E.fill X) e r π := by
  obtain ⟨R, hR⟩ := OrientedPlanarArcCode.exists_radial s
  obtain ⟨D, hD⟩ := R.exists_assembly (ss := withActiveString s Fin.elim0)
    (funext (Fin.cases rfl fun j => j.elim0))
  let E : TangleContext s s := ⟨0, Fin.elim0, D, fun j => j.elim0⟩
  refine ⟨E, rfl, fun X => ?_⟩
  obtain ⟨A⟩ := hD (withActive X E.piece) X (E.fill X) HEq.rfl
    (D.compositeAssembly (withActive X E.piece) (E.region X) (E.seam X) (E.isRegionGluing X))
  obtain ⟨S, -⟩ := (R.radialAssembly hR X).exists_renaming A fun _ => .refl X
  obtain ⟨π, h, -⟩ := S.exists_isRelabelling
  exact ⟨_, _, π, h⟩

end BarNatan

import Canon.Lemmas.DerivedGeometry.DGModule.AcyclicSurjectionLift
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.SemifreeLifting

/-!
# Lifting through resolutions

Maps out of semifree modules lift through acyclic surjections, so two semifree modules
with quasi-isomorphisms to one dg module are joined by a zigzag of quasi-isomorphisms of semifree
modules.

## Main results

* `DerivedGeometry.DGModule.exists_quasiIso_zigzag`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {V W : DGModule A}

/-- Two semifree modules with quasi-isomorphisms to one module are joined by a zigzag of
quasi-isomorphisms of semifree modules. -/
theorem exists_quasiIso_zigzag {L L' : SemifreeModule A} {a : L.toDGModule ⟶ W}
    {a' : L'.toDGModule ⟶ W} (ha : quasiIsomorphisms A a) (ha' : quasiIsomorphisms A a') :
    ∃ (T : SemifreeModule A) (l : L.toDGModule ⟶ T.toDGModule)
      (l' : L'.toDGModule ⟶ T.toDGModule), quasiIsomorphisms A l ∧ quasiIsomorphisms A l' := by
  obtain ⟨T, π, hπ⟩ := exists_semifree_resolution W
  obtain ⟨l, rfl⟩ := hπ.exists_lift a
  obtain ⟨l', rfl⟩ := hπ.exists_lift a'
  exact ⟨T, l, l', (quasiIsomorphisms A).of_postcomp _ _ hπ.quasiIsomorphisms ha,
    (quasiIsomorphisms A).of_postcomp _ _ hπ.quasiIsomorphisms ha'⟩

end DerivedGeometry.DGModule

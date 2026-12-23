import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory

/-!
# Orthogonality of connective and coconnective modules

In the homotopy category of modules over a semifree algebra there is at most one map from a
module without homology in negative degrees to one without homology in degrees `≥ 0`: this is the
orthogonality of the standard t-structure.

## Main results

* `DerivedGeometry.subsingleton_hoHom_of_homologyVanishes`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

open DGModule (homClass)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- There is at most one map in the homotopy category from a module without homology in negative
degrees to one without homology from degree zero on. -/
theorem subsingleton_hoHom_of_homologyVanishes {x y : (moduleCategory R) _⦋0⦌}
    (hx : ∀ a, ∀ i : ℤ, i < 0 →
      ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes i)
    (hy : ∀ a, ∀ i : ℤ, 0 ≤ i →
      ((tupleOf ((moduleCategoryIncl R).app _ y)).obj a).toDGModule.HomologyVanishes i) :
    Subsingleton (SSet.hoObj x ⟶ SSet.hoObj y) := by
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject y
  refine ⟨fun g g' => ?_⟩
  obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge g
  obtain ⟨c', rfl⟩ := exists_homMk_chainMapEdge g'
  refine homMk_chainMapEdge_eq_iff.2 (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
  exact SemifreeModule.homCycles_le_homBoundaries (IsSemifree.deg_eq_bot R.2)
    (hx (⟨0, Nat.one_pos⟩ : Fin 1)) (hy (⟨0, Nat.one_pos⟩ : Fin 1)) (c - c').2

end DerivedGeometry

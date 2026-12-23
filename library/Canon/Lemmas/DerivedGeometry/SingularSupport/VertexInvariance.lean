import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick

/-!
# Coherence with prescribed support is invariant under isomorphisms

In the infinity-category of modules over a semifree algebra a vertex is coherent with singular
support in `N` exactly when the semifree module it names is.  The maps of the homotopy category
are homotopy classes of chain maps, so this property passes to retracts and isomorphic objects.

## Main results

* `DerivedGeometry.isCoherentWithSupport_moduleObject_iff`
* `DerivedGeometry.IsCoherentWithSupport.of_retract`: retracts in the homotopy category.
* `DerivedGeometry.IsCoherentWithSupport.of_iso`: isomorphic objects.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {N : Set (PrimeSpectrum (DG.SingularityRing R.1))}

/-- A module is coherent with support in `N` as a vertex of the family exactly when it is so as a
semifree module. -/
theorem isCoherentWithSupport_moduleObject_iff (P : SemifreeModule R.1.obj) :
    haveI : Fact (IsSemifree R.1) := ⟨R.2⟩
    IsCoherentWithSupport R N ((moduleCategoryIncl R).app _ (moduleObject R P)) ↔
      P.toDGModule.IsCoherent ∧ DG.mapSupport P ⊆ N :=
  Iff.trans ⟨fun ⟨_, h⟩ => h ⟨0, Nat.one_pos⟩, fun h => ⟨rfl, fun _ => h⟩⟩
    DG.isCoherent_and_singularSupport_subset_iff

variable [Algebra ℚ k]

/-- A retract, in the homotopy category, of a coherent module with support in `N` is one. -/
theorem IsCoherentWithSupport.of_retract {x y : (moduleCategory R) _⦋0⦌}
    (hy : IsCoherentWithSupport R N ((moduleCategoryIncl R).app _ y))
    (i : SSet.hoObj x ⟶ SSet.hoObj y) (r : SSet.hoObj y ⟶ SSet.hoObj x) (h : i ≫ r = 𝟙 _) :
    IsCoherentWithSupport R N ((moduleCategoryIncl R).app _ x) := by
  have : Fact (IsSemifree R.1) := ⟨R.2⟩
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject y
  rw [isCoherentWithSupport_moduleObject_iff] at hy ⊢
  obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge i
  obtain ⟨d, rfl⟩ := exists_homMk_chainMapEdge r
  have h₀ := homMk_chainMapEdge_eq_iff.1
    ((homMk_chainMapEdge_comp c d).symm.trans (h.trans homMk_chainMapEdge_id.symm))
  have h' : DGModule.homComp (add_zero (0 : ℤ)) (DGModule.homClass d) (DGModule.homClass c) =
      DGModule.homId P.toDGModule :=
    (DGModule.homComp_homClass _ _ _).trans h₀
  obtain ⟨hQ, hN⟩ := hy
  have hP : P.toDGModule.IsCoherent := hQ.of_retract (add_zero 0) c d h'
  exact ⟨hP, (DG.mapSupport_subset_of_retract (add_zero 0) _ _ h').trans hN⟩

/-- An object isomorphic to a coherent module with support in `N` is one. -/
theorem IsCoherentWithSupport.of_iso {x y : (moduleCategory R) _⦋0⦌}
    (e : SSet.hoObj x ≅ SSet.hoObj y)
    (hy : IsCoherentWithSupport R N ((moduleCategoryIncl R).app _ y)) :
    IsCoherentWithSupport R N ((moduleCategoryIncl R).app _ x) :=
  hy.of_retract e.hom e.inv e.hom_inv_id

end DerivedGeometry

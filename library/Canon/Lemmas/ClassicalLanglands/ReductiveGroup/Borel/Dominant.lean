import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic

/-!
# Dominant cocharacters of a reductive group

## Main result

* `HopfAlgebra.BorelTorus.isDominant_of_simpleRoots`: dominance is tested on the simple roots.
-/

universe u

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X}

/-- A cocharacter of a reductive group is dominant if it is not negative on the simple roots. -/
theorem isDominant_of_simpleRoots (hH : IsReductive k H) {l : X →+ ℤ}
    (h : ∀ α ∈ P.simpleRoots, 0 ≤ l α) : P.IsDominant l := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  rw [F.simpleRoots_eq hb, Set.forall_mem_image] at h
  rw [IsDominant, F.positiveRoots_eq hb, Set.forall_mem_image]
  exact fun i hi ↦ hi.induction_on_add h fun i j m hm hi hj ↦ by
    rw [hm, map_add]
    exact add_nonneg hi (h hj)

end HopfAlgebra.BorelTorus

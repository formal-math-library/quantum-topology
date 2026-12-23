import Canon.AltlandZirnbauer.Crystalline

/-!
# The lattice of a crystallographic symmetry group

* `AltlandZirnbauer.CrystallographicSymmetry.range_vector_eq_setOf`: the lattice consists of the
  translations by elements without a sign.
-/

namespace AltlandZirnbauer.CrystallographicSymmetry

variable {d : ℕ} (C : CrystallographicSymmetry d)

/-- **The lattice of a crystallographic symmetry group is determined by the action**: it consists of
the translations by elements with `φ = c = 1`, so of all translations for a space group, where no
element has a sign. -/
theorem range_vector_eq_setOf : Set.range C.vector = {v | ∃ g, C.lattice.antiunitary g = 1 ∧
    C.lattice.hamiltonian g = 1 ∧ ∀ x, C.isometry g x = x + v} :=
  Set.ext fun _ => ⟨fun ⟨n, hn⟩ => ⟨n, C.lattice.antiunitary_translation n n.2,
    C.lattice.hamiltonian_translation n n.2, fun x => hn ▸ C.isometry_translation n x⟩,
    fun ⟨g, hφ, hc, hg⟩ => C.exists_vector_eq g _ hg hφ hc⟩

end AltlandZirnbauer.CrystallographicSymmetry

import Canon.Lemmas.KhovanovRozansky.InducedMap
import Canon.Lemmas.KhovanovRozansky.MatchedMaps

/-!
# Classes of marked diagrams

The cycles of the complex of a marked link diagram and those among them that are zero in its
homology, for the tests of the maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

variable (n : ℕ)

section MarkedClasses

open scoped DirectSum

variable (n : ℕ) {X Y : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (ε : ZMod 2) (i j : ℤ)

/-- The cycles of a marked diagram in one tridegree. -/
def markedCycles : Submodule ℚ (m.Chain n) where
  carrier := {v | m.IsCycle n ε i j v}
  zero_mem' := ⟨fun γ a ha => by simp at ha, map_zero _, by rw [map_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro u v ⟨t, d, b⟩ ⟨t', d', b'⟩
    refine ⟨?_, by rw [map_add, d, d', add_zero], by rw [map_add]; exact add_mem b b'⟩
    simpa using DiscMatching.hasTridegree_sub_smul t t' (-1)
  smul_mem' := by
    rintro c v ⟨t, d, ⟨u, hu⟩⟩
    exact ⟨hasTridegree_rat_smul n t c, by rw [LinearMap.map_smul_of_tower, d, smul_zero],
      c • u, by rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hu]⟩

/-- Those that are sums of an image of each differential. -/
def markedBoundaries : Submodule ℚ (markedCycles n m ε i j) where
  carrier := {v | ∃ x z, m.HasTridegree n ε (i - 1) j z ∧ m.factorDifferential n z = 0 ∧
    v.1 = m.factorDifferential n x + m.edgeDifferential n z}
  zero_mem' := ⟨0, 0, fun γ a ha => by simp at ha, map_zero _, by simp⟩
  add_mem' := by
    rintro u v ⟨x, z, t, d, e⟩ ⟨x', z', t', d', e'⟩
    refine ⟨x + x', z + z', by simpa using DiscMatching.hasTridegree_sub_smul t t' (-1),
      by rw [map_add, d, d', add_zero], ?_⟩
    rw [Submodule.coe_add, e, e', map_add, map_add]
    abel
  smul_mem' := by
    rintro c v ⟨x, z, t, d, e⟩
    exact ⟨c • x, c • z, hasTridegree_rat_smul n t c,
      by rw [LinearMap.map_smul_of_tower, d, smul_zero],
      by rw [Submodule.coe_smul, e, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
        smul_add]⟩

end MarkedClasses

end KhovanovRozansky.Test

end

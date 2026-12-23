import Canon.GroupTheory.Coxeter.Graph
import Mathlib.Tactic.NormNum

namespace CoxeterGraphWidening.ThreeArm

/-- Fact (1): the three-armed graph with `(p, q, r) = (5, 3, 2)` has `5 + 3 + 2 - 2 = 8`
vertices.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14, p. 17.
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem card_threeArmVertex_five_three_two :
    Fintype.card (CoxeterMatrix.ThreeArmVertex 5 3 2) = 8 := by
  decide

/-- Fact (1): in `threeArm 5 3 2` the centre is joined to the first vertex of arm `0`
(`m = 3`), and the first two vertices of arm `0` are joined.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14, p. 17.
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem threeArm_five_three_two_edges :
    CoxeterMatrix.threeArm 5 3 2 none (some ⟨0, ⟨0, by decide⟩⟩) = 3 ∧
      CoxeterMatrix.threeArm 5 3 2 (some ⟨0, ⟨0, by decide⟩⟩) (some ⟨0, ⟨1, by decide⟩⟩) = 3 := by
  refine ⟨?_, ?_⟩
  · simp [CoxeterMatrix.threeArm, CoxeterMatrix.ofSimpleGraph, CoxeterMatrix.threeArmGraph]
  · simp [CoxeterMatrix.threeArm, CoxeterMatrix.ofSimpleGraph, CoxeterMatrix.threeArmGraph]
    decide

/-- Fact (1): in `threeArm 5 3 2` the first vertex of arm `1` and the first vertex of arm `2`
are not joined (`m = 2`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14, p. 17.
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem threeArm_five_three_two_arms :
    CoxeterMatrix.threeArm 5 3 2 (some ⟨1, ⟨0, by decide⟩⟩) (some ⟨2, ⟨0, by decide⟩⟩) = 2 := by
  simp [CoxeterMatrix.threeArm, CoxeterMatrix.ofSimpleGraph, CoxeterMatrix.threeArmGraph]
  exact fun h ↦ absurd (congrArg Sigma.fst h) (by decide)

/-- Fact (2): the source's hypothesis fails at `(5, 3, 2)`: `1/5 + 1/3 + 1/2 ≠ 1`, though
`5 ≥ 3 ≥ 2 ≥ 1`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14, p. 17.
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem five_three_two_not_affine :
    (5 : ℕ) ≥ 3 ∧ (3 : ℕ) ≥ 2 ∧ (2 : ℕ) ≥ 1 ∧ (1 / 5 + 1 / 3 + 1 / 2 : ℚ) ≠ 1 := by
  norm_num

/-- The triples of `affineE₆`, `affineE₇`, `affineE₈`: `(3, 3, 3)`, `(4, 4, 2)`, `(6, 3, 2)` satisfy
`1/p + 1/q + 1/r = 1`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14, p. 17.
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem printed_cases_affine :
    (1 / 3 + 1 / 3 + 1 / 3 : ℚ) = 1 ∧ (1 / 4 + 1 / 4 + 1 / 2 : ℚ) = 1 ∧
      (1 / 6 + 1 / 3 + 1 / 2 : ℚ) = 1 := by
  norm_num

end CoxeterGraphWidening.ThreeArm

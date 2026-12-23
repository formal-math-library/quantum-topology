/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowDegrees

/-!
# The product of the strands of a row

Along a row of a page the degrees at the two ends differ by the product of the strands between.

## Main results

* `FieldTheoryResults.SurgeryHQFT.mul_eq_prod_strandDegree_mul`: the product.
-/

open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The product of the strands of a row takes its right end to its left end. -/
theorem mul_eq_prod_strandDegree_mul {G : Type*} [Group G] {ι : Type} {d : ι → G}
    {r : BookPage.Rim G} {last : G} : ∀ {l : List (BookPage.Block G ι)} {u ut : G},
    BookPage.IsRowFrom d r last u ut l →
      u * ut = ((BookPage.legs l).map (strandDegree d)).prod * (r.bg * r.gt)
  | [], u, ut, ⟨hu, ht, _⟩ => by simp [BookPage.legs, hu, ht, mul_assoc]
  | s :: l, u, ut, ⟨hu, ht, ht', h⟩ => by
    have ih := mul_eq_prod_strandDegree_mul h
    rw [hu, mul_assoc, ← ht, ht', BookPage.legs, List.map_cons, List.map_cons, List.prod_cons,
      mul_assoc (strandDegree d _), ← BookPage.legs, ← ih]
    simp [strandDegree, mul_assoc]

end FieldTheoryResults.SurgeryHQFT

end

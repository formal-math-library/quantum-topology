/-
Folded products and products of regions for a family of modular categories.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.RegionProduct
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple
import Canon.TensorCat.Modular

/-!
# The categories of a family of theories with surface defects exist

For a family of modular categories every pair has a folded product and every finite sequence a
product of the categories of regions, by the constructed Deligne products.

## Main results

* `DefectTQFT.RTDefect.nonempty_foldedProduct_of_isModular`: folded products of two members.
* `DefectTQFT.RTDefect.nonempty_regionProduct_of_isModular`: products of finitely many members.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
  [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- Any two members of a family of modular categories have a folded product. -/
theorem nonempty_foldedProduct_of_isModular (hθ : ∀ i, IsModular k (θ i)) (i j : ι) :
    Nonempty (FoldedProduct k (θ i) (θ j)) :=
  ⟨constructedFoldedProduct (hθ i).1.2.1 (hθ j).1.2.1 (.of_isFusion (hθ i).1.1)
    (.of_isFusion (hθ j).1.1)⟩

/-- Finitely many members of a family of modular categories have a product of regions. -/
theorem nonempty_regionProduct_of_isModular (hθ : ∀ i, IsModular k (θ i)) {n : ℕ}
    (f : Fin n → ι) : Nonempty (RegionProduct k fun a => θ (f a)) :=
  ⟨constructedRegionProduct (fun a => (hθ (f a)).1.2.1)
    fun a => .of_isFusion (hθ (f a)).1.1⟩

end DefectTQFT.RTDefect

end

/-
Placed operators are multilinear.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotMarks

/-!
# Sums of placed operators

A placement of several operators is a multilinear map of them, so placed sums are sums of the
placed operators over all choices of summands.  With `isSlotPlacement_windowsOp` this applies to
operators on separated windows of slots.

## Main definitions

* `FieldTheoryResults.Orbifold.IsSlotPlacement.multilinearMap`: a placement as a multilinear map.

## Main results

* `FieldTheoryResults.Orbifold.IsSlotPlacement.map_sum_smul`: placed weighted sums.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {k : Type w} [Field k]
  [Preadditive C] [Linear k C] {n r : ℕ} {g : Fin r → ℕ} {slot : ∀ i, Fin (g i) → Fin n}
  {op : ∀ W : Fin n → C,
    (∀ i, slotsObj (fun j => W (slot i j)) ⟶ slotsObj fun j => W (slot i j)) →
      (slotsObj W ⟶ slotsObj W)}

/-- A placement, as a multilinear map of the operators. -/
def IsSlotPlacement.multilinearMap (hop : IsSlotPlacement k slot op) (W : Fin n → C) :
    MultilinearMap k
      (fun i => slotsObj (fun j => W (slot i j)) ⟶ slotsObj fun j => W (slot i j))
      (slotsObj W ⟶ slotsObj W) where
  toFun := op W
  map_update_add' {inst} f i x y := by
    cases Subsingleton.elim inst (instDecidableEqFin r)
    exact hop.map_update_add W f i x y
  map_update_smul' {inst} f i c x := by
    cases Subsingleton.elim inst (instDecidableEqFin r)
    exact hop.map_update_smul W f i c x

/-- **Placed sums**: weighted sums placed are the sums over all choices of the placed summands,
weighted with the products of the weights. -/
theorem IsSlotPlacement.map_sum_smul (hop : IsSlotPlacement k slot op) (W : Fin n → C)
    {ι : Fin r → Type*} [∀ i, Fintype (ι i)] (c : ∀ i, ι i → k)
    (f : ∀ i, ι i → (slotsObj (fun j => W (slot i j)) ⟶ slotsObj fun j => W (slot i j))) :
    op W (fun i => ∑ x, c i x • f i x) =
      ∑ x : ∀ i, ι i, (∏ i, c i (x i)) • op W fun i => f i (x i) := by
  classical
  exact ((hop.multilinearMap W).map_sum fun i x => c i x • f i x).trans
    (Finset.sum_congr rfl fun x _ => (hop.multilinearMap W).map_smul_univ _ _)

end FieldTheoryResults.Orbifold

end

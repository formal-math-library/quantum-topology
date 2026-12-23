/-
Lines between like transparent walls.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.TransparentLine

/-!
# Lines between like transparent walls

Any object of a region labels a line over `n` transparent walls.  Its turn by one wall can be any
automorphism whose power `n` is the twist.

## Main definitions

* `DefectTQFT.RTDefect.unitLine P E r n h ρ hρ`: this line.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.RTDefect

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

attribute [local instance] FrobeniusObj.instTensorUnit regionPivotal

/-- The line of an object over `n` transparent walls in the region `r`, which turns by one wall
by `ρ`. -/
def unitLine (r : ι) (n : ℕ)
    (h : IsRibbon (regionProduct E (loopRegions fun _ : Fin (n + 1) => r)).twist)
    {M : (regionProduct E (loopRegions fun _ : Fin (n + 1) => r)).carrier} (ρ : Aut M)
    (hρ : ρ ^ n = (regionProduct E (loopRegions fun _ : Fin (n + 1) => r)).twist.app M) :
    LineLabel P E where
  size := n
  region _ := r
  region_last := rfl
  wall _ := transparentWall P (mem_loopRegions _ 0) (mem_loopRegions _ 0)
  sign _ := 1
  source_wall _ := rfl
  target_wall _ := rfl
  isRibbon := h
  multimodule := .ofUnits (fun _ => isIso_one_transparent P E h _ _ _) M (fun p _ _ => ρ ^ p)
    (fun _ _ => pow_zero ρ)
    (fun p q _ _ _ _ _ _ => (congrArg (ρ ^ ·) (add_comm p q)).trans (pow_add ρ q p)) fun _ _ => hρ

end DefectTQFT.RTDefect

end

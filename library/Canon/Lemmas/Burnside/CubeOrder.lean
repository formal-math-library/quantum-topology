import Canon.Burnside.Cube

/-!
# The order of the cube category

The cube category is the category of a partial order on the vertices of the cube, in which
`v ≤ w` means that there is a morphism from `v` to `w`. The order is not an instance: the files
that apply lemmas on partial orders to the cube category make it a local one.
-/

namespace Burnside

/-- The order on the vertices of the cube whose category is the cube category `2^n`: here
`v ≤ w` means that there is a morphism from `v` to `w`, that is, that `w` is coordinatewise at
most `v`. It is the reverse of the coordinatewise order. -/
@[reducible]
def Cube.homOrder (n : ℕ) : PartialOrder (Cube n) where
  le v w := ∀ i, w.vertex i ≤ v.vertex i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ i := (h₂ i).trans (h₁ i)
  le_antisymm v w h₁ h₂ := by
    obtain ⟨v⟩ := v
    obtain ⟨w⟩ := w
    exact congrArg Cube.mk (funext fun i => le_antisymm (h₂ i) (h₁ i))

end Burnside

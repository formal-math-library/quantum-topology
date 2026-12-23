import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Iterated comultiplication

The maps `Δ^[n] : H ⟶ H^{⊗n}` of a comonoid object `H` of a monoidal category, defined by
recursion on the number `n` of outputs.
-/

universe v u

namespace CategoryTheory.ComonObj

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The `n`-fold tensor power of an object `H`, bracketed to the left: `H^{⊗0}` is the unit object
and `H^{⊗(n+1)} = H^{⊗n} ⊗ H`. -/
def tensorPower (H : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => tensorPower H n ⊗ H

/-- The iterated comultiplication `Δ^[n] : H ⟶ H^{⊗n}` with `n` outputs of a comonoid object `H`
of a monoidal category: `Δ^[0]` is the counit `ε`, and `Δ^[n+1] = (Δ^[n] ⊗ id) ∘ Δ`.
A Hopf algebra over a commutative ring `k` is a comonoid object of the category of `k`-modules
with the tensor product over `k`, and an `h`-adically complete one is a comonoid object for the
completed tensor product; only the comultiplication and the counit enter.
See more: habiro-unified-wrt p.9
Convention: `H^{⊗(n+1)}` is the object `H^{⊗n} ⊗ H` itself and `H^{⊗0}` the unit object, so `Δ^[1]` lands in `𝟙 ⊗ H`, which the left unitor identifies with `H`. -/
def iteratedComul (H : C) [ComonObj H] : ∀ n : ℕ, H ⟶ tensorPower H n
  | 0 => ε
  | n + 1 => Δ ≫ iteratedComul H n ▷ H

end CategoryTheory.ComonObj

/-
The cells of the oriented bordism bicategory.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.Bordism.BordismBicatCells

/-!
# The cells of the oriented bordism bicategory

Each cell of the symmetric monoidal bicategory `BordismB.BordismBicat m` is its own manifold,
bordism or class of bordisms, so the identity maps are a strict symmetric monoidal homomorphism.
Notions that are defined along such a homomorphism (`BordismB.MonoidalCells`) have their meaning in
`BordismB.BordismBicat m` itself through this one.

## Main results

* `BordismB.BordismBicat.monoidalCells m`: this homomorphism.
-/

open CategoryTheory Bicategory

namespace BordismB.BordismBicat

/-- The identity maps of the oriented bordism bicategory are a strict symmetric monoidal
homomorphism. -/
theorem monoidalCells (m : ℕ) :
    MonoidalCells m (BordismBicat m) (fun X => X) (fun f => f) (fun η => η) :=
  ⟨Oriented.CobBicat.bicategoryCells m, fun _ _ => rfl, rfl, fun _ _ => .rfl, fun _ _ => .rfl,
    fun _ _ => .rfl, fun _ _ _ _ => .rfl, fun _ _ _ => ⟨.rfl, .rfl, .rfl, .rfl⟩,
    fun _ _ _ => .rfl, fun _ _ _ _ => .rfl, fun _ => ⟨.rfl, .rfl, .rfl, .rfl⟩, fun _ => .rfl,
    fun _ => ⟨.rfl, .rfl, .rfl, .rfl⟩, fun _ => .rfl, fun _ _ => ⟨.rfl, .rfl, .rfl⟩,
    fun _ _ => ⟨.rfl, .rfl, .rfl, .rfl⟩, fun _ _ => .rfl, fun _ _ _ => ⟨.rfl, .rfl⟩,
    fun _ _ => .rfl⟩

end BordismB.BordismBicat

/-
The algebra map of the surface with boundary induced by the quantum Frobenius.
-/
import Canon.ChainFactorization.CharacterVariety
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopLift

/-!
# The map induced by the quantum Frobenius exists and is central

On pulled back objects the coefficients of the loop matrices come from one algebra map out of
`O(G ^ (2 g))`, which is the map that the quantum Frobenius induces.

* `ChainFactorization.exists_isFrobeniusMap_range_le_center_of_bicharacter`: the map, with central
  values.
-/

open QuantumGroup

noncomputable section

namespace ChainFactorization

open ClassicalCharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  (hq : G.IsFrobeniusOrder q)
include hq

/-- **The map induced by the quantum Frobenius exists, and its values are central.** -/
theorem exists_isFrobeniusMap_range_le_center_of_bicharacter
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) :
    ∃ Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g,
      IsFrobeniusMap D g Fr ∧ Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g) := by
  obtain ⟨Fr, hZ, h⟩ := exists_framedMap_range_le_center hq hD (g := g)
    (Sum.elim SurfaceLoop.b SurfaceLoop.aInv)
  exact ⟨Fr, ⟨hq, fun V _ n v φ => ⟨h (.inl n) V v φ, h (.inr n) V v φ⟩⟩, hZ⟩

/-- The same when the root of `q` has `ℓ`-th power one. -/
theorem exists_isFrobeniusMap_range_le_center (hr : D.qRoot ^ orderOf q = 1) :
    ∃ Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g,
      IsFrobeniusMap D g Fr ∧ Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g) :=
  exists_isFrobeniusMap_range_le_center_of_bicharacter hq (RibbonDatum.bicharacter_nsmul_left hr)

end ChainFactorization

end

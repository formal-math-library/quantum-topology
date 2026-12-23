/-
The arithmetic of the guts formula.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.AlgebraicTopology.NegEulerCharacteristic

/-!
# The guts formula from its four ingredients

For a cut exterior with `v` state circles, `c` crossings and `e` edges of the reduced state graph,
the Euler characteristic of the guts, the Euler characteristic of the cut exterior and the two
bounds on the complex discs of spanning families give `χ₋(guts) + m = e - v`.

## Main result

* `SkeinStructure.Guts.exists_isLeastComplexDiscs_add_eq`
-/

open Set AlgebraicTopology Manifold3

namespace SkeinStructure.Guts

universe u

variable {X : Type u} [TopologicalSpace X] {P C : Set X} {𝓛 : Set (Set X)} {v c e : ℤ}

/-- If the guts have `χ₋ = χ(B) - χ(X)` with `χ(X) = v - c`, and `-χ(B) - (c - e)` is a lower
bound for the complex discs of the spanning families of `B` which one of them attains, then that
number is the least number of complex discs and `χ₋(guts) + m = e - v`. -/
theorem exists_isLeastComplexDiscs_add_eq (hC : IsCharacteristicSubmanifold P C)
    (hguts : (negEulerCharacteristic ↥(guts hC) : ℤ) =
      eulerCharacteristic ↥(intervalBundlePart P C) - eulerCharacteristic X)
    (hX : eulerCharacteristic X = v - c)
    (hlow : ∀ 𝓔 : Finset (Set X), Spans P (intervalBundlePart P C) 𝓔 →
      -eulerCharacteristic ↥(intervalBundlePart P C) - (c - e) ≤
        ((complexDiscs P 𝓛 (𝓔 : Set (Set X))).ncard : ℤ))
    (hup : ∃ 𝓔 : Finset (Set X), Spans P (intervalBundlePart P C) 𝓔 ∧
      ((complexDiscs P 𝓛 (𝓔 : Set (Set X))).ncard : ℤ) ≤
        -eulerCharacteristic ↥(intervalBundlePart P C) - (c - e)) :
    ∃ m : ℕ, IsLeastComplexDiscs P (intervalBundlePart P C) 𝓛 m ∧
      (negEulerCharacteristic ↥(guts hC) : ℤ) + m = e - v := by
  obtain ⟨𝓔, h𝓔, hle⟩ := hup
  have heq := le_antisymm hle (hlow 𝓔 h𝓔)
  refine ⟨_, isLeastComplexDiscs_iff.2 ⟨⟨𝓔, h𝓔, rfl⟩, fun 𝓔' h𝓔' => ?_⟩, ?_⟩
  · exact_mod_cast hle.trans (hlow 𝓔' h𝓔')
  · rw [hguts, hX, heq]
    ring

end SkeinStructure.Guts

/-
Cycles on the levels of a circle map which read the cocycles modulo two of the bands.
-/
import Canon.Lemmas.Duality.Oriented.EndPages

/-!
# Level systems

Let `p` be a map of a 3-manifold `V` to the circle.  A level system consists of cycles on the levels
of `p` near `1`, which move continuously with the level, and of a square matrix modulo two: every
cocycle of degree two with coefficients in `ℤ/2` and compact support in a band of levels is dual to
a combination of the cycles, it is the coboundary of a cochain of `V`, and the matrix and its
transpose give the values of that cochain on the cycles on either side of the band.

For the zero surgery on a knot, with the capped copies of a Seifert surface as levels, the matrix
is a Seifert matrix.

## Main definitions

* `AlgebraicTopology.ModTwo.IsReading`, `AlgebraicTopology.ModTwo.IsLevelSystem`.
-/

open Set Matrix

noncomputable section

namespace AlgebraicTopology.ModTwo

variable {V : Type} [TopologicalSpace V] {r : ℕ}

/-- The combination `y` of the cycles `γ` **reads** the cochain `β`, which has its support in the
subset `K` of the band of the levels between `a` and `b`: the cup product of a cocycle of the band
with `β` takes on a fundamental chain of `K` the value of the cocycle on the combination; and `β` is
the coboundary of a cochain whose values on the cycles to the right of the band are the entries of
`S y`, and to its left those of `Sᵀ y`. -/
def IsReading (O : singularChain V 3 → V → Prop) (p : C(V, Circle))
    (γ : ℝ → Fin r → singularChain V 1) (S : Matrix (Fin r) (Fin r) (ZMod 2)) (a b : ℝ) (K : Set V)
    (β : singularCochain V (ZMod 2) 2) (y : Fin r → ZMod 2) : Prop :=
  (∀ μ ∈ singularChainsIn V (levelBand p a b) 3, IsOrientedFundamentalChain O K μ →
    ∀ x, IsVanishingOn (singularCoboundary (ZMod 2) V (ZMod 2) 1 x) (levelBand p a b) →
      ∀ s ∈ Ioo a b, Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 3 x β) μ =
          ∑ j, y j * Finsupp.linearCombination ℤ x (γ s j)) ∧
  ∃ η, singularCoboundary (ZMod 2) V (ZMod 2) 1 η = β ∧
    (∀ s ∈ Ioo b 1, ∀ i, Finsupp.linearCombination ℤ η (γ s i) = (S *ᵥ y) i) ∧
    ∀ s ∈ Ioo (-1) a, ∀ i, Finsupp.linearCombination ℤ η (γ s i) = (Sᵀ *ᵥ y) i

/-- The cycles `γ` on the levels between `-1` and `1` and the matrix `S` are a **level system** for
`p`: the cocycles modulo two with compact support in a band are those read by the combinations of
the cycles, for every orientation. -/
def IsLevelSystem (p : C(V, Circle)) (γ : ℝ → Fin r → singularChain V 1)
    (S : Matrix (Fin r) (Fin r) (ZMod 2)) : Prop :=
  (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
    singularChainBoundary V 1 (γ s i) = 0) ∧
  End.IsLevelCylinder p 1 γ ∧
  ∀ O : singularChain V 3 → V → Prop, IsOrientation O → ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 →
    (∀ K, IsCompact K → K ⊆ levelBand p a b → ∀ β,
      singularCoboundary (ZMod 2) V (ZMod 2) 2 β = 0 → IsVanishingOn β Kᶜ →
        ∃ y, IsReading O p γ S a b K β y) ∧
    ∀ y, ∃ K, IsCompact K ∧ K ⊆ levelBand p a b ∧ ∃ β,
      singularCoboundary (ZMod 2) V (ZMod 2) 2 β = 0 ∧ IsVanishingOn β Kᶜ ∧
        IsReading O p γ S a b K β y

end AlgebraicTopology.ModTwo

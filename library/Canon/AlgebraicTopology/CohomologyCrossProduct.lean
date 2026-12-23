/-
The cross product in relative singular cohomology.
-/
import Canon.AlgebraicTopology.RelativeCupProduct
import Canon.AlgebraicTopology.RelativePath

/-!
# The cohomology cross product

For spaces `X` and `Y` with subsets `A ⊆ X` and `B ⊆ Y`, the cross product of classes
`a ∈ H^m(X, A)` and `b ∈ H^n(Y, B)` is the relative cup product of their pull-backs to the
product `X × Y` along the two projections, a class of `X × Y` relative to `A × Y ∪ X × B`.

## Main definition

* `AlgebraicTopology.relativeCohomology.crossProduct`: the cross product
  `H^m(X, A) × H^n(Y, B) → H^(m+n)(X × Y, A × Y ∪ X × B)`.
-/

universe u w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **cross product**, or external product, `H^m(X, A) × H^n(Y, B) → H^(m+n)((X, A) × (Y, B))`
in singular cohomology with coefficients in a commutative ring `R`, where `(X, A) × (Y, B)` is
the pair `(X × Y, A × Y ∪ X × B)`: for classes `a` and `b` it is `a × b = p₁^* a ⌣ p₂^* b`, the
relative cup product of the pull-backs of `a` and `b` along the projections
`p₁ : (X × Y, A × Y) → (X, A)` and `p₂ : (X × Y, X × B) → (Y, B)`.  It is defined for subsets
`A ⊆ X` and `B ⊆ Y` such that `A × Y` and `X × B` are each open in their union, as the relative
cup product requires; this holds when `A` and `B` are open, and when one of them is empty.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.70.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), §4.6–4.7
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.71.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), §4.6–4.7
Convention: built on the sign-free front-face times back-face cochain cup product, so `a × b` is (-1)^(mn) times the cross product built on Milnor–Stasheff's cochain product; the sign of the coboundary does not enter. Hypothesis: `A × Y` and `X × B` open in their union. -/
noncomputable def relativeCohomology.crossProduct {A : Set X} {B : Set Y}
    (hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))))
    (hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y)))) {m n : ℕ} :
    relativeCohomology R X R A m →ₗ[R] relativeCohomology R Y R B n →ₗ[R]
      relativeCohomology R (X × Y) R (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) (m + n) :=
  (triadCupProduct (LinearMap.mul R R) hA hB).compl₁₂
    (relativeCohomology.map R R m ⟨Prod.fst, continuous_fst⟩ (Set.mapsTo_preimage Prod.fst A))
    (relativeCohomology.map R R n ⟨Prod.snd, continuous_snd⟩ (Set.mapsTo_preimage Prod.snd B))

end AlgebraicTopology

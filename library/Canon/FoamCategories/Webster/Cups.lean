import Canon.FoamCategories.Webster.Coevaluation

/-!
# The functors of cups and caps

A cup that adds the ends `μ`, `μ*` in the places `j`, `j + 1` of a sequence gives the tensor
product with the bimodule of the coevaluation, shifted by `(2⟨μ, ρ⟩)[-2ρ^∨(μ)]`; a cap that joins
them gives the derived tensor product with the reflected bimodule. Whether the strand runs
clockwise or counterclockwise, the formula is that of the left one of the two labels.

## Main definitions

* `FoamCat.Webster.IsCup`, `FoamCat.Webster.IsCap`: a functor is that of a cup or a cap.
-/

universe u v

open CategoryTheory Limits

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) {k : Type v}
  [Field k] (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]
  (w : List I) {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))

/-- A functor `Φ : 𝒱^λ ⥤ 𝒱^{λ⁺}` is that of a cup with the ends in the places `j`, `j + 1` of
`λ⁺`: from the block `ν` to the block `ν + i^μ` it is the derived tensor product with the bimodule
of the coevaluation followed by `(2⟨μ, ρ⟩)[-2ρ^∨(μ)]`, for `μ` the label in the place `j`, and
into the other blocks it is zero.

See more: webster-knot-invariants-higher-rep p.72
See more: webster-knot-invariants-higher-rep p.82
See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.83
See more: webster-knot-invariants-higher-rep p.81
See more: webster-knot-invariants-higher-rep p.6
Convention: sources differ: 7.18 prints the shifts 2⟨μ,ρ⟩ and -2ρ^∨(μ) on the trace, 7.4, 7.13 and the proof of 7.20 on the coevaluation, as here; M(a)_n = M_(n+a) (p.6); both orientations: left label; units of 1/D; w a fixed reduced word of w₀ (all alike), μ* in place j+1; other w, labels, D, type: defaults. -/
def IsCup (Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus) : Prop :=
  (∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) ν ⥤
      ScaledDerivedCategory C Q D lamPlus (ν + capContent C w lamPlus j),
    IsDerivedTensor (cupBimodule C Q D w lamPlus j ν) K ∧
      Nonempty (Φ ⋙ Pi.eval _ (ν + capContent C w lamPlus j) ≅ Pi.eval _ ν ⋙ K ⋙
        shift C Q D lamPlus (ν + capContent C w lamPlus j) (D * twoRho C w (lamPlus j.castSucc))
          (-(twoRhoCheck C w (lamPlus j.castSucc) : ℤ)))) ∧
  ∀ μ : Multiset I, ¬capContent C w lamPlus j ≤ μ →
    ∀ X : Cat C Q D (lamPlus ∘ gapSkip j), IsZero ((Φ.obj X) μ)

/-- A functor `Φ : 𝒱^{λ⁺} ⥤ 𝒱^λ` is that of a cap, the quantum trace or the evaluation, with the
ends in the places `j`, `j + 1` of `λ⁺`: on the block `ν` of its target it is the derived tensor
product of the block `ν + i^μ` with the reflected bimodule of the coevaluation.

Proposition 7.13 gives the trace as this derived tensor product, and Definition 7.18 as the right
adjoint `RHom(K, -)` of the coevaluation, with a shift. If both ends are labelled `1` the two agree
up to the shift: the cup is left adjoint to the cap followed by `(2⟨μ, ρ⟩)[-2ρ^∨(μ)]`. For `𝔰𝔩₂` and
weight `2` the cup has no right adjoint on `𝒱`, and the derived tensor product is defined for every
label. In finite type the cap is `T(2⟨μ, ρ⟩)[-2ρ^∨(μ)]` for the left adjoint `T` of the cup, for
every label, place and outer strands (`FurtherNotions.WebsterTrace.nonempty_adjunction_cap_cup`).

See more: webster-knot-invariants-higher-rep p.76
See more: webster-knot-invariants-higher-rep p.82
See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.75
See more: webster-knot-invariants-higher-rep p.81
Convention: sources differ: 7.18 has the trace as RHom(K,-), shifted by 2⟨μ,ρ⟩, -2ρ^∨(μ); 7.13, 7.22, 8.2 (Tor) as -⊗^L the reflected K, unshifted, the shifts on the cup (7.4), as here: RHom leaves 𝒱 for 𝔰𝔩₂, μ=2; left label both ways; w fixed reduced for w₀, μ* in place j+1; other w, labels, D, type: defaults. -/
def IsCap (Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)) : Prop :=
  ∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D lamPlus (ν + capContent C w lamPlus j) ⥤
      ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) ν,
    IsDerivedTensor (capBimodule C Q D w lamPlus j ν) K ∧
      Nonempty (Φ ⋙ Pi.eval _ ν ≅ Pi.eval _ (ν + capContent C w lamPlus j) ⋙ K)

end FoamCat.Webster

import Canon.AlgebraicGeometry.Group.Reductive.RealForm
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

noncomputable section

namespace AddMonoidAlgebra

/-- The Cartan involution `τ_T` of the split torus `T = Spec k[X]` with character lattice `X`: the
inversion automorphism `t ↦ t⁻¹` of `T`, as the bialgebra automorphism of `k[X]` sending the
character `χ` to `-χ` (`single χ a ↦ single (-χ) a`).
See more: glc-i-construction-functor, §1.5.3, p. 14.
Catalogue: rt-not-inversion-automorphism-torus. -/
def torusInversion (k X : Type*) [CommSemiring k] [AddCommGroup X] :
    AddMonoidAlgebra k X ≃ₐc[k] AddMonoidAlgebra k X :=
  domCongrBialgEquiv k k (AddEquiv.neg X)

end AddMonoidAlgebra

namespace HopfAlgebra

variable (H : Type*) [CommRing H] [HopfAlgebra ℂ H]

/-- An algebraic action of `ℂ^×` on the complex affine group `G = Spec H` by group automorphisms,
recorded by comorphisms: `z ↦ φ_z^*` is a homomorphism into the bialgebra automorphisms of `H`, and
every `h ∈ H` is a finite sum of weight vectors `hₙ` (`φ_z^* hₙ = zⁿ hₙ` for all `z`).
See more: Simpson, *Higgs bundles and local systems* (1992), §4, unnumbered ("Groups of Hodge
type"), p. 46.
Catalogue: rt-def-group-hodge-type. -/
structure GmAction where
  /-- The comorphism `φ_z^*` of the automorphism `φ_z` of `G` by `z ∈ ℂ^×`. -/
  act : ℂˣ → H ≃ₐc[ℂ] H
  act_one : ∀ h, act 1 h = h
  act_mul : ∀ z w h, act (z * w) h = act z (act w h)
  /-- Algebraicity: `H` is the sum of the weight spaces `{h | ∀ z, φ_z^* h = zⁿ h}`. -/
  exists_sum_weight : ∀ h, ∃ v : ℤ →₀ H, (v.sum fun _ x => x) = h ∧
    ∀ (n : ℤ) (z : ℂˣ), act z (v n) = ((z : ℂ) ^ n) • v n

variable {H}

/-- The weights of the `ℂ^×`-action on `Lie(G)` lie in `{-1, 0, 1}`: every
derivation `D : H → ℂ` at the identity (a vector of `Lie(G)`) vanishes on every coordinate of
weight `n` with `|n| ≥ 2`, so `Lie(G)` is the sum of its weight spaces for `-1, 0, 1`.
See more: Simpson, *Higgs bundles and local systems* (1992), §4, unnumbered, p. 50.
Catalogue: rt-def-group-hermitian-type. -/
def GmAction.HasLieWeightsLeOne (A : GmAction H) : Prop :=
  ∀ D : H →ₗ[ℂ] ℂ,
    (∀ a b, D (a * b) = Coalgebra.counit (R := ℂ) a * D b + Coalgebra.counit (R := ℂ) b * D a) →
    ∀ (n : ℤ) (h : H), 2 ≤ |n| → (∀ z : ℂˣ, A.act z h = ((z : ℂ) ^ n) • h) → D h = 0

namespace RealStructure

variable (σ : RealStructure H)

/-- A structure of group of Hodge type on the real group `W = (G, σ)`: an algebraic action of
`ℂ^×` on its complexification `G` such that `U(1) ⊆ ℂ^×` preserves `W` and the image `C` of `-1`
is a Cartan involution of `W`.
See more: Simpson, *Higgs bundles and local systems* (1992), §4, unnumbered ("Groups of Hodge
type"), p. 46.
Catalogue: rt-def-group-hodge-type. -/
structure HodgeTypeStructure extends GmAction H where
  /-- `U(1)` preserves `W`: for `|z| = 1`, `φ_z` is defined over `ℝ`. -/
  act_comm : ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ∀ h, act z (σ h) = σ (act z h)
  /-- The image `C` of `-1` is a Cartan involution of `W`. -/
  isCartanInvolution : σ.IsCartanInvolution (act (-1))

/-- The real algebraic group `W = (G, σ)` is of Hodge type: it carries a structure of group of
Hodge type.
See more: Simpson, *Higgs bundles and local systems* (1992), §4, unnumbered ("Groups of Hodge
type"), p. 46.
Catalogue: rt-def-group-hodge-type. -/
def IsHodgeType : Prop := Nonempty σ.HodgeTypeStructure

/-- The real algebraic group `W = (G, σ)` is of Hermitian type: it carries a Hodge type structure
whose `ℂ^×`-weights on `Lie(W) ⊗ ℂ` are `-1, 0, 1` (equivalently, Simpson and Deligne §1.5,
`W/K` is a Hermitian symmetric space for `K` the maximal compact subgroup).
See more: Simpson, *Higgs bundles and local systems* (1992), §4, unnumbered, p. 50.
Catalogue: rt-def-group-hermitian-type. -/
def IsHermitianType : Prop :=
  ∃ S : σ.HodgeTypeStructure, S.toGmAction.HasLieWeightsLeOne

end RealStructure

end HopfAlgebra

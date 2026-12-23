/-
Gluing the states of two pieces along a seam.
-/
import Canon.FieldTheory.BVBFV.ReducedFields
import Canon.FieldTheory.BVBFV.SeriesSeamPairing
import Canon.FieldTheoryResults.BVBFV.State

/-!
# Gluing states

The states of two manifolds are paired along a seam, which gives a functional of the residual fields
of both.  The residual fields of the glued manifold are embedded there as the reduced space, and the
others are integrated out.

## Main definitions

* `FieldTheoryResults.BVBFV.IsGluedSeries`: gluing on cohomological residual fields.
* `FieldTheoryResults.BVBFV.IsGluedState`: the glued state of two pieces, from any residual fields.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV ResidualSpace

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} (G : BoundaryGluing M₂ M₁ M)
  {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} {gf : GaugeFixing M}
  (c₂ : ResidualBases gf₂) (c₁ : ResidualBases gf₁) (c : ResidualBases gf)

/-- The matrix of a linear map `Φ` from the residual fields of `M` to those of the pieces in the
coordinates of the chosen bases, for each of the two kinds of residual fields. -/
def reductionMatrix (Φ : ∀ g, ResidualFields M g →ₗ[ℝ] PairResidual M₂ M₁ g) :
    Bool → (ofBases c).Res → (ofBases c₂).Res ⊕ (ofBases c₁).Res → ℝ
  | true, ⟨p, j⟩, Sum.inl ⟨p', j'⟩ =>
      if h : (p' : ℤ) = 1 - (1 - (p : ℕ)) then
        (c₂.basisA p').repr ((Φ _ (residualA M p (c.basisA p j))).1.1 ⟨p', h⟩) j' else 0
  | true, ⟨p, j⟩, Sum.inr ⟨p', j'⟩ =>
      if h : (p' : ℤ) = 1 - (1 - (p : ℕ)) then
        (c₁.basisA p').repr ((Φ _ (residualA M p (c.basisA p j))).2.1 ⟨p', h⟩) j' else 0
  | false, ⟨p, j⟩, Sum.inl ⟨p', j'⟩ =>
      if h : ((n + 1 - p' : ℕ) : ℤ) = n - 1 - (n - 1 - (n + 1 - p : ℕ)) then
        (c₂.basisB p').repr ((Φ _ (residualB M (n + 1 - p) (c.basisB p j))).1.2 ⟨_, h⟩) j' else 0
  | false, ⟨p, j⟩, Sum.inr ⟨p', j'⟩ =>
      if h : ((n + 1 - p' : ℕ) : ℤ) = n - 1 - (n - 1 - (n + 1 - p : ℕ)) then
        (c₁.basisB p').repr ((Φ _ (residualB M (n + 1 - p) (c.basisB p j))).2.2 ⟨_, h⟩) j' else 0

/-- The **redshirt** residual fields `a₂^×` and `b₁^×` in coordinates, those of `M₂` first: the `A`
are zero on `M₁` and the `B` on `M₂`, and they are orthogonal to the reduced space, which is spanned
by the rows of `R`. -/
def _root_.Supplements.redshirtFields (n : ℕ) {ι ρ₂ ρ₁ ρ : Type} [Fintype ι] [Fintype ρ₂]
    [Fintype ρ₁] (deg : ρ₂ ⊕ ρ₁ → ℕ) (R : Bool × ι × ρ → Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ) :
    Submodule ℝ (Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ) :=
  Submodule.span ℝ {v | (∀ i r, v (true, i, Sum.inr r) = 0) ∧ (∀ i r, v (false, i, Sum.inl r) = 0) ∧
    ∀ x, coordinatePairing n deg v (R x) = 0}

/-- The subspace of the residual coordinates of all components that is the same for every component:
the sum of `K true` among the coordinates of `A` and `K false` among those of `B`. -/
def componentSubspace (ι : Type) {ρ : Type} (K : Bool → Submodule ℝ (ρ → ℝ)) :
    Submodule ℝ (Bool × ι × ρ → ℝ) :=
  ⨅ b, ⨅ i, (K b).comap (LinearMap.funLeft ℝ ℝ fun r => (b, i, r))

variable {ι : Type} [Fintype ι]

/-- The series `Ψ` is obtained by **gluing** the series `Ψ₁` and `Ψ₂` along the seam of `G`: they
are paired along the seam, and the redshirt residual fields `a₂^×` and `b₁^×` are integrated out,
with their conjugates zero.  This leaves the reduced space, which is identified with the residual
fields of `M`.  In dimension two and more the series of the states of two pieces can be glued
(`FieldTheoryResults.BVBFV.exists_isGluedSeries`), and the result is a fibre integral of their pairing along
the seam (`FieldTheoryResults.BVBFV.exists_isFibreIntegral_of_isGluedSeries`).

See more: cmr-perturbative-quantum-gauge p.43
See more: cmr-perturbative-quantum-gauge p.45
See more: cmr-perturbative-quantum-gauge p.51
Convention: on cohomological residual fields, to which all others are first pushed forward, in the coordinates of the chosen bases; the redshirt fields `σ(L^×)` are given as those `a₂` and `b₁` that are orthogonal to the reduced space. -/
def IsGluedSeries (Ψ₂ : List ((ofBases c₂).fields ι).Point → StateRing)
    (Ψ₁ : List ((ofBases c₁).fields ι).Point → StateRing)
    (Ψ : List ((ofBases c).fields ι).Point → StateRing) : Prop :=
  ∃ (Φ : _) (F : _), IsReducedEmbedding G Φ ∧ IsSeriesSeamPairing G Ψ₂ Ψ₁ F ∧
    let deg := Sum.elim (ofBases c₂).deg (ofBases c₁).deg
    let R := componentMatrix ι (reductionMatrix c₂ c₁ c Φ)
    IsSeriesPushforward n M.aPart deg (ofBases c).deg R (Supplements.redshirtFields n deg R) F Ψ

variable [DecidableEq ι]

/-- The functional `φ` is the **glued state** of the states of `V₂` and `V₁` on the residual fields
`W₂` and `W₁` of the pieces, with the vertex variable set to one: both are pushed forward to
cohomological residual fields and then glued.

This gives the state of the whole with the consequent choice of residual fields and propagators, as
in the source's proposition on gluing.  In dimension at least two, for the restrictions of a
unimodular theory on the whole, the glued states on cohomological `W₂` and `W₁` are exactly the
states of the consequent gauge fixings (`FieldTheoryResults.BVBFV.isGluedState_ofBases_iff_consequent`).  For
other `W₂` and `W₁` their acyclic residual fields are integrated out before
(`FieldTheoryResults.BVBFV.isGluedState_iff_consequent`).  The integral over the fields on the seam joins the
graphs of the pieces (`FieldTheoryResults.BVBFV.isSeriesSeamPairing_iff_joined`).

The source pairs the states along the seam and integrates out the redshirt fields alone.  In
dimension at least two `φ` is the BV pushforward of the result to the residual fields of the whole,
for any `W₂` and `W₁` (`FieldTheoryResults.BVBFV.isGluedState_iff_redshirtFields`).  If `W₂` and `W₁` are
cohomological, it is the result itself (`FieldTheoryResults.BVBFV.isGluedState_ofBases_iff`).  All residual
fields that the whole does not have can also be integrated out after the pairing in every dimension
(`FieldTheoryResults.BVBFV.isGluedState_iff_pairing`), and in one step in dimension at least two
(`FieldTheoryResults.BVBFV.isGluedState_iff`).  Any theories `V₂` and `V₁` are allowed; a theory on the whole
gives its restrictions to the pieces (`FieldTheoryResults.BVBFV.restrictTheory`).  The Lagrangian subspaces of
the first step are of the form that a chain contraction gives, the same for every component and the
sum of a part in the coordinates of `A` and one in those of `B`.

See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.43
See more: cmr-perturbative-quantum-gauge p.36
Convention: the residual fields of both pieces are integrated out in steps, the acyclic parts first, in dimension two and more with the same result as in the source's order (test isGluedState_iff_redshirts_first); `φ` is on the cohomological residual fields of the whole; `V₂` and `V₁` are any theories, in the source the restrictions of one on the whole; up to sign, as the torsion half-density is. -/
def IsGluedState (V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)) (V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ))
    (W₂ : ResidualSpace M₂) (W₁ : ResidualSpace M₁)
    (φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ) : Prop :=
  ∃ (gf₂ : GaugeFixing M₂) (gf₁ : GaugeFixing M₁) (c₂ : ResidualBases gf₂)
    (c₁ : ResidualBases gf₁) (R₂ : Bool → (ofBases c₂).Res → W₂.Res → ℝ)
    (R₁ : Bool → (ofBases c₁).Res → W₁.Res → ℝ) (K₂ : _) (K₁ : _) (Ψ₂ : _) (Ψ₁ : _) (Φ₂ : _)
    (Φ₁ : _) (Φ : _),
    W₂.IsState V₂ Ψ₂ ∧ W₂.IsPushforward (ofBases c₂) R₂ (componentSubspace ι K₂) Ψ₂ Φ₂ ∧
    W₁.IsState V₁ Ψ₁ ∧ W₁.IsPushforward (ofBases c₁) R₁ (componentSubspace ι K₁) Ψ₁ Φ₁ ∧
    IsGluedSeries G c₂ c₁ c Φ₂ Φ₁ Φ ∧ IsValueAtOne Φ φ

end FieldTheoryResults.BVBFV

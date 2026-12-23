/-
The states of perturbed BF theories as torsion factors times sums over graphs.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.FieldTheoryResults.BVBFV.BoundaryPairing
import Canon.FieldTheoryResults.BVBFV.CoboundaryOperator
import Canon.FieldTheoryResults.BVBFV.Conjugation
import Canon.FieldTheoryResults.BVBFV.FibreIntegral
import Canon.FieldTheoryResults.BVBFV.QuantumTheory
import Canon.Lemmas.FieldTheoryResults.BVBFV.RestrictionParts
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace

/-!
# States as torsion factors times sums over graphs

The proofs on states of non-abelian BF and split Chern–Simons theory work with the series of
Feynman graphs of a space of residual fields, with the vertex variable set to one, and with the
torsion factor in front.  Here are these states, their pushforwards, products and pairings along
seams in this form, and the two theories.

## Main definitions

* `FieldTheoryResults.BVBFV.IsNormalisedState`: the state with its torsion factor.
* `FieldTheoryResults.BVBFV.IsPushforwardState`: its BV pushforward to a smaller residual space.
* `FieldTheoryResults.BVBFV.IsUnionSpace`: the residual fields of a disjoint union.
* `FieldTheoryResults.BVBFV.IsGluedNormalisedState`: the pushforward of the pairing of two states.
* `FieldTheoryResults.BVBFV.IsClosedState`: a state solving the modified quantum master equation.
* `FieldTheoryResults.BVBFV.IsProductState`: the state of a disjoint union is the product.
* `FieldTheoryResults.BVBFV.IsBFOrSplitChernSimons`: non-abelian BF and split Chern–Simons theory.

This file contains auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι : Type}

section States

variable [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n}

/-- The functional `ψ` is the **state** of `V` on the residual fields `W`: the torsion factor of
`W` times the sum over Feynman graphs with the vertex variable set to one. -/
def IsNormalisedState (V : Interaction n P.M ι) (W : ResidualSpace P)
    (ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) : Prop :=
  ∃ (κ : LaurentSeries ℂ)
    (f : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ),
    W.IsTorsionFactor ι κ ∧ IsValueAtOne (W.state V) f ∧ ψ = κ • f

/-- The functional `φ` is the **BV pushforward of the state** of `V` on `W` to the smaller space
`W'` along the reduction `M` of `W` to `W'`: the torsion factor of `W` times the fibre integral of
its series, with the Gaussian factor of the integral and the vertex variable set to one. -/
def IsPushforwardState (V : Interaction n P.M ι) (W W' : ResidualSpace P)
    (M : Bool → W'.Res → W.Res → ℝ)
    (φ : List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → LaurentSeries ℂ) : Prop :=
  ∃ (κ κ₀ : LaurentSeries ℂ)
    (Ψ₀ : List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → StateRing)
    (f : List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → LaurentSeries ℂ),
    IsResidualReduction W W' M ∧ W.IsTorsionFactor ι κ ∧
    (∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ₀ κ₀) ∧
    IsValueAtOne Ψ₀ f ∧ φ = (κ * κ₀) • f

/-- The functional `ψ` is a **closed state**: a state on the residual fields of `W` and the
boundary fields that solves the modified quantum master equation `(ħ² Δ + Ω) ψ = 0` of `V` and
`W`. -/
def IsClosedState (V : Interaction n P.M ι) (W : ResidualSpace P)
    (ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) : Prop :=
  ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation ∧
    IsFormalImage (W.master V) ψ 0

end States

section Union

variable {P₁ P₂ P : PolarisedManifold n}

/-- Residual fields and gauge-fixing data of a **disjoint union** `P` of two manifolds, exhibited
by a gluing `G` with empty seam, are the **direct sum** of those of the pieces: by `res` every
form is one of a piece and zero on the other, the differential is that of the pieces, and the
propagator is that of each piece and zero between them. -/
def IsUnionSpace (G : BoundaryGluing P₁ P₂ P) (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂)
    (W : ResidualSpace P) (res : W.Res ≃ W₁.Res ⊕ W₂.Res) : Prop :=
  let f₁ := G.fold ∘ Sum.inl
  let f₂ := G.fold ∘ Sum.inr
  let E := EuclideanSpace ℝ (Fin (n + 1))
  IsEmpty G.S ∧
  (∀ r, W.deg r = Sum.elim W₁.deg W₂.deg (res r)) ∧
  (∀ r,
    (∀ x, (⟨W.deg r, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₁ (W.chi r).1 x⟩ : HomForm E) =
        Sum.elim (fun s => ⟨W₁.deg s, (W₁.chi s).1 x⟩) (fun _ => ⟨W.deg r, 0⟩) (res r)) ∧
    ∀ x, (⟨W.deg r, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₂ (W.chi r).1 x⟩ : HomForm E) =
        Sum.elim (fun _ => ⟨W.deg r, 0⟩) (fun s => ⟨W₂.deg s, (W₂.chi s).1 x⟩) (res r)) ∧
  (∀ r,
    (∀ x, (⟨n + 1 - W.deg r,
        Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₁ (W.chiDual r).1 x⟩ : HomForm E) =
        Sum.elim (fun s => ⟨n + 1 - W₁.deg s, (W₁.chiDual s).1 x⟩)
          (fun _ => ⟨n + 1 - W.deg r, 0⟩) (res r)) ∧
    ∀ x, (⟨n + 1 - W.deg r,
        Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₂ (W.chiDual r).1 x⟩ : HomForm E) =
        Sum.elim (fun _ => ⟨n + 1 - W.deg r, 0⟩)
          (fun s => ⟨n + 1 - W₂.deg s, (W₂.chiDual s).1 x⟩) (res r)) ∧
  (∀ r s, W.differential r s =
    match res r, res s with
    | Sum.inl a, Sum.inl b => W₁.differential a b
    | Sum.inr a, Sum.inr b => W₂.differential a b
    | _, _ => 0) ∧
  (∀ x : P₁.M × P₁.M, x.1 ≠ x.2 →
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map f₁ f₁) W.propagator x = W₁.propagator x) ∧
  (∀ x : P₂.M × P₂.M, x.1 ≠ x.2 →
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map f₂ f₂) W.propagator x = W₂.propagator x) ∧
  Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map f₁ f₂) W.propagator = 0 ∧
  Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map f₂ f₁) W.propagator = 0

/-- The functional `φ` is the **pushforward of the pairing along the seam** of the states of `V`
on the residual fields `W₁`, `W₂` of the pieces to the cohomological ones `c` of the glued
manifold: the states of the pieces are pushed forward to cohomological residual fields, and the
pairing of these series is integrated along a compatible identification, with the torsion and
Gaussian factors and the vertex variable set to one. -/
def IsGluedNormalisedState [Fintype ι] [DecidableEq ι]
    (V : ∀ P : PolarisedManifold n, Interaction n P.M ι) (G : BoundaryGluing P₁ P₂ P)
    (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂) {gf : GaugeFixing P} (c : ResidualBases gf)
    (φ : List (compositeSpace n P.N ι c.gaugeData.Res P.aPart c.gaugeData.deg).Point →
      LaurentSeries ℂ) : Prop :=
  ∃ (gf₁ : GaugeFixing P₁) (gf₂ : GaugeFixing P₂) (c₁ : ResidualBases gf₁)
    (c₂ : ResidualBases gf₂) (M₁ : Bool → c₁.gaugeData.Res → W₁.Res → ℝ)
    (M₂ : Bool → c₂.gaugeData.Res → W₂.Res → ℝ),
    IsResidualReduction W₁ (ResidualSpace.ofBases c₁) M₁ ∧
    IsResidualReduction W₂ (ResidualSpace.ofBases c₂) M₂ ∧
    ∃ b₁ b₂ b Φ, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧ IsResidualPairing P b ∧
      IsCompatibleIdentification G b₁ b₂ b Φ ∧
      ∃ (κ₁ κ₂ ε₁ ε₂ κ₀ : LaurentSeries ℂ) (Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
        (Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing)
        (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
        (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing)
        (f : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ),
        W₁.IsTorsionFactor ι κ₁ ∧ W₂.IsTorsionFactor ι κ₂ ∧
        (∃ L, IsFibreIntegral n P₁.aPart W₁.deg c₁.gaugeData.deg (componentMatrix ι M₁) L
          (W₁.state (V P₁)) Ψ₁ ε₁) ∧
        (∃ L, IsFibreIntegral n P₂.aPart W₂.deg c₂.gaugeData.deg (componentMatrix ι M₂) L
          (W₂.state (V P₂)) Ψ₂ ε₂) ∧
        IsCompositeSeamPairing G Ψ₁ Ψ₂ F ∧
        (∃ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
          (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ₀) ∧
        IsValueAtOne Ψ₀ f ∧ φ = (κ₁ * ε₁ * (κ₂ * ε₂) * κ₀) • f

end Union

section Products

variable {P₁ P₂ P : PolarisedManifold n}

/-- The functional `ψ` on the disjoint union is the **product** of `ψ₁` and `ψ₂`: the graded
product of their compositions with the restrictions of boundary fields and of residual fields,
matched by `res`, to the pieces. -/
def IsProductState (G : BoundaryGluing P₁ P₂ P) {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}
    {W : ResidualSpace P} (res : W.Res ≃ W₁.Res ⊕ W₂.Res)
    (ψ₁ : List (compositeSpace n P₁.N ι W₁.Res P₁.aPart W₁.deg).Point → LaurentSeries ℂ)
    (ψ₂ : List (compositeSpace n P₂.N ι W₂.Res P₂.aPart W₂.deg).Point → LaurentSeries ℂ)
    (ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) : Prop :=
  ∃ (j₁ : P₁.N → P.N) (j₂ : P₂.N → P.N) (hj₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ j₁)
    (hj₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ j₂) (ha₁ : P₁.aPart = j₁ ⁻¹' P.aPart)
    (ha₂ : P₂.aPart = j₂ ⁻¹' P.aPart)
    (h₁ : ∀ r r', (res r).getLeft? = some r' → W₁.deg r' = W.deg r)
    (h₂ : ∀ r r', (res r).getRight? = some r' → W₂.deg r' = W.deg r),
    (∀ y, G.outer (j₁ y) = Sum.inl y) ∧ (∀ y, G.outer (j₂ y) = Sum.inr y) ∧
    ψ = mul (comap (restrictionParts j₁ hj₁ ha₁ (fun r => (res r).getLeft?) h₁) ψ₁)
      (comap (restrictionParts j₂ hj₂ ha₂ (fun r => (res r).getRight?) h₂) ψ₂)

end Products

/-- **Non-abelian BF or split Chern–Simons theory**, with its class of propagators and the
constants up to which its states are defined:

* BF theory of a Lie algebra with `tr ad x = 0` for all `x`, `½ ⟨B, [A, A]⟩`, in dimension
  `d ≥ 2`, with all propagators and signs;
* split Chern–Simons theory of a Lie algebra with an invariant symmetric form and a basis adapted
  to `𝔤 = V ⊕ W`, both isotropic and dual, with `tr (π_V ∘ ad x) = 0` on `V` for all `x`, in
  dimension three, with propagators symmetric up to smooth forms and framing constants. -/
inductive IsBFOrSplitChernSimons : {n : ℕ} → {ι : Type} →
    (∀ P : PolarisedManifold n, Interaction n P.M ι) →
    (∀ P : PolarisedManifold n, Set (ResidualSpace P)) → Set (LaurentSeries ℂ) → Prop
  | bf {n : ℕ} {ι : Type} [Fintype ι] (hn : 1 ≤ n) {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
      (b : Basis ι ℝ 𝔤) (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) :
      IsBFOrSplitChernSimons (fun P => Interaction.bf n P.M b) (fun _ => Set.univ) signConstants
  | splitChernSimons {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
      (B : LinearMap.BilinForm ℝ 𝔤) (e : Basis (ι ⊕ ι) ℝ 𝔤)
      (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
      (he : ∀ i j, B (e (Sum.inl i)) (e (Sum.inl j)) = 0 ∧
        B (e (Sum.inr i)) (e (Sum.inr j)) = 0 ∧
        B (e (Sum.inl i)) (e (Sum.inr j)) = if i = j then 1 else 0)
      (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x ∘ₗ
        e.constr ℝ (Sum.elim (fun i => e (Sum.inl i)) 0)) = 0) :
      IsBFOrSplitChernSimons (fun P => Interaction.splitChernSimons P.M B e)
        (fun _ => {W | IsSymmetricUpToSmooth W.propagator}) framingConstants

end FieldTheoryResults.BVBFV

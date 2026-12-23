/-
BF-like theories on a glued manifold: restricted interactions and the consequent gauge fixing.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Manifold.HodgeStar
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# BF-like theories on a glued manifold

A manifold `M` is glued from two pieces along a seam `Σ`.  An interaction on `M` restricts to the
pieces.  Gauge fixings of the pieces give one of `M`: representatives of residual fields and
propagators are carried across the seam by the propagators, and the residual fields of the pieces
that are paired along the seam, the redshirts, are contracted.  The resulting forms are smooth off
the seam and may jump there.

## Main definitions

* `FurtherTheorems.BVBFVGluing.pullbackInteraction`: the pullback of an interaction.
* `FurtherTheorems.BVBFVGluing.IsGluedFieldA`, `FurtherTheorems.BVBFVGluing.IsGluedFieldB`: the
  representatives of residual fields of the glued manifold.
* `FurtherTheorems.BVBFVGluing.IsGluedPropagator`: the propagator for nonreduced residual fields.
* `FurtherTheorems.BVBFVGluing.ConsequentGaugeFixing`: the gauge fixing of the glued manifold.
* `FurtherTheorems.BVBFVGluing.ConsequentGaugeFixing.IsState`: its state.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {n : ℕ} {ι : Type}

/-- The **pullback of an interaction** `∫ V(A, B)` along a smooth map: the same monomials in the
fields, with the coefficients pulled back.  Along the inclusion of a piece of a manifold it is the
restriction of the theory to the piece.

See more: standard textbooks
See more: cmr-perturbative-quantum-gauge p.48 -/
def pullbackInteraction {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
    [IsManifold (𝓡∂ (n + 1)) ∞ M'] (V : Interaction n M ι)
    (f : C^∞⟮𝓡∂ (n + 1), M'; 𝓡∂ (n + 1), M⟯) : Interaction n M' ι where
  Monomial := V.Monomial
  arity := V.arity
  field := V.field
  coeffDegree := V.coeffDegree
  coeff t := Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (V.coeff t)
  degree_eq := V.degree_eq
  isSmooth t := (V.isSmooth t).pullback f.contMDiff
  closed t := by
    rw [Manifold.extDeriv_pullback (V.isSmooth t) f.contMDiff, V.closed t]
    rfl

/-- The integral `∫_{s ∈ S} Θ (x, s)` of a form on `X × S` over the second point, on vectors `u`
at `x`; the vectors of `S` stand before `u`. -/
def fibreIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
    [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] (o : Manifold.Orientation (𝓡 n) S) {q : ℕ}
    (Θ : (p : X × S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin (n + q)]→L[ℝ] ℝ) (x : X)
    (u : Fin q → TangentSpace I x) : ℝ :=
  (-1) ^ (n * q) * Manifold.integral (𝓡 n) o fun s =>
    ((show (E × EuclideanSpace ℝ (Fin n)) [⋀^Fin (n + q)]→L[ℝ] ℝ from
      Θ (x, s)).iteratedCurryLeft fun i => (u i, 0)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin n)))

variable {P₁ P₂ P : PolarisedManifold n}

/-- The forms of degree `q` on a polarised manifold, given pointwise. -/
abbrev Form (P : PolarisedManifold n) (q : ℕ) : Type :=
  (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ

variable (G : BoundaryGluing P₁ P₂ P) (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂)

/-- The seam as a map into the first piece. -/
def seamFst (s : G.S) : P₁.M :=
  P₁.incl (G.seam₁ s)

/-- The seam as a map into the second piece. -/
def seamSnd (s : G.S) : P₂.M :=
  P₂.incl (G.seam₂ s)

/-- The integral `∫_Σ b ∧ a` over the seam of residual fields of the second and of the first
piece. -/
def seamProduct {p q : ℕ} (b : P₂.cohomologyB q) (a : P₁.cohomologyA p) : ℝ :=
  Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
    (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamSnd G) (g₂.repB q b).1.1)
    (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamFst G) (g₁.repA p a).1.1))

/-- The form `χ` on the glued manifold is the **`A`-field glued** from the residual fields `a₁` and
`a₂` of the pieces.  Off the seam `Σ` it is `a₁` on the first piece, and on the second it is `a₂`
plus the extension `(-1) ^ n ∫_{s ∈ Σ} η₂ (x, s) ∧ a₁ (s)` of `a₁` by the propagator.

See more: cmr-perturbative-quantum-gauge p.46
See more: cmr-perturbative-quantum-gauge p.94
Convention: the first piece is the source's `M₂`, as in `BVBFV.BoundaryGluing`; the seam is oriented as its boundary, which changes the sign of the integral; the values on the seam are free. -/
def IsGluedFieldA {p : ℕ} (a₁ : P₁.cohomologyA p) (a₂ : P₂.cohomologyA p) (χ : Form P p) : Prop :=
  let I := 𝓡∂ (n + 1)
  (∀ x, G.fold (Sum.inl x) ∉ Set.range G.seam →
    Manifold.pullback I I (G.fold ∘ Sum.inl) χ x = (g₁.repA p a₁).1.1 x) ∧
  ∀ x, G.fold (Sum.inr x) ∉ Set.range G.seam → ∀ u : Fin p → TangentSpace I x,
    Manifold.pullback I I (G.fold ∘ Sum.inr) χ x u = (g₂.repA p a₂).1.1 x u +
      (-1) ^ n * fibreIntegral I G.seamOrientation (Manifold.wedgeForms
        (Manifold.pullback (I.prod (𝓡 n)) (I.prod I) (fun z => (z.1, seamSnd G z.2)) g₂.propagator)
        (Manifold.pullback (I.prod (𝓡 n)) I (fun z => seamFst G z.2) (g₁.repA p a₁).1.1)) x u

/-- The form `χ` on the glued manifold is the **`B`-field glued** from the residual fields `b₁` and
`b₂` of the pieces.  Off the seam `Σ` it is `b₂` on the second piece, and on the first it is `b₁`
plus the extension `∫_{s ∈ Σ} η₁ (s, y) ∧ b₂ (s)` of `b₂` by the propagator.

See more: cmr-perturbative-quantum-gauge p.46
See more: cmr-perturbative-quantum-gauge p.94
Convention: the first piece is the source's `M₂`, as in `BVBFV.BoundaryGluing`; the seam is oriented as its boundary, which changes the sign of the integral; the values on the seam are free. -/
def IsGluedFieldB {q : ℕ} (b₁ : P₁.cohomologyB q) (b₂ : P₂.cohomologyB q) (χ : Form P q) : Prop :=
  let I := 𝓡∂ (n + 1)
  (∀ x, G.fold (Sum.inr x) ∉ Set.range G.seam →
    Manifold.pullback I I (G.fold ∘ Sum.inr) χ x = (g₂.repB q b₂).1.1 x) ∧
  ∀ y, G.fold (Sum.inl y) ∉ Set.range G.seam → ∀ u : Fin q → TangentSpace I y,
    Manifold.pullback I I (G.fold ∘ Sum.inl) χ y u = (g₁.repB q b₁).1.1 y u +
      fibreIntegral I G.seamOrientation (Manifold.wedgeForms
        (Manifold.pullback (I.prod (𝓡 n)) (I.prod I) (fun z => (seamFst G z.2, z.1)) g₁.propagator)
        (Manifold.pullback (I.prod (𝓡 n)) I (fun z => seamSnd G z.2) (g₂.repB q b₂).1.1)) y u

/-- The form `η` on pairs of points of the glued manifold is the **glued propagator for nonreduced
residual fields**: all residual fields of the pieces are kept, so that those of the glued manifold
are `V₁ × V₂`.  Off the seam `Σ` it is `η₁` on the first piece, `η₂` on the second, zero from the
first to the second, and `(-1) ^ n ∫_{s ∈ Σ} η₂ (x, s) ∧ η₁ (s, y)` for `x` in the second and `y` in
the first.  The propagator for the reduced residual fields, from which the redshirts are
subtracted, is part of a `ConsequentGaugeFixing`.

See more: cmr-perturbative-quantum-gauge p.90
See more: cmr-perturbative-quantum-gauge p.91
See more: cmr-perturbative-quantum-gauge p.92
Convention: the propagator on `V₁ × V₂`, without the redshirt terms of p.92; the first piece is the source's `M₂`, as in `BVBFV.BoundaryGluing`; the seam is oriented as its boundary, which changes the sign of the integral; the values on the seam are free. -/
def IsGluedPropagator (η : P.PairForm n) : Prop :=
  let I := 𝓡∂ (n + 1)
  let f₁ : P₁.M → P.M := G.fold ∘ Sum.inl
  let f₂ : P₂.M → P.M := G.fold ∘ Sum.inr
  let σ := Set.range G.seam
  (∀ x y, f₁ x ∉ σ → f₁ y ∉ σ →
    Manifold.pullback (I.prod I) (I.prod I) (Prod.map f₁ f₁) η (x, y) = g₁.propagator (x, y)) ∧
  (∀ x y, f₂ x ∉ σ → f₂ y ∉ σ →
    Manifold.pullback (I.prod I) (I.prod I) (Prod.map f₂ f₂) η (x, y) = g₂.propagator (x, y)) ∧
  (∀ x y, f₁ x ∉ σ → f₂ y ∉ σ → η (f₁ x, f₂ y) = 0) ∧
  ∀ x y, f₂ x ∉ σ → f₁ y ∉ σ → ∀ u : Fin n → TangentSpace (I.prod I) (x, y),
    Manifold.pullback (I.prod I) (I.prod I) (Prod.map f₂ f₁) η (x, y) u =
      (-1) ^ n * fibreIntegral (I.prod I) G.seamOrientation (Manifold.wedgeForms
        (Manifold.pullback ((I.prod I).prod (𝓡 n)) (I.prod I)
          (fun z : (P₂.M × P₁.M) × G.S => (z.1.1, seamSnd G z.2)) g₂.propagator)
        (Manifold.pullback ((I.prod I).prod (𝓡 n)) (I.prod I)
          (fun z : (P₂.M × P₁.M) × G.S => (seamFst G z.2, z.1.2)) g₁.propagator)) (x, y) u

/-- A **consequent gauge fixing** of the manifold `M` glued from `M₁` and `M₂` along `Σ`:
representatives of the residual fields of `M` and a propagator, made from those of the pieces.

* The residual fields of `M` lie in those of the pieces by a compatible identification.
* The redshirts are residual fields `e_j` of `M₁` and `f_j` of `M₂`, orthogonal to those of `M`.
  They are dual bases for the integral `∫_Σ b ∧ a`, up to the fields on which it vanishes.
* A residual field of `M` is represented by its components on the pieces, of which one is continued
  to the other piece by the propagator.
* The propagator is `η₁` on `M₁`, `η₂` on `M₂` and `± ∫_Σ η₂ ∧ η₁` from `M₂` to `M₁`, less the
  products `(-1) ^ (n (deg e_j + 1)) e_j × f_j` of the continued redshirts.

These forms are smooth off the seam.  Their values on the seam play no part.

See more: cmr-perturbative-quantum-gauge p.92
See more: cmr-perturbative-quantum-gauge p.94
See more: cmr-perturbative-quantum-gauge p.44
Convention: `k = 1`; mirrored like `BVBFV.BoundaryGluing`, so that `M₁` is the source's `M₂`; in dual bases of the redshirts the source's matrices `Λ` and `V` are one, up to sign; its isomorphisms `h₁`, `h₂` enter as any compatible identification. -/
structure ConsequentGaugeFixing where
  /-- The residual fields of the glued manifold as residual fields of the pieces. -/
  toPieces : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g
  /-- This is a compatible identification. -/
  isCompatible : ∃ b₁ b₂ b, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧
    IsResidualPairing P b ∧ IsCompatibleIdentification G b₁ b₂ b toPieces
  /-- The index of the redshirts. -/
  Redshirt : Type
  /-- There are finitely many. -/
  [fintypeRedshirt : Fintype Redshirt]
  /-- The form degrees of the redshirts of the first piece. -/
  deg : Redshirt → ℕ
  /-- The redshirts of the first piece. -/
  redshirtA : ∀ j, P₁.cohomologyA (deg j)
  /-- The redshirts of the second piece. -/
  redshirtB : ∀ j, P₂.cohomologyB (n - deg j)
  /-- They are dual on the seam. -/
  dual : ∀ i j, (i = j → seamProduct G g₁ g₂ (redshirtB i) (redshirtA j) = 1) ∧
    (i ≠ j → seamProduct G g₁ g₂ (redshirtB i) (redshirtA j) = 0)
  /-- All products on the seam are those of the coordinates along the redshirts. -/
  complete : ∀ {p q : ℕ} (a : P₁.cohomologyA p) (b : P₂.cohomologyB q), seamProduct G g₁ g₂ b a =
    ∑ j, seamProduct G g₁ g₂ b (redshirtA j) * seamProduct G g₁ g₂ (redshirtB j) a
  /-- The `A`-fields of the glued manifold are orthogonal to the redshirts. -/
  orthogonalA : ∀ j p (x : P.cohomologyA p), P₂.wedgeIntegral (g₂.repB _ (redshirtB j)).1.1
    (g₂.repA p (componentA P₂ p (toPieces _ (residualA P p x)).2)).1.1 = 0
  /-- The `B`-fields of the glued manifold are orthogonal to the redshirts. -/
  orthogonalB : ∀ j q (y : P.cohomologyB q), P₁.wedgeIntegral
    (g₁.repB q (componentB P₁ q (toPieces _ (residualB P q y)).1)).1.1
    (g₁.repA _ (redshirtA j)).1.1 = 0
  /-- The representatives of `H(M, ∂₁M)`. -/
  repA : ∀ p, P.cohomologyA p → Form P p
  /-- They are made of the components on the pieces. -/
  isGluedFieldA_repA : ∀ p x, IsGluedFieldA G g₁ g₂
    (componentA P₁ p (toPieces _ (residualA P p x)).1)
    (componentA P₂ p (toPieces _ (residualA P p x)).2) (repA p x)
  /-- The representatives of `H(M, ∂₂M)`. -/
  repB : ∀ q, P.cohomologyB q → Form P q
  /-- They are made of the components on the pieces. -/
  isGluedFieldB_repB : ∀ q y, IsGluedFieldB G g₁ g₂
    (componentB P₁ q (toPieces _ (residualB P q y)).1)
    (componentB P₂ q (toPieces _ (residualB P q y)).2) (repB q y)
  /-- The propagator. -/
  propagator : P.PairForm n
  /-- It is made of those of the pieces and of the redshirts. -/
  isGlued_propagator : ∃ (η : P.PairForm n) (χ : ∀ j, Form P (deg j))
    (χ' : ∀ j, Form P (n - deg j)), IsGluedPropagator G g₁ g₂ η ∧
      (∀ j, IsGluedFieldA G g₁ g₂ (redshirtA j) 0 (χ j)) ∧
      (∀ j, IsGluedFieldB G g₁ g₂ 0 (redshirtB j) (χ' j)) ∧
      ∀ x u, propagator x u = η x u -
        ∑ j, (-1) ^ (n * (deg j + 1)) * crossValue (χ j x.1) (χ' j x.2) u

variable {G g₁ g₂}

/-- The series `Ψ` is the **state of the glued manifold** for a consequent gauge fixing, in the
coordinates of `c` on the residual fields: the torsion factor times the sum over the Feynman graphs
with its representatives and propagator.

See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.51
Convention: normalised like `QuantisationTheory.BVBFV.IsNormalisedFeynmanState`, with the torsion half-density up to sign as a monomial in `ħ`. -/
def ConsequentGaugeFixing.IsState (k : ConsequentGaugeFixing G g₁ g₂) {g : GaugeFixing P}
    (c : ResidualBases g) [Fintype ι] [DecidableEq ι] (V : Interaction n P.M ι)
    (Ψ : List (c.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)) : Prop :=
  ∃ (e : ℤ) (z : ℂ), FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
    Ψ = constantCoefficient z e • feynmanState V
      { c.gaugeData with
        chi := fun r => k.repA r.1 (c.basisA r.1 r.2)
        chiDual := fun r => k.repB _ (c.basisB r.1 r.2)
        eta := k.propagator } P.orientation P.boundaryOrientation

end FurtherTheorems.BVBFVGluing

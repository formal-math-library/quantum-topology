/-
BF and Chern-Simons theories as perturbative BV-BFV theories.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.FieldTheory.BVBFV.TSymmetry
import Canon.FieldTheoryResults.BVBFV.BulkFace
import Canon.FieldTheoryResults.BVBFV.ChangeOfData
import Canon.FieldTheoryResults.BVBFV.GluedSeries
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.LinearAlgebra.Trace

/-!
# BF and Chern-Simons theories as perturbative BV-BFV theories
-/

open scoped Manifold ContDiff Topology
open Module FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

namespace BVBFV

/-- **BF and Chern-Simons theories are perturbative BV-BFV theories** (Cattaneo, Mnev,
Reshetikhin).  On polarised manifolds of dimension `d = m + 2` consider BF theory of a unimodular
Lie algebra, and in dimension three split Chern-Simons theory whose short loops contribute zero.
Hidden faces contribute zero if, wherever more than two bulk points collapse, those of all graphs
with the same numbers of vertices and edges and the same outer fields add up to zero.

Let `S M` be the set of all gauge fixings of `M` in BF theory, and of those whose propagator is
symmetric up to smooth forms in Chern-Simons theory.  A gauge fixing is free of anomalies, in
`K M`, if hidden faces contribute zero along a change to one in `S M`.  If the theory is free of
anomalies on `M`, that is, if hidden faces contribute zero for every gauge fixing of `M`, then all
gauge fixings of `M` are in `K M`.  Abelian BF theory is free of anomalies on every manifold.  So is
all BF theory, where the hidden faces of each single graph are zero at every point of collapse
(`FieldTheoryResults.BVBFV.ResidualSpace.bulkFace_bf`), and in Chern-Simons theory the same holds for every
gauge fixing in `S M` (`FieldTheoryResults.BVBFV.ResidualSpace.bulkFace_splitChernSimons`).

* If the hidden faces of a gauge fixing contribute zero, then `Ω = Ω₀ + Ω_pert` is a coboundary
  operator, the state `T_M exp (i S_eff / ħ)` exists, and `(ħ² Δ + Ω) ψ = 0`.
* Another gauge fixing in `K M`, with other representatives of the residual fields, changes the
  state by an exact term and an operator `u` that conjugates `Ω` into the new one.  This `u` starts
  with the identity and depends on the two propagators through their singularities alone.  It is the
  identity where these agree, so that the two states differ by an exact term, and on closed
  manifolds.  In BF theory it maps functionals of the boundary fields `𝔸` alone to such functionals
  and keeps their values at `𝔸 = 0`, so it contains no constant factor.  In Chern-Simons theory the
  states are to be multiplied by their framing factor, a series that starts with one and depends
  only on the singularity of the propagator; on manifolds with boundary `u` may contain another.
* At every seam there are a gauge fixing `k` of the whole and a reflection `r`, and gauge fixings of
  the pieces in `S` and `K` are compatible if near the seam the propagator of each is that of `k`
  less its mirror image, up to smooth forms.  Every state of a piece is equivalent to one of these.
  Two of these can be paired along the seam and pushed forward, and the result is equivalent to the
  state of the whole, in Chern-Simons theory up to a framing factor of the seam.

Catalogue: qt-thm-w-bf-and-chernsimons-theories-as-perturbative-bvbf
First proved or stated (we believe): Cattaneo, Mnev, Reshetikhin (2015), Perturbative quantum gauge theories on manifolds with boundary.
See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.62
See more: cmr-perturbative-quantum-gauge p.65
See more: cmr-perturbative-quantum-gauge p.9
Convention: a framing factor is a series `1 + …` that depends on the propagator only through its singularity on the diagonal (the framing dependent term of p. 59); hidden faces are to contribute zero at each point of collapse, where the text has integrals over whole faces, and for the gauge fixings compared, not for all; short loops do so on every manifold, as for the unimodular perturbations of p. 59; if on one alone, the master equation can fail (`QuantisationTheory.BVBFV.TwoVertexThree.exists_masterOperator_ne_zero`). -/
theorem bf_splitChernSimons_isPerturbativeBVBFVTheory (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {ι : Type} [Fintype ι] [DecidableEq ι] :
    let Claims := fun (m : ℕ)
        (V : ∀ M : PolarisedManifold (m + 1), BFLikeTheory (m + 1) M.M (1 : ι → ℤ)) (CS : Prop) =>
      let n := m + 1
      let Mfd := PolarisedManifold n
      let J := 𝓡∂ (n + 1)
      let I := J.prod J
      let Series := PowerSeries (LaurentPolynomial ℂ)
      let Functional := fun (M : Mfd) {ρ : Type} (deg : ρ → ℕ) =>
        List (compositeSpace n M.N ι ρ M.aPart deg).Point → Series
      let Form := fun (k : ℕ) (M : Mfd) => (x : M.M × M.M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
      let η : ∀ {M : Mfd}, GaugeFixing M → Form n M := fun g => g.propagator
      let Agree := fun {M : Mfd} (s : Set M.M) (θ κ : Form n M) =>
        ∃ U ∈ 𝓝ˢ s, ∃ γ : Form n M, Manifold.IsSmoothForm I γ ∧
          ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → θ x = κ x + γ x
      let 𝓥 := fun {M : Mfd} {g : GaugeFixing M} (c : ResidualBases g) =>
        (ResidualSpace.ofBases c : ResidualSpace M)
      let States := fun {M : Mfd} {g : GaugeFixing M} (c : ResidualBases g) =>
        {Ψ : Functional M (𝓥 c).deg | (𝓥 c).IsState (V M) Ψ}
      let NoHiddenFaces := fun {M : Mfd} (g : GaugeFixing M) =>
        ∀ (c : ResidualBases g) (j e : ℕ) w x q (v : Fin q → _), 0 < j →
          ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 2) × Fin (j + 2))) e, ∑ place,
            (𝓥 c).bulkFace (V M) (fun a b => E (a, b)) w place x v = 0
      let S := fun M : Mfd => {g : GaugeFixing M | CS → ∃ k : Form n M, AreTSymmetric (η g) k ∧
        ∀ x, J.IsInteriorPoint x → Agree {x} (η g) k}
      let K := fun M : Mfd => {g : GaugeFixing M | ∃ g' ∈ S M, ∃ θ : Form m M,
        IsSmoothOnTwoPoints M θ ∧ Agree Set.univ (η g') (η g + Manifold.extDeriv I θ) ∧
          ∀ f : M.M → ℝ, ContMDiff J 𝓘(ℝ) ∞ f → ∃ U : GaugeFixing M,
            η U = (η g + Manifold.extDeriv I fun x => f x.1 • θ x) ∧ NoHiddenFaces U}
      let 𝔸 := fun M : Mfd => {f : Functional M Empty.elim |
        ∀ l, f l ≠ 0 → ∀ x ∈ l, ∃ a, x.1 = Sum.inr (true, a)}
      let IsFraming := fun z : Series => z.constantCoeff = 1 ∧ (CS ∨ z = 1)
      ∃ (F : ∀ M : Mfd, GaugeFixing M → Series) (u : ∀ M : Mfd, GaugeFixing M → GaugeFixing M →
          Functional M Empty.elim → Functional M Empty.elim),
        let Equivalent := fun {M : Mfd} (g g' : GaugeFixing M) =>
          ∀ (c : ResidualBases g) (c' : ResidualBases g'), ∀ Ψ ∈ States c, ∀ Ψ' ∈ States c',
            ∃ R, ∃ Φ : Functional M (𝓥 c').deg, (𝓥 c).IsPushforward (𝓥 c') R ⊥ Ψ Φ ∧
              (𝓥 c).IsChangeOfData (V M) (𝓥 c') (u M g g') (F M g • Φ) (F M g' • Ψ')
        (∀ M (g g' k k' : GaugeFixing M), IsFraming (F M g) ∧
          (Agree Set.univ (η g) (η k) → F M g = F M k ∧ u M g k = id ∧
            (Agree Set.univ (η g') (η k') → u M g g' = u M k k')) ∧
          (IsEmpty M.N → u M g g' = id) ∧
          (CS ∨ ∀ f ∈ 𝔸 M, u M g g' f ∈ 𝔸 M ∧ u M g g' f [] = f [])) ∧
        (∀ M (g : GaugeFixing M) (c : ResidualBases g), NoHiddenFaces g →
          (∃ Ω : Functional M Empty.elim → Functional M Empty.elim,
            (𝓥 c).IsBFVOperator (V M) Ω) ∧ (States c).Nonempty ∧
          ∀ Ψ ∈ States c, @Eq (Functional M _) ((𝓥 c).masterOperator (V M) Ψ) 0) ∧
        (∀ M, (IsLieAbelian 𝔤 → CS ∨ ∀ g : GaugeFixing M, NoHiddenFaces g) ∧
          ((∀ g : GaugeFixing M, NoHiddenFaces g) → ∀ g, g ∈ K M) ∧
          ∀ g ∈ K M, ∀ g' ∈ K M, Equivalent g g') ∧
        ∀ (M₁ M₂ M : Mfd) (G : BoundaryGluing M₂ M₁ M),
          let σ := Set.range G.seam
          let f₁ := G.fold ∘ Sum.inr
          let f₂ := G.fold ∘ Sum.inl
          ∃ k ∈ S M, ∃ (r : M.M → M.M) (E : GaugeFixing M₁ → GaugeFixing M₂ → Series),
            let Pull := fun {P : Mfd} (p q : P.M → M.M) => (fun x =>
              (η k (Prod.map p q x)).compContinuousLinearMap (mfderiv I I (Prod.map p q) x) :
                Form n P)
            let K₁ := {g ∈ S M₁ ∩ K M₁ | Agree (f₁ ⁻¹' σ) (η g) (Pull f₁ f₁ - Pull (r ∘ f₁) f₁)}
            let K₂ := {g ∈ S M₂ ∩ K M₂ | Agree (f₂ ⁻¹' σ) (η g) (Pull f₂ f₂ - Pull f₂ (r ∘ f₂))}
            (∀ᶠ x in 𝓝ˢ σ, ContMDiffAt J J ∞ r x ∧ r (r x) = x ∧ (r x = x ↔ x ∈ σ)) ∧
            (∀ g₁ k₁ g₂ k₂, IsFraming (E g₁ g₂) ∧ (Agree Set.univ (η g₁) (η k₁) →
              Agree Set.univ (η g₂) (η k₂) → E g₁ g₂ = E k₁ k₂)) ∧
            (∀ g ∈ K M₁, ∃ g₁ ∈ K₁, Equivalent g g₁) ∧
            (∀ g ∈ K M₂, ∃ g₂ ∈ K₂, Equivalent g g₂) ∧
            ∀ g₁ ∈ K₁, ∀ g₂ ∈ K₂, ∀ g ∈ K M, ∀ (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂)
              (c : ResidualBases g), ∀ Ψ₁ ∈ States c₁, ∀ Ψ₂ ∈ States c₂, ∀ Ψ ∈ States c,
                (∃ Φ : Functional M (𝓥 c).deg, IsGluedSeries G c₂ c₁ c Ψ₂ Ψ₁ Φ) ∧
                ∀ Φ : Functional M (𝓥 c).deg, IsGluedSeries G c₂ c₁ c Ψ₂ Ψ₁ Φ →
                  ∃ g' ∈ K M, ∃ c' : ResidualBases g',
                    (𝓥 c').IsChangeOfData (V M) (𝓥 c) (u M g' g) Φ ((E g₁ g₂ * F M g) • Ψ)
    (∀ (m : ℕ) (b : Basis ι ℝ 𝔤), (∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) →
      Claims m (fun M => BFLikeTheory.bf (m + 1) M.M b) False) ∧
    ∀ (B : LinearMap.BilinForm ℝ 𝔤) (e : Basis (ι ⊕ ι) ℝ 𝔤) (hB : B.lieInvariant 𝔤)
      (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0),
      (∀ (M : PolarisedManifold 2) (g : GaugeFixing M) (c : ResidualBases g) w x,
        (BFLikeTheory.splitChernSimons M.M B e hB he).loopCoefficient w x ![] •
          (ResidualSpace.ofBases c).shortLoopDifferential x = 0) →
      Claims 1 (fun M => BFLikeTheory.splitChernSimons M.M B e hB he) True :=
  sorry

end BVBFV

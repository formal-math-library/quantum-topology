/-
The theorem that perturbed BF theories are gluing-compatible theories on manifolds with boundary.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.FieldTheory.BVBFV.TSymmetry
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateChange
import Canon.FieldTheoryResults.BVBFV.BulkFace
import Canon.FieldTheoryResults.BVBFV.ClosedState
import Canon.FieldTheoryResults.BVBFV.CoboundaryOperator
import Canon.FieldTheoryResults.BVBFV.Conjugation
import Canon.FieldTheoryResults.BVBFV.DisjointUnion
import Canon.FieldTheoryResults.BVBFV.GaussianPairing
import Canon.FieldTheoryResults.BVBFV.GluedSeries
import Mathlib.LinearAlgebra.Trace

/-!
# Non-abelian BF and split Chern–Simons theory as theories of Atiyah–Segal type

Polarised boundary manifolds get spaces of states with operators that square to zero, and
manifolds get states, which are closed, well defined up to exact terms, multiplicative and
compatible with gluing.
-/

open scoped Manifold ContDiff Topology
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV
open QuantisationTheory.BVBFV (AreEquivalentBy excessRaising)

/-- **Perturbative BF and split Chern–Simons theories are theories of Atiyah–Segal type.**  The
source claims this for all BF-like theories, also for two-dimensional Yang–Mills theory, the Poisson
sigma model and first-order quantum mechanics.  Here it is for these two.

The hidden faces that (3) asks about contribute zero by themselves in BF theory, and in split
Chern–Simons theory for symmetric propagators (`FieldTheoryResults.BVBFV.exists_data_between`).

Let `d = n + 1 ≥ 2`.  On a closed oriented polarised manifold of dimension `n`:

* the states on two complementary unions of components have the space of all states as completed
  tensor product: products embed the algebraic tensor product densely, and every state is the sum of
  a convergent series of products;
* the states on the manifold with reversed orientation and exchanged parts are paired with the given
  ones: any two have exactly one pairing, a formal sum over degrees, and a state whose pairings with
  all of them vanish has no principal part.

For the two models short loops vanish.  On compact manifolds let `W` be residual fields with
gauge-fixing data, the propagator `η`.  Call all data tame in BF theory, and in split Chern–Simons
theory those whose propagators are symmetric up to smooth forms; every manifold has tame data, and
their hidden faces contribute zero.  If `W` is tame or its hidden faces contribute zero, then:

1. `Ω` maps states to states, raises the degree by one, squares to zero, and on the products of
   states of two complementary unions of components it is the differential of a tensor product;
2. the state exists, is a state on residual and boundary fields, and `(ħ² Δ + Ω) ψ = 0`.

Any two data are joined by others: up to smooth forms the propagators satisfy `η' = η + d θ`, and
for every function `f` of the first point there are data with the propagator `η + d (f θ)`.  The
configuration spaces of a change from `W` to `W'` are those of these data in between.  Call `W` and
`W'` related if the hidden faces there contribute zero.  They do so by themselves if `W` and `W'`
are tame, or if those of `W` do and the propagators have the same singularity.  For other data of
split Chern–Simons theory it is a hypothesis.

3. The state of `W` has pushforwards to all smaller or other residual fields and data `W'`.  If
   these are related to `W`, a pushforward is equivalent to the state there: they differ by a
   conjugation of `Ω` and an exact term.
4. On a disjoint union the product of two states is a state.
5. Classes of states glue, by members whose data are compatible with the seam, as in the source.  At
   every seam there are a propagator `η` of the whole and a reflection `r`, and tame data of a piece
   are compatible with the seam if near it their propagator is that of the whole less its mirror
   image, up to smooth forms `η (x, y) - η (x, r y)` on one piece and `η (x, y) - η (r x, y)` on the
   other.  For all data of a piece that are related to tame ones the state is equivalent, in the
   sense of (3), to one on cohomology with compatible data; on the whole, to the one of any tame
   data on cohomology.  Any two states with compatible data can be paired along the seam and pushed
   forward to the cohomology of the whole.  If tame data are related to those chosen there, the
   result is equivalent to the state there.

In split Chern–Simons theory (5) is for the data that are related to those with propagators
symmetric up to smooth forms.  In this theory (3) holds up to a framing factor, as in the source: it
is for the states multiplied by a series in `ħ` that starts with one and depends on the propagator
through its singularity on the diagonal alone.  In (5) the seam adds such a series, which depends on
the propagators of the pieces through their singularities alone.

The states and operators are those of the source:

* a state is the torsion times the exponential of the connected Feynman graphs
  (`FieldTheoryResults.BVBFV.isSummedState_iff_exp_connectedGraphSum`);
* `Ω` comes from the boundary faces of configuration spaces
  (`FieldTheoryResults.BVBFV.ResidualSpace.omega_eq_boundaryOperator`) and is a quantum BFV operator
  (`FieldTheoryResults.BVBFV.ResidualSpace.isBFVOperator_boundaryOperator`);
* a glued state is the state of the whole with the consequent residual fields and propagators
  (`FieldTheoryResults.BVBFV.isGluedState_iff_consequent`);
* any two data are joined by others, without hidden faces between tame ones
  (`StatementNotions.BVBFV.exists_localised`), and in BF theory all data are tame.

If the propagator keeps its singularity, a pushforward in (3) differs from the state by an exact
term alone, in both theories.  In BF theory all equivalences in (3) and (5) are by operators `τ`
that raise the number of letters `𝔸` over that of letters `𝔹`.  No constant but zero does so
(`StatementNotions.BVBFV.smul_one_mem_excessRaising_iff`), so no factor is absorbed.  In split
Chern–Simons theory `τ` may be a constant on manifolds with boundary.  So there the framing factors
are not determined if the singularity changes, nor in (5).

First proved or stated (we believe): Cattaneo, Mnev, Reshetikhin (2015), Perturbative quantum gauge theories on manifolds with boundary.
See more: cmr-perturbative-quantum-gauge p.62
See more: cmr-perturbative-quantum-gauge p.64
See more: cmr-perturbative-quantum-gauge p.9
See more: cmr-perturbative-quantum-gauge p.10
Convention: (3): relevant hidden faces include those of the data between (else false for CS with semisimple 𝔤). (5): tame data have all (CS: symmetric) η; classes glue (last sentence; V_M cohomological), not all states: for su(2), d=4, another η at the seam (p.62) can give exp∫f tr(ad 𝔸)³, not closed if f varies.
Catalogue: qt-thm-w-perturbative-bf-like-theories-form-an-atiyahsega -/
theorem bfLikeModel_isAtiyahSegalTheory :
    (∀ (n : ℕ) (ι : Type) [Fintype ι] (N : Type) [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
      [CompactSpace N] (o : Manifold.Orientation (𝓡 n) N) (A : Set N),
      1 ≤ n → IsClopen A →
      let H := supportedStates ι Empty A Empty.elim o
      let H' := stateSpace ι Aᶜ Empty Empty.elim (-o)
      (∀ s, IsClopen s → IsDenseTensorProduct (H s) (H sᶜ) (H Set.univ) mul ∧
        ∀ F ∈ H Set.univ, ∃ (f : ℕ → H s) (g : ℕ → H sᶜ), ∀ l e,
          HasSum (fun i => (mul (f i).1 (g i).1 l).coeff e) ((F l).coeff e)) ∧
      ∀ F ∈ H Set.univ, (∀ G ∈ H', ∃! z, IsGaussianPairing o F G z) ∧
        ((∀ G ∈ H', IsGaussianPairing o F G 0) → HasNoPrincipalPart o F)) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤],
      let Claims := fun {m : ℕ}
          (V : ∀ P : PolarisedManifold (m + 1), BFLikeTheory (m + 1) P.M (1 : ι → ℤ)) (CS : Prop) =>
        let n := m + 1
        let 𝓜 := PolarisedManifold n
        let 𝓦 : 𝓜 → Type 1 := ResidualSpace
        let Res := fun {P : 𝓜} (W : 𝓦 P) => W.Res
        let 𝓗 := fun {P : 𝓜} (W : 𝓦 P) =>
          List (compositeSpace n P.N ι (Res W) P.aPart W.deg).Point → LaurentSeries ℂ
        let J := 𝓡∂ (n + 1)
        let I := J.prod J
        let X := fun P : 𝓜 => P.M
        let Form := fun (k : ℕ) (P : 𝓜) => (x : X P × X P) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
        let Coh := fun {P : 𝓜} {g : GaugeFixing P} (c : ResidualBases g) =>
          (ResidualSpace.ofBases c : 𝓦 P)
        let H := fun P : 𝓜 =>
          supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation
        let η : ∀ {P : 𝓜}, 𝓦 P → Form n P := fun W => W.propagator
        let Agree := fun {P : 𝓜} (s : Set (X P)) (θ κ : Form n P) =>
          ∃ U ∈ 𝓝ˢ s, ∃ γ : Form n P, Manifold.IsSmoothForm I γ ∧
            ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → θ x = κ x + γ x
        let Tame := fun P : 𝓜 => {W : 𝓦 P | CS → ∃ k : Form n P, AreTSymmetric (η W) k ∧
          ∀ x, J.IsInteriorPoint x → Agree {x} (η W) k}
        let Hidden := fun {P : 𝓜} (W : 𝓦 P) => ∀ (j : ℕ) (E : Fin (j + 3) → Fin (j + 3) → ℕ)
          (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 3)) (x : X P) (q : ℕ)
          (v : Fin q → TangentSpace J x), W.bulkFace (V P) (j := j + 1) E w place x v = 0
        let Joined := fun {P : 𝓜} (s : 𝓦 P → Prop) (W W' : 𝓦 P) =>
          ∃ θ : Form m P, IsSmoothOnTwoPoints P θ ∧
            Agree Set.univ (η W') (η W + Manifold.extDeriv I θ) ∧
            ∀ f : X P → ℝ, ContMDiff J 𝓘(ℝ) ∞ f →
              ∃ U, s U ∧ η U = η W + Manifold.extDeriv I fun x => f x.1 • θ x
        let Related := fun {P : 𝓜} (W U : 𝓦 P) => W ∈ Tame P ∧ U ∈ Tame P ∨ Joined Hidden W U
        let State := fun {P : 𝓜} (W : 𝓦 P) (ψ : 𝓗 W) => W.IsSummedState (V P) ψ
        let Push := fun {P : 𝓜} (W W' : 𝓦 P) (M : Bool → Res W' → Res W → ℝ)
            (φ : 𝓗 W') =>
          ∃ L : Submodule ℝ (Bool × ι × Res W → ℝ), W.IsPushforwardState (V P) W' M L φ
        let One := {z : LaurentSeries ℂ | z = 1 ∨ CS ∧ 0 < (z - 1).order}
        let Equiv := fun {P : 𝓜} (W W' : 𝓦 P) (z : LaurentSeries ℂ) (φ : 𝓗 W') =>
          ∃ ψ : 𝓗 W', State W' ψ ∧ AreEquivalentBy (V P) W W'
            (⨅ _ : ¬CS, excessRaising P ι W'.deg) φ (z • ψ)
        let Exact := fun {P : 𝓜} (W : 𝓦 P) (χ : 𝓗 W) =>
          ∃ ξ ∈ boundedOrderStates ι (Res W) P.aPart W.deg P.boundaryOrientation,
            HasDegree (-1) ξ ∧ IsFormalImage (W.masterOperator (V P)) ξ χ
        let Pull := fun {Y P : 𝓜} (k : 𝓦 P) (f g : X Y → X P) =>
          (fun x => (η k (Prod.map f g x)).compContinuousLinearMap
            (mfderiv I I (Prod.map f g) x) : Form n Y)
        let Near := fun {Y P : 𝓜} (k : 𝓦 P) (σ : Set (X P)) (f : X Y → X P)
            (a b : X P → X P) =>
          {U ∈ Tame Y | Agree (f ⁻¹' σ) (η U) (Pull k f f - Pull k (a ∘ f) (b ∘ f))}
        ∃ F : ∀ P : 𝓜, 𝓦 P → LaurentSeries ℂ,
        let Reached := fun {P : 𝓜} (T : Set (𝓦 P)) => ∀ W : 𝓦 P, ∀ W₀ ∈ Tame P, Related W W₀ →
          ∃ U ∈ T, U.differential = 0 ∧ ∃ M φ, Push W U M φ ∧ Equiv W U (F P U / F P W) φ
        (∀ P : 𝓜, (Tame P).Nonempty ∧ (V P).IsUnimodular ∧
          (∀ W U : 𝓦 P, Joined ⊤ W U ∧
            F P W ∈ One ∧ (Agree Set.univ (η W) (η U) → F P W = F P U)) ∧
          ∀ W : 𝓦 P, (W ∈ Tame P ∨ Hidden W →
            IsCoboundaryOperator (W.boundaryOperator (V P)) (H P Set.univ) ∧
            (∀ s, IsClopen s → ∃ (Ω₁ : Module.End _ (H P s)) (Ω₂ : Module.End _ (H P sᶜ)),
              IsTensorProductDifferential (W.boundaryOperator (V P)) Ω₁ Ω₂) ∧
            Exists (State W) ∧ ∀ ψ : 𝓗 W, State W ψ → W.IsClosedState (V P) ψ) ∧
          ∀ (W' : 𝓦 P) (M : Bool → Res W' → Res W → ℝ), IsResidualReduction W W' M →
            Exists (Push W W' M) ∧
              (Related W W' → ∀ φ, Push W W' M φ → Equiv W W' (F P W' / F P W) φ ∧
                (Agree Set.univ (η W') (η W) → ∀ ψ, State W' ψ → Exact W' (ψ - φ)))) ∧
        ∀ Q R : 𝓜,
          (∀ (W₁ : 𝓦 Q) (W₂ : 𝓦 R) (ψ₁ : 𝓗 W₁) (ψ₂ : 𝓗 W₂), State W₁ ψ₁ → State W₂ ψ₂ →
            State (W₁.disjointUnion W₂) (productState ψ₁ ψ₂)) ∧
          ∀ (P : 𝓜) (G : BoundaryGluing Q R P), ∃ (σ : Set (X P)) (k : 𝓦 P) (r : X P → X P)
              (T₁ : Set (𝓦 Q)) (T₂ : Set (𝓦 R)) (E : 𝓦 Q → 𝓦 R → LaurentSeries ℂ),
            σ = Set.range G.seam ∧ T₁ = Near k σ (G.fold ∘ Sum.inl) id r ∧
            T₂ = Near k σ (G.fold ∘ Sum.inr) r id ∧
            (∀ᶠ x in 𝓝ˢ σ, ContMDiffAt J J ∞ r x ∧ r (r x) = x ∧ (r x = x ↔ x ∈ σ)) ∧
            (∀ (U₁ W₁ : 𝓦 Q) (U₂ W₂ : 𝓦 R), E U₁ U₂ ∈ One ∧ (Agree Set.univ (η U₁) (η W₁) →
              Agree Set.univ (η U₂) (η W₂) → E U₁ U₂ = E W₁ W₂)) ∧ Reached T₁ ∧ Reached T₂ ∧
            ∀ (g : GaugeFixing P) (c : ResidualBases g), (Coh c ∈ Tame P → Reached {Coh c}) ∧
              ∀ U₁ ∈ T₁, ∀ U₂ ∈ T₂, (∃ φ : 𝓗 (Coh c), IsGluedState G c (V Q) (V R) U₁ U₂ φ) ∧
                ((∀ W ∈ Tame P, Related W (Coh c)) →
                  ∀ φ : 𝓗 (Coh c), IsGluedState G c (V Q) (V R) U₁ U₂ φ →
                    ∃ W ∈ Tame P, Equiv W (Coh c) (E U₁ U₂ * F P (Coh c)) φ)
      (∀ (m : ℕ) (b : Basis ι ℝ 𝔤),
        (∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) →
        Claims (fun P : PolarisedManifold (m + 1) => BFLikeTheory.bf (m + 1) P.M b) False) ∧
      ∀ (B : LinearMap.BilinForm ℝ 𝔤) (e : Basis (ι ⊕ ι) ℝ 𝔤) (hB : B.lieInvariant 𝔤)
        (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0),
        (∀ x : 𝔤, ∑ i, e.repr ⁅x, e (Sum.inl i)⁆ (Sum.inl i) = 0) →
        Claims (fun P : PolarisedManifold 2 => BFLikeTheory.splitChernSimons P.M B e hB he) True :=
  sorry

end FieldTheoryResults.BVBFV

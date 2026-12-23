/-
The equivalence of quasi-Hamiltonian spaces and Hamiltonian loop group spaces.
-/
import Canon.FurtherTheory.BanachLoopGroup.Instances
import Canon.Geometry.Manifold.LoopGroup.HolonomyParts
import Canon.Geometry.Manifold.LoopGroup.LoopManifold
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# The equivalence theorem of Alekseev, Malkin and Meinrenken

* `LieGroup.quasiHamiltonian_loopSpace_correspondence`: Hamiltonian loop group spaces with proper
  moment map correspond to compact quasi-Hamiltonian spaces.
-/

open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)]

/-- **Quasi-Hamiltonian spaces and Hamiltonian loop group spaces.**  A map into the Banach Lie group
`LG` (`FurtherTheory.BanachLoopGroup`) is smooth iff its composites with the smooth functions on `G`
are smooth maps into the functions of class `H^s`, which determines the smooth structure of `LG`.
Evaluation at `0` is a surjective smooth homomorphism from `LG` with kernel `ΩG`, the gauge action
is intertwined by the holonomy with conjugation, and `ϖ` is smooth, invariant, with
`dϖ = -Hol^* χ`.  A quasi-Hamiltonian space is compact iff its moment map is proper.

(a) The based loops act freely and properly on a Hamiltonian loop group space with proper moment
map; the quotient is compact, the disjoint sum of compact manifolds, one for each dimension, on
each of which a unique two-form pulls back to `σ + Ψ^* ϖ` and makes it quasi-Hamiltonian; a space
with its holonomy manifold is the fibre product with the connections.  The same holds when the
components of the space have different model spaces: the quotient is then a compact
quasi-Hamiltonian manifold, given in each dimension.

(b) The fibre product of a compact quasi-Hamiltonian space with the connections, with the action
`γ • (p, A) = (γ 0 • p, γ • A)`, the form `pr₁^* ω - pr₂^* ϖ` and the second projection, is a loop
space with proper moment map and with the given space as holonomy manifold.

The two constructions are mutually inverse up to isomorphism: every compact quasi-Hamiltonian
manifold, in finitely many dimensions, is the holonomy manifold of a loop group space with proper
moment map, and two loop group spaces with proper moment maps are isomorphic iff their holonomy
manifolds are.

Catalogue: qt-thm-w-quasi-hamiltonian-g-spaces-correspond-to-hamilto
First proved or stated (we believe): Alekseev–Malkin–Meinrenken (1998), Lie group valued moment maps.
See more: amm-lie-group-valued p.17
See more: amm-lie-group-valued p.4
See more: amm-lie-group-valued p.5
Convention: generating fields (sources differ) are p.4's `v^r - v^l`, velocities of `exp (t ξ) • x`; with the text's `exp (-t ξ) • x` our formalisation of the theorem fails in Lean, the form not basic; kernel axiom: p.5's; one model space per part: a manifold of several dimensions or models is given by a part for each. In detail: only for p.4's does our formalisation of `ι (v_ξ) ϖ = -d⟨A, ξ⟩ + (1/2) Hol^* (θ + θ̄, ξ 0)` (p.17) hold in Lean; with the other, based `ξ` give `ι (ξ_N) (σ + Ψ^* ϖ) = 2 d⟨Ψ, ξ⟩`, not zero, and our formalisation of `pr₁^* ω - pr₂^* ϖ` fails the moment condition in Lean (`Lemmas.StatementNotions.LoopGroupSign`); p.5's `ker ω = {ξ_M : Ad ξ = -ξ}` is equivalent to `ker ω ∩ ker dΦ = 0` by the other axioms; finite-dimensional components of different dimension and Banach components of different model spaces are separate parts. -/
theorem quasiHamiltonian_loopSpace_correspondence
    (m : OrthogonalStructure 𝓘(ℝ, E) G) (_hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    ((((∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (N : Type) [TopologicalSpace N]
        [ChartedSpace P N] (φ : N → SobolevLoop E G s),
        ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
          ∀ (n : ℕ) (f : G → Fin n → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ f),
            ContMDiff (M' := LoopAlgebra (Fin n → ℝ) s) 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra (Fin n → ℝ) s) ∞
              fun p => (φ p).comp f hf) ∧
      Function.Surjective (SobolevLoop.evalHom (E := E) (G := G) (s := s) (0 : AddCircle (1 : ℝ))) ∧
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ∞
        (SobolevLoop.evalHom (E := E) (G := G) (s := s) (0 : AddCircle (1 : ℝ)))) ∧
      (∀ (γ δ : SobolevLoop E G s) (A : LoopConnection E s),
        (1 : SobolevLoop E G s).gaugeAction A = A ∧
        (γ * δ).gaugeAction A = γ.gaugeAction (δ.gaugeAction A) ∧
        (loopHolonomy (γ.gaugeAction A) 1 : G) =
          γ (0 : AddCircle (1 : ℝ)) * loopHolonomy A 1 * (γ (0 : AddCircle (1 : ℝ)))⁻¹)) ∧
    (Manifold.IsSmoothForm 𝓘(ℝ, LoopConnection E s) (loopConnectionForm (s := s) m) ∧
      (∀ (γ : SobolevLoop E G s) (A : LoopConnection E s) (v : Fin 2 → LoopConnection E s),
        loopConnectionForm m (γ.gaugeAction A) (fun i =>
          mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, LoopConnection E s) γ.gaugeAction A (v i)) =
          loopConnectionForm m A v) ∧
      ∀ (A : LoopConnection E s) (v : Fin 3 → LoopConnection E s),
        Manifold.extDeriv 𝓘(ℝ, LoopConnection E s) (loopConnectionForm (s := s) m) A v =
          -m.cartanThreeForm (loopHolonomy A 1) (fun i => mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
            (fun A : LoopConnection E s => (loopHolonomy A 1 : G)) A (v i)))) ∧
    ((∀ (d : ℕ) (M : QuasiHamiltonianSpace.{v} m d),
      CompactSpace M.carrier ↔ IsProperMap M.momentMap) ∧
    (∀ N : HamiltonianLoopSpace.{v} m s, IsProperMap N.momentMap →
      ((∀ γ ∈ SobolevLoop.basedSubgroup E G s, ∀ x : N.carrier, γ • x = x → γ = 1) ∧
        ProperSMul (SobolevLoop.basedSubgroup E G s) N.carrier) ∧
      (CompactSpace (HolonomyQuotient E G s N.carrier) ∧
        T2Space (HolonomyQuotient E G s N.carrier)) ∧
      (∃ (P : HolonomyParts N) (e : HolonomyQuotient E G s N.carrier ≃ₜ Σ d, P.part d),
        ∀ d, (∀ x hx, e (Quotient.mk _ x) = ⟨d, P.proj d ⟨x, hx⟩⟩) ∧
          CompactSpace (P.part d) ∧
          ∃ τ, P.IsInducedForm d τ ∧ (∀ τ', P.IsInducedForm d τ' → τ' = τ) ∧
            IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d)) ∧
      ∀ (d : ℕ) (M : QuasiHamiltonianSpace.{v} m d) (q : N.carrier → M.carrier),
        M.IsHolonomyManifoldOf N q → N.IsFibreProduct M q) ∧
    (∀ N : HamiltonianLoopManifold.{v} m s, IsProperMap N.momentMap →
      ((∀ γ ∈ SobolevLoop.basedSubgroup E G s, ∀ x : N.carrier, γ • x = x → γ = 1) ∧
        ProperSMul (SobolevLoop.basedSubgroup E G s) N.carrier) ∧
      (CompactSpace (HolonomyQuotient E G s N.carrier) ∧
        T2Space (HolonomyQuotient E G s N.carrier)) ∧
      ∃ M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d, N.IsHolonomyManifold M ∧
        (∀ d, CompactSpace (M d).carrier) ∧ {d | Nonempty (M d).carrier}.Finite ∧
        Nonempty (HolonomyQuotient E G s N.carrier ≃ₜ Σ d, (M d).carrier))) ∧
    ((∀ (d : ℕ) (M : QuasiHamiltonianSpace.{v} m d), CompactSpace M.carrier →
      ∃ (N : HamiltonianLoopSpace.{v} m s) (q : N.carrier → M.carrier),
        N.IsFibreProduct M q ∧
        (∀ (γ : SobolevLoop E G s) x, q (γ • x) = γ (0 : AddCircle (1 : ℝ)) • q x ∧
          N.momentMap (γ • x) = γ.gaugeAction (N.momentMap x)) ∧
        (∀ x v, N.form x v = M.form (q x) (fun i => mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x (v i)) -
          loopConnectionForm m (N.momentMap x)
            (fun i => mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x (v i))) ∧
        M.IsHolonomyManifoldOf N q ∧ IsProperMap N.momentMap) ∧
    (∀ M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d, (∀ d, CompactSpace (M d).carrier) →
      {d | Nonempty (M d).carrier}.Finite →
      ∃ N : HamiltonianLoopManifold.{v} m s,
        IsProperMap N.momentMap ∧ N.IsHolonomyManifold M)) ∧
    ∀ (N N' : HamiltonianLoopManifold.{v} m s) (M M' : (d : ℕ) → QuasiHamiltonianSpace.{v} m d),
      IsProperMap N.momentMap → IsProperMap N'.momentMap →
      N.IsHolonomyManifold M → N'.IsHolonomyManifold M' →
        (N.IsIsomorphic N' ↔ ∀ d, (M d).IsIsomorphic (M' d)) := sorry

end LieGroup

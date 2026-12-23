/-
Blanchet's category gives the Witten–Reshetikhin–Turaev theory of `SU(N)`: statement.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Homfly.SUNSkein
import Canon.ReshetikhinTuraev.GraphTQFT
import Canon.ReshetikhinTuraev.Invariant
import Canon.ReshetikhinTuraev.StateSpace
import Canon.Skein.Hecke.MarkovTrace
import Canon.Surface.Basic
import Canon.TensorCat.AdditiveCompletion
import Canon.TensorCat.GaussSum
import Canon.Tilting.QuantumGroupRibbon
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The field theory of `H^{N,K}` and the `SU(N)` invariants

* `Homfly.sunSkein_tqft_eq_wrt`: the Reshetikhin–Turaev construction applied to the completion
  of `H^{N,K}` under direct sums gives a field theory on extended surfaces and bordisms, the
  restriction of its graph theory, whose numbers are those of the quantum group category of `sl_N`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR QuantumGroup
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Homfly

/-- **Blanchet's Hecke-algebra theory recovers the `SU(N)` Witten–Reshetikhin–Turaev
invariants.**

Let `N ≥ 2`, `K ≥ 1`, `s = exp(πi/(N+K))` and `x = exp(-πi/(N(N+K)))`, and let `H` be `H^{N,K}`
with finite direct sums added, with its twist `θ`.  It is modular and its simple objects are the
Young objects of the diagrams of `Γ_{N,K}`.  For every square root `D` of its dimension the
Reshetikhin–Turaev construction applied to `H` gives its theory on surfaces with coloured points
and bordisms with coloured ribbon graphs: the functor of the universal construction from the
invariants of `H` of closed manifolds with coloured graphs.  Restricting this to surfaces without
points and bordisms with the empty graph gives a field theory `Z` on extended surfaces and
extended bordisms:
the space `V(S)` is the one of `S` without points, and the map of a bordism is the one of the
bordism with the empty graph, with the same isomorphisms for the empty surface and for disjoint
unions.  The spaces are finite-dimensional, `V(S)` is the state space of `H`
of the genus of `S` for connected `S`, and for the category `Q` of tilting modules of quantum
`sl_N` at `q = s` modulo negligible morphisms, with the braiding and twist of the R-matrix,

* `Q` is modular of dimension `D²`, and every closed oriented 3-manifold has the same
  Reshetikhin–Turaev invariant for `H` as for `Q`, with the same `D`;
* the number of a closed extended bordism of weight `n` is this invariant times
  `(D/Δ)^n`, where `Δ` is the Gauss sum of the inverse twists; with weight `0` it is the invariant
  itself.

Catalogue: qt-thm-w-blanchet-s-hecke-algebra-tqft-recovers-the-su-n
Convention: the anomaly is resolved by Lagrangian subspaces and integer weights, one form of `p₁`-structures; the weight counts the signature of a bounding 4-manifold; `q` is the parameter whose square is `exp(2πi/(N+K))`, with `q^(1/N) = x⁻¹`; modularity and the list of simples, which the source takes as known, are asserted too.
First proved or stated (we believe): Turaev (1994), Quantum Invariants of Knots and 3-Manifolds [field theory of a modular category]; Yokota (1997), Skeins and quantum SU(N) invariants of 3-manifolds [skein construction of the invariants]; Blanchet (2000), Hecke algebras, modular categories and 3-manifolds quantum invariants [the category H^{N,K}]. -/
theorem sunSkein_tqft_eq_wrt (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + K)))
    (hx : (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + K))))
    (C : CartanDatum (Fin (N - 1))) (hC : C.cartan = CartanMatrix.A (N - 1))
    (hd : ∀ i, C.d i = 1) :
    let H := TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (SUNSkeinCategory.twist x s)
    TensorCat.IsModular ℂ θ ∧
    (∃ e : YoungDiagram.admissible N K ≃ TensorCat.SimpleClass H,
      ∀ μ : YoungDiagram.admissible N K,
        Nonempty ((e μ).out ≅
          (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
            (SUNSkeinCategory.young x s μ.1))) ∧
    ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θ →
      ∃ (_ : BraidedCategory (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)))
        (_ : RightRigidCategory (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)))
        (θQ : 𝟭 (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)) ≅
          𝟭 (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index))),
        Tilting.quantumGroupCategory.IsRMatrixRibbon C x⁻¹ θQ ∧
        TensorCat.IsModular ℂ θQ ∧
        D ^ 2 = TensorCat.premodularDim ℂ θQ ∧
        (∀ (M : ClosedOrientedManifold 3) (z : ℂ),
          ReshetikhinTuraev.IsInvariant ℂ θ D M.carrier M.orientation z ↔
            ReshetikhinTuraev.IsInvariant ℂ θQ D M.carrier M.orientation z) ∧
        ∃ (_ : Finite (TensorCat.SimpleClass H))
          (obj : DecoratedSurface H → ModuleCat.{0} ℂ)
          (map : ∀ {S T : DecoratedSurface H}, DecoratedCobordism S T → (obj S ⟶ obj T))
          (μ : ∀ S T : DecoratedSurface H, obj S ⊗ obj T ≅ obj (S.sum T))
          (u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
          ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map μ u ∧
          let V : ExtendedSurface → ModuleCat.{0} ℂ := fun S =>
            obj ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
          ∃ Z : ExtendedTQFTB fun S => V S,
            Z.unit.symm 1 = u.hom.hom (1 : ℂ) ∧
            (∀ (S S' : ExtendedSurface) (X : ExtendedBordismB S S'),
              ∃ M : DecoratedCobordism (C := H) ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
                  ⟨S', ∅, Set.finite_empty, Set.injOn_empty _⟩,
                M.toBordismB = X.toBordismB ∧ M.weight = X.weight ∧ M.graph.nhd = ∅ ∧
                Z.map X = (map M).hom) ∧
            (∀ (S S' : ExtendedSurface)
              (M : DecoratedCobordism (C := H)
                (DecoratedSurface.sum ⟨S, ∅, Set.finite_empty, Set.injOn_empty _⟩
                  ⟨S', ∅, Set.finite_empty, Set.injOn_empty _⟩)
                ⟨S.sum S', ∅, Set.finite_empty, Set.injOn_empty _⟩),
              M.IsMappingCylinder (Diffeomorph.refl _ (S.sum S').surface.carrier _) →
              ∀ (v : V S) (w : V S'),
                Z.tensor S S' (v ⊗ₜ[ℂ] w) =
                  (map M).hom ((μ _ _).hom.hom (v ⊗ₜ[ℂ] w))) ∧
            (∀ S : ExtendedSurface, Module.Finite ℂ (V S)) ∧
            (∀ (g : ℕ) (S : ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
              Nonempty (V S ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ H g)) ∧
            ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, ∃ z : ℂ,
              ReshetikhinTuraev.IsInvariant ℂ θQ D X.toBordismB.carrier
                X.toBordismB.orientation z ∧
              Z.unit (Z.map X (Z.unit.symm 1)) =
                (D / TensorCat.gaussSum ℂ θQ (-1)) ^ X.weight * z :=
  sorry

end Homfly

end

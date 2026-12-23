/-
Rigidity of complete hyperbolic manifolds of finite volume under homeomorphisms: proof.
-/
import Canon.Hyperbolic.QuasiconformalRigidity.Statements
import Canon.Lemmas.Hyperbolic.Rigidity.Structure.Rigidity

/-!
# Proof of the rigidity of hyperbolic manifolds of finite volume
-/

open scoped ContinuousMap

universe u v

namespace Hyperbolic

set_option linter.unusedVariables false in -- the hypothesis `hf` is that of the statement
/-- The homeomorphism gives an isomorphism of fundamental groups, which an isometry realises.

Route: Not Mostow's route through the boundary map of the lifted quasiconformal map: the
homeomorphism induces an isomorphism of fundamental groups
(`Hyperbolic.ManifoldStructure.exists_mulEquiv_isRealizedBy`), each manifold is covered by
hyperbolic space with a deck group that is a torsion-free lattice
(`Hyperbolic.ManifoldStructure.exists_eq_ofCovering`, the theorem of Killing and Hopf, and
`Hyperbolic.ManifoldStructure.isTorsionFreeLattice_deckGroup`), and the rigidity of such lattices in
the proof of Mostow and Prasad (`Hyperbolic.HalfSpaceModel.exists_conj_isometry_of_lattice`) gives
the isometry, so quasiconformality is not used. Uniqueness: the lifts of two admissible maps differ
by an isometry commuting with the deck group, whose centraliser is trivial
(`Hyperbolic.ManifoldStructure.apply_eq_of_commute_deck`). -/
theorem exists_isIsometryInducingSameIso_and_eq_of_quasiconformal_proved (n : ℕ) (hn : 2 < n + 1)
    (M : Type u) (N : Type v)
    [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace M] [ConnectedSpace N]
    (S : ManifoldStructure (n + 1) M) (T : ManifoldStructure (n + 1) N)
    (hS : S.IsCompleteOfFiniteVolume) (hT : T.IsCompleteOfFiniteVolume) (f : M ≃ₜ N)
    (hf : S.IsQuasiconformal T f) :
    (∃ g : M → N, Function.Surjective g ∧
        ∀ a b, T.pathEDist (g a) (g b) = S.pathEDist a b) ∧
      (∃ g : C(M, N), S.IsIsometryInducingSameIso T ⟨f, f.continuous⟩ g) ∧
      ∀ g₁ g₂ : C(M, N), S.IsIsometryInducingSameIso T ⟨f, f.continuous⟩ g₁ →
        S.IsIsometryInducingSameIso T ⟨f, f.continuous⟩ g₂ → g₁ = g₂ := by
  have : T2Space M := S.t2Space
  have : SecondCountableTopology M := S.secondCountableTopology
  have : T2Space N := T.t2Space
  have : SecondCountableTopology N := T.secondCountableTopology
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨φ, hφ⟩ := ManifoldStructure.exists_mulEquiv_isRealizedBy f x
  obtain ⟨g, hg, hgφ⟩ := ManifoldStructure.exists_pathEDist_map_isRealizedBy (by omega) S T
    hS.1 hS.2 hT.1 hT.2 x (f x) φ
  refine ⟨⟨g, g.surjective, hg⟩, ⟨⟨g, g.continuous⟩, g.surjective, hg, x, f x, φ, hφ, hgφ⟩, ?_⟩
  rintro g₁ g₂ ⟨-, h₁, x₁, y₁, φ₁, hf₁, hg₁⟩ ⟨-, h₂, x₂, y₂, φ₂, hf₂, hg₂⟩
  exact ManifoldStructure.eq_of_isRealizedBy_common (by omega) S T hS.1 hS.2 hT.1
    h₁ h₂ hf₁ hg₁ hf₂ hg₂

end Hyperbolic

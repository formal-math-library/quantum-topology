/-
Rigidity under quasiconformal maps: statements.
-/
import Canon.Hyperbolic.AdmissibleMap
import Canon.Hyperbolic.GeometricNearness
import Canon.Hyperbolic.HyperbolicManifold
import Canon.MeasureTheory.FiniteCovolume
import Canon.Topology.MetricSpace.IsometryTopology
import Canon.Topology.MetricSpace.LinearDilatation

/-!
# Mostow's rigidity theorem for quasiconformal maps

Hyperbolic space of dimension `n + 1` is the upper half-space `Hyperbolic.HalfSpaceModel n` with
its distance, and the isometry group is the group of its distance-preserving bijections with the
compact-open topology.
-/

open scoped ContinuousMap

namespace Hyperbolic

/-- Mostow's main theorem.  In hyperbolic space of dimension `n + 1 > 2` let `Γ` and `Γ'` be
discrete subgroups of finite covolume of the group of all isometries, with its compact-open
topology, `θ` an isomorphism of `Γ` onto `Γ'` and `φ` a quasiconformal homeomorphism of the space
with `φ (γ x) = θ γ (φ x)`.  Then `θ` is the conjugation by an isometry `ψ`.  The local
compactness of the isometry group, which is true in every dimension, is not assumed.

Catalogue: qt-thm-w-ref-add-maintheorem -/
theorem exists_conj_of_quasiconformal_equivariant (n : ℕ) (hn : 2 < n + 1) :
    letI : TopologicalSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
      IsometryEquiv.compactOpenTopology (HalfSpaceModel n) (HalfSpaceModel n)
    ∀ (Γ Γ' : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)),
      DiscreteTopology Γ → DiscreteTopology Γ' → Γ.HasFiniteCovolume → Γ'.HasFiniteCovolume →
        ∀ (θ : Γ ≃* Γ') (φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n),
          Quasiconformal.IsQuasiconformal φ →
          (∀ (γ : Γ) (x : HalfSpaceModel n),
            φ ((γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) x) =
              (θ γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (φ x)) →
          ∃ ψ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ γ : Γ,
            (θ γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) =
              ψ * (γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) * ψ⁻¹ :=
  sorry

/-- Rigidity of hyperbolic manifolds under quasiconformal homeomorphisms.  Let `S` and `T` be
structures of connected hyperbolic manifolds of dimension `n + 1 > 2`, complete of finite volume,
and `f` a homeomorphism that is quasiconformal for their path distances.  Then there is a
surjective map that preserves the path distances, there is one that induces the same isomorphism
of fundamental groups as `f` (Mostow's admissible maps), and any two such maps are equal.

Catalogue: qt-thm-w-ref-add-corollary122 -/
theorem exists_isIsometryInducingSameIso_and_eq_of_quasiconformal (n : ℕ) (hn : 2 < n + 1)
    (M N : Type*)
    [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace M] [ConnectedSpace N]
    (S : ManifoldStructure (n + 1) M) (T : ManifoldStructure (n + 1) N)
    (hS : S.IsCompleteOfFiniteVolume) (hT : T.IsCompleteOfFiniteVolume) (f : M ≃ₜ N)
    (hf : S.IsQuasiconformal T f) :
    (∃ g : M → N, Function.Surjective g ∧
        ∀ a b, T.pathEDist (g a) (g b) = S.pathEDist a b) ∧
      (∃ g : C(M, N), S.IsIsometryInducingSameIso T ⟨f, f.continuous⟩ g) ∧
      ∀ g₁ g₂ : C(M, N), S.IsIsometryInducingSameIso T ⟨f, f.continuous⟩ g₁ →
        S.IsIsometryInducingSameIso T ⟨f, f.continuous⟩ g₂ → g₁ = g₂ :=
  sorry

end Hyperbolic

import Canon.Cluster.XMutationRun
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.GarsideBaxter.BirationalAgreement
import Canon.GarsideBaxter.DecoratedSurface
import Canon.FurtherTheorems.QuantumModularAction
import Canon.Surface.IdealTriangulation.Moves

/-!
# The action of the mapping class group on the quantum spaces of a surface
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.QuantumModularAction

/-- **The mapping class group of a punctured surface acts on its quantum `X`-space and on its
quantum double** by automorphisms.

The surface `M` of genus `g` is compact and oriented, and `P` is the set of its punctures, with
special points on the boundary if there is one.  A closed `M` with `n = |P|` punctures and
`2 * g - 2 + n > 0` has an ideal triangulation without self-folded triangles.  Every such
triangulation `T` is a chart of the two quantum spaces, with the quantum tori of its feed.

* For `SL₂`, exactly one map `φ` of the quantum tori is the quantum mutation attached to a flip from
  `T` to a triangulation without self-folded triangles, in the direction of the exchanged diagonal.
  For every ideal pentagon with the diagonals `d` and `d'`, the composite of the quantum mutations
  along its five flips, of the two diagonals in turn, is the identity; the diagonals then have each
  other's names.
* For `SL_m` with `m ≥ 2`, a homomorphism `ρ` sends the mapping classes to automorphisms of both
  spaces.  In the coordinates of `T`, a mapping class `φ` acts on the moduli space of framed local
  systems by a composite of mutations and a relabelling, and for every such composite `ρ φ` is the
  composite of the quantum mutations in the same directions and of the same relabelling.

Convention: the action is given in a chart `T` without self-folded triangles, where each flip in `T` is a mutation of the feed; it is stated for `SL_m` and for surfaces with special points, as in the source.

Catalogue: qt-thm-w-part-kashaev-quantum-teichmuller-unitary-1 -/
theorem exists_mappingClass_action {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 2) M) {g b : ℕ} {P : Finset M}
    (hM : GarsideBaxter.IsDecoratedSurface M g b P) :
    (b = 0 → 2 < 2 * g + P.card →
      ∃ (F E : Type) (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
        ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] [DecidableEq F]
      (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E), (∀ f, Function.Injective (T.side f)) →
      (∀ T' f₁ k₁ f₂ k₂, f₁ ≠ f₂ → T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ →
        (∀ f, Function.Injective (T'.side f)) → ∃! φ, IsQuantumFlip T T' (T.side f₁ k₁) φ) ∧
      (∀ d d', IsPentagon T d d' →
        IsClusterTransformationMap (triangulationFeed T 2) [d, d', d, d', d] (Equiv.swap d d') 1) ∧
      ∀ m, 2 ≤ m →
        let ActsBy : Surface.MarkedMod o (P : Set M) → List (Cluster.InnerVertex T.side m) →
            Equiv.Perm (Cluster.InnerVertex T.side m) → Prop := fun φ ks π =>
          GarsideBaxter.IsBirationallyEqual
            (Obj := fun K _ => FockGoncharov.FramedLocalSystem K m P)
            (fun _ _ => FockGoncharov.FramedLocalSystem.IsIsomorphic)
            (fun _ _ => FockGoncharov.HasInnerCoordinates T)
            (fun _ _ => IsMappingClassImage φ)
            fun _ _ x v => Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks x (π v)
        ∃ ρ : Surface.MarkedMod o (P : Set M) ⟶ GrpCat.of (QuantumAut (triangulationFeed T m)),
          ∀ φ, (∃ ks π, ActsBy φ ks π) ∧
            ∀ ks π, ActsBy φ ks π → IsClusterTransformationMap (triangulationFeed T m) ks π (ρ φ) :=
  sorry

end FurtherTheorems.QuantumModularAction

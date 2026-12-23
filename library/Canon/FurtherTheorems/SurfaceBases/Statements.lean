/-
The bases of bangles and of bracelets of the cluster algebra of a surface without punctures.
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.Cluster.SemifieldSeed.PositiveLaurent
import Canon.MarkedSurface.BandGraph.GeometricType
import Canon.FurtherTheorems.SurfaceBases
import Canon.StatementNotions.UpperClusterAlgebra
import Canon.Surface.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The bangle and the bracelet basis of a surface without punctures

Two statements of Musiker, Schiffler and Williams about the elements of the compatible collections
of arcs and loops, read with bangles and read with bracelets. Without coefficients both families
are bases of the cluster algebra, which is its own upper cluster algebra. With coefficients of full
rank they are bases whose members are positive Laurent polynomials in every cluster.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SurfaceBases

open ClusterAlgebra Cluster MarkedSurface

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The two bases without coefficients, and with coefficients of full rank.** Let `(S, M)` be a
bordered surface without punctures and with at least two marked points, and `T` an ideal
triangulation with triangles `R`.

Let `S₀` be a seed without coefficients, the semifield `P` having a single element, whose exchange
matrix is the signed adjacency matrix of `T`, of any rank, and let `A` be its cluster algebra. Then:

* the upper cluster algebra of `A` is `A`;
* the elements of the compatible collections read with bracelets are a basis of `A` over `ℤ`,
  indexed by the collections, and so are those of the collections read with bangles.

Let now `S₀` be a seed of geometric type with the same exchange matrix, whose extended exchange
matrix `E` has full rank `n`. Then the elements of the collections, read with bangles and read with
bracelets, are two bases of its cluster algebra over `ℤP`, and all of them have positive Laurent
expansions with respect to every cluster.

Catalogue: qt-thm-w-part-msw-snake-graph-expansion-2 -/
theorem upperClusterAlgebra_eq_and_exists_bases {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) {n : ℕ}
    (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ R : Realisation o T,
      (∀ {P : Type u} [CoefficientSemifield P] [Subsingleton P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)) (hB₀ : S₀.B = R.matrix),
        StatementNotions.upperClusterAlgebra (MonoidAlgebra.of ℤ P) S₀.algebraicIndependent
          S₀.generates S₀.y S₀.skewSymmetrizable = S₀.clusterAlgebra ∧
        (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) ℤ S₀.clusterAlgebra,
          ∀ C, (b C : F) = braceletProduct hS hbd hT hTri R hB₀ C) ∧
        ∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) ℤ S₀.clusterAlgebra,
          ∀ C, (b C : F) = bangleElement hS hbd hT hTri R hB₀ C) ∧
      ∀ {m : ℕ} {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)) (gen : Fin m → P)
        (E : Matrix (Fin n ⊕ Fin m) (Fin n) ℤ), S₀.IsGeometricType gen E →
        ∀ hB₀ : S₀.B = R.matrix, (E.map (fun z : ℤ => (z : ℚ))).rank = n →
        (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
          ∀ C, (b C : F) = bangleElement hS hbd hT hTri R hB₀ C) ∧
        (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
          ∀ C, (b C : F) = braceletProduct hS hbd hT hTri R hB₀ C) ∧
        ∀ U, S₀.Reachable U → ∀ C, bangleElement hS hbd hT hTri R hB₀ C ∈ U.positiveLaurent ∧
          braceletProduct hS hbd hT hTri R hB₀ C ∈ U.positiveLaurent := sorry

/-- **Positivity of the two bases.** Let `(S, M)` be a bordered surface without punctures and with at
least two marked points, and `T` an ideal triangulation with triangles `R`. Let `S₀` be a seed of
geometric type whose exchange matrix is the signed adjacency matrix of `T` and whose extended
exchange matrix `E` has full rank `n`, and let `A` be its cluster algebra. Then the elements of the
compatible collections read with bangles are a basis of `A` over `ℤP`, and so are those of the
collections read with bracelets. Every element of both is, for each seed of `A`, a Laurent
polynomial in its cluster whose coefficients are sums of elements of `P`, with nothing subtracted.

Catalogue: qt-thm-w-part-msw-snake-graph-expansion-3 -/
theorem exists_bases_and_mem_positiveLaurent {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) {n : ℕ}
    (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {m : ℕ} {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)) (gen : Fin m → P)
      (E : Matrix (Fin n ⊕ Fin m) (Fin n) ℤ), S₀.IsGeometricType gen E →
      ∀ hB₀ : S₀.B = R.matrix, (E.map (fun z : ℤ => (z : ℚ))).rank = n →
      (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
        ∀ C, (b C : F) = bangleElement hS hbd hT hTri R hB₀ C) ∧
      (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
        ∀ C, (b C : F) = braceletProduct hS hbd hT hTri R hB₀ C) ∧
      ∀ U, S₀.Reachable U → ∀ C, bangleElement hS hbd hT hTri R hB₀ C ∈ U.positiveLaurent ∧
        braceletProduct hS hbd hT hTri R hB₀ C ∈ U.positiveLaurent := sorry

end FurtherTheorems.SurfaceBases

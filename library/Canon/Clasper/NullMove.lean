/-
Null claspers for a knot in an oriented 3-manifold and simultaneous surgery on them.
-/
import Canon.Clasper.Graph
import Canon.Clasper.FramedSurgery
import Canon.Clasper.YSurgery
import Canon.Manifold3.FiniteType

/-!
# Null claspers and null moves

Let `K` be a knot in an oriented 3-manifold `M`.  A null clasper for `K` is a clasper in the
complement of `K`, with annular leaves and with a node in each component, each of whose leaves is
null-homologous in that complement.  In the 3-sphere this says that each leaf has linking number
zero with `K`; a Y-shaped null clasper is the case of one node and three leaves.  Simultaneous
surgery on disjoint null claspers turns the pair `(M, K)` into a pair `(M', K')`.

## Main definitions

* `Clasper.GraphClasper.IsNullClasper K G`: the clasper `G` is a null clasper for `K`.
* `Clasper.IsNullSurgeryResult K G I o' K'`: simultaneous surgery on the claspers `G i`, `i ∈ I`,
  turns the manifold into `(M', o')` and the knot `K` into `K'`.  It is a relation for all claspers
  in the complement of `K`; in a null move they are null.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The graph clasper `G` in the complement of the knot `K` of the oriented 3-manifold `(M, o)` is
a **null clasper** for `K`: it has no disk-leaf, it has a node and each of its components has one,
and the core of each of its leaves is null-homologous in the complement of `K`.

See more: garoufalidis-rozansky-loop-expansion-kontsevich p.5
Convention: a leaf's core is the circle round the hole of its annulus in a star chart, in any atlas, in either orientation; H₁ of the complement is the abelianised fundamental group; `M` is any oriented 3-manifold, where the source takes an integral homology sphere. -/
def GraphClasper.IsNullClasper (K : Knot.Link (𝓡 3) M 1) (G : GraphClasper o K.carrier) : Prop :=
  G.IsAllowable ∧ 0 < G.numNodes ∧
    ∀ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
      IsAtlas o K.carrier G.leaf G.diskLeaf G.node G.edge ends twist χ →
      ∀ (l : Fin G.numLeaves) (L : Knot.Link (𝓡 3) M 2),
        (∀ t, L 0 t = K 0 t) →
        (∀ t : ℝ, L 1 t = χ (Sum.inl l) (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) →
        Manifold3.linkingHomology L (show (0 : Fin 2) ≠ 1 by decide) = 1

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M']

/-- **Simultaneous surgery on the claspers `G i`, `i ∈ I`, turns the pair `(M, K)` into the pair
`(M', K')`.**  The framed links associated with these claspers, in disjoint regular neighbourhoods
of the claspers away from `K`, make up one framed link, the oriented manifold `(M', o')` is the
result of surgery on it through a map `f` of the complement of the link, and the image `f ∘ K` is
isotopic to `K'`.

This is the operation of a null move.  Surgery is defined for all claspers in the complement of `K`,
so nullity is not part of the relation: in a null move every `G i` is moreover a null clasper for
`K`, which is the separate condition `GraphClasper.IsNullClasper`.

See more: garoufalidis-rozansky-loop-expansion-kontsevich p.5
Convention: a relation: any orientation-preserving identification of the surgered manifold with `(M', o')` is allowed and the knot is up to isotopy, so the results are one class of pairs up to oriented diffeomorphism and isotopy; `M`, `M'` are any oriented 3-manifolds and the claspers need not be null. -/
def IsNullSurgeryResult {m : ℕ} (K : Knot.Link (𝓡 3) M 1)
    (G : Fin m → GraphClasper o K.carrier) (I : Finset (Fin m))
    (o' : Manifold.Orientation (𝓡 3) M') (K' : Knot.Link (𝓡 3) M' 1) : Prop :=
  ∃ (U : Fin m → Set M) (κ : (i : Fin m) → Fin (G i).numEdges × Bool → ℝ × ℂ → M) (f : M → M')
    (ν : (Σ i : I, Fin (G i).numEdges × Bool) → ℝ × ℂ → M') (K₁ : Knot.Link (𝓡 3) M' 1),
    (∀ i ∈ I, (G i).IsSurgeryTube (U i) (κ i) ∧ ∀ t, K 0 t ∉ U i) ∧
      (I : Set (Fin m)).PairwiseDisjoint U ∧
      IsFramedSurgery o (fun x : Σ i : I, Fin (G i).numEdges × Bool => κ x.1 x.2) o' f ν ∧
      (∀ t, K₁ 0 t = f (K 0 t)) ∧ K₁.IsotopicB K'

end Clasper

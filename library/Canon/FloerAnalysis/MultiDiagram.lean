/-
Heegaard multi-diagrams on an abstract Riemann surface, their multi-periodic domains and their
data for holomorphic polygons.
-/
import Canon.FloerAnalysis.Diagram

/-!
# Heegaard multi-diagrams

A multi-diagram is a closed Riemann surface with several families of circles, any two of which
form a pointed diagram, with common basepoints and without triple points.  Holomorphic polygons
have their edges on the tori of the families.

## Main definitions

* `FloerAnalysis.MultiDiagram n`: the surface with `n` families of circles and the basepoints;
  `MultiDiagram.pair` is the pointed diagram of two of them.
* `FloerAnalysis.MultiDiagram.IsMultiPeriodicDomain`, `FloerAnalysis.MultiDiagram.IsAdmissible`:
  multi-periodic domains at the basepoints and admissibility.
* `FloerAnalysis.MultiAnalyticData D`: one triple `(j, η, V)` for all the tori.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- A *pointed Heegaard multi-diagram* with `n ≥ 2` families on a closed Riemann surface of
genus `g`: every family consists of `d ≥ 1` smoothly embedded, pairwise disjoint circles,
`d + 1 = g + k`; circles of different families are transverse; no point lies on circles of three
families; and there are `k` distinct basepoints off all the circles, exactly one in each
component of the complement of each family.  With one basepoint this is a `g`-tuple of attaching
circles in each family, `g ≥ 1`: `g` disjoint circles whose complement is connected.  For `n = 3`
it is then a pointed Heegaard triple-diagram and for `n = 4` a quadruple.

For its Floer homology the source assumes that the genus is positive and the circles are in general
position (p. 33).  Here `d ≥ 1` leaves out only the sphere with empty families and one basepoint,
whose symmetric product is a point.  General position is transversality of circles of different
families, that is, independence of their velocities over the reals (p. 20), and absence of triple
points, so that there are no constant triangles.

See more: ozsvath-szabo-holomorphic-disks p.65 ; ozsvath-szabo-holomorphic-disks p.59 ; ozsvath-szabo-holomorphic-disks p.33
Convention: `k` basepoints for the source's one, one per component of each family's complement; genus > 0 and general position as p. 33 asks of a pair: `d ≥ 1` drops only the sphere without circles; families transverse, no triple points; `j` of `(j, η)` is data and orients Σ; Σ in the lowest universe. -/
structure MultiDiagram (n : ℕ) where
  /-- There are at least two families. -/
  two_le : 2 ≤ n
  /-- The genus of the surface. -/
  genus : ℕ
  /-- The number of basepoints. -/
  k : ℕ
  /-- The number of circles in each family. -/
  d : ℕ
  /-- The number of circles is the genus plus the number of basepoints less one. -/
  d_add_one : d + 1 = genus + k
  /-- There is at least one circle in each family. -/
  d_pos : 0 < d
  /-- The Riemann surface of the diagram. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace ℂ Surface]
  [riemannSurface : RiemannSurface Surface]
  [nonemptySurface : Nonempty Surface]
  /-- The surface is closed of genus `genus`. -/
  isOfType : _root_.Surface.IsOfType Surface genus 0 0
  /-- The circles of the `i`-th family. -/
  curve : Fin n → Fin d → Circle → Surface
  /-- The basepoints. -/
  w : Fin k → Surface
  /-- The circles are smoothly embedded. -/
  curve_isSmoothEmbedding : ∀ i m, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (curve i m)
  /-- Distinct circles of one family are disjoint. -/
  curve_disjoint : ∀ i, Pairwise fun m m' =>
    Disjoint (Set.range (curve i m)) (Set.range (curve i m'))
  /-- Circles of different families are transverse. -/
  transverse : ∀ i j, i ≠ j → ∀ m m' s t, curve i m s = curve j m' t →
    ((starRingEnd ℂ) (HeegaardFloer.velocity (curve i m) s) *
      HeegaardFloer.velocity (curve j m') t).im ≠ 0
  /-- No point lies on circles of three families. -/
  no_triple_point : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
    Set.range (curve i m) ∩ Set.range (curve j m') ∩ Set.range (curve l m'') = ∅
  /-- The basepoints are distinct. -/
  w_injective : Function.Injective w
  /-- The basepoints lie off all the circles. -/
  w_notMem : ∀ m i, w m ∉ ⋃ c, Set.range (curve i c)
  /-- Every component of the surface without one family holds exactly one basepoint. -/
  component : ∀ i, ∀ p ∉ ⋃ c, Set.range (curve i c),
    ∃! m, w m ∈ connectedComponentIn (⋃ c, Set.range (curve i c))ᶜ p

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

instance : TopologicalSpace D.Surface := D.topology

instance : ChartedSpace ℂ D.Surface := D.chartedSpace

instance : RiemannSurface D.Surface := D.riemannSurface

instance : Nonempty D.Surface := D.nonemptySurface

instance : CompactSpace D.Surface := D.isOfType.compactSpace

instance : ConnectedSpace D.Surface := D.isOfType.connectedSpace

/-- The *generators* of the pair `(i, j)` of families: the common points of their two tori in
`Sym^d(Σ)`.

See more: ozsvath-szabo-holomorphic-disks p.60
Convention: all of them, not sorted by Spin^c structures; any two indices. -/
abbrev Generator (i j : Fin n) : Type :=
  ↥(HeegaardFloer.torus (Set.range ∘ D.curve i) ∩ HeegaardFloer.torus (Set.range ∘ D.curve j))

/-- The *pointed diagram of a pair of families*: the `i`-th as the lower circles and the `j`-th as
the upper ones, on the same surface with the same basepoints.

See more: ozsvath-szabo-holomorphic-disks p.74 ; ozsvath-szabo-holomorphic-disks p.59
Convention: the source's `(Σ, α, β, z)` inside a triple-diagram; for any two different indices. -/
abbrev pair (i j : Fin n) (h : i ≠ j) : PointedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  lower := D.curve i
  upper := D.curve j
  w := D.w
  lower_isSmoothEmbedding := D.curve_isSmoothEmbedding i
  upper_isSmoothEmbedding := D.curve_isSmoothEmbedding j
  lower_disjoint := D.curve_disjoint i
  upper_disjoint := D.curve_disjoint j
  transverse := D.transverse i j h
  w_injective := D.w_injective
  w_notMem m hm := hm.elim (D.w_notMem m i) (D.w_notMem m j)
  lower_component := D.component i
  upper_component := D.component j

/-- The function `φ` is a *multi-periodic domain* of the multi-diagram that vanishes at all the
basepoints: an integer on every region of the complement of all the circles, zero at every `w`,
whose boundary is a combination of whole circles.  The latter says that along the circles of
each family the boundary has no end point where the family crosses another one.  The domain is
doubly, triply or quadruply periodic as its boundary runs in two, three or four families.

See more: ozsvath-szabo-holomorphic-disks p.60 ; ozsvath-szabo-holomorphic-disks p.74
Convention: a domain is given by its values off the circles, the others are arbitrary; domains that use only some of the families are among them; no condition to be a sum of doubly periodic domains is made. -/
def IsMultiPeriodicDomain (φ : D.Surface → ℤ) : Prop :=
  ∀ i, Manifold3.IsPeriodicDomain Set.univ (⋃ c, Set.range (D.curve i c))
    (⋃ j ∈ {j | j ≠ i}, ⋃ c, Set.range (D.curve j c)) (Set.range D.w) φ

/-- The multi-diagram is *admissible*: every multi-periodic domain that vanishes at all the
basepoints and is not zero has coefficients of both signs.

See more: ozsvath-szabo-holomorphic-disks p.67 ; ozsvath-szabo-holomorphic-disks p.74 ; hedden-ni-khovanov-module-detection p.12
Convention: asked of all multi-periodic domains, not only of sums of doubly periodic ones, as no Spin^c class of polygons is fixed here; sources differ: this is Hedden–Ni's hypothesis on tuple diagrams and that on the quadruple of the surgery exact triangle; it implies the weak admissibility of p. 67. -/
def IsAdmissible : Prop :=
  ∀ φ, D.IsMultiPeriodicDomain φ → (∃ p ∉ ⋃ i, ⋃ c, Set.range (D.curve i c), φ p ≠ 0) →
    (∃ p ∉ ⋃ i, ⋃ c, Set.range (D.curve i c), 0 < φ p) ∧
      ∃ p ∉ ⋃ i, ⋃ c, Set.range (D.curve i c), φ p < 0

end MultiDiagram

/-- *Data* `(η, V)` *for nearly symmetric structures on a multi-diagram*: finitely many marked
points off all the circles, one at least in every region of the complement of all of them, the
basepoints among them; an open set `V` containing the diagonal and every tuple with a marked
point, whose closure misses the tori of all the families; and the metric of a Kähler form `η`.
That the marked points, `V` and the metric have these properties, the metric being Hermitian for
`j`, is part of the existence of one structure that is nearly symmetric for them and every pair.
The closure is asked to miss the tori as transversality (Theorem 3.4 of the source) needs room
near them: were only `V` to miss them, `V` could be all but the tori, and then every structure
would be the complex one and none could be perturbed.  As two basepoints never share a region,
each can be the marked point of its region; the divisor of a basepoint then lies in `V`, so that
multiplicities at it are not negative, as p. 53 needs.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.19
Convention: one triple serves all pairs and polygons; its laws are that one structure is nearly symmetric for every pair, so g is `j`-Hermitian; the closure of `V`, not only `V`, misses the tori, else Thm 3.4, as we formalise it, fails in Lean (V = all but tori); as we read the source, each region's marked point is open: basepoints are taken. -/
structure MultiAnalyticData {n : ℕ} (D : MultiDiagram n) where
  /-- The marked points. -/
  marked : Set D.Surface
  /-- The open set `V` about the diagonal and the divisors of the marked points. -/
  nearDiagonal : Set (SymmetricProductSpace D.Surface D.d)
  /-- The Hermitian metric of the Kähler form. -/
  metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p
  /-- Some structure is nearly symmetric for these data and any two families. -/
  exists_isNearlySymmetric : ∃ J, ∀ i j, HeegaardFloer.IsNearlySymmetric
    (Set.range ∘ D.curve i) (Set.range ∘ D.curve j) marked nearDiagonal metric J
  /-- Every region of the complement of all the circles contains a marked point. -/
  meetsEveryRegion : ∀ p ∉ ⋃ i, ⋃ c, Set.range (D.curve i c),
    ∃ z ∈ marked, z ∈ connectedComponentIn (⋃ i, ⋃ c, Set.range (D.curve i c))ᶜ p
  /-- The basepoints are marked points. -/
  w_mem : ∀ m, D.w m ∈ marked
  /-- The closure of `V` misses all the tori. -/
  disjoint_closure : ∀ i,
    Disjoint (closure nearDiagonal) (HeegaardFloer.torus (Set.range ∘ D.curve i))

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (A : MultiAnalyticData D)

/-- The property `Q` *holds for generic paths of nearly symmetric structures at the vertices*: for
every pair `i < j` of families there is a set of paths that contains a dense countable intersection
of open subsets of the space of the nearly symmetric paths of the pair, in the `C^∞` topology, and
`Q` holds for every choice of one path from each of these sets.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.22
Convention: paths are chosen independently for the pairs, from one triple `(j, η, V)`; generic is a dense `G_δ` set of paths, as for one pair; only values at pairs `i < j` matter, one per pair of families; which properties are generic (say, transversality) is for theorems; such a property is the argument `Q`. -/
def HoldsForGenericPaths
    (Q : (Fin n → Fin n → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop) : Prop :=
  ∃ P : Fin n → Fin n → (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop,
    (∀ i j, i < j → HeegaardFloer.HoldsForGenericPath (a := Set.range ∘ D.curve i)
      (b := Set.range ∘ D.curve j) (B := A.marked) (V := A.nearDiagonal) (g := A.metric)
      (A.exists_isNearlySymmetric.imp fun _ h => h i j) (P i j)) ∧
    ∀ J, (∀ i j, i < j → P i j (J i j)) → Q J

end MultiAnalyticData

end FloerAnalysis

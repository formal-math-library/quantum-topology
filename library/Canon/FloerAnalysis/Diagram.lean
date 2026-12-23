/-
Pointed Heegaard diagrams on abstract Riemann surfaces and their data for holomorphic discs.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.Surface.TypeCompact

/-!
# The setting of Floer theory on pointed Heegaard diagrams

The analysis of holomorphic discs needs less than a diagram of a three-manifold: a closed
Riemann surface `Σ` of genus `g`, two families of `d = g + k - 1` circles on it and `k`
basepoints.  The discs live in the symmetric product `Sym^d(Σ)`, and their boundaries on the two
tori of the families.  The almost complex structures are taken for data `(j, η, V)` of this
diagram.

## Main definitions

* `FloerAnalysis.PointedDiagram`: the surface with its two families of circles and basepoints;
  `PointedDiagram.Generator` is the set of the common points of the two tori.
* `FloerAnalysis.PointedDiagram.IsAdmissible`: every non-zero periodic domain that vanishes at
  the basepoints takes both signs.
* `FloerAnalysis.NearlySymmetricData D`: marked points, the open set `V` and the metric of a
  Kähler form, for nearly symmetric almost complex structures on the symmetric product of `D`;
  `NearlySymmetricData.IsPath` singles out the nearly symmetric paths and
  `NearlySymmetricData.HoldsForGenericPath` says that a property holds for a generic one.
* `FloerAnalysis.AnalyticData D`: such data whose marked points include the basepoints and whose
  `V` has closure off the tori.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- A *pointed Heegaard diagram* `(Σ, α, β, w_1, …, w_k)` on an abstract closed Riemann surface
`Σ` of genus `g`: two families `lower` (`α`) and `upper` (`β`) of `d ≥ 1` smoothly embedded
circles, `d + 1 = g + k`, the circles of one family pairwise disjoint, every circle of `α`
transverse to every circle of `β`, and `k` distinct basepoints off all the circles such that
each component of `Σ - α` and each component of `Σ - β` contains exactly one of them.

Two circles are transverse when at every common point their velocities, read in the chart of
the surface there, are linearly independent over the reals.  This is assumed wherever Floer theory
is set up on a diagram: it makes the two tori meet transversally, so in finitely many generators.

See more: sarkar-wang-algorithm-heegaard-floer p.2 ; manolescu-ozsvath-sarkar-combinatorial p.6 ; ozsvath-szabo-holomorphic-disks p.33
Convention: Σ is a closed Riemann surface, the oriented surface with a j on it (one exists; Floer theory fixes one, p. 33); not embedded in a three-manifold; α meets β transversally and `d ≥ 1`, as on p. 33 (general position, positive genus); lowest universe; circles are parametrised, images alone matter. -/
structure PointedDiagram where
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
  /-- The lower circles, the family `α`. -/
  lower : Fin d → Circle → Surface
  /-- The upper circles, the family `β`. -/
  upper : Fin d → Circle → Surface
  /-- The basepoints. -/
  w : Fin k → Surface
  /-- The lower circles are smoothly embedded. -/
  lower_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lower i)
  /-- The upper circles are smoothly embedded. -/
  upper_isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upper j)
  /-- Distinct lower circles are disjoint. -/
  lower_disjoint : Pairwise fun i i' => Disjoint (Set.range (lower i)) (Set.range (lower i'))
  /-- Distinct upper circles are disjoint. -/
  upper_disjoint : Pairwise fun j j' => Disjoint (Set.range (upper j)) (Set.range (upper j'))
  /-- At a common point of a lower and an upper circle their velocities are linearly independent
  over the reals. -/
  transverse : ∀ i j s t, lower i s = upper j t →
    ((starRingEnd ℂ) (HeegaardFloer.velocity (lower i) s) *
      HeegaardFloer.velocity (upper j) t).im ≠ 0
  /-- The basepoints are distinct. -/
  w_injective : Function.Injective w
  /-- The basepoints lie off all the circles. -/
  w_notMem : ∀ m, w m ∉ (⋃ i, Set.range (lower i)) ∪ ⋃ j, Set.range (upper j)
  /-- Every component of the surface without the lower circles holds exactly one basepoint. -/
  lower_component : ∀ p ∉ ⋃ i, Set.range (lower i),
    ∃! m, w m ∈ connectedComponentIn (⋃ i, Set.range (lower i))ᶜ p
  /-- Every component of the surface without the upper circles holds exactly one basepoint. -/
  upper_component : ∀ p ∉ ⋃ j, Set.range (upper j),
    ∃! m, w m ∈ connectedComponentIn (⋃ j, Set.range (upper j))ᶜ p

namespace PointedDiagram

variable (D : PointedDiagram)

instance : TopologicalSpace D.Surface := D.topology

instance : ChartedSpace ℂ D.Surface := D.chartedSpace

instance : RiemannSurface D.Surface := D.riemannSurface

instance : Nonempty D.Surface := D.nonemptySurface

instance : CompactSpace D.Surface := D.isOfType.compactSpace

instance : ConnectedSpace D.Surface := D.isOfType.connectedSpace

/-- The *generators* of the diagram: the points of `T_α ∩ T_β` in the symmetric product
`Sym^d(Σ)`, the unordered tuples of points with one on every lower circle which also have one on
every upper circle.

See more: ozsvath-szabo-holomorphic-disks p.10 ; manolescu-ozsvath-sarkar-combinatorial p.7
Convention: all intersection points, not sorted by Spin^c structures. -/
abbrev Generator : Type :=
  ↥(HeegaardFloer.torus (Set.range ∘ D.lower) ∩ HeegaardFloer.torus (Set.range ∘ D.upper))

/-- The diagram is *admissible*: every non-zero periodic domain that vanishes at all the
basepoints has coefficients of both signs.  Equivalently, such a domain without a negative
coefficient is zero.

See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; sarkar-wang-algorithm-heegaard-floer p.3
Convention: periodic domains and their signs are those of `Manifold3.IsAdmissibleDiagram` on the whole surface: integers on the regions whose boundary along the lower circles has no end points; this is weak admissibility for every Spin^c structure at once. -/
def IsAdmissible : Prop :=
  Manifold3.IsAdmissibleDiagram (Set.univ : Set D.Surface) D.lower D.upper (Set.range D.w)

end PointedDiagram

/-- *Data* `(η, V)` *for nearly symmetric almost complex structures* on the symmetric product
of the pointed diagram `D`, with the complex structure `j` of its surface: finitely many marked
points off the circles, at least one in every region; an open set `V` that contains the diagonal
and every unordered tuple with a marked point and misses both tori; and the
Hermitian metric of a Kähler form `η` on the surface.  These are the conditions of the
definition of `(j, η, V)`-nearly symmetric structures, and the complex structure of the
symmetric product is then one of them.

A marked point in every region is what positivity of domains and the energy bound use.

See more: ozsvath-szabo-holomorphic-disks p.19 ; ozsvath-szabo-holomorphic-disks p.20 ; ozsvath-szabo-holomorphic-disks p.22
Convention: every region holds a marked point, the standing choice of p. 19, needed in Lemma 3.2; `V` itself misses the tori, nothing being asked of its closure here (`AnalyticData` asks it); the basepoints need not be marked (`AnalyticData` asks it); η(v,w) = g(iv,w), g Hermitian. -/
structure NearlySymmetricData (D : PointedDiagram) where
  /-- The marked points. -/
  marked : Set D.Surface
  /-- The open set `V` about the diagonal and the divisors of the marked points. -/
  nearDiagonal : Set (SymmetricProductSpace D.Surface D.d)
  /-- The Hermitian metric of the Kähler form. -/
  metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p
  /-- The marked points are finitely many and lie off the circles; `V` is open, contains the
  diagonal and every unordered tuple with a marked point, and misses both tori; and
  multiplication by `i` is an isometry of the metric. -/
  isData : HeegaardFloer.IsNearlySymmetric.Data SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) marked nearDiagonal metric
  /-- Every region contains a marked point. -/
  meetsEveryRegion : HeegaardFloer.MeetsEveryRegion (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) marked

namespace NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- Some almost complex structure is nearly symmetric for these data: the complex structure
`Sym^d(j)` itself. -/
theorem exists_isNearlySymmetric : ∃ J, HeegaardFloer.IsNearlySymmetric (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) A.marked A.nearDiagonal A.metric J :=
  ⟨_, A.isData,
    HeegaardFloer.ComplexStructurePath.isNearlySymmetricPathFor_smul_I A.isData.2.2.2.1 A.metric⟩

/-- The family `J_s` is a smooth path of `(j, η, V)`-nearly symmetric almost complex structures
for the data `A`: every `J_s` is Sym^d(j) on `V` and tames the form induced by η off it.

See more: ozsvath-szabo-holomorphic-disks p.20 ; ozsvath-szabo-holomorphic-disks p.19
Convention: only `0 ≤ s ≤ 1` matters, the family being given for every real `s`; the paths are smooth in `s` and the point together. -/
abbrev IsPath (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop :=
  HeegaardFloer.IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric J

/-- The property `P` *holds for a generic path* of nearly symmetric almost complex structures for
the data `A`: on a dense countable intersection of open subsets of the space of all these
paths, in the `C^∞` topology.  This is only the meaning of the words "for a generic path": that
the moduli spaces of disks are smoothly cut out is a property `P`, and it is a theorem that it
holds for a generic one.

See more: ozsvath-szabo-holomorphic-disks p.20 ; ozsvath-szabo-holomorphic-disks p.22
Convention: generic among all nearly symmetric paths for the data, not only those near the complex structure; the dense set is asked to be a countable intersection of open sets, so that no Baire property is assumed; which properties are generic (say, transversality) is for theorems; such a property is the argument `P`. -/
abbrev HoldsForGenericPath (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop) : Prop :=
  HeegaardFloer.HoldsForGenericPath A.exists_isNearlySymmetric P

end NearlySymmetricData

/-- *Analytic data* of the pointed diagram `D`, for its Floer complex: data `(η, V)` for nearly
symmetric almost complex structures such that the closure of `V` misses both tori, with a marked
point in every region and all the basepoints among the marked points, so that `V` contains the
divisor of every basepoint, along which every structure is then the complex one.

The closure is what the proof of transversality uses: if `V` were the complement of the tori,
every structure would be `Sym^d(j)` by continuity and none could be perturbed, so the complex
would have no generic paths.  The marked basepoints lose nothing: a basepoint moved inside its
region to a marked point gives the same multiplicities, hat differential and admissibility.

See more: ozsvath-szabo-holomorphic-disks p.19 ; ozsvath-szabo-holomorphic-disks p.33 ; ozsvath-szabo-holomorphic-disks p.22 ; ozsvath-szabo-holomorphic-disks p.53
Convention: data (j, η, V) as fixed in Theorem 3.4, with closure of `V` off the tori (else it is false: all J = Sym(j)) and basepoints marked (p. 53, no loss); p. 33's further choices are not data here: the path (quantified by `HoldsForGenericPath`), genericity of j (for CF^± only), orientations (none mod 2). -/
structure AnalyticData (D : PointedDiagram) extends NearlySymmetricData D where
  /-- The closure of `V` misses both tori. -/
  disjoint_closure : Disjoint (closure nearDiagonal)
    (HeegaardFloer.torus (Set.range ∘ D.lower) ∪ HeegaardFloer.torus (Set.range ∘ D.upper))
  /-- The basepoints are marked points. -/
  w_mem : ∀ m, D.w m ∈ marked

end FloerAnalysis

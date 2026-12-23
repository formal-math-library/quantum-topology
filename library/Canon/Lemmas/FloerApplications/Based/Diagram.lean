/-
Diagrams on closed Riemann surfaces without a count of circles, and their data.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.Surface.TypeCompact

/-!
# Based diagrams

The analysis of holomorphic discs uses a closed Riemann surface, two families of `d` circles and
basepoints, one in each component of the complement of either family, but not that `d + 1` is the
genus plus the number of basepoints.  Without the count the notion also holds of the capped
surface of a balanced sutured diagram, where the genus can be larger than `d`.

## Main definitions

* `FarFloer.Based.BasedDiagram`: the diagrams.
* `FarFloer.Based.NearlySymmetricData`, `FarFloer.Based.AnalyticData`: their data.
-/

open scoped Manifold ContDiff

namespace FarFloer.Based

/-- A *based diagram*: a closed Riemann surface with two families of `d ≥ 1` smoothly embedded
circles, transverse to one another, and basepoints off them, one in each component of the surface
without either family.  No relation between `d`, the genus and the number of basepoints is
imposed. -/
structure BasedDiagram where
  /-- The genus of the surface. -/
  genus : ℕ
  /-- The number of basepoints. -/
  k : ℕ
  /-- The number of circles in each family. -/
  d : ℕ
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

namespace BasedDiagram

variable (D : BasedDiagram)

instance : TopologicalSpace D.Surface := D.topology

instance : ChartedSpace ℂ D.Surface := D.chartedSpace

instance : RiemannSurface D.Surface := D.riemannSurface

instance : Nonempty D.Surface := D.nonemptySurface

instance : CompactSpace D.Surface := D.isOfType.compactSpace

instance : ConnectedSpace D.Surface := D.isOfType.connectedSpace

/-- The *generators* of the diagram: the points of `T_α ∩ T_β` in the symmetric product
`Sym^d(Σ)`, the unordered tuples of points with one on every lower circle which also have one on
every upper circle.-/
abbrev Generator : Type :=
  ↥(HeegaardFloer.torus (Set.range ∘ D.lower) ∩ HeegaardFloer.torus (Set.range ∘ D.upper))

/-- The diagram is *admissible*: every non-zero periodic domain that vanishes at all the
basepoints has coefficients of both signs.  Equivalently, such a domain without a negative
coefficient is zero.-/
def IsAdmissible : Prop :=
  Manifold3.IsAdmissibleDiagram (Set.univ : Set D.Surface) D.lower D.upper (Set.range D.w)

end BasedDiagram

/-- *Data* `(η, V)` *for nearly symmetric almost complex structures* on the symmetric product
of the pointed diagram `D`, with the complex structure `j` of its surface: finitely many marked
points off the circles, at least one in every region; an open set `V` that contains the diagonal
and every unordered tuple with a marked point and misses both tori; and the
Hermitian metric of a Kähler form `η` on the surface.  These are the conditions of the
definition of `(j, η, V)`-nearly symmetric structures, and the complex structure of the
symmetric product is then one of them.

A marked point in every region is what positivity of domains and the energy bound use.-/
structure NearlySymmetricData (D : BasedDiagram) where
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

variable {D : BasedDiagram} (A : NearlySymmetricData D)

/-- Some almost complex structure is nearly symmetric for these data: the complex structure
`Sym^d(j)` itself. -/
theorem exists_isNearlySymmetric : ∃ J, HeegaardFloer.IsNearlySymmetric (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) A.marked A.nearDiagonal A.metric J :=
  ⟨_, A.isData,
    HeegaardFloer.ComplexStructurePath.isNearlySymmetricPathFor_smul_I A.isData.2.2.2.1 A.metric⟩

/-- The family `J_s` is a smooth path of `(j, η, V)`-nearly symmetric almost complex structures
for the data `A`: every `J_s` is Sym^d(j) on `V` and tames the form induced by η off it.-/
abbrev IsPath (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop :=
  HeegaardFloer.IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric J

/-- The property `P` holds for a generic path of nearly symmetric almost complex structures for
the data `A`: on a dense countable intersection of open subsets of the space of all these
paths, in the `C^∞` topology.-/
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
region to a marked point gives the same multiplicities, hat differential and admissibility.-/
structure AnalyticData (D : BasedDiagram) extends NearlySymmetricData D where
  /-- The closure of `V` misses both tori. -/
  disjoint_closure : Disjoint (closure nearDiagonal)
    (HeegaardFloer.torus (Set.range ∘ D.lower) ∪ HeegaardFloer.torus (Set.range ∘ D.upper))
  /-- The basepoints are marked points. -/
  w_mem : ∀ m, D.w m ∈ marked

end FarFloer.Based

import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Canon.AlgebraicTopology.Spectrum.Sequential
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Published2.SimplicialNeighbourhood
import Canon.Topology.Homotopy.NDRPair
import Mathlib.Analysis.InnerProductSpace.PiL2

universe u

open Topology DefectTQFT Published2.SimplicialNeighbourhood

namespace AbstractSimplicialComplex

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- The regular neighbourhood `N(L)` of a subcomplex `L` of `K`: the union of all simplices whose
closure meets `|L|`, together with their faces, where `K` and `L` have first been subdivided twice,
barycentrically. It is a subcomplex of the second subdivision of `K`.

A common account takes the simplices of the given triangulation and says that `N(L)` collapses onto `L`.
That holds only if the triangulation is fine enough near `L`: in a circle made of three edges the
simplices that meet one of the edges are all of them. After two subdivisions it holds for every
finite subcomplex `L` of a locally finite complex `K`.
Convention: the simplices are those of the second barycentric subdivision of `K`, where that common account does not subdivide, since its claim that `N(L)` collapses onto `L` fails for the simplices of `K` itself.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §11.1.
See more: Frigerio–Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307, Definition 11.1.4.
Catalogue: ht-con-regular-neighborhood. -/
def regularNeighborhood (L : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (Finset (Finset V)) :=
  neighbourhood (barycentricSubdivision (barycentricSubdivision K.toPreAbstractSimplicialComplex))
    (barycentricSubdivision (barycentricSubdivision L))

end AbstractSimplicialComplex

namespace Set

variable {Y : Type u} [TopologicalSpace Y]

/-- `S ⊆ Y` is a *finite simplicial subcomplex* of `Y`: for some triangulation `|K| ≃ₜ Y`, `S` is
the image of the union of the closed simplices `Δ^σ` of finitely many simplices `σ` of `K` (which
is the realization of the finite subcomplex they generate). The empty set is one.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.9.3.
See more: Cohen, A general theory of relative regular neighborhoods.
Catalogue: ht-con-spanier-whitehead-dual. -/
def IsFiniteSubcomplex (S : Set Y) : Prop :=
  ∃ (T : AbstractSimplicialComplex.Triangulation Y) (F : Set T.complex.faces), F.Finite ∧
    S = T.homeomorph '' (Quot.mk T.complex.FaceRel '' (Sigma.fst ⁻¹' F))

end Set

/-- A geometric Spanier–Whitehead dual `D_nX` of `X ⊆ S^{n+1}`: a finite simplicial subcomplex
`D_nX ⊆ S^{n+1}` contained in `S^{n+1} − X` which is a deformation retract of `S^{n+1} − X`,
recorded by the final map `r : S^{n+1} − X → D_nX` and a homotopy rel `D_nX` from the identity of
`S^{n+1} − X` to `i ∘ r`. Here `S^{n+1}` is the unit sphere of `ℝ^{n+2}`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.9.3.
See more: Cohen, A general theory of relative regular neighborhoods.
Catalogue: ht-con-spanier-whitehead-dual. -/
structure GeometricSpanierWhiteheadDual (n : ℕ)
    (X : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) where
  /-- The subset `D_nX ⊆ S^{n+1}`. -/
  carrier : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
  /-- `D_nX` is a finite simplicial subcomplex of `S^{n+1}`. -/
  isFiniteSubcomplex : carrier.IsFiniteSubcomplex
  /-- `D_nX ⊆ S^{n+1} − X`. -/
  subset_compl : carrier ⊆ Xᶜ
  /-- The final stage of the deformation, `r : S^{n+1} − X → D_nX`. -/
  retraction : C(↥Xᶜ, ↥(Subtype.val ⁻¹' carrier : Set ↥Xᶜ))
  /-- The deformation: a homotopy rel `D_nX` from the identity of `S^{n+1} − X` to `i ∘ r`. -/
  homotopy : (ContinuousMap.id ↥Xᶜ).HomotopyRel
    (((ContinuousMap.id ↥Xᶜ).restrict (Subtype.val ⁻¹' carrier)).comp retraction)
    (Subtype.val ⁻¹' carrier)

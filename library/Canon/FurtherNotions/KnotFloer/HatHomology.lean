/-
Hat knot Floer homology of a knot in the three-sphere with coefficients in any ring, counted by
holomorphic disks with coherent orientations.
-/
import Canon.Grid.Homology
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.IntegralHomology

/-!
# Hat knot Floer homology

Let a Heegaard diagram of the three-sphere with analytic data become, with a second basepoint `z`, a
diagram of a knot `K`, and let a coherent system of orientations and a generic path of almost
complex structures on the symmetric product be given.  The complex of `K` with coefficients in a
commutative ring `R` is the free module on the points of `T_α ∩ T_β`, and its differential counts,
with signs, the rigid holomorphic disks that avoid both basepoints.  It lowers the Maslov grading by
one and keeps the Alexander grading, so its homology is bigraded.

## Main definitions

* `FurtherNotions.KnotFloer.IsHatHomology R K H`: the bigraded module `H` is the hat knot Floer
  homology of `K` with coefficients in `R`, read on every diagram of `K`.

Its parts are `IsHatHomology.count` (the signed number of disks) and `IsHatHomology.differential`,
in any model of the symmetric product and for any signs of the disks, `IsHatHomology.piece` (the
homology in one bidegree), `IsHatHomology.IsDiagramOf` (the diagrams of `K`) and
`IsHatHomology.IsReadOn` (the homology of one diagram and one path).
-/

open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FurtherNotions.KnotFloer

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : S) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
  (ε : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
    WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
      Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ)

/-- The signed number of rigid `J`-holomorphic disks from `x` to `y` that avoid `w` and `z`: the sum
of the signs `ε` of the orbits of disks in the classes whose one Maslov index is one and whose one
multiplicity is zero both at `w` and at `z`. -/
def IsHatHomology.count (x y : ↥(torus.model q a ∩ torus.model q b)) : ℤ :=
  ∑ᶠ (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) y)
    (_ : AnalyticDiagram.integralHomology.IsCounted q a b w φ 0 ∧
      AnalyticDiagram.integralHomology.IsCounted q a b z φ 0),
    ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) (x : X) y φ,
      ε x y φ O

/-- The differential of the complex of the curves `a`, `b` and the basepoints `w`, `z` with
coefficients in `R`, in a model `X` of the symmetric product with quotient map `q`: a generator `x`
goes to the sum of the generators `y`, each as often as there are disks from `x` to `y`, counted
with the signs `ε`. -/
def IsHatHomology.differential (R : Type*) [CommRing R] :
    Module.End R (↥(torus.model q a ∩ torus.model q b) →₀ R) :=
  Finsupp.linearCombination R fun x => ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b),
    Finsupp.single y (IsHatHomology.count q a b w z J ε x y : R)

end Model

/-- The homology in Maslov grading `m` and Alexander grading `s` of the complex that is free on the
set `G` of generators with gradings `M` and `A`, for the differential `δ`: the cycles of that
bidegree modulo the boundaries of the chains of bidegree `(m + 1, s)`. -/
def IsHatHomology.piece {R G : Type*} [CommRing R] (δ : Module.End R (G →₀ R)) (M A : G → ℤ)
    (m s : ℤ) : ModuleCat R :=
  ModuleCat.of R (Grid.cyclesModBoundaries δ
    (Finsupp.supported R R {x | M x = m ∧ A x = s})
    (Finsupp.supported R R {x | M x = m + 1 ∧ A x = s}))

/-- The diagram `D` of the three-sphere, with `z` as its second basepoint, is a diagram of the
oriented knot `K`. -/
def IsHatHomology.IsDiagramOf (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
    (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K

/-- The bigraded module `H` is the homology read on the diagram `D` of `K` with second basepoint
`z`, for the system of orientations `or` and the path `J`.  The generators have a Maslov and an
Alexander grading, normalised as in the knot-filtered complex of `K`, and for such gradings `H m s`
is isomorphic, for all `m` and `s`, to the homology in that bidegree of the complex that is free
over `R` on the generators, with the signed count of the disks that avoid both basepoints. -/
def IsHatHomology.IsReadOn (R : Type) [CommRing R]
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (H : ℤ → ℤ → ModuleCat.{0} R) (D : AnalyticDiagram (Manifold.sphereOrientation 3))
    (z : D.Surface) (or : D.Orientations) (J : D.StructurePath) : Prop :=
  (∃ M A δ C F, IsKnotFilteredComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z J K
      M A δ C F) ∧
    ∀ M A δ C F, IsKnotFilteredComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z J K
        M A δ C F →
      ∀ m s, Nonempty (H m s ≃ₗ[R] IsHatHomology.piece (IsHatHomology.differential
        SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z J
        (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R) M A m s)

/-- The bigraded module `H` is the *hat knot Floer homology* `ĤFK(K; R)` of the oriented knot `K` in
the three-sphere with coefficients in the commutative ring `R`, `H m s` being the part of Maslov
grading `m` and Alexander grading `s`.  Equivalently, on a marked diagram, the generators are sorted
by the absolute degree and by the Chern class of their relative `Spin^c` structure
(`FurtherNotions.KnotFloer.isHatHomology_iff_nonempty_supportedHomology`).

Convention: for a knot of the three-sphere and any coefficient ring; a relation up to isomorphism in every bidegree; infinite sums are 0 (finite for a generic path); gradings of the complex over `F₂`; sphere oriented as boundary of the ball, surface as boundary of the α handlebody, which `K` leaves at `w`. 

The gradings are those of the source, for every knot and every ring: on each marked diagram of `K`
the module `H m s` is the homology at the generators of absolute degree `m` whose relative `Spin^c`
structure, that of the closest generator of the zero surgery, has a first Chern class with value
`2 s` on the capped Seifert surface (theorem
`FurtherNotions.KnotFloer.isHatHomology_iff_nonempty_supportedHomology`).  A link with one component has
the same homology as the knot (`FurtherNotions.KnotFloer.isLinkHatHomology_iff_isHatHomology`).

It is the module that every choice gives.  The knot `K` has a Heegaard diagram with two basepoints.
On each such diagram, for all analytic data, every coherent system of orientations and a generic
path of almost complex structures, `H` is isomorphic in every bidegree to the homology of the
complex that is free over `R` on the points of `T_α ∩ T_β`, whose differential counts, with signs,
the holomorphic disks of Maslov index one that avoid both basepoints.  Every Heegaard diagram of the
three-sphere is admissible, so that no such condition is needed.

Every knot has such a module over every ring, and only one up to isomorphism:
`FurtherNotions.KnotFloer.exists_isHatHomology`,
`FurtherNotions.KnotFloer.IsHatHomology.nonempty_linearEquiv`. For a generic path the differential
squares to zero: `FurtherNotions.LinkKnotFloer.holdsForGenericPath_differential_comp_self`.

See more: ozsvath-szabo-knot-invariants p.14 ; ozsvath-szabo-knot-invariants p.13 ; ozsvath-szabo-knot-invariants p.18 -/
def IsHatHomology (R : Type) [CommRing R]
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (H : ℤ → ℤ → ModuleCat.{0} R) : Prop :=
  (∃ D z, IsHatHomology.IsDiagramOf D z K) ∧
    ∀ D z, IsHatHomology.IsDiagramOf D z K → ∀ or : D.Orientations,
      D.HoldsForGenericPath (IsHatHomology.IsReadOn R K H D z or)

end FurtherNotions.KnotFloer

/-
Hat knot Floer homology of an oriented link in the three-sphere, counted by holomorphic disks on
the knot that the link becomes in a connected sum of copies of `S² × S¹`.
-/
import Canon.FurtherNotions.KnotFloer.HatHomology
import Canon.FurtherNotions.KnotFloer.Knotification

/-!
# Hat knot Floer homology of links

An oriented link `L` with `m + 1` components in the three-sphere becomes one null-homologous knot
`κ(L)` in the connected sum `Y` of `m` copies of `S² × S¹`.  The hat knot Floer homology of `L` is
that of `κ(L)`: the homology of a complex that is free on the generators of a Heegaard diagram of
`κ(L)` with two basepoints `w`, `z` and counts the holomorphic disks that avoid both of them.

If only the disks that avoid `w` are counted, or only those that avoid `z`, the homology is that of
`Y`, the exterior algebra on `ℤ^m` with its top class in degree `m / 2`.  The first count fixes the
Maslov grading `M` of the generators, the second the difference `M - 2 A` with twice the Alexander
grading `A`.

## Main definitions

* `FurtherNotions.KnotFloer.IsLinkHatHomology R L H`: the bigraded module `H` is the hat knot Floer
  homology of `L` with coefficients in `R`.

Its parts are `IsLinkHatHomology.HasTopDegreeZero` and `IsLinkHatHomology.IsGrading` (the gradings,
with the top class in degree zero) and `IsLinkHatHomology.IsReadOn` (the homology of a knot of `Y`).
-/

open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FurtherNotions.KnotFloer

/-- The homology of the endomorphism `δ` of the vector space over the field with two elements on the
set `G`, with the degrees `M` of the elements of `G`, has *top degree zero*: zero is the greatest
degree in which some cycle is not a boundary. -/
def IsLinkHatHomology.HasTopDegreeZero {G : Type*} (δ : Module.End (ZMod 2) (G →₀ ZMod 2))
    (M : G → ℤ) : Prop :=
  IsGreatest {e | ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e},
    δ c = 0 ∧ c ∉ LinearMap.range δ} 0

/-- The functions `M` and `A` on the generators are the *Maslov and Alexander gradings, counted from
the top*, for the basepoints `w` and `z` and the path `J`: they are gradings up to constants, and
the constants are such that the homology of the disks that avoid `w` has top degree zero for `M`,
and that of the disks that avoid `z` has top degree zero for `M - 2 A`. -/
def IsLinkHatHomology.IsGrading {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (M A : ↥(torus.model q a ∩ torus.model q b) → ℤ) : Prop :=
  IsKnotFilteredComplex.IsRelativeGrading q a b w z M A ∧
    HasTopDegreeZero (IsKnotFilteredComplex.hatDifferential q a b w J) M ∧
    HasTopDegreeZero (IsKnotFilteredComplex.hatDifferential q a b z J) fun x => M x - 2 * A x

/-- The bigraded module `H` is the hat knot Floer homology, counted from the top, of the knot `K` in
the manifold `Y` oriented by `o`, a connected sum of copies of `S² × S¹`.

There are a diagram of `Y` with analytic data, admissible and with basepoint `w`, a second basepoint
`z` with which it is a diagram of `K`, and a coherent system of orientations, such that for a
generic path of almost complex structures `ĤF(Y)` is a free abelian group and `H e i` is isomorphic,
for all `e` and `i`, to the part of Maslov grading `e` and Alexander grading `i` of the homology of
the disks that avoid `w` and `z`. -/
def IsLinkHatHomology.IsReadOn {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] (R : Type) [CommRing R]
    (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) (H : ℤ → ℤ → ModuleCat.{0} R) :
    Prop :=
  ∃ (D : AnalyticDiagram o) (z : D.Surface) (or : D.Orientations), D.IsAdmissible ∧
    Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
      (fun _ => D.inclusion z) K ∧
    D.HoldsForGenericPath fun J =>
      Module.Free ℤ (D.integralHomology or J .hat Set.univ) ∧
      ∃ M A, IsGrading SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
          D.basepoint z J M A ∧
        ∀ e i, Nonempty (H e i ≃ₗ[R] IsHatHomology.piece
          (IsHatHomology.differential SymmetricProductSpace.mk (Set.range ∘ D.lower)
            (Set.range ∘ D.upper) D.basepoint z J
            (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R) M A e i)

/-- The bigraded module `H` is the *hat knot Floer homology* `ĤFK(L; R)` of the oriented link `L`
with `m + 1` components in the three-sphere, over the commutative ring `R`: `H d i` is the part of
Maslov grading `d`, a number in `m / 2 + ℤ`, and of Alexander grading `i`.

Convention: for links of the three-sphere and any coefficient ring; a relation up to isomorphism in every bidegree, read on some diagram whose generators all have torsion Spin^c structure (the others have no homology), for a generic path; the orientation system is the one for which `ĤF(Y; ℤ)` is free, the standard one.

It is that of the source, for every link and ring (theorem
`FurtherNotions.KnotFloer.isLinkHatHomology_iff_forall`): on every admissible marked diagram, with its
two basepoints `w` and `z`, of the knot `κ(L)` that `L` becomes in the connected sum `Y` of `m`
copies of `S² × S¹`, it is the homology of the disks that avoid both, at the generators of absolute
degree `d` whose relative `Spin^c` structure has a first Chern class with value `2 i` on the capped
Seifert surface.

In the definition the gradings are counted from the top class of `ĤF(Y)`, of degree `m / 2`: `M` by
the disks that avoid `w`, `M - 2 A` by those that avoid `z`.  On every admissible diagram with two
basepoints these are the absolute degrees for `w` and for `z` (theorem
`FurtherNotions.KnotFloer.holdsForGenericPath_isGrading_iff_degree`).  The system of orientations is the
standard one, for which `ĤF(Y; ℤ)` is free; another coherent system can give another homology
(theorem `FurtherNotions.KnotFloer.exists_orientations_isEmpty_linearEquiv`).  There is exactly one such
`H` up to isomorphism in every bidegree (theorem
`FurtherNotions.KnotFloer.exists_forall_isLinkHatHomology_iff`).

See more: ozsvath-szabo-knot-invariants p.15 ; ozsvath-szabo-knot-invariants p.1 ; ozsvath-szabo-knot-invariants p.19 -/
def IsLinkHatHomology (R : Type) [CommRing R] {m : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    (H : ℚ → ℤ → ModuleCat.{0} R) : Prop :=
  (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y)
      (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1),
      IsKnotification o K (Manifold.sphereOrientation 3) L ∧
        IsLinkHatHomology.IsReadOn R o K fun e i => H (e + m / 2) i) ∧
    ∀ (d : ℚ) (i : ℤ), (∀ e : ℤ, d ≠ e + m / 2) → Subsingleton (H d i)

end FurtherNotions.KnotFloer

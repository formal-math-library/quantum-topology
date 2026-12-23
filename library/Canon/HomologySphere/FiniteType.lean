/-
Alternating sums of surgeries on integral homology 3-spheres, the three filtrations which they
span in the free module on the set of homology spheres, and the invariants of finite degree.
-/
import Canon.Manifold3.FiniteType

/-!
# Alternating sums of surgeries and finite type invariants of homology 3-spheres

Let `ℳ` be the set of oriented integral homology 3-spheres up to orientation-preserving
diffeomorphism (`Manifold3.HomologySphereClass`) and let `R` be a commutative ring, so that
`Manifold3.HomologySphereClass →₀ R` is the free module `Rℳ`.

## Main definitions

* `HomologySphere.IsAlternatingSum R T x`: `x` is the alternating sum `[M, L]` over the sublinks
  of the link `L` framed by the tube `T`.
* `HomologySphere.algebraicallySplitFiltration R d`, `HomologySphere.boundaryLinkFiltration R d`
  and `HomologySphere.yGraphFiltration R d`: the submodules `F_d^as(Rℳ)`, `F_d^b(Rℳ)` and
  `F_d^Y(Rℳ)` of `Rℳ`.
* `HomologySphere.IsFiniteTypeInvariant F d v`: the linear form `v` on `Rℳ` is a finite type
  invariant of degree `d` for the filtration `F`, one of the three.

The alternating sum and the three filtrations are written out here, over the links, tubes,
surgeries and Y-graphs of `Canon.Manifold3.FiniteType` and `Canon.Clasper.YSurgery`.  They
agree with the relation `Manifold3.IsLinkBracket` and with the submodules
`Manifold3.asFiltration`, `Manifold3.boundaryFiltration` and `Manifold3.yFiltration` of
`Canon.Manifold3.FiniteType`; the last definition is stated over the names given here.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HomologySphere

open Manifold3

/-- `IsAlternatingSum R T x` says that the element `x` of the free `R`-module on the set of
integral homology spheres is the **alternating sum of surgeries** `[M, L]` of the link `L` in
the closed oriented 3-manifold `M`, framed by the tube `T`: the sum over all sublinks `L'` of
`L`, the empty one and `L` among them, of `(-1) ^ #L'` times the class of the manifold `M_{L'}`
obtained from `M` by surgery along `L'` with the framings of `L`, where `#L'` is the number of
components of `L'`.  The term of the empty sublink is the class of `M`.

In full: there are integral homology spheres `W s`, one for each set `s` of components, such
that `W s` is obtained from `M` by surgery along the solid tori `T i` with `i` in `s`, each
framed by its parallel, and `x` is the sum over all sets `s` of `(-1) ^ |s|` times the basis
element of the class of `W s`.  It agrees with the relation `Manifold3.IsLinkBracket`.

See more: ohtsuki-problems-invariants p.145; ohtsuki-problems-invariants p.145
Convention: a framed link is a link with a tube, and surgery is a relation between oriented manifolds, so the alternating sum is a relation too; it is stated for every framed link and holds only if all `M_{L'}` are integral homology spheres; classes are up to orientation-preserving diffeomorphism. -/
def IsAlternatingSum (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    {L : Knot.Link (𝓡 3) M.carrier d} (T : Knot.Tube L) (x : HomologySphereClass →₀ R) : Prop :=
  ∃ (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier),
    (∀ s : Finset (Fin d),
      Clasper.IsTubeSurgery M.orientation (fun i : s => T i) (W s).orientation) ∧
    x = ∑ s : Finset (Fin d),
      (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1

/-- The submodule `F_d^as(Rℳ)` of the free `R`-module on the set of integral homology spheres,
the term of index `d` of the **algebraically split filtration**: it is spanned by the
alternating sums `[M, L]`, where `M` runs over the integral homology spheres and `L` over the
links with `d` components in `M` which are algebraically split (distinct components have linking
number zero) and unit-framed (each framing is `1` or `-1`).

It agrees with the submodule `Manifold3.asFiltration R d`.

See more: ohtsuki-problems-invariants p.145; ohtsuki-problems-invariants p.145
Convention: homology spheres are smooth and are taken up to orientation-preserving diffeomorphism; a framed link is a link with a tube, its alternating sum is the relation `HomologySphere.IsAlternatingSum`, and linking number zero is read as in `Manifold3.IsAlgebraicallySplit`. -/
def algebraicallySplitFiltration (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
    (L : Knot.Link (𝓡 3) M.carrier d) (T : Knot.Tube L),
    IsIntegralHomologySphere (𝓡 3) M.carrier ∧ IsAlgebraicallySplit L ∧
      T.HasUnitFraming ∧ IsAlternatingSum R T x}

/-- The submodule `F_d^b(Rℳ)` of the free `R`-module on the set of integral homology spheres,
the term of index `d` of the **boundary link filtration**: it is spanned by the alternating sums
`[M, L]`, where `M` runs over the integral homology spheres and `L` over the unit-framed
boundary links with `d` components in `M`, a boundary link being one whose components bound
pairwise disjoint Seifert surfaces.

It agrees with the submodule `Manifold3.boundaryFiltration R d`.

See more: ohtsuki-problems-invariants p.145; ohtsuki-problems-invariants p.145
Convention: homology spheres are smooth and are taken up to orientation-preserving diffeomorphism; a framed link is a link with a tube, and its alternating sum is the relation `HomologySphere.IsAlternatingSum`. -/
def boundaryLinkFiltration (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
    (L : Knot.Link (𝓡 3) M.carrier d) (T : Knot.Tube L),
    IsIntegralHomologySphere (𝓡 3) M.carrier ∧ L.IsBoundaryLink ∧
      T.HasUnitFraming ∧ IsAlternatingSum R T x}

/-- The submodule `F_d^Y(Rℳ)` of the free `R`-module on the set of integral homology spheres,
the term of index `d` of the **Y-graph filtration**: it is spanned by the alternating sums
`[M, G]`, where `M` runs over the integral homology spheres and `G` over the families of `d`
pairwise disjoint Y-graphs in `M`; the alternating sum is the sum over the subfamilies `G'` of
`G` of `(-1) ^ #G'` times the class of the manifold obtained from `M` by surgery on the members
of `G'`.

In full: a generator is given by Y-graphs `S i` in `M`, for `i < d`, each with solid tori `κ i`
around its associated framed link inside a regular neighbourhood `U i`, the neighbourhoods of
different members being disjoint, and by integral homology spheres `W s`, one for each set `s`
of indices, such that `W s` is obtained from `M` by surgery along the solid tori of the members
`S i` with `i` in `s`; the generator is the sum over all sets `s` of `(-1) ^ |s|` times the
basis element of the class of `W s`.  The submodule agrees with `Manifold3.yFiltration R d`.

See more: ohtsuki-problems-invariants p.145; ohtsuki-problems-invariants p.145
Convention: homology spheres are smooth, up to orientation-preserving diffeomorphism; a Y-graph is a graph clasper with one node and three leaves, given with solid tori around its framed link in a neighbourhood, disjoint for distinct members; surgery is a relation, as in `Manifold3.IsYBracket`. -/
def yGraphFiltration (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (HomologySphereClass →₀ R) :=
  Submodule.span R {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier),
    IsIntegralHomologySphere (𝓡 3) M.carrier ∧
    ∃ (U : Fin d → Set M.carrier)
      (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier),
      (∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
        (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation) ∧
      x = ∑ s : Finset (Fin d),
        (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1}

/-- The linear form `v` on the free `R`-module on the set of integral homology spheres is a
**finite type invariant of degree `d`** with respect to the filtration `F`, which is the
algebraically split filtration, the boundary link filtration or the Y-graph filtration: `v`
vanishes on the submodule `F (d + 1)`.  For the three filtrations these are the finite type
invariants of `F^as`-degree `d`, of `F^b`-degree `d` and of `F^Y`-degree `d`.

See more: ohtsuki-problems-invariants p.145
See more: ohtsuki-problems-invariants p.146; ohtsuki-problems-invariants p.146
Convention: the filtration is an argument `F`, which must be one of the three families `HomologySphere.algebraicallySplitFiltration R`, `HomologySphere.boundaryLinkFiltration R` and `HomologySphere.yGraphFiltration R`; for any other family the notion does not hold. -/
def IsFiniteTypeInvariant {R : Type*} [CommRing R]
    (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) : Prop :=
  (F = algebraicallySplitFiltration R ∨ F = boundaryLinkFiltration R ∨
      F = yGraphFiltration R) ∧
    F (d + 1) ≤ LinearMap.ker v

end HomologySphere

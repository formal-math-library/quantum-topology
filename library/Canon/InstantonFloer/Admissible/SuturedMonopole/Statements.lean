/-
Sutured instanton and monopole homology: closure independence, tautness and the genus of knots.
-/
import Canon.InstantonFloer.Admissible.KnotData
import Canon.InstantonFloer.Admissible.SuturedMonopole
import Canon.MonopoleFloer.SuturedHomology
import Canon.Knot.Seifert

/-!
# Sutured instanton and monopole homology: statements

For a balanced sutured manifold closures and the data of the two theories exist, and each
statement is made for all of them.

## Main statements

* `InstantonFloer.Admissible.nonempty_linearEquiv_closures`: sutured instanton and monopole
  homology do not depend on the closure.
* `InstantonFloer.Admissible.nontrivial_of_isTaut`: both are non-zero for taut sutured manifolds.
* `InstantonFloer.Admissible.khi_khm_genus`: instanton and monopole knot homology detect the
  genus of a knot.
-/

open scoped Manifold ContDiff TensorProduct
open Module

noncomputable section

namespace InstantonFloer.Admissible

/-- **Independence of the closure.**  A balanced sutured manifold has closures of genus at least
two with a non-separating curve on the auxiliary surface and a standard curve.  For every closure
of this kind a curve that meets `R̄` transversely an odd number of times exists, and for each such
curve data for instanton homology exist, the homology `SHI` of any data is finite-dimensional and
is the whole generalised eigenspace of `μ(R̄)` for `2g - 2`; a monopole homology `HM(Y|R̄)` exists.
For two closures with their standard curves the instanton spaces are isomorphic for any data, and
so they are for two odd curves whose bundles have the same class modulo two on `M`.  Any monopole
homologies of the two closures are isomorphic abelian groups.

Bundles that differ on `M` cannot be compared, so the claim for all pairs of odd curves, as we read and formalise it, fails in Lean:
`FurtherProofs.not_nonempty_linearEquiv_closures_of_isOddCurve`.  Let `M` be `S¹ × S²` less a
ball, with one suture.  The standard curve misses `M` and gives a space of rank two.  Together with
a circle that runs once around `S¹` inside `M` it gives zero: a bundle of odd degree on a sphere has
no flat connections.

The data present a bundle by frames over whole chart domains.  This gives every bundle, as the
domains are convex by definition, and would miss classes on others.  With an injective chart round
the surface of the closure no connection is marked by the curve, so there are no generators and the
homology is zero.

Catalogue: qt-thm-w-closure-independence-of-sutured-instanton-and-mo
Convention: w, w' must agree mod 2 on M, as p.44's circles do, else our formal reading has a counterexample (in Lean): for M = S¹ × S² less a ball SHI has rank 2 if w is even on the sphere, 0 if odd; any odd-pairing w; HM is a relation, asserted to exist; μ(point) has eigenvalue 2; only convex charts: others miss classes, SHI can be 0.
First proved or stated (we believe): Kronheimer–Mrowka (2010), Knots, sutures, and excision. -/
theorem nonempty_linearEquiv_closures
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    (γ : Sutured.SuturedManifold o) (hγ : γ.IsBalanced) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w) ∧
      ∀ (Y Y' : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
        [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
        [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [CompactSpace Y']
        (oY : Manifold.Orientation (𝓡 3) Y) (oY' : Manifold.Orientation (𝓡 3) Y')
        (C : γ.Closure oY) (C' : γ.Closure oY'),
        2 ≤ C.genus → C.HasNonseparatingCurve → 2 ≤ C'.genus → C'.HasNonseparatingCurve →
          ((∃ w, IsOddCurve C w) ∧
            (∀ w, IsOddCurve C w →
              (∃ a : FloerData oY w, Nonempty (OrientationData a)) ∧
              ∀ (a : FloerData oY w) (d : OrientationData a),
                FiniteDimensional ℂ ↥(d.suturedHomology C) ∧
                  d.suturedHomology C =
                    Module.End.maxGenEigenspace (d.mu C.dual) (2 * (C.genus : ℂ) - 2)) ∧
            ∀ (w : Set Y) (w' : Set Y'),
              IsStandardCurve C w ∧ IsStandardCurve C' w' ∨
                IsOddCurve C w ∧ IsOddCurve C' w' ∧
                  MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w C'.inclM w' →
              ∀ (a : FloerData oY w) (a' : FloerData oY' w')
                (d : OrientationData a) (d' : OrientationData a'),
                Nonempty (↥(d.suturedHomology C) ≃ₗ[ℂ] ↥(d'.suturedHomology C'))) ∧
          ((∃ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V) ∧
            ∀ V V' : ModuleCat.{0} ℤ, C.IsMonopoleHomology V → C'.IsMonopoleHomology V' →
              Nonempty (V ≃ₗ[ℤ] V')) :=
  sorry

/-- **Non-vanishing for taut sutured manifolds.**  A taut balanced sutured manifold has closures of
genus at least two with standard curves.  For every closure of genus at least two whose auxiliary
surface does not lie in a disc of `R̄`, and every curve that crosses `R̄` transversely an odd number
of times, in particular once, data for instanton homology exist and the sutured instanton homology
of any data is not zero; a monopole homology `HM(Y|R̄)` exists and every one is not zero.

The auxiliary surface lies in a disc of `R̄` only if it is a disc itself or becomes one when the
components of `M` that are balls are added to it.  Every closure of the paper is covered, as its
condition (C2) asks for a curve on the auxiliary surface that is non-separating in `R̄` (pp. 19 and
44).

Discs have to be left out.  Let `K` be the Mazur pattern in a tubular neighbourhood of a circle
factor of the 3-torus.  It crosses the product of the other two factors three times, and no torus
exactly once.  A tube along `K` between two crossings of opposite sign turns this product into a
surface of genus two, which `K` crosses once.  The exterior of `K`, cut along this surface, is taut,
and its only suture is a meridian of `K`.  A disc closes it to the 3-torus with `R̄` the surface of
genus two.  As `R̄` is homologous to a torus, both homology groups are zero.

The data present a bundle by frames over whole chart domains.  This gives every bundle when the
domains are convex, as small charts round each point can be, and would miss classes on others.
With an injective chart round the surface of the closure no connection is marked by the curve, so
there are no generators and the homology is zero.

Catalogue: qt-thm-w-taut-sutured-manifolds-have-non-trivial-sutured
Convention: T lies in no disc of R̄, else false: a disc closes some taut M to the 3-torus with R̄ of genus 2 homologous to a torus, where both groups vanish; every curve of odd intersection is allowed; monopole homology is a relation, asserted to exist; only convex chart domains, else SHI may be zero.
First proved or stated (we believe): Kronheimer–Mrowka (2010), Knots, sutures, and excision. -/
theorem nontrivial_of_isTaut
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    (γ : Sutured.SuturedManifold o) (hγ : γ.IsBalanced) (hT : γ.IsTaut) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
        (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY),
        2 ≤ C.genus →
          (¬ ∃ D : Set Y, Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ (∀ y ∈ D, C.dual y = 1) ∧
            C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ D) →
          (∀ w, IsOddCurve C w →
            (∃ a : FloerData oY w,
                (∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (a.atlas.domain i)) ∧
              Nonempty (OrientationData a)) ∧
              ∀ (a : FloerData oY w) (d : OrientationData a),
                (∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (a.atlas.domain i)) →
                d.suturedHomology C ≠ ⊥) ∧
          ((∃ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V) ∧
            ∀ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V → Nontrivial V) :=
  sorry

/-- **Instanton and monopole knot homology detect the genus.**  Let `K` be a knot in the 3-sphere
of genus `g`.  Data for its instanton knot homology exist, and for each of them the homology is a
finite-dimensional direct sum of the summands `KHI(K, i)`, which are zero for `|i| > g` and not
zero for `i = g`.  Closures of genus at least two with a capped Seifert surface exist, and for each
of them every spin-c structure of `KHM(K)` lies in exactly one summand and each summand `KHM(K, i)`
exists.  With complex coefficients, as the tensor product with `ℂ`, it is zero for `|i| > g` and not
zero for `i = g`.

The data present a bundle by frames over whole chart domains.  This gives every bundle, as the
domains are convex by definition, and would miss classes on others.  With an injective chart round
the surface of the closure no connection is marked by the curve, so there are no generators and the
homology is zero.

Catalogue: qt-thm-w-khi-and-khm-detect-the-seifert-genus-of-a-classi
Convention: monopole homology is a relation between a closure and a group, so its existence is asserted; the grading comes from any capped Seifert surface; only convex chart domains: on others frames miss classes, and an injective chart round the closure's surface makes all summands vanish.
First proved or stated (we believe): Kronheimer–Mrowka (2010), Knots, sutures, and excision. -/
theorem khi_khm_genus
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (Nonempty (KnotData K) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥(D.orientations.suturedHomology D.geometry.closure) ∧
          iSupIndep D.khi ∧
          (⨆ i, D.khi i) = D.orientations.suturedHomology D.geometry.closure ∧
          D.khi (Knot.genus K : ℤ) ≠ ⊥ ∧ ∀ i : ℤ, (Knot.genus K : ℤ) < |i| → D.khi i = ⊥) ∧
      (∃ C : Sutured.KnotClosure K, 2 ≤ C.closure.genus) ∧
      ∀ C : Sutured.KnotClosure K, 2 ≤ C.closure.genus →
        (∀ s ∈ C.closure.spincStructures, ∃! i : ℤ, s ∈ C.summandStructures i) ∧
        ∀ i : ℤ, (∃ V : ModuleCat.{0} ℤ, C.IsMonopoleSummand i V) ∧
          ∀ V : ModuleCat.{0} ℤ, C.IsMonopoleSummand i V →
            (i = (Knot.genus K : ℤ) → Nontrivial (ℂ ⊗[ℤ] V)) ∧
              ((Knot.genus K : ℤ) < |i| → Subsingleton (ℂ ⊗[ℤ] V)) :=
  sorry

end InstantonFloer.Admissible

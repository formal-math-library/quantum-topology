import Canon.ClassicalLanglands.PointsDimension
import Canon.LanglandsStatement.Satake.Category
import Canon.LanglandsStatement.Satake.IntersectionCohomology
import Canon.LanglandsStatement.Satake.WeightFunctor
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Weight functors on the Satake category

The semi-infinite orbits meet the Schubert cells in sets of known dimension. The compactly
supported cohomology of an object of the Satake category on a semi-infinite orbit lives in one
degree, these spaces decompose the cohomology, and for intersection cohomology modules their
dimensions count irreducible components.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DirectSum

namespace LanglandsStatement

/-- **Weight functors.** Let `G = Spec H` be a connected reductive group over an algebraically
closed field `k` of characteristic zero with a Borel subgroup and maximal torus `P`, let the
affine Grassmannian be realised in the lattice ambient varieties by a faithful family `ρ`, and
write `d = ⟨2ρ, l⟩` for a cocharacter `l`. When `m` is dominant and `t^l` lies in the closure of
`Gr^m`, the orbit `S_l` meets `Gr^m` itself, and every irreducible component of the intersection
of `S_l` with the closure of `Gr^m` has dimension `⟨ρ, l + m⟩`. For every level `N`:

* for each object `A` of the Satake category at level `N` and each `l`, `H_c^j(S_l, A)` vanishes
  for `j ≠ d`, and `F_l(A) = H_c^d(S_l, A)` maps bijectively to `H_c^d` of the closure of `S_l`;
* for each integer `e` there is an isomorphism from `H^e(A)` to the sum of the `F_l(A)` with
  `⟨2ρ, l⟩ = e` whose component at `l` is restriction to the closure of `S_l` followed by the
  inverse of that map;
* when the orbit `Gr^m` of a dominant `m` has a point of level `N`, `IC_m` exists in the Satake category at level `N`,
  and the dimension of `F_l(IC_m)` is the number of irreducible components of the intersection of
  `S_l` with the closure of `Gr^m`.

Catalogue: qt-thm-w-gl-satake-weight-functors
First proved or stated (we believe): Mirković, Vilonen (1997), Perverse sheaves on loop Grassmannians and Langlands duality [announcement]; Mirković, Vilonen (2007), Geometric Langlands duality and representations of algebraic groups over commutative rings [proof]. -/
theorem satake_weight_functors {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (N : ℕ) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    (∀ l m : X →+ ℤ, P.IsDominant m → P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
      (P.semiInfiniteOrbit l ∩ P.arcOrbit m).Nonempty ∧
      ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
        ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
          pointsDimension (loopQuotient k H) (Subtype.val '' C) = d) ∧
    (∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
      ρ.IsSatakeModule P N A →
        (∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho →
          Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
            (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A)) ∧
        (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
        ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
            ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
          ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
            ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
              ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
                (l P.twoRho)).app A).hom a) ∧
    ∀ m : X →+ ℤ, P.IsDominant m → (ρ.schubertPoints P N m).Nonempty →
      (∃ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A) ∧
      ∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A → ∀ l : X →+ ℤ,
          Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
          Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
          Module.finrank k ((ρ.weightFunctor P N l).obj A) =
            Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
  sorry

end LanglandsStatement

end

import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic
import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.ZariskiOpen
import Canon.InfinityCat.AltSlice
import Canon.Lemmas.InfinityCat.Slice

/-!
# Atlases of prestacks by affines

A prestack is given by its points and their projection `q : Y ⟶ B` to algebras, a left fibration.
A family of points `u i` is a map to `Y` from the disjoint union of their affines.  A property of
maps of algebras is a set of edges of `B`, in the case of interest the smooth maps of animated
algebras, and ordinary rings are read through `π : B ⟶ N(CommAlgCat k)`, in the case of interest
`π₀`.

## Main definitions

* `DerivedGeometry.IsAffineMorphismWith q S f`: `f` is affine and its base changes to affines have
  the property `S`.
* `DerivedGeometry.slicePointEdge`: the map carried by a point of the affine of a point.
* `DerivedGeometry.IsJointlySurjective π q u`: the family is surjective on underlying spectra.
* `DerivedGeometry.IsAffineAtlas π q S u`: a jointly surjective family of affine `S`-maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace DerivedGeometry

section

variable {B X Y : SSet.{u}}

/-- Let `B` be an infinity-category of algebras.  A morphism `f : X ⟶ Y` of prestacks over it is
affine *with base changes in* `S`, a property of maps of algebras, if for each affine over `Y`,
given by a point `y`, the fibre product is affine, so it has an initial point, and the map from the
algebra of `y` to the algebra of that point, which `q` reads off, has the property `S`.  For `S` the
flat, smooth or étale maps of animated algebras these are the flat, smooth or étale affine
morphisms.  For presheaves of sets the notion is Mathlib's `MorphismProperty.presheaf`.

See more: gaitsgory-rozenblyum-vol1 p.151
Convention: affine means corepresented by a strongly initial vertex; S is any set of edges of the base, a condition on maps of algebras stable under equivalence in the case of interest, the property that the source varies (p.148: flat, ppf, smooth, étale, open embedding); prestacks are given by their points, the left fibrations over B, in derived geometry the infinity-category of animated algebras; the affine of y is the slice of the points under it, a left fibration over those of Y, so the strict fibre product is that of prestacks. -/
structure IsAffineMorphismWith (q : Y ⟶ B) (S : Set (B _⦋1⦌)) (f : X ⟶ Y) : Prop where
  /-- The algebras form an infinity-category. -/
  quasicategory : Quasicategory B
  /-- The target is a prestack. -/
  leftFibrations_target : leftFibrations q
  /-- The source is a prestack. -/
  leftFibrations_source : leftFibrations (f ≫ q)
  /-- The base changes to affines are affine, and their maps of algebras have the property `S`. -/
  exists_initial (y : Y _⦋0⦌) : ∃ c : (pointFibreProduct f y : SSet.{u}) _⦋0⦌,
    InfinityCat.IsStronglyInitial c ∧ q.app _ (pointFibreProduct.edge c) ∈ S

/-- The map from `y` carried by a point of the affine `Y_{y/}` of `y`, as an edge of `Y` from
`y` to the image of that point. -/
noncomputable def slicePointEdge {y : Y _⦋0⦌}
    (x : (InfinityCat.altSlice (const y : Δ[0] ⟶ Y)) _⦋0⦌) :
    SSet.Edge y ((InfinityCat.altSlice.forget (const y : Δ[0] ⟶ Y)).app _ x) :=
  SSet.Edge.mk (yonedaEquiv (lift (lift (const (stdSimplex.obj₀Equiv.symm 0))
      (const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ x.1.1))
    (by
      have h := congrFun (congrArg (fun r : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ Y ↦
        (r.app (op ⦋0⦌) : _ → _)) x.2.1)
          (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
      refine Eq.trans (InfinityCat.δ_one_yonedaEquiv _) (Eq.trans ?_
        (h.trans (InfinityCat.const_app_zero _ _)))
      exact congrArg (x.1.1.app _) (Prod.ext (Prod.ext
        (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
        (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))) rfl))
    (by
      have h := congrFun (congrArg (fun r : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ Y ↦
        (r.app (op ⦋0⦌) : _ → _)) x.2.2)
          (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
      refine Eq.trans (InfinityCat.δ_zero_yonedaEquiv _) (Eq.trans ?_ (h.trans ?_))
      · exact congrArg (x.1.1.app _) (Prod.ext (Prod.ext
          (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
          (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))) rfl)
      · exact (congrArg (fun r : (Δ[0] : SSet.{u}) ⟶ Y ↦ r.app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) (InfinityCat.altSlice.snd_eq_const x)).trans
            (InfinityCat.const_app_zero _ _))

end

section

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) {ι : Type (u + 1)} (u : ι → Y _⦋0⦌)

/-- The family of points `u i` is *jointly surjective*: for every point `y` over an algebra `A`
and every prime of `π₀ A` there are an index `i`, a common point `z` under `y` and `u i`, and a
prime of `π₀` of the algebra of `z` over the given one.  Here `k` is any commutative ring, and
nothing is asked of `q` and `π`, where the source has stacks over a field of characteristic zero.
For a prestack over `k` this says that every point over a field comes, after a field extension, from
one of the `u i`: `DerivedGeometry.AtlasSanity.isJointlySurjective_iff_isField`.

See more: gaitsgory-rozenblyum-vol1 p.167
Convention: surjective means surjective on the primes of π₀, read through π. A common point z under y and u i is a point of the fibre product of the two affines over Y, so when this is affine the condition is surjectivity of its spectrum onto that of y. -/
def IsJointlySurjective : Prop :=
  ∀ (y : Y _⦋0⦌) (p : PrimeSpectrum (pointRing π q y)),
    ∃ (i : ι) (z : Y _⦋0⦌) (e : SSet.Edge y z) (_ : SSet.Edge (u i) z),
      p ∈ Set.range (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom)

/-- The family of points `u i` is an *atlas by affines in* `S`: each map from the affine of `u i`
is affine with base changes in `S`, and the family is jointly surjective.  For `S` the smooth
maps of animated algebras and `π` equal to `π₀` this is a smooth surjection from the disjoint
union of these affines.  Here `Y` is any prestack over any commutative ring `k`, where the source
has a stack over a field of characteristic zero, and the family may be indexed by a large set.  When
`Y` has affine diagonal each map from an affine to it is affine
(`DerivedGeometry.isAffineMorphism_forget_of_hasAffineDiagonal`), so the first condition asks only
that the base changes have the property `S`.

See more: gaitsgory-rozenblyum-vol1 p.167
Convention: S is any set of maps of algebras; the atlases are those whose members are affine over Y, as they are when Y has affine diagonal, which is narrower than the source's representable ones. -/
def IsAffineAtlas (S : Set (B _⦋1⦌)) : Prop :=
  (∀ i, IsAffineMorphismWith q S (InfinityCat.altSlice.forget (const (u i) : Δ[0] ⟶ Y))) ∧
    IsJointlySurjective π q u

end

end DerivedGeometry

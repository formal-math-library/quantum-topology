import Canon.CategoryTheory.Enriched.ChainComplexDG
import Canon.InfinityCat.DifferentialGradedNerve
import Canon.InfinityCat.FullSubcomplex
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The derived infinity-category of an abelian category

The unbounded derived infinity-category is the differential graded nerve of the chain complexes
that are fibrant for the model structure whose cofibrations are the monomorphisms and whose weak
equivalences are the quasi-isomorphisms.  Degrees and homology are indexed homologically.

## Main definitions

* `InfinityCat.IsFibrantComplex M`: the chain complex `M` is fibrant.
* `InfinityCat.derivedInfinityCategory A`: the derived infinity-category.
* `InfinityCat.derivedOfFibrant A`: the map to it from the nerve of the fibrant complexes.
* `InfinityCat.derivedGE A n`, `InfinityCat.derivedLE A n`: the objects whose homology vanishes
  below `n`, respectively above `n`.
* `InfinityCat.derivedHomologyZero A`: the functor of homology in degree `0`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace InfinityCat

-- The arrows of a category are those of the category itself, not of its reflexive quiver.
attribute [local instance high] CategoryStruct.toQuiver

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- A chain complex `M` is fibrant when every chain map into `M` from the source of a
monomorphic quasi-isomorphism extends to its target.  These are the fibrant objects of the model
structure on unbounded chain complexes with monomorphisms as cofibrations and quasi-isomorphisms
as weak equivalences.

See more: lurie-ha p.121
Convention: A is any abelian category; the model structure is known to exist when A is Grothendieck. -/
def IsFibrantComplex : ObjectProperty (ChainComplex A ℤ) := fun M =>
  ∀ ⦃X Y : ChainComplex A ℤ⦄ (i : X ⟶ Y), Mono i → QuasiIso i →
    ∀ a : X ⟶ M, ∃ b : Y ⟶ M, i ≫ b = a

/-- The derived infinity-category of `A`: the full subcategory of the differential graded nerve
of the chain complexes in `A` on the fibrant complexes.

See more: lurie-ha p.125
Convention: the nerve of the full differential graded subcategory of fibrant complexes is written as a full simplicial subset of the nerve of all complexes. A may be any abelian category, the source's being Grothendieck. -/
noncomputable def derivedInfinityCategory : SSet.{max u v} :=
  (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ)) {x | IsFibrantComplex A (x.obj 0)} :
    SSet.{max u v})

/-- The chain complex underlying an object of the derived infinity-category. -/
noncomputable def derivedUnderlying (x : (derivedInfinityCategory A) _⦋0⦌) : ChainComplex A ℤ :=
  DGNerve.Simplex.obj x.1 0

/-- The map to the derived infinity-category from the nerve of the category of fibrant complexes
and chain maps: composable chain maps go to the simplex with these maps and their composites as
edges, in which all higher homotopies are zero.

See more: lurie-ha p.127
Convention: the map N(A°) → D(A) in the proof of Proposition 1.3.5.15, before the weak equivalences are inverted; A° is the ordinary category of fibrant complexes. The composite in the proposition, through L, restricts to this map on A°, up to equivalence. A is any abelian category. -/
noncomputable def derivedOfFibrant :
    nerve (IsFibrantComplex A).FullSubcategory ⟶ derivedInfinityCategory A :=
  SSet.Subcomplex.lift (nerveMap ((IsFibrantComplex A).ι ⋙
      EnrichedDGCategory.chainMapCycles A) ≫ nerveToDGNerve ℤ (ChainComplex A ℤ))
    (by
      rintro Δ _ ⟨F, rfl⟩ w
      exact (F.obj (w.toOrderHom 0)).property)

/-- The objects of the derived infinity-category whose homology vanishes in degrees below `n`.  Here
`A` is any abelian category; in the source it is a Grothendieck one.

See more: lurie-ha p.128 -/
noncomputable def derivedGE (n : ℤ) : Set ((derivedInfinityCategory A) _⦋0⦌) :=
  {x | ∀ i < n, IsZero ((derivedUnderlying A x).homology i)}

/-- The objects of the derived infinity-category whose homology vanishes in degrees above `n`.  Here
`A` is any abelian category; in the source it is a Grothendieck one.

See more: lurie-ha p.128 -/
noncomputable def derivedLE (n : ℤ) : Set ((derivedInfinityCategory A) _⦋0⦌) :=
  {x | ∀ i, n < i → IsZero ((derivedUnderlying A x).homology i)}

open EnrichedDGCategory CochainComplex.HomComplex in
/-- Homology in degree `0`, as a functor on the cycles of degree `0` between chain complexes:
the homology of the reindexed complex, in the same degree. -/
noncomputable def cyclesHomologyZero : ZeroCycles ℤ (ChainComplex A ℤ) ⥤ A where
  obj M := (reindexUp A M.as).homology 0
  map f := HomologicalComplex.homologyMap
    (Cocycle.homOf (Cocycle.mk f.1 1 (by omega) (LinearMap.mem_ker.1 f.2))) 0
  map_id M := (congrArg (HomologicalComplex.homologyMap · 0)
    (Cocycle.homOf_ofHom_eq_self (𝟙 (reindexUp A M.as)))).trans
      (HomologicalComplex.homologyMap_id _ _)
  map_comp {L M N} f g := by
    rw [← HomologicalComplex.homologyMap_comp]
    congr 1
    ext i
    exact Cochain.comp_v f.1 g.1 rfl i i i (add_zero i) (add_zero i)

open EnrichedDGCategory CochainComplex.HomComplex in
/-- Homology in degree `0` on the homotopy category of chain complexes. -/
noncomputable def homotopyHomologyZero :
    EnrichedDGCategory.HomotopyCategory ℤ (ChainComplex A ℤ) ⥤ A :=
  CategoryTheory.Quotient.lift _ (cyclesHomologyZero A) fun M N f g ⟨z, hz⟩ => by
    refine Homotopy.homologyMap_eq ((Cochain.equivHomotopy _ _).symm ⟨z, ?_⟩) 0
    rw [Cocycle.cochain_ofHom_homOf_eq_coe, Cocycle.cochain_ofHom_homOf_eq_coe]
    exact (sub_eq_iff_eq_add.1 hz.symm)

/-- The functor `H_0` from the derived infinity-category to the nerve of `A`.  Here `A` is any
abelian category; in the source it is a Grothendieck one.

See more: lurie-ha p.129 -/
noncomputable def derivedHomologyZero : derivedInfinityCategory A ⟶ nerve A :=
  SSet.Subcomplex.ι _ ≫
    dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ) ≫
      { app := fun _ => ↾fun F => F ⋙ homotopyHomologyZero A
        naturality := fun _ _ _ => rfl }

end InfinityCat

/-
Khovanov's topological field theory on Bar-Natan's cobordism category, and the homology of a
formal complex.
-/
import Canon.BarNatan.FormalComplex
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Khovanov's topological field theory and the homology of a formal complex

Bar-Natan's formal complexes over `Cob³/l` become complexes in an abelian category, with
homology, once an additive functor from `Cob³/l` to that category is applied to them.  The
standard such functor is Khovanov's topological field theory on `Cob³/l(∅)`, with values in
graded abelian groups.

## Main definitions

* `BarNatan.GradedModuleCatB R`: graded modules over a commutative ring `R`; for `R = ℤ`, graded
  abelian groups.
* `BarNatan.khovanovTQFT`: Khovanov's topological field theory, a functor from `Cob3l 0` to the
  graded abelian groups with the homomorphisms of the underlying groups as morphisms.
* `BarNatan.homology F i : KomH (Mat_ (Cob3l k)) ⥤ A`: the homology in degree `i` of the
  complex that an additive functor `F : Cob3l k ⥤ A` to an abelian category makes of a formal
  complex.

## Implementation notes

The entries of the matrices of the field theory are `Cobordism.khovanovEntry`, in
`Canon.BarNatan.KhovanovEntry`; the proof that they are functorial and respect the local relations
is in `Canon.Lemmas.BarNatan.KhovanovMatrix` and `Canon.Lemmas.BarNatan.KhovanovFunctor`.

The formal complexes carry no degree shifts.  So the homology of a formal complex under
Khovanov's field theory is taken with the degrees forgotten: it is the abelian group
`(homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj Ω`.
-/

open CategoryTheory

namespace BarNatan

/-- A **graded `R`-module**, for a commutative ring `R`: an `R`-module together with a direct sum
decomposition into submodules, one for every integer degree.  It is the same as a collection of
modules, one for every degree: `BarNatan.GradedModuleCatB.isCollection`.

For `R = ℤ` these are the graded abelian groups, the objects of the category `ZMod` in which
Khovanov's topological field theory takes its values (Section 7 of Bar-Natan's paper).  The
type carries no category structure.  Where graded modules are the objects of a category here,
the morphisms are all the homomorphisms of the underlying modules, in Mathlib's
`InducedCategory` of the field `carrier`, since a cobordism acts by a homomorphism that shifts
the degrees.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.64.
See more: Stacks Project, Tag 0125; Rognes, Lecture Notes on Algebraic Topology II, Example 2.7.4
Convention: of the two forms of Definition 3.1 (1) the second is taken: a module with a direct sum decomposition, the summands being submodules indexed by the integers. -/
structure GradedModuleCatB (R : Type) [CommRing R] : Type 1 where
  /-- The underlying module. -/
  carrier : ModuleCat.{0} R
  /-- The part of degree `j`. -/
  part : ℤ → Submodule R carrier
  /-- The module is the direct sum of its parts. -/
  isInternal : DirectSum.IsInternal part

/-- The functor that forgets the degrees of a graded module, from the graded modules with the
homomorphisms of the underlying modules as morphisms. -/
abbrev GradedModuleCatB.forget {R : Type} [CommRing R] :
    InducedCategory (ModuleCat.{0} R) (GradedModuleCatB.carrier (R := R)) ⥤ ModuleCat.{0} R :=
  inducedFunctor GradedModuleCatB.carrier

/-- **Khovanov's topological field theory** `F`, as a functor from `Cob³/l(∅)` to graded abelian
groups.  By `BarNatan.exists_khovanovTQFT_equiv_tensorPower` it is the theory that `ε`, `η`, `Δ` and
`m` generate: the one theory on the tensor powers of `V` in which disjoint unions go to tensor
products and the two discs and the two pairs of pants to these maps.

Convention: the tensor power of `V` over the loops is given in its basis of pure tensors: the value on a collection of loops is the free group on the subsets of the loops, a subset being the loops that carry `v₋`; a cobordism acts by its matrix in these bases, the product of the factors of its components. 

* A collection of `n` loops is sent to the `n`-th tensor power of the graded group `V` that is free
  on two elements `v₊` of degree `1` and `v₋` of degree `-1`: the free abelian group on the states
  of the loops, a state being the set `S` of the loops that carry `v₋`, in degree `n - 2 |S|`.
* A cobordism is sent to a homomorphism of the underlying groups, which shifts the degrees.  Its
  matrix entry from a state of the bottom to a state of the top is a product over the components.
  Mark the bottom loops that carry `v₋` and the top loops that carry `v₊`.  A component of genus
  `0` with exactly one marked boundary loop has the factor `1`, a component of genus `1` without
  marked boundary loops has the factor `2`, and every other component has the factor `0`.

With the scalars extended it is the tautological functor of the empty smoothing on the dotted
cobordisms: `BarNatan.exists_khovanovCobIso`.

See more: bar-natan-tangles-cobordisms p.28 -/
noncomputable def khovanovTQFT :
    Cob3l 0 ⥤ InducedCategory (ModuleCat.{0} ℤ) (GradedModuleCatB.carrier (R := ℤ)) where
  obj X := GradedModuleCatB.mk (khovanovFunctor.obj X) (Cob3l.smoothing X).statePart
    (Cob3l.smoothing X).isInternal_statePart
  map f := InducedCategory.homMk (khovanovFunctor.map f)
  map_id X := InducedCategory.hom_ext (khovanovFunctor.map_id X)
  map_comp f g := InducedCategory.hom_ext (khovanovFunctor.map_comp f g)

/-- Khovanov's topological field theory with the degrees forgotten is additive. -/
instance khovanovTQFT_forget_additive :
    (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier).Additive where
  map_add {_ _ f g} := by simp [khovanovTQFT]; rfl

/-- The extension of an additive functor on `Cob³/l` to formal direct sums, sending them to direct
sums.  This is `CategoryTheory.Mat_.lift`, without its requirement that the two categories live in
the same universes. -/
@[simps]
noncomputable def matLift {k : ℕ} {A : Type*} [Category A] [Preadditive A]
    [Limits.HasFiniteBiproducts A] (F : Cob3l k ⥤ A) [F.Additive] : Mat_ (Cob3l k) ⥤ A where
  obj X := Limits.biproduct fun i => F.obj (X.X i)
  map f := Limits.biproduct.matrix fun i j => F.map (f i j)
  map_id X := by
    classical
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_comp f g := by ext i j; simp [Limits.biproduct.lift_desc]

instance matLift_additive {k : ℕ} {A : Type*} [Category A] [Preadditive A]
    [Limits.HasFiniteBiproducts A] (F : Cob3l k ⥤ A) [F.Additive] : (matLift F).Additive where
  map_add {M N f g} := by
    change Limits.biproduct.matrix (fun i j => F.map ((f + g) i j)) =
      Limits.biproduct.matrix (fun i j => F.map (f i j)) +
        Limits.biproduct.matrix (fun i j => F.map (g i j))
    refine Limits.biproduct.hom_ext' _ _ fun i => Limits.biproduct.hom_ext _ _ fun j => ?_
    simp [Preadditive.comp_add, Preadditive.add_comp]

/-- The **homology** `Hⁱ(F Ω)` of a formal complex `Ω` over `Cob³/l` under an additive functor
`F` from `Cob³/l` to an abelian category `A`, as a functor from `Kob/h`, the formal complexes up
to homotopy, to `A`.  For Khovanov's field theory it is the Khovanov homology of the code of a
diagram, in every bidegree, and for Lee's it is Lee homology:
`BarNatan.OrientedTangleDiagram.nonempty_khovanovHomologyPart_linearEquiv`,
`AdditionalLemmas.nonempty_homology_leeTQFT_linearEquiv`.  The functor `F` is extended to formal direct
sums by taking them to direct sums in `A`; applied to the chain objects and the differentials of `Ω`
it yields a complex in `A`, whose homology in degree `i` is the value.  A morphism of formal
complexes induces a morphism on homology, which depends only on its homotopy class.  For the complex
of an oriented link diagram and the field theory of Khovanov this is the sum of his homology groups
of the diagram (`BarNatan.exists_addEquiv_khovanovHomology`).

See more: bar-natan-tangles-cobordisms p.27
Convention: the functor `F` is additive, as the extension to formal direct sums and to complexes requires: the categories of the source are pre-additive (p.10); the set `B` of boundary points is `k` points, and `F` may be defined on `Cob³/l(B)` for one `k` only. -/
noncomputable def homology {k : ℕ} {A : Type*} [Category A] [Abelian A]
    (F : Cob3l k ⥤ A) [F.Additive] (i : ℤ) : KomH (Mat_ (Cob3l k)) ⥤ A :=
  haveI : Limits.HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
  CategoryTheory.Quotient.lift (Kom.homotopic (Mat_ (Cob3l k)))
    ((finiteLength (Mat_ (Cob3l k))).ι ⋙
      (matLift F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i)
    fun _ _ _ _ h => h.elim fun H => ((matLift F).mapHomotopy H).homologyMap_eq i

end BarNatan

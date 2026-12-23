import Canon.ClassicalLanglands.GraphNeighbourhood
import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.Ran

/-!
# Factorization algebras as sheaves on the Ran space

A factorization algebra on `X` is a D-module on the Ran space of `X` whose value at a union of
disjoint finite sets of points is identified with the tensor product of its values at these sets,
associatively and commutatively up to coherent homotopy.  All of this is given at once by the
coCartesian sections of the tuples of modules over the tuples of disjoint finite sets.

## Main definitions

* `ComplementaryLemmas.DisjointSubsets X`: the tuples of disjoint finite sets of points of `X`;
* `ComplementaryLemmas.factorizationAlgebras X`: the infinity-category of factorization algebras on `X`;
* `ComplementaryLemmas.factorizationAlgebras.toRan X`: their D-modules on the Ran space;
* `ComplementaryLemmas.factorizationAlgebras.toCurve X`: their D-modules on `X`;
* `ComplementaryLemmas.connectiveFactorizationAlgebras X`: the connective ones.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- A finite tuple of non-empty finite sets of points of `X` over an algebra such that points of
different sets have disjoint graphs. -/
structure DisjointSubsets : Type (u + 1) where
  /-- The algebra over which the points are defined. -/
  algebra : CommAlgCat.{u} k
  /-- The number of sets, as a pointed finite set. -/
  index : FinPtd.{u + 1}
  /-- The sets of points. -/
  subset (i : Fin index.card) : (finiteSubsets (Prestack.algebraPoints X)).obj algebra
  /-- Points of different sets have disjoint graphs. -/
  disjoint {i j : Fin index.card} (h : i ≠ j)
    {a b : (Prestack.algebraPoints X).obj algebra} (ha : a ∈ (subset i).1)
    (hb : b ∈ (subset j).1) :
    ClassicalLanglands.LiesOffGraphs (fun _ : PUnit.{1} => a.left) (𝟙 _) b.left

namespace DisjointSubsets

variable {X}

/-- A map of tuples of disjoint sets: a map of the algebras and a pointed map of the numbers, such
that each set of the target is the union of the images of the sets whose numbers go to its own. -/
@[ext]
structure Hom (x y : DisjointSubsets X) : Type u where
  /-- The map of algebras. -/
  onAlgebra : x.algebra ⟶ y.algebra
  /-- The map of the numbers. -/
  onIndex : x.index ⟶ y.index
  /-- The sets of the target are the unions of the images. -/
  mem_iff (j : Fin y.index.card) (b : (Prestack.algebraPoints X).obj y.algebra) :
    b ∈ (y.subset j).1 ↔ ∃ i, onIndex i = some j ∧
      b ∈ ((finiteSubsets (Prestack.algebraPoints X)).map onAlgebra (x.subset i)).1

instance : Category.{u} (DisjointSubsets X) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, fun j b => by
    rw [CategoryTheory.Functor.map_id]
    exact ⟨fun h => ⟨j, rfl, h⟩, fun ⟨i, hi, h⟩ => Option.some_injective _ hi ▸ h⟩⟩
  comp {x y z} f g := ⟨f.onAlgebra ≫ g.onAlgebra, f.onIndex ≫ g.onIndex, fun l c => by
    rw [g.mem_iff]
    constructor
    · rintro ⟨j, hj, b, hb, rfl⟩
      obtain ⟨i, hi, a, ha, rfl⟩ := (f.mem_iff j b).1 hb
      exact ⟨i, (congrArg (Option.bind · g.onIndex) hi).trans hj, a, ha,
        Functor.map_comp_apply _ _ _ _⟩
    · rintro ⟨i, hi, a, ha, rfl⟩
      obtain ⟨j, hij, hj⟩ := Option.bind_eq_some_iff.1 hi
      exact ⟨j, hj, _, (f.mem_iff j _).2 ⟨i, hij, a, ha, rfl⟩,
        (Functor.map_comp_apply _ _ _ _).symm⟩⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

variable (X)

/-- The algebra over which the points of a tuple are defined. -/
def toAlgebra : DisjointSubsets X ⥤ CommAlgCat.{u} k where
  obj x := x.algebra
  map f := f.onAlgebra

/-- The number of sets of a tuple. -/
def toIndex : DisjointSubsets X ⥤ FinPtd.{u + 1} where
  obj x := x.index
  map f := f.onIndex

/-- The numbers of sets along a chain of tuples. -/
def toNFin : nerve (DisjointSubsets X) ⟶ NFin.{u + 1} where
  app _ := ↾fun σ => σ ⋙ toIndex X
  naturality _ _ _ := rfl

/-- A non-empty finite set, as a tuple of length one. -/
def single : (finiteSubsets (Prestack.algebraPoints X)).Elements ⥤ DisjointSubsets X where
  obj x := ⟨x.1, FinPtd.of 1, fun _ => x.2, fun h => (h (Subsingleton.elim _ _)).elim⟩
  map {x y} f := ⟨f.1, 𝟙 _, fun j b => by
    have h := Set.ext_iff.1 (congrArg Subtype.val f.2) b
    exact ⟨fun hb => ⟨j, rfl, h.2 hb⟩, fun ⟨_, _, hb⟩ => h.1 hb⟩⟩

end DisjointSubsets

/-- The tuples of disjoint points of the Ran space over the affine derived schemes `S`: a semifree
dg algebra `A` that presents `S`, and a tuple of disjoint finite sets of points of `X` over
`(π₀ A)_red`. -/
def disjointPoints : (nerve (DisjointSubsets X) ⊗ DGAlgebra k).Subcomplex :=
  DerivedGeometry.fibreProduct (nerveMap (DisjointSubsets.toAlgebra X))
    (toAnimated k ≫ animatedAlgebras.reducedPiZero k)

namespace disjointPoints

/-- The dg algebra and the number of sets. -/
def proj : (disjointPoints X : SSet.{u + 1}) ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
  (disjointPoints X).ι ≫ lift (snd _ _) (fst _ _ ≫ DisjointSubsets.toNFin X)

/-- The points of the Ran space, as tuples of length one. -/
def single : (Prestack.dgPoints (Prestack.ranSpace X) : SSet.{u + 1}) ⟶ disjointPoints X :=
  Subcomplex.lift (lift
    ((Prestack.dgPoints (Prestack.ranSpace X)).ι ≫ fst _ _ ≫
      (DerivedGeometry.fibreProduct _ _).ι ≫ fst _ _ ≫ nerveMap (DisjointSubsets.single X))
    (Prestack.dgPoints.algebra _)) (by
      rintro d _ ⟨⟨⟨⟨⟨σ, A'⟩, h⟩, A⟩, h'⟩, rfl⟩
      exact (show _ = (animatedAlgebras.reducedPiZero k).app d A' from h).trans
        (congrArg ((animatedAlgebras.reducedPiZero k).app d) h'))

theorem single_proj : single X ≫ proj X =
    lift (Prestack.dgPoints.algebra _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  ext d x
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end disjointPoints

/-- The infinity-category `FactAlg(X)` of factorization algebras on `X`: a factorization algebra
`A` gives each finite set `x` of points of `X` over an affine `S` a module `A_x` over `S`, and
identifies the module at a union of disjoint sets with the tensor product of their modules, and
the pullback of `A_x` with the module at the pullback of `x`, all this coherently.
Here `k` contains `ℚ`, affine derived schemes are presented by semifree dg algebras, and algebras
need not have units.
See more: GLC II (Kac–Moody localization and the FLE), §B.9.1.
Catalogue: rt-def-connective-factorization-algebra. -/
abbrev factorizationAlgebras [Algebra ℚ k] :
    ((ihom (disjointPoints X : SSet.{u + 1})).obj (moduleFamily k) ⊗ Δ[0]).Subcomplex :=
  coCartesianSections (moduleFamilyProj k) (fst _ Δ[0] ≫ disjointPoints.proj X)

/-- Restriction along a map of bases that goes with a map of parameters carries coCartesian sections
to coCartesian sections. -/
theorem range_restrict_le_coCartesianSections {E B T T' K K' : SSet.{u}} {q : E ⟶ B}
    {g : K ⊗ T ⟶ B} {g' : K' ⊗ T' ⟶ B} (a : K' ⟶ K) (c : T ⟶ T')
    (h : a ▷ T ≫ g = K' ◁ c ≫ g') :
    Subcomplex.range ((coCartesianSections q g).ι ≫ ((MonoidalClosed.pre a).app E ⊗ₘ c)) ≤
      coCartesianSections q g' := by
  rintro d _ ⟨x, rfl⟩
  have hx := coCartesianSections_range_restrict_le q g a d ⟨x, rfl⟩
  rw [h] at hx
  refine ⟨?_, hx.2⟩
  have h' := hx.1
  rw [MonoidalClosed.curry_natural_left] at h'
  exact h'

/-- A point of a functor, as a finite set with one element. -/
def singleton (P : CommAlgCat.{u} k ⥤ Type u) : P ⟶ finiteSubsets P where
  app R := ↾fun a => ⟨{a}, Set.finite_singleton a, Set.singleton_nonempty a⟩
  naturality R S φ := by
    ext a
    exact Subtype.ext (Set.image_singleton).symm

variable [Algebra ℚ k]

namespace factorizationAlgebras

/-- The D-module `A_Ran` on the Ran space that underlies a factorization algebra `A`.
See more: GLC II (Kac–Moody localization and the FLE), §B.9.1.
Catalogue: rt-def-connective-factorization-algebra. -/
def toRan : (factorizationAlgebras X : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.ranSpace X) :=
  Subcomplex.lift (Subcomplex.lift _ (range_restrict_le_coCartesianSections
    (disjointPoints.single X) (SSet.const (NFin.pt.{u + 1} 1)) (by
      rw [whiskerRight_fst_assoc, disjointPoints.single_proj]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))))
    (range_le_fibre _ _ _ (by
      rw [Subcomplex.lift_ι_assoc, Category.assoc, tensorHom_snd, SSet.comp_const,
        SSet.comp_const]))

/-- The D-module `A_X` on `X`, the pullback of `A_Ran` along `X → Ran`.
See more: GLC II (Kac–Moody localization and the FLE), §B.9.13.
Catalogue: rt-def-connective-factorization-algebra. -/
def toCurve : (factorizationAlgebras X : SSet.{u + 1}) ⟶
    Prestack.QCoh (deRhamOfFunctor.obj (Prestack.algebraPoints X)) :=
  toRan X ≫ Prestack.underlyingPullback (deRhamOfFunctor.map (singleton (Prestack.algebraPoints X)))

end factorizationAlgebras

/-- A factorization algebra `A` is *connective* if the quasi-coherent sheaf of `A_X` is: the modules
at the points of `X` have no homology in negative degrees. They are tested at the maps to `X` from
the reduced schemes of affine schemes, which extend to the affine schemes if `X` is smooth, as in
the source.
See more: GLC II (Kac–Moody localization and the FLE), §B.9.13.
Catalogue: rt-def-connective-factorization-algebra. -/
def connectiveFactorizationAlgebras : Set ((factorizationAlgebras X : SSet.{u + 1}) _⦋0⦌) :=
  {A | (factorizationAlgebras.toCurve X).app _ A ∈ Prestack.connectiveSheaves _}

end ComplementaryLemmas

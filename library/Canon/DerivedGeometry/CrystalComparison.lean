import Canon.ClassicalLanglands.QuasiCoherentFamily
import Canon.DerivedGeometry.CrystalComparison.DModuleFamily
import Canon.DerivedGeometry.CrystalComparison.SheafFamily
import Canon.DerivedGeometry.DModuleTuples
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.FamilyComparison
import Canon.DerivedGeometry.SchemeStack
import Canon.DerivedGeometry.SmoothVarieties
import Canon.InfinityCat.EquivalentOver

/-!
# Comparisons of D-modules with sheaves on de Rham prestacks

On smooth schemes over a field of characteristic zero, complexes of quasi-coherent sheaves and of
left D-modules are compared with quasi-coherent sheaves on derived stacks and on their de Rham
prestacks.  The complexes are K-flat over `O` and form tuples with multilinear maps over maps of
schemes, so that one localisation of all of them carries the tensor products and inverse images.
The notions make sense for any class `P` of schemes.

## Main definitions

* `DerivedGeometry.HasCoCartesianLifts`: a functor is an opfibration, and
  `DerivedGeometry.HasInverseImagesAndTensors`: a class of tuples of D-modules gives one.
* `DerivedGeometry.IsQCohComparison`, `DerivedGeometry.IsCrystalComparison`: the comparisons.
* `DerivedGeometry.IsForgetfulPullback`: pullback to quasi-coherent sheaves forgets the action.
* `DerivedGeometry.IsDModuleLocalization`: the derived category of D-modules on one scheme.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

/-- A functor `p` *has coCartesian lifts* if every map `p A ⟶ b` out of the image of an object is
the image of a strongly coCartesian map out of `A`: it is an opfibration of categories.

See more: standard textbooks -/
def HasCoCartesianLifts {T S : Type*} [Category T] [Category S] (p : T ⥤ S) : Prop :=
  ∀ (A : T) {b : S} (g : p.obj A ⟶ b), ∃ (B : T) (φ : A ⟶ B), p.IsStronglyCocartesian g φ

section Lifts

variable {k : Type u} [CommRing k]

/-- A class `Q` of tuples of complexes of left D-modules on the schemes with the property `P` *has
inverse images and tensor products* if it has coCartesian maps over every map of schemes and of
pointed finite sets.  Unless another one is named, `Q` is the class of all tuples.

The complexes have quasi-coherent terms and are K-flat over `O`.  The ground ring and the schemes
may be any; the maps of tuples commute with vector fields, which generate the differential operators
on smooth schemes in characteristic zero, and not in general.

See more: standard textbooks -/
def HasInverseImagesAndTensors (P : ObjectProperty (Over (Spec (CommRingCat.of k))))
    (Q : ObjectProperty (DModuleTuple P) := ⊤) : Prop :=
  HasCoCartesianLifts (Q.ι ⋙ DModuleTuple.proj)

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

variable [Algebra ℚ k] (F : P.FullSubcategory ⥤ Prestack k)

/-- The pairs of tuples of K-flat complexes of quasi-coherent sheaves and dg points of the
prestacks of their schemes.  The functor `F` to prestacks may be any, over any commutative ring that
contains the rationals; the case of interest is that of the derived stacks of the schemes.

See more: standard textbooks -/
abbrev qcohPairs : SSet.{u + 1} := (familyPairs Scheme.KFlatTuple.proj F : SSet.{u + 1})

/-- The pairs of tuples of complexes of D-modules and dg points of the de Rham prestacks of
their schemes.  The functor `F` to prestacks may be any, over any commutative ring that contains the
rationals; the case of interest is that of the derived stacks of the schemes.

The complexes have quasi-coherent terms and are K-flat over `O`.  The schemes may be any; the maps
of tuples commute with vector fields, which generate the differential operators on smooth schemes in
characteristic zero, and not in general.

See more: standard textbooks -/
abbrev crystalPairs : SSet.{u + 1} :=
  (familyPairs DModuleTuple.proj (F ⋙ Prestack.deRhamFunctor k) : SSet.{u + 1})

end Lifts

section Family

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]

variable (G : C ⥤ Prestack k)

/-- The *family* of the categories `QCoh (G c)` with their pullbacks and tensor products: the nerve
of `Cᵒᵖ` relative to the functor `c ↦ QCoh (G c)`, over the opposite of `C` and pointed finite sets.
A simplex lies over its chain and over the pointed finite sets of its last value.  The ground ring
is any commutative ring that contains the rationals, where the source has a field of characteristic
zero.

See more: lurie-htt p.213 ; gaitsgory-rozenblyum-vol1 p.196
Convention: each DG category `QCoh (G c)` is taken as its symmetric monoidal infinity-category, so the projection of the relative nerve to the nerve of `Cᵒᵖ` is taken together with that of the categories of sheaves to pointed finite sets, which carries their tensor products. -/
def familyProj : QCohFibration.total G ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1}) where
  app n := ↾fun x : Export.RelativeNerveSimplex (QCohFibration.diagram G) n.unop =>
    (x.chain ⋙ AsSmall.down).prod'
      ((Prestack.qcohProj _).app n (x.family n.unop (𝟙 _)) : ComposableArrows FinPtd.{u + 1} _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => congrArg
    (fun p : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) _ × ComposableArrows FinPtd.{u + 1} _ =>
      (p.1 ⋙ AsSmall.down).prod' p.2)
    (ConcreteCategory.congr_hom ((QCohFibration.proj G).naturality f) x)

/-- The category `QCoh (G c)` as the fibre of this family over `c`: a simplex with its faces, over
the constant chain. -/
def sheavesAt (c : C) :
    (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}) ⟶ QCohFibration.total G where
  app _ := ↾fun x =>
    { chain := (Functor.const _).obj (AsSmall.up.obj (op c))
      family := fun _ θ => (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).map θ.op x
      compat := fun _ _ ψ θ => (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((QCohFibration.diagram G).map_id _) _) _).trans
          ((Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).map_comp_apply θ.op ψ.op x) }
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => Export.RelativeNerveSimplex.ext rfl
    (heq_of_eq (funext fun _ => funext fun θ =>
      ((Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).map_comp_apply f θ.op x).symm))

/-- It is the inclusion of a value into a relative nerve. -/
theorem sheavesAt_eq_inclusion (c : C) : sheavesAt G c = QCohFibration.inclusion G c := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact Monadicity.simplex_ext (F := QCohFibration.diagram G) (n := n.unop)
    (s := (sheavesAt G c).app n x) (t := (QCohFibration.inclusion G c).app n x) rfl fun _ _ => rfl

end Family

section Fibres

variable {k : Type u} [CommRing k] (P : ObjectProperty (Over (Spec (CommRingCat.of k))))

/-- The structure functor of the tuples of K-flat complexes of quasi-coherent sheaves on the schemes
with the property `P`. -/
abbrev kFlatTuples : Scheme.KFlatTuple P ⥤ P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} :=
  Scheme.KFlatTuple.proj.{u}

/-- The structure functor of the tuples of complexes of left D-modules on the schemes with the
property `P`. -/
abbrev dModuleTuples : DModuleTuple P ⥤ P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} :=
  DModuleTuple.proj

variable {P}

/-- The tuples of K-flat complexes of quasi-coherent sheaves on a scheme `X`, among all of them. -/
abbrev kFlatOver (X : P.FullSubcategory) : (nerve (Scheme.KFlatTuple P)).Subcomplex :=
  operatorFibre (kFlatTuples P) X

/-- The simplices over a scheme `X` of the tuples of K-flat complexes of quasi-coherent sheaves.

See more: standard textbooks -/
abbrev kFlatFibre (X : P.FullSubcategory) : SSet.{u + 1} := (kFlatOver X : SSet.{u + 1})

/-- The tuples of complexes of left D-modules on a scheme `X`, among all of them. -/
abbrev dModuleOver (X : P.FullSubcategory) : (nerve (DModuleTuple P)).Subcomplex :=
  operatorFibre (dModuleTuples P) X

/-- The complexes underlying tuples on `X` form tuples on `X`. -/
theorem range_forgetOver_le (X : P.FullSubcategory) :
    Subcomplex.range ((dModuleOver X).ι ≫ nerveMap DModuleTuple.forget) ≤ kFlatOver X := by
  rintro d _ ⟨⟨σ, hσ⟩, rfl⟩
  exact hσ

/-- Complexes on `X` are tuples on `X`. -/
theorem range_singlesOver_le (X : P.FullSubcategory) :
    Subcomplex.range (nerveMap (DModuleTuple.single X)) ≤ dModuleOver X :=
  range_le_fibre _ _ _ (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => by rfl)

/-- The simplices over a smooth scheme `X` of the tuples of complexes of left D-modules, over a
field of characteristic zero: their maps are multilinear over `O_X` and commute with vector fields
by the Leibniz rule.

See more: standard textbooks
Convention: the complexes are those with quasi-coherent terms that are K-flat over `O_X`, so that their tensor products are the derived ones; vector fields generate the differential operators on smooth schemes. -/
abbrev dModuleFibre {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (X : P.FullSubcategory)
    [Smooth X.obj.hom] : SSet.{u + 1} :=
  (dModuleOver X : SSet.{u + 1})

end Fibres

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

instance smooth_hom_smoothSeparatedFiniteType (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    Smooth X.obj.hom :=
  X.property.1

/-- The functor forgetting the action of differential operators, on the tuples over `X`. -/
def forgetOver (X : P.FullSubcategory) : (dModuleOver X : SSet.{u + 1}) ⟶ kFlatFibre X :=
  Subcomplex.lift ((dModuleOver X).ι ≫ nerveMap DModuleTuple.forget) (range_forgetOver_le X)

/-- Let `F` be a functor from the schemes with the property `P` to prestacks.  A functor `Φ`
*compares* quasi-coherent sheaves on the `F X` with complexes on the `X` if it exhibits the
`QCoh (F X)`, with pullback and tensor product, as the family of derived infinity-categories of
quasi-coherent sheaves on the `X`; on `X` it is the functor `Λ X`.

See more: standard textbooks
Convention: the functor `F` may be any; the case of interest is that of the derived stacks of the schemes. The complexes on the `X` are K-flat complexes of quasi-coherent sheaves, so tensor product and inverse image are derived; they resolve all complexes if `X` is quasi-compact and separated, else a default. -/
structure IsQCohComparison (F : P.FullSubcategory ⥤ Prestack k)
    (Φ : nerve (Scheme.KFlatTuple P) ⟶ sheafFamily F)
    (Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)) : Prop where
  /-- The `QCoh (F X)` are the derived infinity-categories of the `X`. -/
  isDerivedFamily : Scheme.IsDerivedQCohFamily P Φ (familyProj F)
  /-- Inverse images and tensor products of complexes go to those of sheaves on the `F X`. -/
  isCoCartesianEdge : ∀ {A B : Scheme.KFlatTuple P} (φ : A ⟶ B),
    (kFlatTuples P).IsStronglyCocartesian ((kFlatTuples P).map φ) φ →
      IsCoCartesianEdge (familyProj F) (Φ.app _ (ComposableArrows.mk₁ φ))
  /-- The functor `Λ X` is the restriction to `X`. -/
  restrict : ∀ X, Λ X ≫ sheavesAt F X = (kFlatOver X).ι ≫ Φ

section Forget

variable {X : P.FullSubcategory} [Smooth X.obj.hom] {Y : Prestack k}

/-- Let `Λ` and `Λ₀` be functors from complexes of left D-modules and of quasi-coherent sheaves on a
smooth scheme `X` to D-modules and sheaves on a prestack `Y`.  Pullback along a map `q : Y ⟶ Y_dR`
*is the forgetful functor* if after `Λ` it is naturally equivalent, compatibly with tensor products,
to the functor that forgets the action of differential operators, followed by `Λ₀`.

See more: standard textbooks
Convention: D-modules are left D-modules, and sheaves and their pullback are quasi-coherent; for right D-modules these are ind-coherent sheaves and their exceptional pullback. The map `q` may be any; the case of interest is the natural one for the derived stack of `X`. -/
def IsForgetfulPullback (q : Y ⟶ Prestack.deRham Y)
    (Λ : dModuleFibre X ⟶ Prestack.DModTensor Y) (Λ₀ : kFlatFibre X ⟶ Prestack.QCohTensor Y) :
    Prop :=
  AreNaturallyEquivalentOver (Prestack.qcohProj Y) (Λ ≫ Prestack.pullback q) (forgetOver X ≫ Λ₀)

end Forget

/-- Let `F X` be the derived stacks of the smooth schemes `X` with the property `P`, functorially in
`X`.  A functor `Φ` *compares* crystals, the quasi-coherent sheaves on the `(F X)_dR`, with left
D-modules if it exhibits the `D-mod (F X)`, with pullback and tensor product, as the family of
derived infinity-categories of left D-modules on the `X`; on `X` it is the functor `Λ X`.

Over a smooth scheme that is not quasi-compact and separated the localisation of the K-flat
complexes with quasi-coherent terms is taken by convention, whether or not it is the derived
category.

See more: standard textbooks
Convention: the complexes are K-flat over `O`, so their strict inverse images and tensor products are the derived ones; localising the family localises each member, so each `Λ X` is the localisation on `X`; that the underlying quasi-coherent sheaves agree is a further property, `IsForgetfulPullback`. -/
structure IsCrystalComparison [∀ X : P.FullSubcategory, Smooth X.obj.hom]
    (F : P.FullSubcategory ⥤ Prestack k)
    (Φ : nerve (DModuleTuple P) ⟶ sheafFamily (F ⋙ Prestack.deRhamFunctor k))
    (Λ : ∀ X, dModuleFibre X ⟶ Prestack.DModTensor (F.obj X)) : Prop where
  /-- The prestacks `F X` are the derived stacks of the schemes `X`, naturally in `X`. -/
  isStack : ∃ η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _,
    ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)
  /-- The `D-mod (F X)` are the derived infinity-categories of left D-modules on the `X`. -/
  isDerivedFamily : IsDerivedDModuleFamily Φ (familyProj (F ⋙ Prestack.deRhamFunctor k))
  /-- Inverse images and tensor products of D-modules go to those of crystals. -/
  isCoCartesianEdge : ∀ {A B : DModuleTuple P} (φ : A ⟶ B),
    (dModuleTuples P).IsStronglyCocartesian ((dModuleTuples P).map φ) φ →
      IsCoCartesianEdge (familyProj (F ⋙ Prestack.deRhamFunctor k))
        (Φ.app _ (ComposableArrows.mk₁ φ))
  /-- The functor `Λ X` is the restriction to `X`. -/
  restrict : ∀ X, Λ X ≫ sheavesAt (F ⋙ Prestack.deRhamFunctor k) X = (dModuleOver X).ι ≫ Φ

section Single

/-- The complexes of D-modules on `X` with K-flat underlying complex, as tuples over `X`. -/
def singlesOver (X : P.FullSubcategory) :
    nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap (DModuleTuple.single X)) (range_singlesOver_le X)

/-- The complexes of D-modules on `X` with K-flat underlying complex, as complexes of
quasi-coherent D-modules. -/
def ofKFlat (X : Over (Spec (CommRingCat.of k))) :
    (isKFlatDModuleComplex X).FullSubcategory ⥤ CochainComplex (DModule X) ℤ where
  obj K :=
    { X := fun n => ⟨K.obj.X n, K.property.1 n⟩
      d := fun i j => ObjectProperty.homMk (K.obj.d i j)
      shape := fun i j h => ObjectProperty.hom_ext _ (K.obj.shape i j h)
      d_comp_d' := fun i j l _ _ => ObjectProperty.hom_ext _ (K.obj.d_comp_d i j l) }
  map φ :=
    { f := fun n => ObjectProperty.homMk (φ.hom.f n)
      comm' := fun i j _ => ObjectProperty.hom_ext _ (φ.hom.comm i j) }

/-- Let `Y` be the derived stack of a smooth scheme `X`.  Functors `L` and `Λ` exhibit `D-mod(Y)`,
with its tensor product, as the *derived infinity-category of left D-modules* on `X`: `L` is a
localisation of the complexes of quasi-coherent D-modules, `Λ` is symmetric monoidal on those that
are K-flat over `O`, with tensor product over `O`, and on single complexes the two agree.

Over a smooth scheme that is not quasi-compact and separated this localisation is taken by
convention, whether or not it has every complex with quasi-coherent cohomology.

See more: standard textbooks
Convention: the derived infinity-category is taken as the localisation of the category of all complexes at quasi-isomorphisms; these are detected in all sheaves of D-modules. -/
structure IsDModuleLocalization {X : P.FullSubcategory} [Smooth X.obj.hom] {Y : Prestack k}
    (Λ : dModuleFibre X ⟶ Prestack.DModTensor Y)
    (L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ Prestack.DMod Y) : Prop where
  /-- The prestack `Y` is the derived stack of `X`. -/
  isStack : ∃ η : (schemeAnimatedPoints k).obj X.obj ⟶ Y.obj, IsUniversalMapTo IsDerivedStack η
  /-- The functor `L` is a localisation at the quasi-isomorphisms. -/
  isLocalization : IsLocalization L
    {f | QuasiIso (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
      (ComplexShape.up ℤ)).map
        (show ComposableArrows (CochainComplex (DModule X.obj) ℤ) 1 from f).hom)}
  /-- The functor `Λ` is symmetric monoidal. -/
  isSymMonFunctor : IsSymMonFunctor ((dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P))
    (Prestack.qcohProj (Prestack.deRham Y)) Λ
  /-- The two functors agree on single complexes. -/
  areNaturallyEquivalent : AreNaturallyEquivalentOver (Prestack.qcohProj (Prestack.deRham Y))
    (nerveMap (ofKFlat X.obj) ≫ L ≫ (Prestack.DMod Y).ι) (singlesOver X ≫ Λ)

end Single

end DerivedGeometry

end

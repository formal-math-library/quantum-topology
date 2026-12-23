import Canon.ClassicalLanglands.QuasiCoherentDerived.SchemeFibre
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.InfinityCat.RelativeLocalization
import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Derived categories of quasi-coherent sheaves

Let `S` be a quasi-compact separated scheme.  The base is the nerve of the product of two
categories, the opposite of the category of quasi-compact separated schemes over `S` and the
category of pointed finite sets.  Tuples of K-flat complexes with quasi-coherent terms lie over it,
and their localisation at the quasi-isomorphisms in the fibres is the family of derived
infinity-categories of quasi-coherent sheaves.  Its fibre over `(X, ⟨1⟩)` is `D(X)`; coCartesian
transport gives derived pullback and derived tensor product, and derived pushforward is the right
adjoint of derived pullback.

## Main definitions

* `AlgebraicGeometry.Scheme.qcohFamily`: the family of derived infinity-categories.
* `AlgebraicGeometry.Scheme.derivedQCoh`: the derived infinity-category `D(X)`.
* `AlgebraicGeometry.Scheme.IsDerivedPullback`, `IsDerivedPushforward`, `IsDerivedTensor`.
* `AlgebraicGeometry.Scheme.IsExternalTensor`: the external tensor product.
* `AlgebraicGeometry.Scheme.IsIntegralFunctor`: the functor given by a kernel.
* `AlgebraicGeometry.Scheme.IsBaseLinear`: linearity over the derived category of the base.

Statements about an arbitrary family `q` of derived infinity-categories name it, and its
localisation `L`, as arguments; the notions do not depend on them, and the fibre of `q` over
`(X, ⟨1⟩)` is equivalent to `D(X)`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat Limits

namespace AlgebraicGeometry.Scheme

/-- The total space of the family of derived infinity-categories of quasi-coherent sheaves. -/
noncomputable def qcohTotal (S : Scheme.{u}) : SSet.{u + 1} :=
  relativeLocalization (nerveMap (KFlatTuple.proj.{u} (P := quasicompactSeparated S)))
    {e | KFlatTuple.quasiIso (quasicompactSeparated S) (e : ComposableArrows _ 1).hom}

variable (S : Scheme.{u}) [S.IsSeparated] [CompactSpace S]

/-- The *family of derived infinity-categories of quasi-coherent sheaves* on quasi-compact separated
schemes: the tuples of K-flat complexes with quasi-coherent terms, localised at the
quasi-isomorphisms in the fibres over schemes and pointed finite sets.

See more: standard textbooks
Convention: the schemes are quasi-compact and separated over a scheme `S` with these properties; there K-flat complexes with quasi-coherent terms present the derived category. The base is the opposite of the category of these schemes times that of pointed finite sets, so that coCartesian transport is derived pullback and derived tensor product. -/
@[nolint unusedArguments]
noncomputable def qcohFamily (S : Scheme.{u}) [S.IsSeparated] [CompactSpace S] :
    qcohTotal S ⟶ operatorBase (quasicompactSeparated S) :=
  relativeLocalization.toBase _ _

/-- The localisation, from tuples of K-flat complexes to the family. -/
noncomputable def qcohLocalization :
    nerve (KFlatTuple (quasicompactSeparated S)) ⟶ qcohTotal S :=
  relativeLocalization.unit _ _

variable {S} {E : SSet.{u + 1}}

/-- The derived infinity-category `D(X)` of quasi-coherent sheaves on a quasi-compact separated
scheme `X`: K-flat complexes with quasi-coherent terms, localised at the quasi-isomorphisms.  It is
the fibre of the family of these categories over `X` and the pointed set with one point other than
the base point.

See more: standard textbooks
Convention: the schemes are quasi-compact and separated; there K-flat complexes with quasi-coherent terms present the derived category. It does not depend on the first argument. -/
@[nolint unusedArguments]
noncomputable abbrev derivedQCoh (_ : E ⟶ operatorBase (quasicompactSeparated S))
    (X : (quasicompactSeparated S).FullSubcategory) : SSet.{u + 1} :=
  fibre (qcohFamily S) (operatorBase.pt X 1)

variable (q : E ⟶ operatorBase (quasicompactSeparated S))
  {X Y Z : (quasicompactSeparated S).FullSubcategory}

/-- Let `f : Y ⟶ X` be a morphism of quasi-compact separated schemes.  A functor
`F : D(X) ⟶ D(Y)` is a *derived pullback* along `f` if it is associated, by coCartesian transport
in the family of derived categories, to the edge given by `f`.

See more: standard textbooks -/
def IsDerivedPullback (f : Y ⟶ X)
    (F : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y) : Prop :=
  IsAssociatedFunctor (qcohFamily S) (operatorBase.edge f (𝟙 (FinPtd.of 1))) F

/-- A functor `R : D(Y) ⟶ D(X)` is a *derived pushforward* along `f : Y ⟶ X` if it is a right
adjoint of a derived pullback along `f`.

See more: standard textbooks
Convention: the derived pushforward is given by its universal property, for quasi-compact separated schemes the right derived functor of the direct image of quasi-coherent sheaves. -/
def IsDerivedPushforward (f : Y ⟶ X)
    (R : (derivedQCoh q Y : SSet.{u + 1}) ⟶ derivedQCoh q X) : Prop :=
  ∃ (F : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y)
    (hX : Quasicategory (derivedQCoh q X : SSet.{u + 1}))
    (hY : Quasicategory (derivedQCoh q Y : SSet.{u + 1})),
    IsDerivedPullback q f F ∧ Nonempty (InfinityCat.Adjunction
      (C := ⟨_, hX⟩) (D := ⟨_, hY⟩) (ObjectProperty.homMk F) (ObjectProperty.homMk R))

variable (X) in
/-- Let `X` be a quasi-compact separated scheme.  A functor `T : D(X) × D(X) ⟶ D(X)` is a *derived
tensor product* if it is the product of the symmetric monoidal infinity-category `D(X)^⊗`, which the
simplices of the family over `X` form over the pointed finite sets: composed with the components
over the two inert maps, `T` is naturally equivalent to a functor associated to the active map to
the pointed set with one point.

See more: standard textbooks
Convention: the components over the inert maps identify the objects over the pointed set with two points with pairs of objects of `D(X)`. -/
def IsDerivedTensor
    (T : (derivedQCoh q X : SSet.{u + 1}) ⊗ (derivedQCoh q X : SSet.{u + 1}) ⟶
      derivedQCoh q X) : Prop :=
  IsSymmetricMonoidal
      ((schemeFibre (qcohFamily S) X).ι ≫ qcohFamily S ≫ operatorBase.toFinPointed) ∧
    ∃ (F : (fibre (qcohFamily S) (operatorBase.pt X 2) : SSet.{u + 1}) ⟶ derivedQCoh q X)
      (G : Fin 2 → ((fibre (qcohFamily S) (operatorBase.pt X 2) : SSet.{u + 1}) ⟶
        derivedQCoh q X)),
      IsAssociatedFunctor (qcohFamily S) (operatorBase.edge (𝟙 X) (FinPtd.fold 2)) F ∧
        (∀ i, IsAssociatedFunctor (qcohFamily S)
          (operatorBase.edge (𝟙 X) (FinPtd.rho 2 i)) (G i)) ∧
          InfinityCat.AreNaturallyEquivalent F (lift (G 0) (G 1) ≫ T)

/-- A functor `D(X) × D(Y) ⟶ D(Z)` is the *external tensor product*, where `Z` is the product of
`X` and `Y` over the base with projections `p₁` and `p₂`, if it is naturally equivalent to
`(x, y) ↦ Lp₁^* x ⊗ Lp₂^* y`.  Here `X`, `Y` and `Z` are quasi-compact separated schemes, and so is
the base; the notion does not depend on the argument `q`.

See more: standard textbooks -/
def IsExternalTensor (p₁ : Z ⟶ X) (p₂ : Z ⟶ Y)
    (G : (derivedQCoh q X : SSet.{u + 1}) ⊗ (derivedQCoh q Y : SSet.{u + 1}) ⟶
      derivedQCoh q Z) : Prop :=
  IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom ∧
  ∃ (F₁ : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Z)
    (F₂ : (derivedQCoh q Y : SSet.{u + 1}) ⟶ derivedQCoh q Z)
    (T : (derivedQCoh q Z : SSet.{u + 1}) ⊗ (derivedQCoh q Z : SSet.{u + 1}) ⟶ derivedQCoh q Z),
    IsDerivedPullback q p₁ F₁ ∧ IsDerivedPullback q p₂ F₂ ∧ IsDerivedTensor q Z T ∧
      InfinityCat.AreNaturallyEquivalent G ((F₁ ⊗ₘ F₂) ≫ T)

/-- An object `x` of `D(X)` is *represented* by a K-flat complex `K` on `X` if it is connected by
an invertible edge of `D(X)` to the image of `K`. -/
def IsRepresentedBy (x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌)
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) : Prop :=
  ∃ (y : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge x y),
    y.1 = (qcohLocalization S).app (op ⦋0⦌)
      (nerveEquiv.symm (⟨X, 1, fun _ => K⟩ : KFlatTuple (quasicompactSeparated S))) ∧
    InfinityCat.IsInvertibleEdge e

/-- Let `X` be a quasi-compact separated scheme.  An object `x` of `D(X)` is *the sheaf `M` placed
in degree `n`* if it is represented by a complex whose cohomology sheaf in degree `n` is isomorphic
to `M` and whose other cohomology sheaves vanish.

See more: standard textbooks
Convention: degrees are cohomological, so `M` in degree `n` is `M[-n]`. The notion does not depend on the first two arguments. -/
@[nolint unusedArguments]
def IsSheafInDegree (_ : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E)
    (M : X.obj.left.Modules) (n : ℤ) (x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ K : (isKFlatQuasicoherent X.obj.left).FullSubcategory,
    IsRepresentedBy q x K ∧ (∀ m : ℤ, m ≠ n → IsZero (K.obj.homology m)) ∧
      Nonempty (K.obj.homology n ≅ M)

/-- Let `X` be a quasi-compact separated scheme.  An object `x` of `D(X)` *has bounded coherent
cohomology* if it is represented by a complex whose cohomology sheaves are of finite presentation
and all but finitely many of which vanish.

See more: standard textbooks
Convention: coherent means of finite presentation, which is the same on locally Noetherian schemes. The notion does not depend on the first two arguments. -/
@[nolint unusedArguments]
def HasBoundedCoherentCohomology (_ : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E)
    (x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ K : (isKFlatQuasicoherent X.obj.left).FullSubcategory,
    IsRepresentedBy q x K ∧
      (∀ n : ℤ, SheafOfModules.IsFinitePresentation (R := X.obj.left.ringCatSheaf)
        (K.obj.homology n)) ∧
      ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.obj.homology n)

/-- A functor `F` of `D(X)` to itself is *tensoring with the object `c`*. -/
def IsTensorWith (c : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌)
    (F : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q X) : Prop :=
  ∃ T, IsDerivedTensor q X T ∧
    InfinityCat.AreNaturallyEquivalent F (lift (𝟙 _) (SSet.const c) ≫ T)

/-- Let `X` be a quasi-compact separated scheme.  A functor of `D(X)` to itself is the *shift* `[n]`
if it is tensoring with the structure sheaf placed in degree `-n`.

See more: standard textbooks
Convention: the shift of a stable infinity-category is given on `D(X)` as tensoring with the structure sheaf in degree `-n`, which is naturally equivalent to it. -/
def IsShiftFunctor (L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E) (n : ℤ)
    (F : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q X) : Prop :=
  ∃ c, IsSheafInDegree q L (SheafOfModules.unit X.obj.left.ringCatSheaf) (-n) c ∧
    IsTensorWith q c F

/-- Let `Z` be the product of `X` and `Y` over the base, with projections `p₁` and `p₂`, all these
schemes being quasi-compact and separated, and `c` an object of `D(Z)`.  A functor
`Φ : D(X) ⟶ D(Y)` is the *integral functor with kernel* `c` if it is naturally equivalent to
`x ↦ Rp₂_* (Lp₁^* x ⊗ c)`, all functors being derived.

See more: standard textbooks
Convention: the functor is taken on quasi-coherent complexes, without a group action. -/
def IsIntegralFunctor (p₁ : Z ⟶ X) (p₂ : Z ⟶ Y)
    (c : (derivedQCoh q Z : SSet.{u + 1}) _⦋0⦌)
    (Φ : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y) : Prop :=
  IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom ∧
  ∃ F T R, IsDerivedPullback q p₁ F ∧ IsTensorWith q c T ∧
    IsDerivedPushforward q p₂ R ∧ InfinityCat.AreNaturallyEquivalent Φ (F ≫ T ≫ R)

/-- A functor `Φ : D(X) ⟶ D(Y)` is *linear over `D(B)`*, for morphisms `a : X ⟶ B` and `b : Y ⟶ B`
of quasi-compact separated schemes, if it underlies a functor of `D(B)`-tensored
infinity-categories, `D(X)` and `D(Y)` being tensored over `D(B)` through monoidal pullback along
`a` and `b`.  The infinity-categories that underlie the tensored ones are identified with `D(X)`
and `D(Y)` by equivalences `U` and `V`.

See more: standard textbooks
Convention: linearity is over the monoidal infinity-category `D(B)`, taken over the simplex category. -/
def IsBaseLinear {B X Y : (quasicompactSeparated S).FullSubcategory} (a : X ⟶ B) (b : Y ⟶ B)
    (Φ : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y) : Prop :=
  ∃ (Fa : monoidalQCoh (qcohFamily S) B ⟶ monoidalQCoh (qcohFamily S) X)
    (Fb : monoidalQCoh (qcohFamily S) B ⟶ monoidalQCoh (qcohFamily S) Y),
    IsMonoidalPullback (qcohFamily S) a Fa ∧ IsMonoidalPullback (qcohFamily S) b Fb ∧
    ∃ (G : leftModuleOfFunctor (monoidalQCoh.proj (qcohFamily S) X) Fa ⟶
          leftModuleOfFunctor (monoidalQCoh.proj (qcohFamily S) Y) Fb)
      (hG : IsLinearFunctor (monoidalQCoh.proj (qcohFamily S) B)
        (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj (qcohFamily S) X) Fa)
        (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj (qcohFamily S) Y) Fb) G)
      (U : (tensoredUnderlying (monoidalQCoh.proj (qcohFamily S) B)
          (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj (qcohFamily S) X) Fa) :
            SSet.{u + 1}) ⟶ derivedQCoh q X)
      (V : (tensoredUnderlying (monoidalQCoh.proj (qcohFamily S) B)
          (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj (qcohFamily S) Y) Fb) :
            SSet.{u + 1}) ⟶ derivedQCoh q Y),
      InfinityCat.IsEquivalence U ∧ InfinityCat.IsEquivalence V ∧
      U ≫ (fibre (qcohFamily S) (operatorBase.pt X 1)).ι = (Subcomplex.ι _) ≫
        leftModuleOfFunctor.source (monoidalQCoh.proj (qcohFamily S) X) Fa ≫
          monoidalQCoh.incl (qcohFamily S) X ∧
      V ≫ (fibre (qcohFamily S) (operatorBase.pt Y 1)).ι = (Subcomplex.ι _) ≫
        leftModuleOfFunctor.source (monoidalQCoh.proj (qcohFamily S) Y) Fb ≫
          monoidalQCoh.incl (qcohFamily S) Y ∧
      InfinityCat.AreNaturallyEquivalent (hG.underlying ≫ V) (U ≫ Φ)

end AlgebraicGeometry.Scheme

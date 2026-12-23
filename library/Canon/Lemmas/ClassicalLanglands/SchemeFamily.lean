import Canon.ClassicalLanglands.QuasiCoherentDerived.SchemeFibre
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalFunctorModule
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Functors between the values of a family of infinity-categories over schemes

Let `q` be any map to the nerve of the product of the opposite of a category of schemes with the
category of pointed finite sets.  Its value at a scheme `X` is the fibre over `X` and the pointed
set with one point; coCartesian transport gives pullback and tensor product, pushforward is a right
adjoint of pullback.  When `q` is a family of derived categories of quasi-coherent sheaves, these
are the derived categories and derived functors of `Canon.ClassicalLanglands.QuasiCoherentDerived`.

## Main definitions

* `AlgebraicGeometry.Scheme.familyValue`: the value of a family at a scheme.
* `AlgebraicGeometry.Scheme.IsFamilyPullback`, `IsFamilyPushforward`, `IsFamilyTensor`,
  `IsFamilyExternalTensor`, `IsFamilyShift`, `IsFamilyIntegral`: functors between values.
* `AlgebraicGeometry.Scheme.IsPlacedSheaf`, `HasBoundedCoherentModel`: objects of a value that come
  from K-flat complexes.
* `AlgebraicGeometry.Scheme.IsFamilyLinear`: linearity over the value at the base.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat Limits

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  (q : E ⟶ operatorBase P)

/-- The value of a family `q` at the scheme `X`: its fibre over `X` and the pointed set with one
point other than the base point. -/
noncomputable abbrev familyValue (X : P.FullSubcategory) : E.Subcomplex :=
  fibre q (operatorBase.pt X 1)

/-- A functor between values is a *pullback* along `f : Y ⟶ X` if it is associated, by coCartesian
transport in the family, to the edge given by `f`. -/
def IsFamilyPullback {X Y : P.FullSubcategory} (f : Y ⟶ X)
    (F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y) : Prop :=
  IsAssociatedFunctor q (operatorBase.edge f (𝟙 (FinPtd.of 1))) F

/-- A functor between values is a *pushforward* along `f : Y ⟶ X` if it is a right adjoint of a
pullback along `f`. -/
def IsFamilyPushforward {X Y : P.FullSubcategory} (f : Y ⟶ X)
    (R : (familyValue q Y : SSet.{u + 1}) ⟶ familyValue q X) : Prop :=
  ∃ (F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y)
    (hX : Quasicategory (familyValue q X : SSet.{u + 1}))
    (hY : Quasicategory (familyValue q Y : SSet.{u + 1})),
    IsFamilyPullback q f F ∧ Nonempty (InfinityCat.Adjunction
      (C := ⟨_, hX⟩) (D := ⟨_, hY⟩) (ObjectProperty.homMk F) (ObjectProperty.homMk R))

/-- A functor `T` from the square of a value to itself is a *tensor product* if, composed with the
components over the two inert maps, it is naturally equivalent to a functor associated to the
active map to the pointed set with one point, all over the identity of `X`. -/
def IsFamilyTensor (X : P.FullSubcategory)
    (T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶
      familyValue q X) : Prop :=
  ∃ (F : (fibre q (operatorBase.pt X 2) : SSet.{u + 1}) ⟶ familyValue q X)
    (G : Fin 2 → ((fibre q (operatorBase.pt X 2) : SSet.{u + 1}) ⟶ familyValue q X)),
    IsAssociatedFunctor q (operatorBase.edge (𝟙 X) (FinPtd.fold 2)) F ∧
      (∀ i, IsAssociatedFunctor q (operatorBase.edge (𝟙 X) (FinPtd.rho 2 i)) (G i)) ∧
        InfinityCat.AreNaturallyEquivalent F (lift (G 0) (G 1) ≫ T)

/-- A functor of two variables is an *external tensor product* for morphisms `p₁ : Z ⟶ X` and
`p₂ : Z ⟶ Y` if it is naturally equivalent to the tensor product of the pullbacks along `p₁` and
`p₂`. -/
def IsFamilyExternalTensor {X Y Z : P.FullSubcategory} (p₁ : Z ⟶ X) (p₂ : Z ⟶ Y)
    (G : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q Y : SSet.{u + 1}) ⟶
      familyValue q Z) : Prop :=
  ∃ (F₁ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Z)
    (F₂ : (familyValue q Y : SSet.{u + 1}) ⟶ familyValue q Z)
    (T : (familyValue q Z : SSet.{u + 1}) ⊗ (familyValue q Z : SSet.{u + 1}) ⟶ familyValue q Z),
    IsFamilyPullback q p₁ F₁ ∧ IsFamilyPullback q p₂ F₂ ∧ IsFamilyTensor q Z T ∧
      InfinityCat.AreNaturallyEquivalent G ((F₁ ⊗ₘ F₂) ≫ T)

variable (L : nerve (KFlatTuple P) ⟶ E)

/-- An object `x` of the value at `X` is *modelled on* a K-flat complex `K` on `X` if it is
connected by an invertible edge to the image of `K`. -/
def IsModelledOn {X : P.FullSubcategory} (x : (familyValue q X : SSet.{u + 1}) _⦋0⦌)
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) : Prop :=
  ∃ (y : (familyValue q X : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge x y),
    (y : E _⦋0⦌) = L.app (op ⦋0⦌) (nerveEquiv.symm (⟨X, 1, fun _ => K⟩ : KFlatTuple P)) ∧
      InfinityCat.IsInvertibleEdge e

/-- An object `x` of the value at `X` is *the sheaf `M` placed in degree `n`* if it is modelled
on a complex whose cohomology sheaf in degree `n` is isomorphic to `M` and whose other cohomology
sheaves vanish. -/
def IsPlacedSheaf {X : P.FullSubcategory} (M : X.obj.left.Modules) (n : ℤ)
    (x : (familyValue q X : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ K : (isKFlatQuasicoherent X.obj.left).FullSubcategory,
    IsModelledOn q L x K ∧ (∀ m : ℤ, m ≠ n → IsZero (K.obj.homology m)) ∧
      Nonempty (K.obj.homology n ≅ M)

/-- An object `x` of the value at `X` *has a bounded coherent model* if it is modelled on a
complex whose cohomology sheaves are of finite presentation and all but finitely many of which
vanish. -/
def HasBoundedCoherentModel {X : P.FullSubcategory}
    (x : (familyValue q X : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ K : (isKFlatQuasicoherent X.obj.left).FullSubcategory,
    IsModelledOn q L x K ∧
      (∀ n : ℤ, SheafOfModules.IsFinitePresentation (R := X.obj.left.ringCatSheaf)
        (K.obj.homology n)) ∧
      ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.obj.homology n)

/-- A functor `F` of the value at `X` to itself is *tensoring with the object `c`*. -/
def IsTensoringWith {X : P.FullSubcategory} (c : (familyValue q X : SSet.{u + 1}) _⦋0⦌)
    (F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X) : Prop :=
  ∃ T, IsFamilyTensor q X T ∧ InfinityCat.AreNaturallyEquivalent F (lift (𝟙 _) (SSet.const c) ≫ T)

/-- A functor of the value at `X` to itself is the *shift* `[n]` if it is tensoring with the
structure sheaf placed in degree `-n`. -/
def IsFamilyShift {X : P.FullSubcategory} (n : ℤ)
    (F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X) : Prop :=
  ∃ c, IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) (-n) c ∧
    IsTensoringWith q c F

/-- Let `p₁ : Z ⟶ X` and `p₂ : Z ⟶ Y` be morphisms and `c` an object of the value at `Z`.  A functor
`Φ` from the value at `X` to that at `Y` is the *integral functor with kernel* `c` if it is
naturally equivalent to pullback along `p₁`, tensoring with `c` and pushforward along `p₂`. -/
def IsFamilyIntegral {X Y Z : P.FullSubcategory} (p₁ : Z ⟶ X) (p₂ : Z ⟶ Y)
    (c : (familyValue q Z : SSet.{u + 1}) _⦋0⦌)
    (Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y) : Prop :=
  ∃ F T R, IsFamilyPullback q p₁ F ∧ IsTensoringWith q c T ∧ IsFamilyPushforward q p₂ R ∧
    InfinityCat.AreNaturallyEquivalent Φ (F ≫ T ≫ R)

/-- A functor `Φ` from the value at `X` to that at `Y` is *linear over the value at `B`*, for
morphisms `a : X ⟶ B` and `b : Y ⟶ B`, if it underlies a functor of tensored infinity-categories,
the values being tensored over that at `B` through monoidal pullback along `a` and `b`. -/
def IsFamilyLinear {B X Y : P.FullSubcategory} (a : X ⟶ B) (b : Y ⟶ B)
    (Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y) : Prop :=
  ∃ (Fa : monoidalQCoh q B ⟶ monoidalQCoh q X) (Fb : monoidalQCoh q B ⟶ monoidalQCoh q Y),
    IsMonoidalPullback q a Fa ∧ IsMonoidalPullback q b Fb ∧
    ∃ (G : leftModuleOfFunctor (monoidalQCoh.proj q X) Fa ⟶
          leftModuleOfFunctor (monoidalQCoh.proj q Y) Fb)
      (hG : IsLinearFunctor (monoidalQCoh.proj q B)
        (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj q X) Fa)
        (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj q Y) Fb) G)
      (U : (tensoredUnderlying (monoidalQCoh.proj q B)
          (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj q X) Fa) : SSet.{u + 1}) ⟶
        familyValue q X)
      (V : (tensoredUnderlying (monoidalQCoh.proj q B)
          (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj q Y) Fb) : SSet.{u + 1}) ⟶
        familyValue q Y),
      U ≫ (familyValue q X).ι = (Subcomplex.ι _) ≫
        leftModuleOfFunctor.source (monoidalQCoh.proj q X) Fa ≫ monoidalQCoh.incl q X ∧
      V ≫ (familyValue q Y).ι = (Subcomplex.ι _) ≫
        leftModuleOfFunctor.source (monoidalQCoh.proj q Y) Fb ≫ monoidalQCoh.incl q Y ∧
      InfinityCat.AreNaturallyEquivalent (hG.underlying ≫ V) (U ≫ Φ)

end AlgebraicGeometry.Scheme

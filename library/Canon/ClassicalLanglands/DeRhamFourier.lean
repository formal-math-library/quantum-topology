import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.ClassicalLanglands.RelativeDeRham
import Canon.ClassicalLanglands.TensorConnection
import Canon.InfinityCat.Localization
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The Fourier transform for D-modules

For a module `P` with connection along `p : Z ⟶ X`, linear over `q : Z ⟶ S`, a complex of left
`D_X`-modules goes to the relative de Rham complex of `p^* M ⊗ P`, and its derived pushforward
along `q` is the transform with kernel `P`. For the universal line bundle with connection on an
abelian variety this is the Fourier transform of Laumon and Rothstein.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  Limits

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

instance : (forgetAction X).Additive where
  map_add := rfl

instance {Z S : Scheme.{u}} (q : Z ⟶ S) : (relativePushforward q).Additive where
  map_add := rfl

instance {Z S : Scheme.{u}} (q : Z ⟶ S) :
    (SheafOfModules.restrictScalars.{u} (pulledBackInclusion q)).Additive where
  map_add := rfl

instance : (isQuasicoherentDModule X).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, by
    have h : IsZero (SheafOfModules.free (R := X.left.ringCatSheaf) PEmpty.{u + 1}) :=
      (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i => i.elim)
    exact (SheafOfModules.isQuasicoherent X.left.ringCatSheaf).prop_of_iso
      (h.iso (Functor.map_isZero (forgetAction X) (isZero_zero _))) inferInstance⟩

/-- `L` exhibits `D` as the derived infinity-category of left `D_X`-modules which are
quasi-coherent over `O_X`: the localisation of their complexes at the quasi-isomorphisms.

Here `X` is any scheme over any commutative ring `k`; in the standard setting it is smooth over a
field of characteristic zero.

See more: standard textbooks
Convention: complexes whose terms are quasi-coherent, with quasi-isomorphisms tested in all sheaves of `D_X`-modules. -/
def IsDerivedCategoryOfDModules (X : Over (Spec (CommRingCat.of k))) {D : SSet.{u + 1}}
    (L : nerve (CochainComplex (DModule X) ℤ) ⟶ D) : Prop :=
  InfinityCat.IsLocalization L
    {e | QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (e : ComposableArrows (CochainComplex (DModule X) ℤ) 1).hom)}

/-- `L'` exhibits `D'` as the derived infinity-category of all sheaves of modules on `Y`: the
localisation of their complexes at the quasi-isomorphisms. -/
def IsDerivedCategoryOfModules (Y : Scheme.{u}) {D' : SSet.{u + 1}}
    (L' : nerve (CochainComplex Y.Modules ℤ) ⟶ D') : Prop :=
  InfinityCat.IsLocalization L'
    {e | QuasiIso (e : ComposableArrows (CochainComplex Y.Modules ℤ) 1).hom}

namespace ConnectionAlong

variable {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules} (C : ConnectionAlong p q P)

/-- The functor `M ↦ DR(p^* M ⊗ P)` on left `D_X`-modules. -/
def deRhamFunctor (n : ℕ) : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ where
  obj M := (C.tensor M).relativeDeRhamComplex n
  map φ := (C.tensor _).relativeDeRhamMap (C.tensor _) n (tensorSheafMap p P φ)
    (C.tensorSheafMap_act φ)
  map_id M := by
    refine (congrArg (fun f => HomologicalComplex.extendMap f _) ?_).trans
      (HomologicalComplex.extendMap_id _ _)
    ext1 i
    refine (congrArg (relativeForms p i ⋙
      SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map ?_).trans
      ((relativeForms p i ⋙ SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map_id _)
    exact (congrArg (fun f : (forgetAction X).obj M ⟶ (forgetAction X).obj M =>
      (moduleBimodule p P).sheafTensor.map f.val) ((forgetAction X).map_id M)).trans
        ((moduleBimodule p P).sheafTensor.map_id _)
  map_comp φ ψ := by
    refine (congrArg (fun f => HomologicalComplex.extendMap f _) ?_).trans
      (HomologicalComplex.extendMap_comp _ _ _)
    ext1 i
    refine (congrArg (relativeForms p i ⋙
      SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map ?_).trans
      ((relativeForms p i ⋙ SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map_comp
        (tensorSheafMap p P φ) (tensorSheafMap p P ψ))
    exact (congrArg (fun f : (forgetAction X).obj _ ⟶ (forgetAction X).obj _ =>
      (moduleBimodule p P).sheafTensor.map f.val) ((forgetAction X).map_comp φ ψ)).trans
        ((moduleBimodule p P).sheafTensor.map_comp _ _)

instance (n : ℕ) : (C.deRhamFunctor n).PreservesZeroMorphisms where
  map_zero M N := by
    refine (congrArg (fun f => HomologicalComplex.extendMap f _) ?_).trans
      (HomologicalComplex.extendMap_zero _ _ _)
    ext1 i
    refine (congrArg (relativeForms p i ⋙
      SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map ?_).trans
      ((congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
        ((relativeForms p i).map_zero _ _)).trans
          ((SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map_zero _ _))
    exact (congrArg (fun f : (forgetAction X).obj M ⟶ (forgetAction X).obj N =>
      (moduleBimodule p P).sheafTensor.map f.val) ((forgetAction X).map_zero M N)).trans
        ((moduleBimodule p P).sheafTensor.map_zero _ _)

/-- The functor `M ↦ DR(p^* M ⊗ P)` on complexes of quasi-coherent left `D_X`-modules: the total
complex of the relative de Rham complexes of the `p^* Mⁱ ⊗ P`, where a vector field acts by
`v (t ⊗ m) = v t ⊗ m + t ⊗ v m`. -/
def totalDeRham (n : ℕ) : CochainComplex (DModule X) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ :=
  ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up ℤ)

/-- The functorial K-injective resolutions `DR(p^* M ⊗ P) ⟶ I M` that respect the
quasi-isomorphisms of complexes `M` of left `D_X`-modules. -/
def DeRhamResolution (n : ℕ) : Type (u + 1) :=
  {I : CochainComplex (DModule X) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ //
    (∃ η : C.totalDeRham n ⟶ I, ∀ M, QuasiIso (η.app M) ∧ (I.obj M).IsKInjective) ∧
      ∀ ⦃M N : CochainComplex (DModule X) ℤ⦄ (f : M ⟶ N),
        QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f) →
          QuasiIso (I.map f)}

/-- The transform `M ↦ R q_* DR(p^* M ⊗ P)` with kernel `P`, on complexes `M` of quasi-coherent left
`D_X`-modules: the direct image on `S` of a functorial K-injective resolution of the de Rham
complexes.

It is wider than the transform of the source: `k` is any commutative ring, `X` any scheme over it,
`P` any module with a connection along `X`, and `n` any number; another `n` only shifts the result.
That `X` is smooth of relative dimension `n`, that `p` is flat and that `P` is a line bundle is
asked by `IsDerivedTransform` alone.

See more: Laumon, Transformation de Fourier généralisée, 3.1
Convention: `n` is the relative dimension and the top forms are in degree `0`; `M ↦ DR(p^* M ⊗ P)` respects quasi-isomorphisms, as for a line bundle `P` on a product, so that only `q_*` is derived. Two resolutions give homotopy equivalent complexes. -/
def deRhamTransform (n : ℕ) (I : C.DeRhamResolution n) :
    CochainComplex (DModule X) ℤ ⥤ CochainComplex S.left.Modules ℤ :=
  I.1 ⋙ (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)

/-- `G` is the transform `M ↦ R q_* DR(p^* M ⊗ P)` whose kernel is a line bundle `P` with connection
along `X`, where `X` is smooth of relative dimension `n` and `p` is flat. It goes from the derived
infinity-category of left `D_X`-modules which are quasi-coherent over `O_X` to that of all
`O_S`-modules: `L` and `L'` are the localisations of complexes at the quasi-isomorphisms, and on
complexes `G` is naturally equivalent to `q_*` of a functorial K-injective resolution of the de Rham
complexes. On an abelian variety every line bundle with connection is the kernel of a transform,
unique up to natural equivalence
(`ClassicalLanglands.ConnectionAlong.exists_isDerivedTransform_iff`).

Convention: `p^*` and the tensor product are not derived; they are exact as `p` is flat and `P` is a line bundle, and no other kernel is allowed. The derived pushforward is computed by K-injective resolutions; two functorial resolutions give naturally equivalent results.

It is wider than the transform of the source, where `X` is an abelian scheme in characteristic zero,
`S` the universal extension of its dual and `P` the universal line bundle with connection: here `k`
is any commutative ring, `X` any smooth scheme over it, `S` any scheme over it for which the
projection `p` of the product of `X` and `S` is flat, and `P` any line bundle with connection along
`X`.

See more: Laumon, Transformation de Fourier généralisée, 3.1 -/
def IsDerivedTransform (n : ℕ) {D D' : SSet.{u + 1}}
    (L : nerve (CochainComplex (DModule X) ℤ) ⟶ D)
    (L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D') (G : D ⟶ D') : Prop :=
  SmoothOfRelativeDimension n X.hom ∧ Flat p.left ∧ P.IsInvertible ∧
    IsDerivedCategoryOfDModules X L ∧ IsDerivedCategoryOfModules S.left L' ∧
    ∃ I : C.DeRhamResolution n,
      InfinityCat.AreNaturallyEquivalent (L ≫ G) (nerveMap (C.deRhamTransform n I) ≫ L')

end ConnectionAlong

/-- `Lq` and `L'` exhibit `Dq` and `D'` as the derived infinity-categories of quasi-coherent
sheaves and of all sheaves of modules on a quasi-compact separated scheme `Y`, and `incl` is
induced by the inclusion.

See more: standard textbooks
Convention: complexes whose terms are quasi-coherent, with quasi-isomorphisms tested in all sheaves of modules; `Y` is quasi-compact and separated, where this is the same as complexes with quasi-coherent cohomology. -/
def IsDerivedCategoryOfQuasicoherent (Y : Scheme.{u}) {Dq D' : SSet.{u + 1}}
    (Lq : nerve (CochainComplex
      (ObjectProperty.FullSubcategory fun F : Y.Modules => F.IsQuasicoherent) ℤ) ⟶ Dq)
    (L' : nerve (CochainComplex Y.Modules ℤ) ⟶ D')
    (incl : Dq ⟶ D') : Prop :=
  CompactSpace Y ∧ Y.IsSeparated ∧
    InfinityCat.IsLocalization Lq
      {e | QuasiIso (((ObjectProperty.ι _).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (e : ComposableArrows (CochainComplex
          (ObjectProperty.FullSubcategory fun F : Y.Modules => F.IsQuasicoherent) ℤ) 1).hom)} ∧
    IsDerivedCategoryOfModules Y L' ∧
    InfinityCat.AreNaturallyEquivalent (Lq ≫ incl)
      (nerveMap ((ObjectProperty.ι fun F : Y.Modules => F.IsQuasicoherent).mapHomologicalComplex
        (ComplexShape.up ℤ)) ≫ L')

/-- `N` is the left `D_X`-module induced from the `O_X`-module `M`, that is `D_X ⊗_O M`: a map
`M ⟶ N` through which every map of `M` to a left `D_X`-module factors by one `D_X`-linear map. These
are the D-modules isomorphic to the tensor product of sheaves `D_X ⊗_O M`
(`ClassicalLanglands.isInducedDModule_iff_nonempty_iso`).

Here `X` is any scheme over any commutative ring `k`; in the standard setting it is smooth over a
field of characteristic zero.

See more: standard textbooks -/
def IsInducedDModule (M : X.left.Modules) (N : DModule X) : Prop :=
  ∃ u : M ⟶ (forgetAction X).obj N.obj, ∀ N' : SheafOfModules.{u} (differentialOperatorSheaf X),
    Function.Bijective fun f : N.obj ⟶ N' => u ≫ (forgetAction X).map f

/-- An object `x` of the derived infinity-category `D'` of all `O_S`-modules is `π^* R f_* F` for a
sheaf `F` on `Z`, a map `f : Z ⟶ Y` and a flat map `π : S ⟶ Y`: it is connected by an invertible
edge to the inverse image of the direct image of a K-injective resolution of `F` in degree `0`.

See more: standard textbooks
Convention: the inverse image is not derived; this is `L π^*` as `π` is flat, and no other `π` is allowed. -/
def IsPullbackOfDerivedPushforward {Z Y S : Scheme.{u}} (f : Z ⟶ Y) (π : S ⟶ Y) (F : Z.Modules)
    {D' : SSet.{u + 1}} (L' : nerve (CochainComplex S.Modules ℤ) ⟶ D')
    (x : D'.obj (Opposite.op (SimplexCategory.mk 0))) : Prop :=
  Flat π ∧ IsDerivedCategoryOfModules S L' ∧ ∃ (I : CochainComplex Z.Modules ℤ)
    (j : (HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj F ⟶ I),
    QuasiIso j ∧ I.IsKInjective ∧
      ∃ e : SSet.Edge x (L'.app _ (nerveEquiv.symm
          (((Scheme.Modules.pullback π).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))),
        InfinityCat.IsInvertibleEdge e

end ClassicalLanglands

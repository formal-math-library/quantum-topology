import Canon.Lemmas.DerivedGeometry.ModuleDescentCoalgebra
import Canon.Lemmas.DerivedGeometry.ModuleDescentPseudofunctor
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Faithfully flat descent of modules

Along a faithfully flat map of affine schemes, every descent datum of modules is the pullback of a
module, and so are the maps of descent data.

## Main definitions and results, in `DerivedGeometry.ModuleDescent`

* `toCoalgebra k A`: descent data along `Spec A → Spec k`, as coalgebras.
* `isEquivalence_groundFunctor`: faithfully flat descent.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace DerivedGeometry.ModuleDescent

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

variable {k} in
/-- One affine scheme, as a family. -/
abbrev single (_ : PUnit.{u + 2}) : CommAlgCat.{u} k := CommAlgCat.of k A

section Coalgebra

variable {k A}

/-- The module of a descent datum along one affine scheme. -/
def singleObj (E : (affineModules k).DescentData (groundMap (single (k := k) A))) :
    ModuleCat.{u} A :=
  E.obj PUnit.unit

/-- The isomorphisms of a descent datum along one affine scheme. -/
def pairMaps (E : (affineModules k).DescentData (groundMap (single (k := k) A))) :
    PairMaps (k := k) (singleObj E) where
  map R f f' := E.hom (CommAlgCat.ofHom (Algebra.ofId k R)).op f.op f'.op (ground_hom_ext _ _)
    (ground_hom_ext _ _)
  natural _ _ g f f' x := ConcreteCategory.congr_hom (iso_comp_extendScalarsMap E _ _ f f' _ _ g
    (ground_hom_ext _ _) (ground_hom_ext _ _) rfl rfl (ground_hom_ext _ _) (ground_hom_ext _ _)
      rfl rfl) x
  self _ _ := E.hom_self _ _ (ground_hom_ext _ _)
  comp _ _ _ _ := E.hom_comp _ _ _ _ _ _ _

variable (k A) in
/-- Descent data along one affine scheme, as coalgebras. -/
def toCoalgebra : (affineModules k).DescentData (groundMap (single (k := k) A)) ⥤
    (scalarsComonad k A).Coalgebra where
  obj E := (pairMaps E).coalgebra
  map {E E'} t :=
    { f := t.hom PUnit.unit
      h := ((pairMaps E).coaction_comp_iff (pairMaps E') (t.hom PUnit.unit)).2 fun _ f f' =>
        t.comm _ f.op f'.op (ground_hom_ext _ _) (ground_hom_ext _ _) }

instance : (toCoalgebra k A).Faithful where
  map_injective h := Pseudofunctor.DescentData.hom_ext fun _ =>
    congrArg Comonad.Coalgebra.Hom.f h

instance : (toCoalgebra k A).Full where
  map_surjective {E E'} t := ⟨
    { hom := fun _ => t.f
      comm := fun Z q _ _ f f' _ _ => by
        obtain rfl := ground_hom_ext q (CommAlgCat.ofHom (Algebra.ofId k Z.unop)).op
        exact ((pairMaps E).coaction_comp_iff (pairMaps E') t.f).1 t.h f.unop f'.unop }, rfl⟩

/-- The isomorphisms of the pullbacks of a module over the ground ring. -/
theorem homOf_groundDatum {ι : Type (u + 1)} {X : ι → CommAlgCat.{u} k} (N : ModuleCat.{u} k)
    {i j : ι} {R : CommAlgCat.{u} k} (f : X i ⟶ R) (f' : X j ⟶ R)
    (h : algebraMap k R = f.hom.toRingHom.comp (algebraMap k (X i)))
    (h' : algebraMap k R = f'.hom.toRingHom.comp (algebraMap k (X j))) :
    homOf (groundDatum (𝟙 _) (𝟙 _) (nervePoint X) N) f f' =
      (baseChangeIso h N).hom ≫ (baseChangeIso h' N).inv := by
  obtain ⟨x, rfl⟩ := exists_pointHom (a := X) f
  obtain ⟨y, rfl⟩ := exists_pointHom (a := X) f'
  exact homOf_pointHom _ x y

end Coalgebra

/-- The pullbacks of modules over `k` to `A`, as coalgebras. -/
def groundCoalgebra : ModuleCat.{u} k ⥤ (scalarsComonad k A).Coalgebra :=
  groundFunctor (𝟙 _) (𝟙 _) (nervePoint (single (k := k) A)) ⋙ toDescentData ⋙ toCoalgebra k A

/-- The isomorphisms of the pullback of a module over `k` to `A`. -/
def groundPairMaps (N : ModuleCat.{u} k) :
    PairMaps (k := k) ((ModuleCat.extendScalars.{u, u, u} (algebraMap k A)).obj N) :=
  pairMaps (toDescentData.obj (groundDatum (𝟙 _) (𝟙 _) (nervePoint (single (k := k) A)) N))

theorem groundPairMaps_map (N : ModuleCat.{u} k) {R : CommAlgCat.{u} k}
    (f f' : CommAlgCat.of k A ⟶ R) (h : algebraMap k R = f.hom.toRingHom.comp (algebraMap k A))
    (h' : algebraMap k R = f'.hom.toRingHom.comp (algebraMap k A)) :
    (groundPairMaps k A N).map f f' = (baseChangeIso h N).hom ≫ (baseChangeIso h' N).inv :=
  homOf_groundDatum (X := single (k := k) A) (i := PUnit.unit) (j := PUnit.unit) N f f' h h'

theorem groundPairMaps_coaction (N : ModuleCat.{u} k) : (groundPairMaps k A N).coaction =
    (ModuleCat.extendScalars (algebraMap k A)).map
      ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap k A)).unit.app N) :=
  PairMaps.coaction_eq (groundPairMaps k A N)
    ((Algebra.TensorProduct.includeLeft : A →ₐ[k] TensorProduct k A A).comp_algebraMap).symm
    ((Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k A A).comp_algebraMap).symm
    (groundPairMaps_map k A N _ _ _ _)

/-- The coalgebra of a pullback is that of the comparison functor. -/
def groundCoalgebraObjIso (N : ModuleCat.{u} k) : (groundPairMaps k A N).coalgebra ≅
    (Comonad.comparison (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap k A))).obj N :=
  Comonad.Coalgebra.isoMk (Iso.refl _) <|
    (congrArg ((groundPairMaps k A N).coaction ≫ ·) ((scalarsComonad k A).map_id _)).trans
      ((Category.comp_id _).trans ((groundPairMaps_coaction k A N).trans (Category.id_comp _).symm))

/-- The pullbacks as coalgebras are the comparison functor of the extension of scalars. -/
def groundCoalgebraIso : groundCoalgebra k A ≅
    Comonad.comparison (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap k A)) :=
  NatIso.ofComponents (groundCoalgebraObjIso k A) fun _ => Comonad.Coalgebra.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem isEquivalence_comparison [Module.FaithfullyFlat k A] : (Comonad.comparison
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap k A))).IsEquivalence := by
  have hf : (algebraMap k A).FaithfullyFlat :=
    (RingHom.faithfullyFlat_algebraMap_iff).2 inferInstance
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf.flat
  have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
  have : Comonad.HasEqualizerOfIsCosplitPair (ModuleCat.extendScalars.{u, u, u} (algebraMap k A)) :=
    ⟨fun _ _ => inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair
      (ModuleCat.extendScalars.{u, u, u} (algebraMap k A)) :=
    ⟨fun _ _ => inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap k A))).eqv

/-- **Faithfully flat descent** of modules. -/
theorem isEquivalence_groundFunctor [Module.FaithfullyFlat k A] :
    (groundFunctor (𝟙 _) (𝟙 _) (nervePoint (single (k := k) A))).IsEquivalence := by
  have := isEquivalence_comparison k A
  have h : (groundCoalgebra k A).IsEquivalence :=
    Functor.isEquivalence_of_iso (groundCoalgebraIso k A).symm
  have : (toCoalgebra k A).EssSurj := ⟨fun C => by
    obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := groundCoalgebra k A) C
    exact ⟨_, ⟨e⟩⟩⟩
  have : (toCoalgebra k A).IsEquivalence := {}
  have : (toDescentData ⋙ toCoalgebra k A).IsEquivalence := Functor.isEquivalence_trans _ _
  have : (groundFunctor (𝟙 _) (𝟙 _) (nervePoint (single (k := k) A)) ⋙
    toDescentData ⋙ toCoalgebra k A).IsEquivalence := h
  exact Functor.isEquivalence_of_comp_right _ (toDescentData ⋙ toCoalgebra k A)

end DerivedGeometry.ModuleDescent

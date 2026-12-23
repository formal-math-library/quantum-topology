/-
The functor of filtered complexes that an exact functor induces.
-/
import Canon.AlgebraicGeometry.Perverse.Adic.FilteredImage
import Canon.Lemmas.ComplementaryLemmas.FilteredImage.SplitDerived
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# The functor of filtered complexes that an exact functor induces

A functor `T` of abelian categories induces the functor `filteredImage T` of finitely filtered
complexes: `T(K)` is filtered by the images of the `T(F^i K)`. When `T` is exact these images are
the `T(F^i K)` themselves, so `filteredImage T` commutes with graded pieces, preserves filtered
quasi-isomorphisms, and descends to the filtered derived categories as its own left derived functor.

## Main definitions

* `levelIso`: the filtered complex `T(K)` consists of the `T(F^i K)`.
* `grIso`: its graded pieces are the `T` of the graded pieces of `K`.
* `derived`: the functor of filtered derived categories; `derivedGrIso`: it commutes with graded
  pieces.

## Main results

* `quasiIso_map`: `filteredImage T` preserves filtered quasi-isomorphisms.
* `isLeftDerivedFunctor_derived`: `derived T` is the left derived functor of `filteredImage T`.
* `isEmpty_derived_comp_derivedSplit_iso`: for `T ≠ 0` it is not the only functor with its effect on
  graded pieces.
-/

noncomputable section

namespace ComplementaryLemmas.FilteredImage

open CategoryTheory Limits Opposite CochainComplex FilteredSplit

universe w' w v' v u' u

section Coker

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (T : A ⥤ B) [T.PreservesZeroMorphisms]

/-- A functor that preserves cokernels commutes with the cokernel functor on arrows. -/
def mapArrowCokerIso [PreservesColimitsOfShape WalkingParallelPair T] :
    coker A ⋙ T ≅ T.mapArrow ⋙ coker B :=
  NatIso.ofComponents (fun f ↦ PreservesCokernel.iso T f.hom) fun u ↦
    (preserves_cokernel_iso_comp_cokernel_map T _ _ u.left u.right (Arrow.w u).symm).symm

end Coker

section Image

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- The maps from a diagram to the images of its maps to the value at `-∞`. -/
def toImages : 𝟭 ((WithBot (WithTop ℤ))ᵒᵖ ⥤ D) ⟶ imagesInBot where
  app Y :=
    { app i := factorThruImage (Y.map (homOfLE (bot_le : ⊥ ≤ i.unop)).op)
      naturality _ _ f := (image.factor_map ((arrowsToBot.obj Y).map f)).symm }
  naturality _ _ g := by
    ext i
    exact (image.factor_map ((arrowsToBot.map g).app i)).symm

/-- For a filtration these maps are isomorphisms. -/
theorem isIso_toImages_app (Y : (WithBot (WithTop ℤ))ᵒᵖ ⥤ D)
    (h : ∀ i : WithBot (WithTop ℤ), Mono (Y.map (homOfLE (bot_le : ⊥ ≤ i)).op)) :
    IsIso (toImages.app Y) := by
  have (i : (WithBot (WithTop ℤ))ᵒᵖ) : IsIso ((toImages.app Y).app i) := by
    have := h i.unop
    have : Mono (factorThruImage (Y.map (homOfLE (bot_le : ⊥ ≤ i.unop)).op)) :=
      mono_of_mono_fac (image.fac _)
    exact isIso_of_mono_of_epi (factorThruImage (Y.map (homOfLE (bot_le : ⊥ ≤ i.unop)).op))
  exact NatIso.isIso_of_isIso_app _

end Image

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- An exact functor `T` applied to every step of a filtration. -/
abbrev levelwise : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex A ℤ) ⥤
    (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex B ℤ :=
  (Functor.whiskeringRight _ _ _).obj (T.mapHomologicalComplex (ComplexShape.up ℤ))

/-- An exact functor takes a filtration to a filtration, whose steps are their own images. -/
theorem isIso_toImages_levelwise (K : Filtered A) :
    IsIso (toImages.app ((levelwise T).obj K.obj)) :=
  isIso_toImages_app _ fun i ↦ by
    have := K.property.1 (bot_le : ⊥ ≤ i)
    exact inferInstanceAs (Mono ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (K.obj.map (homOfLE (bot_le : ⊥ ≤ i)).op)))

/-- **The filtered complex `T(K)` consists of the `T(F^i K)`**, for an exact functor `T`. -/
def levelIso : (IsFiniteFiltration A).ι ⋙ levelwise T ≅
    filteredImage T ⋙ (IsFiniteFiltration B).ι :=
  NatIso.ofComponents (fun K ↦ @asIso _ _ _ _ _ (isIso_toImages_levelwise T K))
    fun f ↦ toImages.naturality ((levelwise T).map f.hom)

/-- The arrow `F^{p+1} ⟶ F^p`, whose cokernel is the graded piece. -/
def grArrow (p : ℤ) :
    ((WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex A ℤ) ⥤ Arrow (CochainComplex A ℤ) where
  obj X := Arrow.mk (X.map (homOfLE (WithBot.coe_le_coe.2
    (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1)))).op)
  map f := Arrow.homMk (f.app _) (f.app _)

/-- An exact functor, applied to every step of a filtration, commutes with graded pieces. -/
def grLevelwiseIso (p : ℤ) :
    gr p ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ) ≅ levelwise T ⋙ gr p :=
  Functor.isoWhiskerLeft (grArrow p)
    (mapArrowCokerIso (T.mapHomologicalComplex (ComplexShape.up ℤ)))

/-- **The graded pieces of `T(K)` are the `T` of the graded pieces of `K`**, for an exact
functor `T`. -/
def grIso (p : ℤ) :
    (IsFiniteFiltration A).ι ⋙ gr p ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      filteredImage T ⋙ (IsFiniteFiltration B).ι ⋙ gr p :=
  Functor.isoWhiskerLeft (IsFiniteFiltration A).ι (grLevelwiseIso T p) ≪≫
    Functor.isoWhiskerRight (levelIso T) (gr p)

/-- **An exact functor preserves filtered quasi-isomorphisms.** -/
theorem quasiIso_map {K L : Filtered A} (f : K ⟶ L) (hf : Filtered.quasiIso A f) :
    Filtered.quasiIso B ((filteredImage T).map f) := fun p ↦ by
  have := hf p
  have h : QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map ((gr p).map f.hom)) :=
    inferInstance
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso (grIso T p) (Arrow.mk f))).1 h

/-- The functor of filtered derived categories that an exact functor induces. -/
def derived : FilteredDerivedCategory A ⥤ FilteredDerivedCategory B :=
  Localization.lift (filteredImage T ⋙ (Filtered.quasiIso B).Q)
    (fun _ _ f hf ↦ Localization.inverts (Filtered.quasiIso B).Q (Filtered.quasiIso B) _
      (quasiIso_map T f hf)) (Filtered.quasiIso A).Q

/-- It is computed by applying the functor to filtered complexes. -/
def derivedFac : (Filtered.quasiIso A).Q ⋙ derived T ≅
    filteredImage T ⋙ (Filtered.quasiIso B).Q :=
  Localization.fac _ _ _

/-- **The functor that an exact functor induces is its left derived functor.** -/
instance isLeftDerivedFunctor_derived :
    (derived T).IsLeftDerivedFunctor (derivedFac T).hom (Filtered.quasiIso A) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ _

section HasDerivedCategory

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

/-- **The functor that an exact functor induces commutes with graded pieces.** -/
def derivedGrIso (p : ℤ) : derived T ⋙ FilteredDerivedCategory.gr p ≅
    FilteredDerivedCategory.gr p ⋙ T.mapDerivedCategory :=
  Localization.liftNatIso (Filtered.quasiIso A).Q (Filtered.quasiIso A)
    ((Filtered.quasiIso A).Q ⋙ derived T ⋙ FilteredDerivedCategory.gr p)
    ((Filtered.quasiIso A).Q ⋙ FilteredDerivedCategory.gr p ⋙ T.mapDerivedCategory) _ _
    (Functor.isoWhiskerRight (derivedFac T) (FilteredDerivedCategory.gr p) ≪≫
      Functor.isoWhiskerLeft (filteredImage T) (grFac B p) ≪≫
      Functor.isoWhiskerRight (grIso T p).symm DerivedCategory.Q ≪≫
      Functor.isoWhiskerLeft ((IsFiniteFiltration A).ι ⋙ gr p) T.mapDerivedCategoryFactors.symm ≪≫
      Functor.isoWhiskerRight (grFac A p).symm T.mapDerivedCategory)

end HasDerivedCategory

/-- An exact functor preserves acyclic complexes. -/
theorem acyclic_map {K : CochainComplex A ℤ} (h : K.Acyclic) :
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic :=
  fun n ↦ (h n).map T

/-- **Splitting in two changes the functor induced by an exact functor** that does not vanish,
though it does not change the graded pieces. -/
theorem isEmpty_derived_comp_derivedSplit_iso {M : A} (h : ¬ IsZero (T.obj M)) :
    IsEmpty (derived T ⋙ derivedSplit B ≅ derived T) := by
  let _ := HasDerivedCategory.standard B
  let X := coneFiltered ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M)
  let e (i : (WithBot (WithTop ℤ))ᵒᵖ) : (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (X.obj.obj i) ≅ ((filteredImage T).obj X).obj.obj i := ((levelIso T).app X).app i
  have h₁ := isEmpty_derivedSplit_iso (X := (filteredImage T).obj X)
    (fun n ↦ (acyclic_map T (acyclic_coneFiltered _) n).of_iso (e _))
    (not_acyclic_single h _ ((e _).symm ≪≫
      (T.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso (coneFilteredOne _) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex T (ComplexShape.up ℤ) 0).app M))
  exact ⟨fun φ ↦ h₁.false ((derivedSplit B).mapIso ((derivedFac T).app X).symm ≪≫
    φ.app ((Filtered.quasiIso A).Q.obj X) ≪≫ (derivedFac T).app X)⟩

end ComplementaryLemmas.FilteredImage

end

/-
The 3-category of fusion categories inside the 3-category of finite tensor categories.
-/
import Canon.HigherCat.CompositionFunctor
import Canon.HigherCat.FullyDualizablePart
import Canon.TensorCat.Basic
import Canon.TensorCat.TC.Presentation
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Data.Complex.Basic

/-!
# The 3-category `Fus`

A symmetric monoidal 3-category is a functor from Segal's category `Γ` to 3-uple simplicial
spaces. Given classes of objects and of 1-morphisms of such a functor `A`, the cells all of whose
objects and 1-morphisms lie in the classes form a sub-functor. For a presentation of `A` as the
3-category of finite tensor categories over `ℂ`, the classes of nonzero multifusion categories
and of semisimple bimodule categories give `Fus`.

## Main definitions

* `HigherFusion.subGamma A p q`: the cells of `A` with objects in `p` and 1-morphisms in `q`.
* `HigherFusion.IsFusionCat Φ`: a finite tensor category is a fusion category, the unit not
  necessarily simple.
* `HigherFusion.fusGamma P`: `Fus` inside a presentation `P`.
* `HigherFusion.FullEmbedding B D`: `B` as a full sub-3-category of `D`, up to equivalence.
* `HigherFusion.FusEmbedding C`: `Fus` as a full sub-3-category of the fully dualizable part of `C`;
  `IsObjValue` and `IsArrowValue` read off the images of fusion categories and of their bimodules.
* `HigherFusion.IsRegularModule M`: a fusion category as a module category over itself.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

universe w u

section Sub

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
  (p : Set (A.obj (1 : ℕ)).Obj) (q : Set ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj)

/-- The simplices of the level `K` of `A⟨m⟩` all of whose objects lie in `p` and all of whose
1-morphisms lie in `q`: for every morphism `⟨m⟩ ⟶ ⟨1⟩`, every map of multi-indices from
`(0, …, 0)` or from `(1, 0, …, 0)` and every vertex, the image is in the class. -/
def subGammaLevel (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    ((A.obj m).obj K).Subcomplex where
  obj L := {s | ∀ (g : m ⟶ ((1 : ℕ) : SegalGamma)) (v : L ⟶ op ⦋0⦌),
    (∀ φ : K ⟶ op (zeroIndex (n + 1)),
      ((A.map g).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)
        (((A.obj m).map φ).app (op ⦋0⦌) (((A.obj m).obj K).map v s)) ∈ p) ∧
    ∀ φ : K ⟶ op ((consFunctor n).obj (⦋1⦌, zeroIndex n)),
      ((A.map g).app (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌)
        (((A.obj m).map φ).app (op ⦋0⦌) (((A.obj m).obj K).map v s)) ∈ q}
  map {L L'} i s hs g v := by
    simpa only [Functor.map_comp, types_comp_apply] using hs g (i ≫ v)

/-- A map of multi-indices sends the simplices of the sub-functor to simplices of the
sub-functor. -/
theorem map_mem_subGammaLevel (m : SegalGamma) {K K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (ψ : K ⟶ K') {L : SimplexCategoryᵒᵖ} {s : ((A.obj m).obj K).obj L}
    (hs : s ∈ (subGammaLevel A p q m K).obj L) :
    ((A.obj m).map ψ).app L s ∈ (subGammaLevel A p q m K').obj L := by
  intro g v
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · simpa [NatTrans.naturality_apply] using (hs g v).1 (ψ ≫ φ)
  · simpa [NatTrans.naturality_apply] using (hs g v).2 (ψ ≫ φ)

/-- A morphism of `Γ` sends the simplices of the sub-functor to simplices of the sub-functor. -/
theorem app_mem_subGammaLevel {m m' : SegalGamma} (h : m ⟶ m')
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) {L : SimplexCategoryᵒᵖ} {s : ((A.obj m).obj K).obj L}
    (hs : s ∈ (subGammaLevel A p q m K).obj L) :
    ((A.map h).app K).app L s ∈ (subGammaLevel A p q m' K).obj L := by
  intro g v
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · have hn := congrArg (fun t => t.app L s)
      ((A.map h).naturality φ)
    simp only [NatTrans.comp_app, types_comp_apply] at hn
    simpa [NatTrans.naturality_apply, hn] using (hs (h ≫ g) v).1 φ
  · have hn := congrArg (fun t => t.app L s)
      ((A.map h).naturality φ)
    simp only [NatTrans.comp_app, types_comp_apply] at hn
    simpa [NatTrans.naturality_apply, hn] using (hs (h ≫ g) v).2 φ

/-- The sub-functor of a functor `A` from `Γ` to (n+1)-uple simplicial spaces on a class `p` of
objects and a class `q` of 1-morphisms of `A⟨1⟩`: at every level the simplices all of whose
objects and 1-morphisms, in every image in `A⟨1⟩`, lie in the classes. Higher morphisms between
these are all kept. -/
def subGamma : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1) where
  obj m :=
    { obj := fun K => (subGammaLevel A p q m K).toFunctor
      map := fun {K _} ψ => Subfunctor.lift ((subGammaLevel A p q m K).ι ≫ (A.obj m).map ψ)
        fun L => by
          rintro _ ⟨s, rfl⟩
          exact map_mem_subGammaLevel A p q m ψ s.2
      map_id := fun K => by
        ext L s
        exact Subtype.ext (congrArg (fun t => t.app L s.1) ((A.obj m).map_id K))
      map_comp := fun ψ ψ' => by
        ext L s
        exact Subtype.ext (congrArg (fun t => t.app L s.1) ((A.obj m).map_comp ψ ψ')) }
  map {m m'} h :=
    { app := fun K => Subfunctor.lift ((subGammaLevel A p q m K).ι ≫ (A.map h).app K)
        fun L => by
          rintro _ ⟨s, rfl⟩
          exact app_mem_subGammaLevel A p q h K s.2
      naturality := fun K K' ψ => by
        ext L s
        exact Subtype.ext (congrArg (fun t => t.app L s.1) ((A.map h).naturality ψ)) }
  map_id m := by
    ext K L s
    exact Subtype.ext (congrArg (fun t => (t.app K).app L s.1) (A.map_id m))
  map_comp h h' := by
    ext K L s
    exact Subtype.ext (congrArg (fun t => (t.app K).app L s.1) (A.map_comp h h'))

/-- The inclusion of the sub-functor. -/
def subGamma.ι : subGamma A p q ⟶ A where
  app m :=
    { app := fun K => (subGammaLevel A p q m K).ι
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- In a model `D` mapped to two spaces by `p` and `ι`, some object lies over the label `l` in the
first and over `x` in the second. -/
def IsImageAlong {D T X : NUpleSimplicialSpace.{w} n} (p : D ⟶ T) (ι : D ⟶ X) (l : T.Obj)
    (x : X.Obj) : Prop :=
  ∃ y : D.Obj, IsEquivalentObj T (objMap p y) l ∧ IsEquivalentObj X (objMap ι y) x

end Sub

/-- A fusion category: a finite tensor category that is multifusion, that is semisimple, and
nonzero, in the sense that its unit object is not a zero object
(`HigherFusion.isFusionCat_iff_isSemisimple`). The unit object need not be simple; when its
endomorphisms are the scalars, this is `CategoryTheory.IsFusionCategory`
(`HigherFusion.isFusionCategory_iff_isFusionCat`). A regular module of a fusion category is nonzero
(`HigherFusion.IsRegularModule.exists_not_isZero`).

See more: freed-teleman-gapped-boundary-3d p.5
See more: freed-teleman-gapped-boundary-3d p.2
Convention: the zero category lies outside the source's domain, so the unit must be nonzero: by p.2 the theory of every fusion category has a nonzero boundary theory built from its regular module, and that of the zero category has none. Definition 1.10(ii) is read so. -/
def IsFusionCat {k : Type w} [Field k] (Φ : FinTensorCat.{w, w, u} k) : Prop :=
  IsMultifusion k Φ.carrier ∧ ¬ IsZero (𝟙_ Φ.carrier)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- For a labelling of objects by finite tensor categories, the objects that are fusion
categories: those equivalent to the label of one. -/
def fusLabelObjects {X : NUpleSimplicialSpace.{0} 3} (obj : FinTensorCat.{0, 0, 1} ℂ → X.Obj) :
    Set X.Obj :=
  {x | ∃ Φ, IsFusionCat Φ ∧ IsEquivalentObj X (obj Φ) x}

/-- For a labelling of objects by finite tensor categories and of 1-morphisms by bimodule
categories, the 1-morphisms that are semisimple bimodule categories between fusion categories: a
point of the 2-fold space of all 1-morphisms equivalent to such a label. -/
def fusLabelArrows {X : NUpleSimplicialSpace.{0} 3} {obj : FinTensorCat.{0, 0, 1} ℂ → X.Obj}
    (one : ∀ {Φ Ψ}, FinBimodCat ℂ Φ Ψ → (oneHom X (obj Φ) (obj Ψ)).Obj) :
    Set (X.curry _⦋1⦌).Obj :=
  {f | ∃ (Φ Ψ : FinTensorCat.{0, 0, 1} ℂ) (M : FinBimodCat ℂ Φ Ψ), IsFusionCat Φ ∧ IsFusionCat Ψ ∧
    IsSemisimple M.carrier ∧
      IsEquivalentObj (X.curry _⦋1⦌) (objMap (homSpaceArrow _ (obj Φ) (obj Ψ)) (one M)) f}

/-- The 1-morphisms of a presentation that are semisimple bimodule categories between fusion
categories. -/
def fusArrows (P : TCPresentation ℂ A) : Set ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj :=
  fusLabelArrows (obj := P.obj) fun M => P.one M

/-- `Fus`, the fusion categories inside a presentation `P` of `A` as the 3-category of finite
tensor categories over `ℂ`, the subcategory of Douglas, Schommer-Pries and Snyder of the Morita
3-category of finitely cocomplete linear categories: the sub-functor of `A` of the cells whose
objects are equivalent to fusion categories and whose 1-morphisms are finite semisimple bimodule
categories between these; all their 2-morphisms (bimodule functors) and 3-morphisms (natural
transformations) are kept, as in that Morita 3-category. In the Morita 3-category of finitely
cocomplete linear categories itself it is the sub-3-category of Freed and Teleman's Definition
1.10(iii), for some presentation: `HigherFusion.exists_fusGamma_toMorita`. It is a symmetric
monoidal 3-category and has duals: `HigherFusion.isFullyDualizableCategory_fusGamma`. A fusion
category is nonzero, and its unit need not be simple: Freed and Teleman do not assume that it is
(Remark 1.11(2)), and others call their fusion categories multifusion.

Convention: the ambient is any 3-category presented by finite tensor categories, bimodule categories, functors and transformations, standing for the part of Freed and Teleman's Morita 3-category that holds `Fus`, into which their Remark 1.8(2) puts that 3-category. Cells are taken up to equivalence.

`Fus` does not depend on the presentation: every presentation of `A` gives the same sub-functor
(`HigherFusion.fusGamma_eq`), and a presentation of any other 3-category gives an equivalent `Fus`
(`HigherFusion.exists_span_fusGamma`). Its objects are the fusion categories
(`HigherFusion.exists_fusGamma_obj_iff`) and its 1-morphisms their finite semisimple bimodule
categories (`HigherFusion.exists_fusGamma_arrow_iff`).

See more: freed-teleman-gapped-boundary-3d p.5
See more: freed-teleman-gapped-boundary-3d p.4 -/
def fusGamma (P : TCPresentation ℂ A) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  subGamma A (fusLabelObjects P.obj) (fusArrows P)

/-- The inclusion of `Fus` in the 3-category of finite tensor categories. -/
def fusGamma.ι (P : TCPresentation ℂ A) : fusGamma P ⟶ A :=
  subGamma.ι A _ _

/-- An embedding of `B` in `D` as a full sub-3-category: a symmetric monoidal 3-category `model`
with a levelwise weak equivalence `toBase` to `B`, and a symmetric monoidal functor `incl` from it
to `D` that is fully faithful: between any two objects it is an equivalence of the 2-categories of
1-morphisms. A homotopy coherent functor from `B` to `D` that is fully faithful gives such an
embedding with the same values (`Checks.FullEmbedding.exists_of_coherent`). A full embedding of `B`
in `D` exists exactly when `B` is equivalent to the full part of `D` on a class of objects
(`HigherFusion.FullEmbedding.nonempty_iff_exists_subGamma`).

Convention: containment is up to equivalence; the functor is a strict map out of some model of `B`, so a homotopy coherent one qualifies through its replacement.

See more: freed-teleman-gapped-boundary-3d p.7 -/
structure FullEmbedding (B D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) where
  /-- A model of `B`. -/
  model : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3
  /-- The model is a symmetric monoidal 3-category. -/
  model_complete : IsSymmetricMonoidalComplete model
  /-- The comparison of the model with `B`. -/
  toBase : model ⟶ B
  /-- The comparison is a weak equivalence in every level. -/
  toBase_weakEquivalence : ∀ m : SegalGamma, levelwiseWeakEquivalences 3 (toBase.app m)
  /-- The functor from the model to `D`. -/
  incl : model ⟶ D
  /-- It is fully faithful. -/
  fullyFaithful : ∀ x y : (model.obj (1 : ℕ)).Obj,
    IsDwyerKanEquivalence (homSpaceMap (incl.app (1 : ℕ)) x y)

/-- A choice of the fully dualizable part of a symmetric monoidal 3-category `C`: a symmetric
monoidal 3-category with a map to `C` that is the part of 3-dualizable objects and of morphisms
with all adjoints. Its objects are exactly the 3-dualizable objects of `C`
(`HigherFusion.FdPart.isKDualizableObject_iff`), and all its 1-morphisms and 2-morphisms have
adjoints (`HigherFusion.FdPart.hasDuals`). A 3-category `C` has duals exactly if its part is all of
it (`HigherFusion.FdPart.isFullyDualizableCategory_iff`), and functors to `C` from 3-categories with
duals factor through the part in exactly one way, which determines it
(`HigherFusion.isFullyDualizablePart_iff`). A small `C` has one
(`HigherFusion.exists_isFullyDualizablePart`), and any two are isomorphic over `C` in exactly one
way (`HigherFusion.FdPart.existsUnique_iso`).

Convention: the part is only determined up to an isomorphism over `C`, so one is given as data; `isPart` is false unless `C` is a symmetric monoidal complete 3-fold Segal space, so giving a part asks this of `C`.

See more: freed-teleman-gapped-boundary-3d p.3 -/
structure FdPart (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) where
  /-- The fully dualizable part of `C`. -/
  part : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3
  /-- The inclusion of the part. -/
  partι : part ⟶ C
  /-- It is the fully dualizable part. -/
  isPart : IsFullyDualizablePart partι

/-- An embedding of `B` as a full sub-3-category of the part that a map `ι` includes in `C`: in
the part itself, not in `C`. -/
abbrev FullEmbeddingInto {C D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (_ι : D ⟶ C)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) :=
  FullEmbedding B D

/-- An embedding into the part, followed by the map to `C`. -/
abbrev FullEmbeddingInto.toAmbient {C D B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {ι : D ⟶ C}
    (F : FullEmbeddingInto ι B) : F.model ⟶ C :=
  F.incl ≫ ι

/-- `Fus` as a full sub-3-category of the fully dualizable part of a symmetric monoidal 3-category
`C`: the fully dualizable part of `C`, a presentation `pres` of a 3-category `tc` of finite tensor
categories over `ℂ`, and an embedding of `fusGamma pres` in the part as a full sub-3-category. The
cells of a presentation are labelled by these categories and their bimodules, and which presentation
is taken does not matter: with the `Fus` of one presentation the part has that of every other as a
full sub-3-category (`HigherFusion.FusEmbedding.nonempty_fullEmbeddingInto`). Some symmetric
monoidal 3-category has such an embedding (`HigherFusion.exists_isNCategory_fusEmbedding`), and
under every embedding the finite tensor categories with an image are the fusion categories
(`HigherFusion.FusEmbedding.exists_isObjValue_iff`). `C` has such an embedding exactly when a full
part of its fully dualizable part is equivalent to `Fus`
(`HigherFusion.FusEmbedding.nonempty_iff_exists_subGamma`), and every 1-morphism of the part between
images of fusion categories is then the image of a semisimple bimodule category
(`HigherFusion.FusEmbedding.exists_isArrowValue_of_isObjValue`).

Convention: any presentation of the 3-category of finite tensor categories is allowed; `C` is small and a symmetric monoidal complete 3-fold Segal space, as a part requires; fullness is asked in the fully dualizable part, not in `C`.

See more: freed-teleman-gapped-boundary-3d p.7
See more: freed-teleman-gapped-boundary-3d p.9 -/
structure FusEmbedding (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) extends FdPart C where
  /-- A 3-category of finite tensor categories. -/
  tc : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3
  /-- Its presentation. -/
  pres : TCPresentation ℂ tc
  /-- `Fus` inside it is a full sub-3-category of the part. -/
  embedding : FullEmbeddingInto partι (fusGamma pres)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The model of `Fus` that maps to `C`. -/
abbrev model : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  E.embedding.model

/-- The model is a symmetric monoidal 3-category. -/
theorem model_complete : IsSymmetricMonoidalComplete E.model :=
  E.embedding.model_complete

/-- The comparison of the model with `Fus`. -/
abbrev toFus : E.model ⟶ fusGamma E.pres :=
  E.embedding.toBase

/-- The comparison is a weak equivalence in every level. -/
theorem toFus_weakEquivalence (m : SegalGamma) : levelwiseWeakEquivalences 3 (E.toFus.app m) :=
  E.embedding.toBase_weakEquivalence m

/-- The functor from the model of `Fus` to the fully dualizable part. -/
abbrev incl :=
  E.embedding.incl

/-- It is fully faithful. -/
theorem fullyFaithful (x y : (E.model.obj (1 : ℕ)).Obj) :
    IsDwyerKanEquivalence (homSpaceMap (E.incl.app (1 : ℕ)) x y) :=
  E.embedding.fullyFaithful x y

/-- The object `x` of `C` is the image of the finite tensor category `Φ`: some object of the model
of `Fus` is `Φ` up to equivalence and has image equivalent to `x`. The finite tensor categories with
an image are the fusion categories (`HigherFusion.FusEmbedding.exists_isObjValue_iff`). The images
of a fusion category are the objects of `C` equivalent to one of them
(`HigherFusion.FusEmbedding.exists_forall_isObjValue_iff`). Two fusion categories have a common
image exactly when they are Morita equivalent
(`HigherFusion.FusEmbedding.isObjValue_iff_of_isObjValue`).

Convention: a relation up to equivalence, as the embedding is; it holds of no finite tensor category outside `Fus`, up to equivalence.

See more: freed-teleman-gapped-boundary-3d p.7 -/
def IsObjValue (Φ : FinTensorCat.{0, 0, 1} ℂ) (x : (C.obj (1 : ℕ)).Obj) : Prop :=
  IsImageAlong ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) (E.embedding.toAmbient.app (1 : ℕ))
    (E.pres.obj Φ) x

/-- The 1-morphism `f` of `C` is the image of the bimodule category `M`: some 1-morphism of the
model of `Fus` is `M` up to equivalence in the 2-fold space of all 1-morphisms and has image
equivalent to `f`. A semisimple bimodule category between fusion categories has an image between any
two images of these, and its images are the 1-morphisms that are isomorphic to this one as arrows of
the homotopy category of `C` (`HigherFusion.FusEmbedding.exists_forall_isArrowValue_iff`). A value
of a bimodule category over vector spaces has it as its underlying linear category
(`FurtherNotions.FusTheories.isUnderlyingCategory_of_isArrowValue`). The bimodule categories between
fusion categories that have an image are the semisimple ones
(`HigherFusion.FusEmbedding.exists_isArrowValue_iff`). An image of one bimodule category is also one
of another exactly when the two are Morita equivalent
(`HigherFusion.FusEmbedding.isArrowValue_iff_of_isArrowValue`).

Convention: 1-morphisms are compared among all 1-morphisms, ends up to paths; a bimodule category has its source acting on the left, as in the presentation, so Freed and Teleman's regular left module is here a category with its own action on the right.

See more: freed-teleman-gapped-boundary-3d p.7
See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsArrowValue {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ Φ Ψ)
    (f : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj) : Prop :=
  IsImageAlong ((curryMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌))
    ((curryMap (E.embedding.toAmbient.app (1 : ℕ))).app (op ⦋1⦌))
    (objMap (homSpaceArrow _ (E.pres.obj Φ) (E.pres.obj Ψ)) (E.pres.one M)) f

end FusEmbedding

/-- The bimodule category `M` from `Vect` to `Φ` is `Φ` as a module category over itself: an
equivalence to `Φ` is linear, right exact and commutes coherently with the action of `Φ`; that of
`Vect` is determined by linearity. So `M` is equivalent to `Φ`, with `Vect` acting by tensoring, as
a bimodule category (`HigherFusion.isRegularModule_iff_exists_isEquivalence`). The regular left
module of the source is this module over the monoidal opposite
(`HigherFusion.isRegularModule_mop_iff`).

Convention: sources differ on sides: a 1-morphism from A to B is here, as in Douglas, Schommer-Pries and Snyder, an A–B bimodule category, in Freed and Teleman a B–A one. So their regular left module, a morphism from 1 to Φ, is here Φ as a Vect–Φ bimodule, acting on itself on the right.

See more: freed-teleman-gapped-boundary-3d p.8
See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsRegularModule {k : Type w} [Field k] {Φ : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k (FinTensorCat.vect k) Φ) : Prop :=
  ∃ (e : M.carrier ⥤ Φ.carrier) (_ : e.RightLinear Φ.carrier),
    e.IsEquivalence ∧ IsRightExactLinear k e

end HigherFusion

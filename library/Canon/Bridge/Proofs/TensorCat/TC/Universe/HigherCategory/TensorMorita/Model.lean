import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable
import Canon.Other.Proofs.HigherCategory.SegalSpace.FibrantSymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells
import Canon.Other.Proofs.HigherCategory.TensorMorita.BundledComposite
import Canon.Other.Proofs.HigherCategory.TensorMorita.External
import Canon.Other.Proofs.HigherCategory.TensorMorita.Horizontal
import Canon.Other.Proofs.HigherCategory.TensorMorita.Vect

/-!
# Models of the Morita 3-category of finite tensor categories

A model is a symmetric monoidal complete 3-fold Segal space whose cells are identified with
the objects and morphisms built from finite tensor categories: bimodule categories in dimension one,
their right exact functors in dimension two and transformations of these in dimension three, with
their composites in every direction and with Deligne's tensor product as monoidal product.

A composite along an object, or a monoidal product, of cells of any dimension is a cell of the
space of 2-simplices, or of the level at two points, with the two cells as outer faces; the
identifications of composites are by simplices, equalities being asked up to a path.
-/

universe w

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace

attribute [local instance] BimoduleCategory.regular

/-- An assignment of cells of a diagram of 3-fold simplicial spaces to finite tensor categories,
finite bimodule categories, their right exact bimodule functors and transformations of these, each
cell having as ends the cells of its source and target. It is a choice alone: exhausting the
diagram and respecting compositions are asked separately. -/
abbrev TensorMoritaCells (k : Type w) [Field k] (X : GammaSpace.{w} 3) : Type (w + 2) :=
  Σ' (obj : FiniteTensorCat.{w, w, w + 1} k → (X.level 1).Object)
    (bimodule : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k},
      FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier → (Hom (obj C) (obj D)).Object)
    (functor : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier},
      BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier →
        (Hom (bimodule M) (bimodule N)).Object),
    ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier},
      (F ⟶ G) → (Hom (functor F) (functor G)).Object

namespace TensorMoritaCells

variable {k : Type w} [Field k] {X : GammaSpace.{w} 3} (A : TensorMoritaCells k X)

/-- The object of a finite tensor category. -/
abbrev obj (C : FiniteTensorCat.{w, w, w + 1} k) : (X.level 1).Object :=
  A.1 C

/-- The 1-morphism of a finite bimodule category. -/
abbrev bimodule {C D : FiniteTensorCat.{w, w, w + 1} k}
    (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) : (Hom (A.obj C)
        (A.obj D)).Object :=
  A.2.1 M

/-- The 2-morphism of a bimodule functor. -/
abbrev functor {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    (Hom (A.bimodule M) (A.bimodule N)).Object :=
  A.2.2.1 F

/-- The 3-morphism of a bimodule transformation. -/
abbrev transformation {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (η : F ⟶ G) :
    (Hom (A.functor F) (A.functor G)).Object :=
  A.2.2.2 η

/-- The cells exhaust the diagram: every object is equivalent to a finite tensor category, every
1-morphism between two to a finite bimodule category and every 2-morphism to a right exact
bimodule functor; transformations are in bijection with the components of the spaces of
3-morphisms, and these components are contractible. -/
def IsExhaustive : Prop :=
  Function.Surjective (fun C ↦ SSet.π₀.mk (A.obj C)) ∧
  (∀ C D : FiniteTensorCat.{w, w, w + 1} k, Function.Surjective
    fun M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier ↦ SSet.π₀.mk (A.bimodule M)) ∧
  (∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
    (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier), Function.Surjective
    fun F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ↦
      SSet.π₀.mk (A.functor F)) ∧
  (∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier),
    Function.Bijective fun η : F ⟶ G ↦ SSet.π₀.mk (A.transformation η)) ∧
  ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (η : F ⟶ G),
    IsWeakEquivalence
      (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (A.transformation η)} : SSet))

/-- Cells lie in one component exactly when what they are cells of is equivalent: finite tensor
categories when two bimodule categories between them compose both ways to the regular ones,
bimodule categories when some bimodule functor is an equivalence between them, bimodule functors
when they are isomorphic. -/
def ReflectsEquivalences : Prop :=
  (∀ C D : FiniteTensorCat.{w, w, w + 1} k, SSet.π₀.mk (A.obj C) = SSet.π₀.mk (A.obj D) ↔
    ∃ (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
      (N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier C.carrier),
      M.IsComposite N (FiniteTensorCat.regularBimodule k C) ∧
        N.IsComposite M (FiniteTensorCat.regularBimodule k D)) ∧
  (∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
    (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
    SSet.π₀.mk (A.bimodule M) = SSet.π₀.mk (A.bimodule N) ↔
      AreBimoduleEquivalent k C.carrier D.carrier M.carrier N.carrier) ∧
  ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier),
    SSet.π₀.mk (A.functor F) = SSet.π₀.mk (A.functor G) ↔ Nonempty (F ≅ G)

/-- The assignment respects the 2-category of bimodule categories between two objects: identities
are identity transformations and identity functors; transformations compose as natural
transformations; functors compose as functors, by simplices `functorComp` which are associative;
and along a bimodule category transformations compose horizontally.


-/
def ComposesFunctors : Prop :=
  (∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier),
    SSet.π₀.mk (identity (A.functor F)) = SSet.π₀.mk (A.transformation (𝟙 F)) ∧
      ∀ {G H} (η : F ⟶ G) (θ : G ⟶ H),
        ∃ σ, IsComposite (A.transformation η) (A.transformation θ) (A.transformation (η ≫ θ)) σ) ∧
  (∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
    (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
    SSet.π₀.mk (identity (A.bimodule M)) =
      SSet.π₀.mk
        (A.functor (M := M) (N := M) (BimoduleFunctor.id k C.carrier D.carrier M.carrier))) ∧
  ∃ functorComp : ∀ ⦃C D : FiniteTensorCat.{w, w, w + 1} k⦄
      ⦃M N P : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier⦄,
      BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier →
        BimoduleFunctor k C.carrier D.carrier N.carrier P.carrier →
          (Hom (A.obj C) (A.obj D)).Simplices 2,
    ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N P : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
      (G : BimoduleFunctor k C.carrier D.carrier N.carrier P.carrier),
      IsComposite (A.functor F) (A.functor G) (A.functor (F.comp G)) (functorComp F G) ∧
      (∀ {Q : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
        (H : BimoduleFunctor k C.carrier D.carrier P.carrier Q.carrier),
        ∃ τ : (Hom (A.obj C) (A.obj D)).Simplices 3,
          face 3 τ = functorComp F G ∧ face 0 τ = functorComp G H ∧
            face 2 τ = functorComp F (G.comp H) ∧ face 1 τ = functorComp (F.comp G) H) ∧
      ∀ {F' G'} (η : F ⟶ F') (θ : G ⟶ G') (ζ : F.comp G ⟶ F'.comp G'),
        (∀ m : M.carrier, ζ.toNatTrans.app m =
          G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) →
        ∃ (ω : (Hom (functorComp F G) (functorComp F' G')).Object)
          (w : (Hom (A.functor (F.comp G)) (A.functor (F'.comp G'))).Object),
          mapCell₁ (faceMap _ 2) ω.1 = cell (A.transformation η) ∧
            mapCell₁ (faceMap _ 0) ω.1 = cell (A.transformation θ) ∧
            mapCell₁ (faceMap _ 1) ω.1 = cell w ∧
            SSet.π₀.mk w = SSet.π₀.mk (A.transformation ζ)

/-- Composition of 1-morphisms is given by the relative Deligne tensor product, exhibited by
simplices `bimoduleComp`, with regular bimodule categories as identities, and composition of
2-morphisms and 3-morphisms along objects by its functoriality, exhibited by cells `functorComp`
between those simplices and by cells between these.


-/
def ComposesBimodules : Prop :=
  (∀ C : FiniteTensorCat.{w, w, w + 1} k,
    SSet.π₀.mk (identity (A.obj C)) =
      SSet.π₀.mk (A.bimodule (FiniteTensorCat.regularBimodule k C))) ∧
  ∃ bimoduleComp : ∀ ⦃C D E : FiniteTensorCat.{w, w, w + 1} k⦄
      ⦃M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier⦄
      ⦃N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier⦄
      ⦃P : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier⦄
      (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier),
      B.toBalancedFunctor.IsRelativeTensor → (X.level 1).Simplices 2,
    (∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
      {P : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
      (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier)
      (hB : B.toBalancedFunctor.IsRelativeTensor),
      IsComposite (A.bimodule M) (A.bimodule N) (A.bimodule P) (bimoduleComp B hB)) ∧
    ∃ functorComp : ∀ ⦃C D E : FiniteTensorCat.{w, w, w + 1} k⦄
        ⦃M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier⦄
        ⦃N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier⦄
        ⦃P P' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier⦄
        ⦃B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier⦄
        ⦃B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
          P'.carrier⦄
        ⦃F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier⦄
        ⦃G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier⦄
        ⦃H : BimoduleFunctor k C.carrier E.carrier P.carrier P'.carrier⦄,
        ∀ h : BimoduleFunctor.HorizontalComposite B B' F G H,
          (Hom (bimoduleComp B h.source_isRelativeTensor)
            (bimoduleComp B' h.target_isRelativeTensor)).Object,
      (∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
        {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
        {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
        {P P' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
        {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier}
        {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
          P'.carrier}
        {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
        {G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
        {H : BimoduleFunctor k C.carrier E.carrier P.carrier P'.carrier}
        (h : BimoduleFunctor.HorizontalComposite B B' F G H),
        mapCell₁ (faceMap _ 2) (functorComp h).1 = cell (A.functor F) ∧
          mapCell₁ (faceMap _ 0) (functorComp h).1 = cell (A.functor G) ∧
          mapCell₁ (faceMap _ 1) (functorComp h).1 = cell (A.functor H)) ∧
      ∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
        {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
        {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
        {P P' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
        {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier}
        {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
          P'.carrier}
        {F F₁ : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
        {G G₁ : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
        {H H₁ : BimoduleFunctor k C.carrier E.carrier P.carrier P'.carrier}
        (h : BimoduleFunctor.HorizontalComposite B B' F G H)
        (h₁ : BimoduleFunctor.HorizontalComposite B B' F₁ G₁ H₁)
        (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁),
        h.IsHorizontalTransformation h₁ η θ ζ →
        ∃ (ω : (Hom (functorComp h) (functorComp h₁)).Object)
          (w : (Hom (A.functor H) (A.functor H₁)).Object),
          mapCell₂ (faceMap _ 2) (cell ω) = cell₃ (A.transformation η) ∧
            mapCell₂ (faceMap _ 0) (cell ω) = cell₃ (A.transformation θ) ∧
            mapCell₂ (faceMap _ 1) (cell ω) = cell₃ w ∧
            SSet.π₀.mk w = SSet.π₀.mk (A.transformation ζ)

/-- The monoidal product is Deligne's tensor product for objects and for morphisms of every
dimension, exhibited by cells in the level at two points, and its unit is vector spaces; coherence
of the product is that of the levels over finite pointed sets. -/
def HasDeligneProduct : Prop :=
  (∀ u : (X.level 0).Object,
    SSet.π₀.mk (Object.map (X.levelMap ⟨fun i : Fin 0 ↦ i.elim0⟩) u) =
      SSet.π₀.mk (A.obj (FiniteTensorCat.vect k))) ∧
  ∃ objProd : ∀ ⦃C C' P : FiniteTensorCat.{w, w, w + 1} k⦄,
      FiniteTensorCat.ExternalProduct C C' P → (X.level 2).Object,
    (∀ {C C' P : FiniteTensorCat.{w, w, w + 1} k} (e : FiniteTensorCat.ExternalProduct C C' P),
      Object.map X.pairFst (objProd e) = A.obj C ∧
        Object.map X.pairSnd (objProd e) = A.obj C' ∧
        Object.map X.pairMul (objProd e) = A.obj P) ∧
    ∃ bimoduleProd : ∀ ⦃C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k⦄
        ⦃eC : FiniteTensorCat.ExternalProduct C C' P⦄ ⦃eD : FiniteTensorCat.ExternalProduct D D' Q⦄
        ⦃M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier⦄
        ⦃M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier⦄
        ⦃R : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier⦄,
        FiniteBimoduleCat.ExternalProduct eC eD M M' R →
          (Hom (objProd eC) (objProd eD)).Object,
      (∀ {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
        {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
        {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
        {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
        {R : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
        (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R),
        mapCell₁ X.pairFst (bimoduleProd e).1 = (A.bimodule M).1 ∧
          mapCell₁ X.pairSnd (bimoduleProd e).1 = (A.bimodule M').1 ∧
          mapCell₁ X.pairMul (bimoduleProd e).1 = (A.bimodule R).1) ∧
      ∃ functorProd : ∀ ⦃C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k⦄
          ⦃eC : FiniteTensorCat.ExternalProduct C C' P⦄
          ⦃eD : FiniteTensorCat.ExternalProduct D D' Q⦄
          ⦃M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier⦄
          ⦃M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier⦄
          ⦃R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier⦄
          ⦃eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R⦄
          ⦃eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S⦄
          ⦃F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier⦄
          ⦃F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier⦄
          ⦃H : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier⦄,
          BimoduleFunctor.ExternalProduct eM eN F F' H →
            (Hom (bimoduleProd eM) (bimoduleProd eN)).Object,
        (∀ {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
          {eC : FiniteTensorCat.ExternalProduct C C' P}
          {eD : FiniteTensorCat.ExternalProduct D D' Q}
          {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
          {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
          {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
          {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
          {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
          {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
          {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
          {H : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
          (h : BimoduleFunctor.ExternalProduct eM eN F F' H),
          mapCell₂ X.pairFst (cell (functorProd h)) = cell (A.functor F) ∧
            mapCell₂ X.pairSnd (cell (functorProd h)) = cell (A.functor F') ∧
            mapCell₂ X.pairMul (cell (functorProd h)) = cell (A.functor H)) ∧
        ∀ {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
          {eC : FiniteTensorCat.ExternalProduct C C' P}
          {eD : FiniteTensorCat.ExternalProduct D D' Q}
          {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
          {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
          {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
          {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
          {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
          {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
          {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
          {H K : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
          (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
          (h' : BimoduleFunctor.ExternalProduct eM eN G G' K)
          (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K),
          h.IsExternalTransformation h' η η' ζ →
          ∃ (ω : (Hom (functorProd h) (functorProd h')).Object)
            (w : (Hom (A.functor H) (A.functor K)).Object),
            mapCell₃ X.pairFst (cell₃ ω) = cell₃ (A.transformation η) ∧
              mapCell₃ X.pairSnd (cell₃ ω) = cell₃ (A.transformation η') ∧
              mapCell₃ X.pairMul (cell₃ ω) = cell₃ w ∧
              SSet.π₀.mk w = SSet.π₀.mk (A.transformation ζ)

/-- An object is the finite tensor category `C` up to equivalence: it lies in the path component
of the object of `C`.


-/
def IsEquivalentTo (x : (X.level 1).Object) (C : FiniteTensorCat.{w, w, w + 1} k) : Prop :=
  SSet.π₀.mk x = SSet.π₀.mk (A.obj C)

end TensorMoritaCells

/-- A model of the symmetric monoidal (3,3)-category of finite tensor categories over `k`: a
symmetric monoidal complete 3-fold Segal space with finite tensor categories as its objects,
their finite bimodule categories as 1-morphisms and bimodule functors as 2-morphisms, each up to
equivalence and faithfully so, and with transformations of these in bijection with the 3-morphisms;
they compose as such, composition of 1-morphisms being the relative Deligne tensor product, and
the monoidal product is Deligne's tensor product in every dimension.


-/
structure TensorMoritaModel (k : Type w) [Field k] where
  /-- The symmetric monoidal 3-category. -/
  category : SymmetricMonoidalInfinityNCategory.{w} 3
  /-- The cells of finite tensor categories and of their morphisms. -/
  cells : TensorMoritaCells k category.space
  /-- The diagram is injectively fibrant, so that strict spaces of morphisms are homotopy fibres; in
  these the cells are all cells up to equivalence, transformations being the 3-morphisms, and cells
  are equivalent exactly when what they are cells of is. -/
  exhaustive : IsInjectivelyFibrant category.space ∧ cells.IsExhaustive ∧ cells.ReflectsEquivalences
  /-- Functors and transformations compose as such. -/
  functorComposition : cells.ComposesFunctors
  /-- Bimodule categories compose by relative Deligne products, and functors and transformations
  along objects by their functoriality. -/
  bimoduleComposition : cells.ComposesBimodules
  /-- The monoidal product is Deligne's. -/
  monoidalProduct : cells.HasDeligneProduct

end Canon

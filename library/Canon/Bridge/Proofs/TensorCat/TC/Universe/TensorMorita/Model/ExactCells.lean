import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Anchor
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Replacement

/-!
# Cells with composites and products on the nose

An assignment of cells may exhibit composites and products by cells with exactly the prescribed
faces. Such cells are anchored, and their images along a map compose and multiply as the axioms of a
model ask as soon as the identities and the unit are right up to paths.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace GammaSpace

/-- The face of the image of a morphism between triangles is the image of its face. -/
theorem MultiSimplicialSpace.mapCell₁_faceMap_map {n : ℕ} {Y W : MultiSimplicialSpace.{w} (n + 2)}
    (F : Y ⟶ W) {ω : Simplices (Y.slice.obj (op ⦋2⦌)) 1} (i : Fin 3)
    {c : Simplices (Y.slice.obj (op ⦋1⦌)) 1} (e : mapCell₁ (faceMap _ i) ω = c) :
    mapCell₁ (faceMap _ i) (mapCell₁ (sliceMap F _) ω) = mapCell₁ (sliceMap F _) c :=
  (congrArg (fun G ↦ mapCell₁ G ω) (faceMap_comp_sliceMap F i).symm).trans
    (congrArg (mapCell₁ (sliceMap F _)) e)

/-- The face of the image of a morphism between squares is the image of its face. -/
theorem MultiSimplicialSpace.mapCell₂_faceMap_map {n : ℕ} {Y W : MultiSimplicialSpace.{w} (n + 3)}
    (F : Y ⟶ W) {ω : Simplices ((Y.slice.obj (op ⦋2⦌)).slice.obj (op ⦋1⦌)) 1} (i : Fin 3)
    {c : Simplices ((Y.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1}
    (e : mapCell₂ (faceMap _ i) ω = c) :
    mapCell₂ (faceMap _ i) (mapCell₂ (sliceMap F _) ω) = mapCell₂ (sliceMap F _) c :=
  (congrArg (fun G ↦ mapCell₂ G ω) (faceMap_comp_sliceMap F i).symm).trans
    (congrArg (mapCell₂ (sliceMap F _)) e)

namespace TensorMoritaCells

attribute [local instance] BimoduleCategory.regular

variable {k : Type w} [Field k] {X Z : GammaSpace.{w} 3}

/-- Composites of bimodule functors and transformations with exact faces. -/
structure FunctorComposites (A : TensorMoritaCells k X) where
  /-- The identity transformation is the identity. -/
  identity_functor : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier),
      identity (A.functor F) = A.transformation (𝟙 F)
  /-- Transformations compose. -/
  exists_comp_transformation : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {F G H : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (η : F ⟶ G) (θ : G ⟶ H),
      ∃ σ, IsComposite (A.transformation η) (A.transformation θ) (A.transformation (η ≫ θ)) σ
  /-- The triangle of a composite. -/
  comp : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier},
      BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier →
        BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier →
          (Hom (A.obj C) (A.obj D)).Simplices 2
  /-- The triangle has the given faces. -/
  isComposite_comp : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
      (G : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier),
      IsComposite (A.functor F) (A.functor G) (A.functor (F.comp G)) (comp F G)
  /-- Composition is associative. -/
  exists_assoc : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N R S : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
      (G : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier)
      (H : BimoduleFunctor k C.carrier D.carrier R.carrier S.carrier),
      ∃ τ : (Hom (A.obj C) (A.obj D)).Simplices 3,
        face 3 τ = comp F G ∧ face 0 τ = comp G H ∧
          face 2 τ = comp F (G.comp H) ∧ face 1 τ = comp (F.comp G) H
  /-- Transformations compose along a bimodule category. -/
  exists_whisker : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {F F' : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
      {G G' : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier} (η : F ⟶ F') (θ : G ⟶ G')
      (ζ : F.comp G ⟶ F'.comp G'), (∀ m : M.carrier, ζ.toNatTrans.app m =
        G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) →
      ∃ ω : (Hom (comp F G) (comp F' G')).Object,
        mapCell₁ (faceMap _ 2) ω.1 = cell (A.transformation η) ∧
          mapCell₁ (faceMap _ 0) ω.1 = cell (A.transformation θ) ∧
          mapCell₁ (faceMap _ 1) ω.1 = cell (A.transformation ζ)

/-- Composites along objects with exact faces. -/
structure BimoduleComposites (A : TensorMoritaCells k X) where
  /-- The triangle of a composite. -/
  comp : ∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
      {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
      (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier),
      B.toBalancedFunctor.IsRelativeTensor → (X.level 1).Simplices 2
  /-- The triangle has the given faces. -/
  isComposite_comp : ∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
      {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
      (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)
      (hB : B.toBalancedFunctor.IsRelativeTensor),
      IsComposite (A.bimodule M) (A.bimodule N) (A.bimodule R) (comp B hB)
  /-- The square of a horizontal composite. -/
  square : ∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
      {R R' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
      {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
      {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier
          N'.carrier R'.carrier}
      {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
      {G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
      {H : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
      (h : BimoduleFunctor.HorizontalComposite B B' F G H),
      (Hom (comp B h.source_isRelativeTensor) (comp B' h.target_isRelativeTensor)).Object
  /-- The square has the given faces. -/
  faces_square : ∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
      {R R' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
      {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
      {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier
          N'.carrier R'.carrier}
      {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
      {G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
      {H : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
      (h : BimoduleFunctor.HorizontalComposite B B' F G H),
      mapCell₁ (faceMap _ 2) (square h).1 = cell (A.functor F) ∧
        mapCell₁ (faceMap _ 0) (square h).1 = cell (A.functor G) ∧
        mapCell₁ (faceMap _ 1) (square h).1 = cell (A.functor H)
  /-- Transformations compose along objects. -/
  exists_cube : ∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
      {R R' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
      {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
      {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier
          N'.carrier R'.carrier}
      {F F' : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
      {G G' : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
      {H H' : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
      (h : BimoduleFunctor.HorizontalComposite B B' F G H)
      (h' : BimoduleFunctor.HorizontalComposite B B' F' G' H')
      (η : F ⟶ F') (θ : G ⟶ G') (ζ : H ⟶ H'), h.IsHorizontalTransformation h' η θ ζ →
      ∃ ω : (Hom (square h) (square h')).Object,
        mapCell₂ (faceMap _ 2) (cell ω) = cell₃ (A.transformation η) ∧
          mapCell₂ (faceMap _ 0) (cell ω) = cell₃ (A.transformation θ) ∧
          mapCell₂ (faceMap _ 1) (cell ω) = cell₃ (A.transformation ζ)

/-- Products with exact components and product. -/
structure ProductCells (A : TensorMoritaCells k X) where
  /-- The pair of a product of finite tensor categories. -/
  objProd : ∀ {C C' Q : FiniteTensorCat.{w, w, w + 1} k},
      FiniteTensorCat.ExternalProduct C C' Q → (X.level 2).Object
  /-- Its components and product. -/
  faces_objProd : ∀ {C C' Q : FiniteTensorCat.{w, w, w + 1} k}
      (e : FiniteTensorCat.ExternalProduct C C' Q),
      Object.map X.pairFst (objProd e) = A.obj C ∧ Object.map X.pairSnd (objProd e) = A.obj C' ∧
        Object.map X.pairMul (objProd e) = A.obj Q
  /-- The pair of a product of bimodule categories. -/
  bimoduleProd : ∀ {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
      {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
      {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
      {R : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier},
      FiniteBimoduleCat.ExternalProduct eC eD M M' R → (Hom (objProd eC) (objProd eD)).Object
  /-- Its components and product. -/
  faces_bimoduleProd : ∀ {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
      {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
      {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
      {R : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
      (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R),
      mapCell₁ X.pairFst (bimoduleProd e).1 = (A.bimodule M).1 ∧
        mapCell₁ X.pairSnd (bimoduleProd e).1 = (A.bimodule M').1 ∧
        mapCell₁ X.pairMul (bimoduleProd e).1 = (A.bimodule R).1
  /-- The pair of a product of bimodule functors. -/
  functorProd : ∀ {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
      {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
      {R S : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
      {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
      {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
      {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
      {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
      {H : BimoduleFunctor k Q.carrier Q'.carrier R.carrier S.carrier},
      BimoduleFunctor.ExternalProduct eM eN F F' H →
        (Hom (bimoduleProd eM) (bimoduleProd eN)).Object
  /-- Its components and product. -/
  faces_functorProd : ∀ {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
      {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
      {R S : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
      {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
      {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
      {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
      {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
      {H : BimoduleFunctor k Q.carrier Q'.carrier R.carrier S.carrier}
      (h : BimoduleFunctor.ExternalProduct eM eN F F' H),
      mapCell₂ X.pairFst (cell (functorProd h)) = cell (A.functor F) ∧
        mapCell₂ X.pairSnd (cell (functorProd h)) = cell (A.functor F') ∧
        mapCell₂ X.pairMul (cell (functorProd h)) = cell (A.functor H)
  /-- Transformations multiply. -/
  exists_externalTransformation : ∀ {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
      {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
      {R S : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
      {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
      {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
      {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
      {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
      {H K : BimoduleFunctor k Q.carrier Q'.carrier R.carrier S.carrier}
      (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
      (h' : BimoduleFunctor.ExternalProduct eM eN G G' K)
      (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K), h.IsExternalTransformation h' η η' ζ →
      ∃ ω : (Hom (functorProd h) (functorProd h')).Object,
        mapCell₃ X.pairFst (cell₃ ω) = cell₃ (A.transformation η) ∧
          mapCell₃ X.pairSnd (cell₃ ω) = cell₃ (A.transformation η') ∧
          mapCell₃ X.pairMul (cell₃ ω) = cell₃ (A.transformation ζ)

variable {A : TensorMoritaCells k X}

/-- Anchoring keeps composites of bimodule functors. -/
def FunctorComposites.anchor (c : FunctorComposites A) : FunctorComposites A.anchor where
  identity_functor F :=
      (anchorHom₃_identity _).symm.trans (congrArg anchorHom₃ (c.identity_functor F))
  exists_comp_transformation η θ := by
    obtain ⟨σ, hσ⟩ := c.exists_comp_transformation η θ
    exact exists_isComposite_anchorHom₃ hσ
  comp F G := anchorHom (c.comp F G)
  isComposite_comp F G := isComposite_anchorHom (c.isComposite_comp F G)
  exists_assoc F G H := by
    obtain ⟨τ, e₃, e₀, e₂, e₁⟩ := c.exists_assoc F G H
    exact ⟨anchorHom τ, (face_anchorHom 3 τ).trans (congrArg anchorHom e₃),
      (face_anchorHom 0 τ).trans (congrArg anchorHom e₀),
      (face_anchorHom 2 τ).trans (congrArg anchorHom e₂),
      (face_anchorHom 1 τ).trans (congrArg anchorHom e₁)⟩
  exists_whisker η θ ζ hζ := by
    obtain ⟨z, f₂, f₀, f₁⟩ := c.exists_whisker η θ ζ hζ
    exact exists_anchor_whisker f₂ f₀ f₁

/-- Anchoring keeps composites along objects. -/
def BimoduleComposites.anchor (c : BimoduleComposites A) : BimoduleComposites A.anchor where
  comp B hB := anchorSimplex (c.comp B hB)
  isComposite_comp B hB := isComposite_anchorSimplex (c.isComposite_comp B hB)
  square h := anchorSquare (c.square h) (c.faces_square h).1 (c.faces_square h).2.1
  faces_square h := faces_anchorSquare (c.square h) (c.faces_square h).1 (c.faces_square h).2.1
    (c.faces_square h).2.2
  exists_cube h h' η θ ζ hζ := by
    obtain ⟨z, f₂, f₀, f₁⟩ := c.exists_cube h h' η θ ζ hζ
    exact exists_anchor_cube f₂ f₀ f₁

/-- Anchoring keeps products. -/
def ProductCells.anchor (c : ProductCells A) : ProductCells A.anchor where
  objProd e := anchorObj (c.objProd e)
  faces_objProd e :=
    ⟨(map_anchorObj _ _).trans (congrArg anchorObj (c.faces_objProd e).1),
      (map_anchorObj _ _).trans (congrArg anchorObj (c.faces_objProd e).2.1),
      (map_anchorObj _ _).trans (congrArg anchorObj (c.faces_objProd e).2.2)⟩
  bimoduleProd e := anchorMorphism (c.bimoduleProd e)
  faces_bimoduleProd e :=
    ⟨mapCell₁_anchorMorphism _ _ _ (c.faces_bimoduleProd e).1,
      mapCell₁_anchorMorphism _ _ _ (c.faces_bimoduleProd e).2.1,
      mapCell₁_anchorMorphism _ _ _ (c.faces_bimoduleProd e).2.2⟩
  functorProd h := anchorHom₂ (c.functorProd h)
  faces_functorProd h :=
    ⟨mapCell₂_anchorHom₂ _ _ _ (c.faces_functorProd h).1,
      mapCell₂_anchorHom₂ _ _ _ (c.faces_functorProd h).2.1,
      mapCell₂_anchorHom₂ _ _ _ (c.faces_functorProd h).2.2⟩
  exists_externalTransformation h h' η η' ζ hζ := by
    obtain ⟨z, e₁, e₂, e₃⟩ := c.exists_externalTransformation h h' η η' ζ hζ
    exact ⟨anchorHom₃ z, mapCell₃_anchorHom₃ _ _ _ e₁, mapCell₃_anchorHom₃ _ _ _ e₂,
      mapCell₃_anchorHom₃ _ _ _ e₃⟩

variable (ψ : X ⟶ Z)

/-- The image composes, given the identity functors up to paths. -/
theorem FunctorComposites.composesFunctors (c : FunctorComposites A)
    (hid : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
      SSet.π₀.mk (identity ((A.map ψ).bimodule M)) =
        SSet.π₀.mk ((A.map ψ).functor (M := M) (N := M)
          (BimoduleFunctor.id k C.carrier D.carrier M.carrier))) :
    (A.map ψ).ComposesFunctors := by
  let F₁ := fun C D ↦ mapHom ((Functor.curry.map ψ).app (SegalGamma.mk 1)) (A.obj C) (A.obj D)
  refine ⟨fun F ↦ ⟨?_, fun η θ ↦ ?_⟩, hid,
    fun C D M N R F G ↦ Object.map (sliceMap (F₁ C D) _) (c.comp F G),
    fun {C D M N R} F G ↦ ⟨(c.isComposite_comp F G).map _, fun {S} H ↦ ?_,
      fun {F' G'} η θ ζ hζ ↦ ?_⟩⟩
  · exact (congrArg SSet.π₀.mk (map_identity _ _)).symm.trans
      (π₀_mk_map _ (congrArg SSet.π₀.mk (c.identity_functor F)))
  · obtain ⟨σ, hσ⟩ := c.exists_comp_transformation η θ
    exact ⟨_, hσ.map _⟩
  · obtain ⟨τ, e₃, e₀, e₂, e₁⟩ := c.exists_assoc F G H
    exact ⟨Object.map (sliceMap (F₁ C D) _) τ, (face_map _ 3 τ).trans (congrArg _ e₃),
      (face_map _ 0 τ).trans (congrArg _ e₀), (face_map _ 2 τ).trans (congrArg _ e₂),
      (face_map _ 1 τ).trans (congrArg _ e₁)⟩
  · obtain ⟨ω, e₂, e₀, e₁⟩ := c.exists_whisker η θ ζ hζ
    exact ⟨Object.map (mapHom (sliceMap (F₁ C D) _) _ _) ω,
      Object.map (mapHom (mapHom (F₁ C D) _ _) _ _) (A.transformation ζ),
      mapCell₁_faceMap_map (F₁ C D) 2 e₂, mapCell₁_faceMap_map (F₁ C D) 0 e₀,
      mapCell₁_faceMap_map (F₁ C D) 1 e₁, rfl⟩

/-- The image composes by relative tensor products, given the regular bimodule categories up to
paths. -/
theorem BimoduleComposites.composesBimodules (c : BimoduleComposites A)
    (hid : ∀ C : FiniteTensorCat.{w, w, w + 1} k,
      SSet.π₀.mk (identity ((A.map ψ).obj C)) =
        SSet.π₀.mk ((A.map ψ).bimodule (FiniteTensorCat.regularBimodule k C))) :
    (A.map ψ).ComposesBimodules := by
  let F₁ := (Functor.curry.map ψ).app (SegalGamma.mk 1)
  refine ⟨hid, fun C D E M N R B hB ↦ Object.map (sliceMap F₁ _) (c.comp B hB),
    fun B hB ↦ (c.isComposite_comp B hB).map _,
    fun C D E M M' N N' R R' B B' F G H h ↦ Object.map (mapHom (sliceMap F₁ _) _ _) (c.square h),
    ?_, ?_⟩
  · intro C D E M M' N N' R R' B B' F G H h
    obtain ⟨e₂, e₀, e₁⟩ := c.faces_square h
    exact ⟨mapCell₁_faceMap_map F₁ 2 e₂, mapCell₁_faceMap_map F₁ 0 e₀,
      mapCell₁_faceMap_map F₁ 1 e₁⟩
  · intro C D E M M' N N' R R' B B' F F' G G' H H' h h' η θ ζ hζ
    obtain ⟨ω, e₂, e₀, e₁⟩ := c.exists_cube h h' η θ ζ hζ
    exact ⟨Object.map (mapHom (mapHom (sliceMap F₁ _) _ _) _ _) ω,
      Object.map (mapHom (mapHom (mapHom F₁ _ _) _ _) _ _) (A.transformation ζ),
      mapCell₂_faceMap_map F₁ 2 e₂, mapCell₂_faceMap_map F₁ 0 e₀,
      mapCell₂_faceMap_map F₁ 1 e₁, rfl⟩

/-- The image multiplies by Deligne products, given the unit up to paths. -/
theorem ProductCells.hasDeligneProduct (c : ProductCells A)
    (hunit : ∀ u : (Z.level 0).Object,
      SSet.π₀.mk (Object.map (Z.levelMap ⟨fun i : Fin 0 ↦ i.elim0⟩) u) =
        SSet.π₀.mk ((A.map ψ).obj (FiniteTensorCat.vect k))) :
    (A.map ψ).HasDeligneProduct := by
  let L := Functor.curry.map ψ
  let L₁ := L.app (SegalGamma.mk 1)
  let L₂ := L.app (SegalGamma.mk 2)
  have nat : ∀ {m l : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk l),
      L.app (SegalGamma.mk m) ≫ Z.levelMap f = X.levelMap f ≫ L.app (SegalGamma.mk l) :=
    fun f ↦ (L.naturality f).symm
  refine ⟨hunit, fun C C' Q e ↦ Object.map L₂ (c.objProd e), ?_,
    fun C C' Q D D' Q' eC eD M M' R e ↦ Object.map (mapHom L₂ _ _) (c.bimoduleProd e), ?_,
    fun C C' Q D D' Q' eC eD M N M' N' R S eM eN F F' H h ↦
      Object.map (mapHom (mapHom L₂ _ _) _ _) (c.functorProd h), ?_, ?_⟩
  · intro C C' Q e
    obtain ⟨e₁, e₂, e₃⟩ := c.faces_objProd e
    exact ⟨(congrArg (fun G ↦ Object.map G (c.objProd e)) (nat _)).trans (congrArg _ e₁),
      (congrArg (fun G ↦ Object.map G (c.objProd e)) (nat _)).trans (congrArg _ e₂),
      (congrArg (fun G ↦ Object.map G (c.objProd e)) (nat _)).trans (congrArg _ e₃)⟩
  · intro C C' Q D D' Q' eC eD M M' R e
    obtain ⟨e₁, e₂, e₃⟩ := c.faces_bimoduleProd e
    exact ⟨(congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd e).1) (nat _)).trans
        (congrArg (mapCell₁ L₁) e₁),
      (congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd e).1) (nat _)).trans
        (congrArg (mapCell₁ L₁) e₂),
      (congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd e).1) (nat _)).trans
        (congrArg (mapCell₁ L₁) e₃)⟩
  · intro C C' Q D D' Q' eC eD M N M' N' R S eM eN F F' H h
    obtain ⟨e₁, e₂, e₃⟩ := c.faces_functorProd h
    exact ⟨(congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd h))) (nat _)).trans
        (congrArg (mapCell₂ L₁) e₁),
      (congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd h))) (nat _)).trans
        (congrArg (mapCell₂ L₁) e₂),
      (congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd h))) (nat _)).trans
        (congrArg (mapCell₂ L₁) e₃)⟩
  · intro C C' Q D D' Q' eC eD M N M' N' R S eM eN F G F' G' H K h h' η η' ζ hζ
    obtain ⟨ω, e₁, e₂, e₃⟩ := c.exists_externalTransformation h h' η η' ζ hζ
    exact ⟨Object.map (mapHom (mapHom (mapHom L₂ _ _) _ _) _ _) ω,
      Object.map (mapHom (mapHom (mapHom L₁ _ _) _ _) _ _) (A.transformation ζ),
      (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (nat _)).trans (congrArg (mapCell₃ L₁) e₁),
      (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (nat _)).trans (congrArg (mapCell₃ L₁) e₂),
      (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (nat _)).trans (congrArg (mapCell₃ L₁) e₃), rfl⟩

end TensorMoritaCells

end Canon

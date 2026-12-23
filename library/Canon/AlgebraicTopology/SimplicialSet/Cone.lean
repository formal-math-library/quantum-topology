import Canon.AlgebraicTopology.SimplicialSet.Subdivision

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

namespace Augmented

/-- The inclusion `X ⟶ X ⋆ Y` of the left factor of the join of presheaves on `Δ₊`, given a point
`y` of `Y` in degree `−1`: `x ↦ (x, y)`, through the Kan extension unit at `(a, ⦋-1⦌)` and the
unitor `a ⊕ ⦋-1⦌ = a`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144; Riehl, Complicial
sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak complicial sets I,
arXiv:math/0604414.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def presheafJoinInl (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (y : Y.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) : X ⟶ presheafJoin.obj (X, Y) where
  app a := ↾fun x ↦ (presheafJoin.obj (X, Y)).map (ρ_ a).hom
    (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y))).app
      (a, 𝟙_ _) ((x, y) : X.obj a × Y.obj (𝟙_ _)))
  naturality a a' f := by
    ext x
    have h := NatTrans.naturality_apply
      ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ _).obj (X, Y)))
      ((f, 𝟙 (𝟙_ AugmentedSimplexCategoryᵒᵖ)) : (a, 𝟙_ _) ⟶ (a', 𝟙_ _))
      ((x, y) : X.obj a × Y.obj (𝟙_ _))
    dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
      externalProductBifunctor_obj_obj, externalProductBifunctor_obj_map, types_comp_apply,
      Functor.comp_map, tensor_map, TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk] at h ⊢
    simp only [CategoryTheory.Functor.map_id, whiskerLeft_id, tensorHom_id,
      ConcreteCategory.id_apply] at h
    erw [h, ← CategoryTheory.Functor.map_comp_apply, ← CategoryTheory.Functor.map_comp_apply,
      rightUnitor_naturality]

/-- The inclusion `Y ⟶ X ⋆ Y` of the right factor of the join of presheaves on `Δ₊`, given a
point `x` of `X` in degree `−1`: `y ↦ (x, y)`, through the Kan extension unit at `(⦋-1⦌, b)` and
the unitor `⦋-1⦌ ⊕ b = b`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144; Riehl, Complicial
sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak complicial sets I,
arXiv:math/0604414.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def presheafJoinInr (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (x : X.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) : Y ⟶ presheafJoin.obj (X, Y) where
  app b := ↾fun y ↦ (presheafJoin.obj (X, Y)).map (λ_ b).hom
    (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y))).app
      (𝟙_ _, b) ((x, y) : X.obj (𝟙_ _) × Y.obj b))
  naturality b b' g := by
    ext y
    have h := NatTrans.naturality_apply
      ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ _).obj (X, Y)))
      ((𝟙 (𝟙_ AugmentedSimplexCategoryᵒᵖ), g) : (𝟙_ _, b) ⟶ (𝟙_ _, b'))
      ((x, y) : X.obj (𝟙_ _) × Y.obj b)
    dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
      externalProductBifunctor_obj_obj, externalProductBifunctor_obj_map, types_comp_apply,
      Functor.comp_map, tensor_map, TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk] at h ⊢
    simp only [CategoryTheory.Functor.map_id, id_whiskerRight, id_tensorHom,
      ConcreteCategory.id_apply] at h
    erw [h, ← CategoryTheory.Functor.map_comp_apply, ← CategoryTheory.Functor.map_comp_apply,
      leftUnitor_naturality]

end Augmented

/-- The left cone `K^◁ = Δ⁰ ⋆ K` of a simplicial set `K`: the join of a point with `K`, the point
first. Its cone point `−∞` is `leftConePoint`; that `−∞` is initial is not claimed here.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def leftCone (K : SSet.{u}) : SSet.{u} := join.obj (Δ[0], K)

/-- The right cone `K^▷ = K ⋆ Δ⁰` of a simplicial set `K`: the join of `K` with a point, the
point last. Its cone point `∞` is `rightConePoint`; that `∞` is final is not claimed here.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def rightCone (K : SSet.{u}) : SSet.{u} := join.obj (K, Δ[0])

/-- The left cone `K ↦ K^◁ = Δ⁰ ⋆ K` as a functor; its `obj K` is `leftCone K` by `rfl`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def leftConeFunctor : SSet.{u} ⥤ SSet.{u} :=
  Functor.prod' ((Functor.const _).obj Δ[0]) (𝟭 _) ⋙ join

/-- The right cone `K ↦ K^▷ = K ⋆ Δ⁰` as a functor; its `obj K` is `rightCone K` by `rfl`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def rightConeFunctor : SSet.{u} ⥤ SSet.{u} :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj Δ[0]) ⋙ join

/-- The trivial augmentation of `K`, read as a presheaf on `Δ₊` (a point in degree `−1`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144; Riehl, Complicial
sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak complicial sets I,
arXiv:math/0604414.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable abbrev trivAugmentationPresheaf (K : SSet.{u}) :
    AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation (Type u)).obj K)

/-- A map of simplicial sets, between the trivial augmentations read as presheaves on `Δ₊`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144; Riehl, Complicial
sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak complicial sets I,
arXiv:math/0604414.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable abbrev trivAugmentationPresheafMap {K K' : SSet.{u}} (f : K ⟶ K') :
    trivAugmentationPresheaf K ⟶ trivAugmentationPresheaf K' :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.map
    ((SimplicialObject.trivAugmentation (Type u)).map f)

/-- The point of a trivially augmented simplicial set in degree `−1`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144; Riehl, Complicial
sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak complicial sets I,
arXiv:math/0604414.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def trivAugmentationPt (K : SSet.{u}) :
    (trivAugmentationPresheaf K).obj (𝟙_ AugmentedSimplexCategoryᵒᵖ) :=
  Limits.Types.terminalIso.inv PUnit.unit

/-- A trivially augmented simplicial set has at most one point in degree `−1` (and
`trivAugmentationPt` is one).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144; Riehl, Complicial
sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak complicial sets I,
arXiv:math/0604414.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
instance (K : SSet.{u}) :
    Subsingleton ((trivAugmentationPresheaf K).obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) :=
  ⟨fun _ _ ↦ Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)⟩

/-- The cone point `−∞ : Δ⁰ ⟶ K^◁`, natural in `K`: the inclusion of the first join factor.
That `−∞` is an initial vertex of `K^◁` is not claimed here.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def leftConePoint : (Functor.const SSet.{u}).obj Δ[0] ⟶ leftConeFunctor where
  app K := Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op
    (Augmented.presheafJoinInl (trivAugmentationPresheaf Δ[0]) (trivAugmentationPresheaf K)
      (trivAugmentationPt K))
  naturality K L f := by
    have key {X X' Y Y' : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} (φ : X ⟶ X') (ψ : Y ⟶ Y')
        (y : Y.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (y' : Y'.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ))
        (hy : ψ.app _ y = y') :
        φ ≫ Augmented.presheafJoinInl X' Y' y' =
          Augmented.presheafJoinInl X Y y ≫
            Augmented.presheafJoin.map ((φ, ψ) : (X, Y) ⟶ (X', Y')) := by
      subst hy
      ext a x
      have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom (NatTrans.congr_app
        ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
          ((externalProductBifunctor _ _ _).map ((φ, ψ) : (X, Y) ⟶ (X', Y')))) (a, 𝟙_ _)))
      dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
        externalProductBifunctor_obj_obj, Functor.id_map, NatTrans.comp_app, types_comp_apply,
        Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
        TypeCat.Fun.toFun_apply] at h ⊢
      erw [NatTrans.naturality_apply]
      exact congrArg _ h
    have hφ : trivAugmentationPresheafMap (𝟙 Δ[0]) = 𝟙 _ := by
      simp only [trivAugmentationPresheafMap, CategoryTheory.Functor.map_id]
    have h := key (trivAugmentationPresheafMap (𝟙 Δ[0])) (trivAugmentationPresheafMap f)
      (trivAugmentationPt K) (trivAugmentationPt L) (Subsingleton.elim _ _)
    refine (Category.id_comp _).trans
      (congrArg (Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op) (Eq.trans ?_ h))
    rw [hφ, Category.id_comp]

/-- The cone point `∞ : Δ⁰ ⟶ K^▷`, natural in `K`: the inclusion of the second join factor.
That `∞` is a final vertex of `K^▷` is not claimed here.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def rightConePoint : (Functor.const SSet.{u}).obj Δ[0] ⟶ rightConeFunctor where
  app K := Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op
    (Augmented.presheafJoinInr (trivAugmentationPresheaf K) (trivAugmentationPresheaf Δ[0])
      (trivAugmentationPt K))
  naturality K L f := by
    have key {X X' Y Y' : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} (φ : X ⟶ X') (ψ : Y ⟶ Y')
        (x : X.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (x' : X'.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ))
        (hx : φ.app _ x = x') :
        ψ ≫ Augmented.presheafJoinInr X' Y' x' =
          Augmented.presheafJoinInr X Y x ≫
            Augmented.presheafJoin.map ((φ, ψ) : (X, Y) ⟶ (X', Y')) := by
      subst hx
      ext b y
      have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom (NatTrans.congr_app
        ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
          ((externalProductBifunctor _ _ _).map ((φ, ψ) : (X, Y) ⟶ (X', Y')))) (𝟙_ _, b)))
      dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
        externalProductBifunctor_obj_obj, Functor.id_map, NatTrans.comp_app, types_comp_apply,
        Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
        TypeCat.Fun.toFun_apply] at h ⊢
      erw [NatTrans.naturality_apply]
      exact congrArg _ h
    have hφ : trivAugmentationPresheafMap (𝟙 Δ[0]) = 𝟙 _ := by
      simp only [trivAugmentationPresheafMap, CategoryTheory.Functor.map_id]
    have h := key (trivAugmentationPresheafMap f) (trivAugmentationPresheafMap (𝟙 Δ[0]))
      (trivAugmentationPt K) (trivAugmentationPt L) (Subsingleton.elim _ _)
    refine (Category.id_comp _).trans
      (congrArg (Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op) (Eq.trans ?_ h))
    rw [hφ, Category.id_comp]

/-- The base inclusion `K ⟶ K^◁`, natural in `K`: the inclusion of the second join factor.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def leftConeIncl : 𝟭 SSet.{u} ⟶ leftConeFunctor where
  app K := Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op
    (Augmented.presheafJoinInr (trivAugmentationPresheaf Δ[0]) (trivAugmentationPresheaf K)
      (trivAugmentationPt Δ[0]))
  naturality _ _ f := by
    have key {X X' Y Y' : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} (φ : X ⟶ X') (ψ : Y ⟶ Y')
        (x : X.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (x' : X'.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ))
        (hx : φ.app _ x = x') :
        ψ ≫ Augmented.presheafJoinInr X' Y' x' =
          Augmented.presheafJoinInr X Y x ≫
            Augmented.presheafJoin.map ((φ, ψ) : (X, Y) ⟶ (X', Y')) := by
      subst hx
      ext b y
      have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom (NatTrans.congr_app
        ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
          ((externalProductBifunctor _ _ _).map ((φ, ψ) : (X, Y) ⟶ (X', Y')))) (𝟙_ _, b)))
      dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
        externalProductBifunctor_obj_obj, Functor.id_map, NatTrans.comp_app, types_comp_apply,
        Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
        TypeCat.Fun.toFun_apply] at h ⊢
      erw [NatTrans.naturality_apply]
      exact congrArg _ h
    exact congrArg (Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op)
      (key (trivAugmentationPresheafMap (𝟙 Δ[0])) (trivAugmentationPresheafMap f) _ _
        (Subsingleton.elim _ _))

/-- The base inclusion `K ⟶ K^▷`, natural in `K`: the inclusion of the first join factor.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.3.
See more: Groth, A short course on ∞-categories, Examples 2.14(i).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
noncomputable def rightConeIncl : 𝟭 SSet.{u} ⟶ rightConeFunctor where
  app K := Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op
    (Augmented.presheafJoinInl (trivAugmentationPresheaf K) (trivAugmentationPresheaf Δ[0])
      (trivAugmentationPt Δ[0]))
  naturality _ _ f := by
    have key {X X' Y Y' : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} (φ : X ⟶ X') (ψ : Y ⟶ Y')
        (y : Y.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (y' : Y'.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ))
        (hy : ψ.app _ y = y') :
        φ ≫ Augmented.presheafJoinInl X' Y' y' =
          Augmented.presheafJoinInl X Y y ≫
            Augmented.presheafJoin.map ((φ, ψ) : (X, Y) ⟶ (X', Y')) := by
      subst hy
      ext a x
      have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom (NatTrans.congr_app
        ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
          ((externalProductBifunctor _ _ _).map ((φ, ψ) : (X, Y) ⟶ (X', Y')))) (a, 𝟙_ _)))
      dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
        externalProductBifunctor_obj_obj, Functor.id_map, NatTrans.comp_app, types_comp_apply,
        Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
        TypeCat.Fun.toFun_apply] at h ⊢
      erw [NatTrans.naturality_apply]
      exact congrArg _ h
    exact congrArg (Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op)
      (key (trivAugmentationPresheafMap f) (trivAugmentationPresheafMap (𝟙 Δ[0])) _ _
        (Subsingleton.elim _ _))

end SSet

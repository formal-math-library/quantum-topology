import Canon.AlgebraicTopology.Quasicategory.Stable.SimplicialFiltration

universe u u'

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace SSet

/-- `t[0]` is the cone shift: `(t[0]Y)_m = Y_{m+1}` (`Δ^0 ⋆ Δ^m = Δ^{m+1}`).
Catches a join without the `+1` (`[n] ⋆ [m] = [n + m]`).
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem joinTranslation_zero_obj (Y : SSet.{u}) (m : ℕ) :
    ((joinTranslation.obj (op ⦋0⦌)).obj Y).obj (op ⦋m⦌) = Y.obj (op ⦋m + 1⦌) := by
  show Y.obj (op (SimplexCategory.mk (0 + m + 1))) = _
  rw [Nat.zero_add]

/-- In the `X`-direction the faces of `t[0]Y` skip the cone point: `d₀` on the `1`-simplices of
`t[0]Y` (the `2`-simplices of `Y`) is `d₁` of `Y`, not `d₀`.
Catches the join on the other side (`[m]` placed first).
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem joinTranslation_zero_map_δ_zero (Y : SSet.{u}) :
    ((joinTranslation.obj (op ⦋0⦌)).obj Y).map (SimplexCategory.δ (n := 0) 0).op =
      Y.map (SimplexCategory.δ (n := 1) 1).op := by
  have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (n := 0) 0) =
      SimplexCategory.δ (n := 1) 1 :=
    SimplexCategory.Hom.ext_one_left _ _
  exact congrArg (fun g => Y.map (Quiver.Hom.op g)) h

/-- In the simplicial direction `[n]`, the face `d₀ : t[1]Y → t[0]Y` is `d₀` of `Y` on the
`2`-simplices (the `0`-simplices of `t[1]Y`): it drops the first vertex of `Δ^1`.
Catches `Δ^n` oriented backwards (`d₁` in place of `d₀`).
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem joinTranslation_map_δ_zero_app (Y : SSet.{u}) :
    ((joinTranslation.map (SimplexCategory.δ (n := 0) 0).op).app Y).app (op ⦋0⦌) =
      Y.map (SimplexCategory.δ (n := 1) 0).op := by
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (n := 0) 0) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (n := 1) 0 :=
    SimplexCategory.Hom.ext_one_left _ _
  exact congrArg (fun g => Y.map (Quiver.Hom.op g)) h

/-- `t[0]Y → Y` sends a vertex of `t[0]Y` (an edge of `Y`) to its target.
Catches restriction along the cone point instead of `[m] → [n] ⋆ [m]`.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem translationToSelf_zero_app_zero (Y : SSet.{u}) :
    ((translationToSelf ⦋0⦌).app Y).app (op ⦋0⦌) = Y.map (SimplexCategory.δ (n := 0) 0).op := by
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (n := 0) 0 :=
    SimplexCategory.Hom.ext_zero_left _ _
  exact congrArg (fun g => Y.map (Quiver.Hom.op g)) h

/-- `t[1]Y → Y` sends a vertex of `t[1]Y` (a `2`-simplex of `Y`) to its last vertex.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem translationToSelf_one_app_zero (Y : SSet.{u}) :
    ((translationToSelf ⦋1⦌).app Y).app (op ⦋0⦌) =
      Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op := by
  have h : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ = SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 :=
    SimplexCategory.Hom.ext_zero_left _ _
  exact congrArg (fun g => Y.map (Quiver.Hom.op g)) h

/-- `t[1]Y → Y_1` sends a vertex of `t[1]Y` (a `2`-simplex of `Y`) to its face on `{0, 1}`,
i.e. `d₂`, not a degenerate edge.
Catches a degenerate edge in place of the face `d₂`.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem translationToConst_one_app_zero (Y : SSet.{u}) :
    ((translationToConst ⦋1⦌).app Y).app (op ⦋0⦌) = Y.map (SimplexCategory.δ (n := 1) 2).op := by
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (n := 1) 2 :=
    SimplexCategory.Hom.ext_one_left _ _
  exact congrArg (fun g => Y.map (Quiver.Hom.op g)) h

/-- `t[0]Y → Y_0` sends an edge of `t[0]Y` (a `2`-simplex of `Y`) to its first vertex, the cone
point.
Catches restriction along the second factor in place of the first.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem translationToConst_zero_app_one (Y : SSet.{u}) :
    ((translationToConst ⦋0⦌).app Y).app (op ⦋1⦌) =
      Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op := by
  have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ = SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _
  exact congrArg (fun g => Y.map (Quiver.Hom.op g)) h

end SSet

namespace CategoryTheory.SimplicialCategory

/-- The vertices of `Map_{T[0]C}(x, y)` are the edges of `Map_C(x, y)`.
Catches `T[n]C` transported along `t[n+1]`.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem translation_zero_hom_obj_zero (C : Type u') [EnrichedCategory SSet.{u} C] (X Y : C) :
    (EnrichedCategory.Hom (V := SSet.{u}) (C := Translation ⦋0⦌ C) X Y).obj (op ⦋0⦌) =
      (EnrichedCategory.Hom (V := SSet.{u}) (C := C) X Y).obj (op ⦋1⦌) :=
  rfl

/-- Composition in `T[n]C` is `t[n]` applied to composition in `C` (`t[n]` preserves products on
the nose).
Catches an off-by-one transport or a non-identity product comparison.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem translation_eComp (n : SimplexCategory) (C : Type u') [EnrichedCategory SSet.{u} C]
    (X Y Z : C) :
    eComp SSet.{u} (C := Translation n C) X Y Z =
      (SSet.joinTranslation.obj (op n)).map (eComp SSet.{u} X Y Z) :=
  (TransportEnrichment.eComp_eq (F := SSet.joinTranslation.{u}.obj (op n)) (C := C) X Y Z).trans
    (Category.id_comp _)

/-- The face `d₀ : T[1]C → T[0]C` of `T•C` on mapping spaces, at the vertices: `d₀` of `Map_C(x, y)`
on its `2`-simplices.
Catches the simplicial direction of `T•C` reversed.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem simplicialTranslation_hom_map_δ_zero (C : Type u') [EnrichedCategory SSet.{u} C]
    (X Y : C) :
    ((EnrichedCategory.Hom (V := SimplexCategoryᵒᵖ ⥤ SSet.{u}) (C := SimplicialTranslation C)
        X Y).map (SimplexCategory.δ (n := 0) 0).op).app (op ⦋0⦌) =
      (EnrichedCategory.Hom (V := SSet.{u}) (C := C) X Y).map
        (SimplexCategory.δ (n := 1) 0).op :=
  SSet.joinTranslation_map_δ_zero_app _

/-- Level `n` of `T•C` is `T[n]C`, composition included.
Catches a `T•C` whose levels are not the `T[n]C`.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem simplicialTranslation_eComp_app (n : SimplexCategory) (C : Type u')
    [EnrichedCategory SSet.{u} C] (X Y Z : C) :
    (eComp (SimplexCategoryᵒᵖ ⥤ SSet.{u}) (C := SimplicialTranslation C) X Y Z).app (op n) =
      eComp SSet.{u} (C := Translation n C) X Y Z :=
  rfl

/-- The vertices of `Map_{C_1}(x, y)` are the `1`-simplices of `Map_C(x, y)`.
Catches `C_n` built from the `(n+1)`-simplices (a dimension shift off by one).
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem level_one_hom_obj_zero (C : Type u') [EnrichedCategory SSet.{u} C] (X Y : C) :
    (EnrichedCategory.Hom (V := SSet.{u}) (C := DiscreteLevel ⦋1⦌ C) X Y).obj (op ⦋0⦌) =
      (EnrichedCategory.Hom (V := SSet.{u}) (C := C) X Y).obj (op ⦋1⦌) :=
  rfl

/-- `Map_{C_n}(x, y)` is constant in the simplicial direction: every structure map is the
identity, so `C_n` is a discrete simplicial category.
Catches `C_n` with mapping spaces `Map_C(x, y)` itself (`C` in place of `C_n`).
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem level_hom_map (n : SimplexCategory) (C : Type u') [EnrichedCategory SSet.{u} C]
    (X Y : C) {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') :
    (EnrichedCategory.Hom (V := SSet.{u}) (C := DiscreteLevel n C) X Y).map f = 𝟙 _ :=
  rfl

/-- Composition in `C_n` is, in every simplicial degree, composition of `n`-simplices in `C`.
Catches an off-by-one transport or a non-identity product comparison.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem level_eComp_app (n : SimplexCategory) (C : Type u') [EnrichedCategory SSet.{u} C]
    (X Y Z : C) (m : SimplexCategoryᵒᵖ) :
    (eComp SSet.{u} (C := DiscreteLevel n C) X Y Z).app m = (eComp SSet.{u} X Y Z).app (op n) :=
  (congrArg (fun t => NatTrans.app t m)
    (TransportEnrichment.eComp_eq (F := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op n) ⋙
      Functor.const SimplexCategoryᵒᵖ) (C := C) X Y Z)).trans rfl

/-- The face `d₀ : C_1 → C_0` of `C•` on mapping spaces, at the vertices: `d₀` of `Map_C(x, y)`
on its `1`-simplices (an edge goes to its target).
Catches the simplicial direction of `C•` reversed.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem simplicialLevel_hom_map_δ_zero (C : Type u') [EnrichedCategory SSet.{u} C] (X Y : C) :
    ((EnrichedCategory.Hom (V := SimplexCategoryᵒᵖ ⥤ SSet.{u}) (C := SimplicialLevel C)
        X Y).map (SimplexCategory.δ (n := 0) 0).op).app (op ⦋0⦌) =
      (EnrichedCategory.Hom (V := SSet.{u}) (C := C) X Y).map
        (SimplexCategory.δ (n := 0) 0).op :=
  rfl

/-- Level `n` of `C•` is `C_n`, composition included.
Catches a `C•` whose levels are not the `C_n`.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
theorem simplicialLevel_eComp_app (n : SimplexCategory) (C : Type u')
    [EnrichedCategory SSet.{u} C] (X Y Z : C) :
    (eComp (SimplexCategoryᵒᵖ ⥤ SSet.{u}) (C := SimplicialLevel C) X Y Z).app (op n) =
      eComp SSet.{u} (C := DiscreteLevel n C) X Y Z :=
  rfl

end CategoryTheory.SimplicialCategory

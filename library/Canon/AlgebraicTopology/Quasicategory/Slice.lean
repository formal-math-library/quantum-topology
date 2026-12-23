import Canon.AlgebraicTopology.SimplicialSet.Marked
import Canon.AlgebraicTopology.SimplicialSet.Subdivision
/-!
# Joins, slices and décalage

The inclusions of two simplicial sets into their join, Joyal's slices, the modified join of
simplicial sets and of marked ones, and its right adjoints.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion)

namespace SSet

set_option quotPrecheck false in
/-- `X` trivially augmented, as a presheaf on `Δ₊`. -/
local notation "⟪" X "⟫" => equivAugmentedSimplicialObject.inverse.obj
  ((SimplicialObject.trivAugmentation _).obj X)
set_option quotPrecheck false in
/-- `X` augmented by `π₀ X`, as a presheaf on `Δ₊`. -/
local notation "⟪" X "⟫₀" => equivAugmentedSimplicialObject.inverse.obj (augmentπ₀.obj X)

/-- The structure map `P_a × Q_b → (P ⋆ Q)_{a ⊕ b}` of the join of presheaves on `Δ₊`: the
`(a, b)` component of the unit of the left Kan extension along the ordinal sum.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.2.8.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli,
Model structures for (∞,n)-categories, arXiv:1809.10621; Riehl–Verity, The 2-category theory of
quasi-categories, arXiv:1306.5144, Definitions 2.4.1, 2.4.2.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 3.4.14.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Riehl, Verity, The
2-category theory of quasi-categories, arXiv:1306.5144.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions 2.4.1
and 2.4.2; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak
complicial sets I, arXiv:math/0604414.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
noncomputable def Augmented.presheafJoinι (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (a b : AugmentedSimplexCategoryᵒᵖ) :=
  ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app
    ((externalProductBifunctor _ _ _).obj (P, Q))).app (a, b)

/-- The inclusion `X ⟶ X ⋆ Y`, natural in `Y`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.2.8.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli,
Model structures for (∞,n)-categories, arXiv:1809.10621; Riehl–Verity, The 2-category theory of
quasi-categories, arXiv:1306.5144, Definitions 2.4.1, 2.4.2.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 3.4.14.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.4.1, Definition 2.4.5,
§2.4.8; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, 6.1.9.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions 2.4.1
and 2.4.2; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak
complicial sets I, arXiv:math/0604414.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
noncomputable def joinInl (X : SSet.{u}) :
    (Functor.const SSet.{u}).obj X ⟶ Prod.sectR X SSet.{u} ⋙ join where
  app Y :=
    { app n := ↾fun x ↦ Augmented.presheafJoinι ⟪X⟫ ⟪Y⟫ (op (WithInitial.of n.unop))
        (op WithInitial.star) (x, Types.terminalIso.inv PUnit.unit)
      naturality n m θ := by
        ext x
        refine Eq.trans ?_ (NatTrans.naturality_apply ((Functor.lanUnit (tensor _)).app
          ((externalProductBifunctor _ _ _).obj (⟪X⟫, ⟪Y⟫)))
            (((inclusion.op.map θ, 𝟙 _)) : (op (WithInitial.of n.unop), op WithInitial.star) ⟶
              (op (WithInitial.of m.unop), op WithInitial.star)) _)
        exact congrArg (fun z ↦ Augmented.presheafJoinι ⟪X⟫ ⟪Y⟫ _ _ z)
          (Prod.ext rfl (Functor.map_id_apply ⟪Y⟫ _ _).symm) }
  naturality Y Y' g := by
    ext n x
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Functor.lanUnit (tensor _)).naturality ((externalProductBifunctor _ _ _).map
        ((equivAugmentedSimplicialObject.inverse.map ((SimplicialObject.trivAugmentation _).map
          (𝟙 X)), equivAugmentedSimplicialObject.inverse.map
            ((SimplicialObject.trivAugmentation _).map g)) :
              (⟪X⟫, ⟪Y⟫) ⟶ (⟪X⟫, ⟪Y'⟫))))
      (op (WithInitial.of n.unop), op WithInitial.star)) _)
    exact congrArg (fun z ↦ Augmented.presheafJoinι ⟪X⟫ ⟪Y'⟫ _ _ z)
      (Prod.ext rfl (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)))

/-- The inclusion `Y ⟶ X ⋆ Y`, natural in `X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.2.8.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Ozornova–Rovelli,
Model structures for (∞,n)-categories, arXiv:1809.10621; Riehl–Verity, The 2-category theory of
quasi-categories, arXiv:1306.5144, Definitions 2.4.1, 2.4.2.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 3.4.14.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.4.1, Definition 2.4.5,
§2.4.8; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, 6.1.9.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions 2.4.1
and 2.4.2; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak
complicial sets I, arXiv:math/0604414.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
noncomputable def joinInr (Y : SSet.{u}) :
    (Functor.const SSet.{u}).obj Y ⟶ Prod.sectL SSet.{u} Y ⋙ join where
  app X :=
    { app n := ↾fun y ↦ Augmented.presheafJoinι ⟪X⟫ ⟪Y⟫ (op WithInitial.star)
        (op (WithInitial.of n.unop)) (Types.terminalIso.inv PUnit.unit, y)
      naturality n m θ := by
        ext y
        refine Eq.trans ?_ (NatTrans.naturality_apply ((Functor.lanUnit (tensor _)).app
          ((externalProductBifunctor _ _ _).obj (⟪X⟫, ⟪Y⟫)))
            (((𝟙 _, inclusion.op.map θ)) : (op WithInitial.star, op (WithInitial.of n.unop)) ⟶
              (op WithInitial.star, op (WithInitial.of m.unop))) _)
        exact congrArg (fun z ↦ Augmented.presheafJoinι ⟪X⟫ ⟪Y⟫ _ _ z)
          (Prod.ext (Functor.map_id_apply ⟪X⟫ _ _).symm rfl) }
  naturality X X' g := by
    ext n y
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Functor.lanUnit (tensor _)).naturality ((externalProductBifunctor _ _ _).map
        ((equivAugmentedSimplicialObject.inverse.map ((SimplicialObject.trivAugmentation _).map
          g), equivAugmentedSimplicialObject.inverse.map
            ((SimplicialObject.trivAugmentation _).map (𝟙 Y))) :
              (⟪X⟫, ⟪Y⟫) ⟶ (⟪X'⟫, ⟪Y⟫))))
      (op WithInitial.star, op (WithInitial.of n.unop))) _)
    exact congrArg (fun z ↦ Augmented.presheafJoinι ⟪X'⟫ ⟪Y⟫ _ _ z)
      (Prod.ext (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)) rfl)

/-- Joyal's slice `f/A` of `f : X ⟶ A` (cones under `f`): its `n`-simplices are the maps
`X ⋆ Δⁿ ⟶ A` restricting to `f` along `X ⟶ X ⋆ Δⁿ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.2.8.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions 2.4.1,
2.4.2; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 3.4.14.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.4.1, Definition 2.4.5,
§2.4.8; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, 6.1.9.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions 2.4.1
and 2.4.2; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak
complicial sets I, arXiv:math/0604414.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
noncomputable def coslice {X A : SSet.{u}} (f : X ⟶ A) : SSet.{u} :=
  Subcomplex.toSSet (X := (stdSimplex ⋙ Prod.sectR X SSet.{u} ⋙ join).op ⋙ yoneda.obj A)
    { obj n := {g | (joinInl X).app (stdSimplex.obj n.unop) ≫ g = f}
      map θ g hg := (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ g)
        (((joinInl X).naturality (stdSimplex.map θ.unop)).symm.trans (Category.id_comp _))).trans
          hg }

/-- Joyal's slice `A/f` of `f : X ⟶ A` (cones over `f`): its `n`-simplices are the maps
`Δⁿ ⋆ X ⟶ A` restricting to `f` along `X ⟶ Δⁿ ⋆ X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.2.8.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions 2.4.1,
2.4.2; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 3.4.14.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.4.1, Definition 2.4.5,
§2.4.8; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, 6.1.9.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions 2.4.1
and 2.4.2; Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Verity, Weak
complicial sets I, arXiv:math/0604414.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
noncomputable def slice {X A : SSet.{u}} (f : X ⟶ A) : SSet.{u} :=
  Subcomplex.toSSet (X := (stdSimplex ⋙ Prod.sectL SSet.{u} X ⋙ join).op ⋙ yoneda.obj A)
    { obj n := {g | (joinInr X).app (stdSimplex.obj n.unop) ≫ g = f}
      map θ g hg := (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ g)
        (((joinInr X).naturality (stdSimplex.map θ.unop)).symm.trans (Category.id_comp _))).trans
          hg }

/-- The modified join `X ⋆′ Y`: augment both factors by their path components, join, and
forget the augmentation; `X ⋆′ ∅ = ∅`.
Original citation: Riehl, Categorical Homotopy Theory, §17.5.
See more: Ehlers, Porter, Joins for (Augmented) Simplicial Sets, arXiv:math/9904039, Definitions
2(iii) and 3(i); Verity, Weak complicial sets I, arXiv:math/0604414, §3.1.
Catalogue: ht-con-the-modified-join-bifunctor-on-simplicial-sets-and-its-marke. -/
noncomputable def modifiedJoin : SSet.{u} × SSet.{u} ⥤ SSet.{u} :=
  (augmentπ₀.prod augmentπ₀) ⋙ Augmented.join ⋙ SimplicialObject.Augmented.drop

/-- The modified join of marked simplicial sets: an edge of `X ⋆′ Y` is marked iff it is
degenerate or comes from a marked edge of `X` or of `Y`.
Original citation: Riehl, Categorical Homotopy Theory, §17.5.
See more: Ehlers, Porter, Joins for (Augmented) Simplicial Sets, arXiv:math/9904039, Definitions
2(iii) and 3(i); Verity, Weak complicial sets I, arXiv:math/0604414, §3.1.
Catalogue: ht-con-the-modified-join-bifunctor-on-simplicial-sets-and-its-marke. -/
noncomputable def Marked.modifiedJoin : Marked.{u} × Marked.{u} ⥤ Marked.{u} where
  obj K :=
    { toSSet := SSet.modifiedJoin.obj (K.1.toSSet, K.2.toSSet)
      marked := {e | e ∈ (SSet.modifiedJoin.obj (K.1.toSSet, K.2.toSSet)).degenerate 1 ∨
        (∃ x ∈ K.1.marked, ∃ c,
          Augmented.presheafJoinι ⟪K.1.toSSet⟫₀ ⟪K.2.toSSet⟫₀
            (op (WithInitial.of ⦋1⦌)) (op WithInitial.star) (x, c) = e) ∨
        ∃ y ∈ K.2.marked, ∃ c,
          Augmented.presheafJoinι ⟪K.1.toSSet⟫₀ ⟪K.2.toSSet⟫₀
            (op WithInitial.star) (op (WithInitial.of ⦋1⦌)) (c, y) = e}
      degenerate_subset _ h := Or.inl h }
  map {K L} f := ⟨SSet.modifiedJoin.map (f.1.hom, f.2.hom), by
    have key := fun j p ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).naturality
        ((externalProductBifunctor _ _ _).map
          ((equivAugmentedSimplicialObject.inverse.map (augmentπ₀.map f.1.hom),
            equivAugmentedSimplicialObject.inverse.map (augmentπ₀.map f.2.hom)) :
              (⟪K.1.toSSet⟫₀, ⟪K.2.toSSet⟫₀) ⟶
                (⟪L.1.toSSet⟫₀, ⟪L.2.toSSet⟫₀)))) j) p
    rintro _ (h | ⟨x, hx, c, rfl⟩ | ⟨y, hy, c, rfl⟩)
    · exact Or.inl (degenerate_app_apply h _)
    · exact Or.inr (Or.inl ⟨_, f.1.map_marked x hx, mapπ₀ f.2.hom c,
        (key (op (WithInitial.of ⦋1⦌), op WithInitial.star) (x, c))⟩)
    · exact Or.inr (Or.inr ⟨_, f.2.map_marked y hy, mapπ₀ f.1.hom c,
        (key (op WithInitial.star, op (WithInitial.of ⦋1⦌)) (c, y))⟩)⟩
  map_id K := Marked.Hom.ext (SSet.modifiedJoin.map_id (K.1.toSSet, K.2.toSSet))
  map_comp {K L M} f g := Marked.Hom.ext
    (SSet.modifiedJoin.map_comp (X := (K.1.toSSet, K.2.toSSet))
      (Y := (L.1.toSSet, L.2.toSSet)) (Z := (M.1.toSSet, M.2.toSSet)) (f.1.hom, f.2.hom)
        (g.1.hom, g.2.hom))

/-- The décalage `dec_l((Δⁿ)♭, −)`, right adjoint to `(Δⁿ)♭ ⋆′ −`: `k`-simplices
the maps `(Δⁿ)♭ ⋆′ (Δᵏ)♭ ⟶ X`, marked edges the degenerate ones and the maps
`(Δⁿ)♭ ⋆′ (Δ¹)♯ ⟶ X`.
Original citation: Riehl, Categorical Homotopy Theory, §17.5.
See more: Ehlers, Porter, Joins for (Augmented) Simplicial Sets, arXiv:math/9904039, Definitions
2(iii) and 3(i); Verity, Weak complicial sets I, arXiv:math/0604414, §3.1.
Catalogue: ht-con-d-calage. -/
noncomputable def Marked.decalageLeft (n : ℕ) : Marked.{u} ⥤ Marked.{u} where
  obj X :=
    { toSSet := (stdSimplex ⋙ Marked.flatFunctor ⋙ Prod.sectR (Marked.flat Δ[n]) Marked.{u} ⋙
        Marked.modifiedJoin).op ⋙ yoneda.obj X
      marked := {α | α ∈ degenerate _ 1 ∨
        ∀ e ∈ (Marked.modifiedJoin.obj (Marked.flat Δ[n], Marked.sharp Δ[1])).marked,
          (Marked.Hom.hom (X := Marked.modifiedJoin.obj (Marked.flat Δ[n], Marked.flat Δ[1]))
            α).app _ e ∈ X.marked}
      degenerate_subset _ h := Or.inl h }
  map g := ⟨Functor.whiskerLeft _ (yoneda.map g), fun _ h ↦
    h.imp (fun h' ↦ degenerate_app_apply h' _) fun h' e he ↦ g.map_marked _ (h' e he)⟩

/-- The décalage `dec_r(−, (Δⁿ)♭)`, right adjoint to `− ⋆′ (Δⁿ)♭`: `k`-simplices
the maps `(Δᵏ)♭ ⋆′ (Δⁿ)♭ ⟶ X`, marked edges the degenerate ones and the maps
`(Δ¹)♯ ⋆′ (Δⁿ)♭ ⟶ X`.
Original citation: Riehl, Categorical Homotopy Theory, §17.5.
See more: Ehlers, Porter, Joins for (Augmented) Simplicial Sets, arXiv:math/9904039, Definitions
2(iii) and 3(i); Verity, Weak complicial sets I, arXiv:math/0604414, §3.1.
Catalogue: ht-con-d-calage. -/
noncomputable def Marked.decalageRight (n : ℕ) : Marked.{u} ⥤ Marked.{u} where
  obj X :=
    { toSSet := (stdSimplex ⋙ Marked.flatFunctor ⋙ Prod.sectL Marked.{u} (Marked.flat Δ[n]) ⋙
        Marked.modifiedJoin).op ⋙ yoneda.obj X
      marked := {α | α ∈ degenerate _ 1 ∨
        ∀ e ∈ (Marked.modifiedJoin.obj (Marked.sharp Δ[1], Marked.flat Δ[n])).marked,
          (Marked.Hom.hom (X := Marked.modifiedJoin.obj (Marked.flat Δ[1], Marked.flat Δ[n]))
            α).app _ e ∈ X.marked}
      degenerate_subset _ h := Or.inl h }
  map g := ⟨Functor.whiskerLeft _ (yoneda.map g), fun _ h ↦
    h.imp (fun h' ↦ degenerate_app_apply h' _) fun h' e he ↦ g.map_marked _ (h' e he)⟩

end SSet

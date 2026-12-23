import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.Relabel
/-!
# The left cone of a simplex and the slices of a simplicial set

The left cone of `Δⁿ` is the simplex of the next dimension. So the `n`-simplices of the slice of `X`
under a vertex `x` are the `(n + 1)`-simplices of `X` that begin at `x`. At the end the file shows
that the edges of the nerve of the associative operad over inert maps are coCartesian.

## Main definitions

* `SSet.leftConeIso`: the cone of a simplex is a simplex.
* `SSet.underSlice.simplexEquiv`: the simplices of a slice.

## Main results

* `SSet.AssCocartesian.isCocartesianEdge_assProj`: the edges over inert maps are coCartesian.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

namespace LeftConeMap

/-- The representable presheaf `Δ₊(−, a)` on the augmented simplex category.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev yo (a : AugmentedSimplexCategory) : AugmentedSimplexCategoryᵒᵖ ⥤ Type := yoneda.obj a

/-- The ordinal sum of maps `(f, g) ↦ f ⊕ g`, a map `Δ₊(−, a) ⊠ Δ₊(−, b) ⟶ (⊕) ⋙ Δ₊(−, a ⊕ b)`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def sumMap (a b : AugmentedSimplexCategory) :
    (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (yo a, yo b) ⟶ tensor AugmentedSimplexCategoryᵒᵖ ⋙ yo (a ⊗ b) where
  app p := TypeCat.ofHom fun fg => (fg.1 ⊗ₘ fg.2 : p.1.unop ⊗ p.2.unop ⟶ a ⊗ b)
  naturality p q u := by
    ext fg
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- `Δⁿ` into the underlying simplicial set of `Δ₊(−, [n])`: a `d`-simplex as its map `[d] → [n]`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def augLeft (n : ℕ) : (Δ[n] : SSet.{0}) ⟶
    SimplicialObject.Augmented.drop.obj
      (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj
        (yo (WithInitial.of ⦋n⦌))) where
  app _ := TypeCat.ofHom fun x => (stdSimplex.objEquiv x : _)
  naturality _ _ _ := rfl

/-- The trivially augmented `Δⁿ` into the augmented simplicial set of `Δ₊(−, [n])`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def augHom (n : ℕ) :
    (SimplicialObject.trivAugmentation Type).obj (Δ[n] : SSet.{0}) ⟶
      AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj
        (yo (WithInitial.of ⦋n⦌)) where
  left := augLeft n
  right := TypeCat.ofHom fun _ => WithInitial.starInitial.to _
  w := rfl

/-- The trivially augmented `Δⁿ`, as a presheaf on `Δ₊`, into `Δ₊(−, [n])`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def augToYo (n : ℕ) : trivAugmentationPresheaf (Δ[n] : SSet.{0}) ⟶ yo (WithInitial.of ⦋n⦌) :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.map (augHom n) ≫
    AugmentedSimplexCategory.equivAugmentedSimplicialObject.unitIso.inv.app _

/-- `augToYo n` sends a `d`-simplex of `Δⁿ` to its map `[d] → [n]`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem augToYo_app (n : ℕ) (m : SimplexCategory) (x : (Δ[n] : SSet.{0}).obj (op m)) :
    (augToYo n).app (op (WithInitial.of m)) x = (stdSimplex.objEquiv x : _) := by
  simp only [yoneda_obj_obj, augToYo, augHom, augLeft, SimplicialObject.Augmented.drop_obj,
    NatTrans.comp_app, AugmentedSimplexCategory.equivAugmentedSimplicialObject_inverse_map_app,
    AugmentedSimplexCategory.equivAugmentedSimplicialObject_unitIso_inv_app_app, Iso.app_inv,
    Iso.refl_inv, NatTrans.id_app, Functor.comp_obj, yoneda_obj_map, unop_id, Category.id_comp]
  rfl

/-- The map `Δ⁰₊ ⊠ Δⁿ₊ ⟶ (⊕) ⋙ Δ₊(−, [0] ⊕ [n])`, `(a, b) ↦ a ⊕ b`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def conePair (n : ℕ) :
    (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0})) ⟶
      tensor AugmentedSimplexCategoryᵒᵖ ⋙ yo (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋n⦌) :=
  (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).map
    ((augToYo 0, augToYo n) : (_, _) ⟶ (_, _)) ≫ sumMap _ _

/-- The map out of the left Kan extension `Δ⁰₊ ⋆ Δⁿ₊` induced by `conePair`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def coneDesc (n : ℕ) : (tensor AugmentedSimplexCategoryᵒᵖ).lan.obj
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0}))) ⟶
    yo (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋n⦌) :=
  (((tensor AugmentedSimplexCategoryᵒᵖ).lanAdjunction Type).homEquiv _ _).symm (conePair n)

/-- `coneDesc n` restricts to `conePair n` along the Kan extension unit.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem coneDesc_unit (n : ℕ) (p) (z) :
    (coneDesc n).app ((tensor AugmentedSimplexCategoryᵒᵖ).obj p)
      (((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ
          Type).obj (trivAugmentationPresheaf Δ[0],
            trivAugmentationPresheaf (Δ[n] : SSet.{0})))).app p z) =
      (conePair n).app p z := by
  have h := ((tensor AugmentedSimplexCategoryᵒᵖ).lanAdjunction Type).homEquiv_unit
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0}))) _ (coneDesc n)
  rw [coneDesc, Equiv.apply_symm_apply, Functor.lanAdjunction_unit] at h
  rw [h]
  rfl

/-- `augToYo n` is injective in each degree: on `[m]` it is `Δⁿ_m ≃ Δ([m], [n])`, and in degree
`−1` its source is one point.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem augToYo_injective (n : ℕ) (c : AugmentedSimplexCategoryᵒᵖ) :
    Function.Injective ((augToYo n).app c) := by
  obtain ⟨c⟩ := c
  cases c with
  | of m =>
    intro a b h
    exact stdSimplex.objEquiv.injective
      ((augToYo_app n m a).symm.trans (h.trans (augToYo_app n m b)))
  | star =>
    intro a b _
    exact Subsingleton.elim (α := (trivAugmentationPresheaf (Δ[n] : SSet.{0})).obj
      (𝟙_ AugmentedSimplexCategoryᵒᵖ)) a b

/-- Every simplex `a` of the trivially augmented `Δⁿ` is the top simplex pulled back along its
own map `augToYo n a` into `[n]`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem augToYo_map_top (n : ℕ) (c : AugmentedSimplexCategoryᵒᵖ)
    (a : (trivAugmentationPresheaf (Δ[n] : SSet.{0})).obj c) :
    (trivAugmentationPresheaf (Δ[n] : SSet.{0})).map ((augToYo n).app c a).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) : (Δ[n] : SSet.{0}) _⦋n⦌) = a := by
  apply augToYo_injective n c
  erw [NatTrans.naturality_apply (augToYo n)]
  change ((augToYo n).app c a) ≫ (augToYo n).app (op (WithInitial.of ⦋n⦌))
    (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = _
  rw [augToYo_app, Equiv.apply_symm_apply]
  exact Category.comp_id _

/-- The top cone simplex of `Δ⁰₊ ⋆ Δⁿ₊`: the Kan extension unit at `([0], [n])` on the top simplices
of `Δ⁰` and `Δⁿ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def coneTop (n : ℕ) : ((tensor AugmentedSimplexCategoryᵒᵖ).lan.obj
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0})))).obj
    ((tensor AugmentedSimplexCategoryᵒᵖ).obj (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋n⦌))) :=
  ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0})))).app
    (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋n⦌))
    ((stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{0}) _⦋0⦌),
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) : (Δ[n] : SSet.{0}) _⦋n⦌))

/-- The inverse of `coneDesc n`: the map out of the representable `Δ₊(−, [0] ⊕ [n])` picking the
top cone simplex.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def coneInv (n : ℕ) : yo (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋n⦌) ⟶
    (tensor AugmentedSimplexCategoryᵒᵖ).lan.obj
      ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
        (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0}))) :=
  CategoryTheory.yonedaEquiv.symm (coneTop n)

/-- `coneDesc n` sends the top cone simplex to the identity of `[0] ⊕ [n]`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem coneDesc_coneTop (n : ℕ) :
    (coneDesc n).app _ (coneTop n) = 𝟙 (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋n⦌) := by
  rw [coneTop, coneDesc_unit]
  change ((augToYo 0).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ⊗ₘ
    (augToYo n).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) :
      WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋n⦌ ⟶ WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋n⦌) = _
  rw [augToYo_app, augToYo_app, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact AugmentedSimplexCategory.tensor_id _ _

/-- `coneInv n ≫ coneDesc n = 𝟙`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem coneInv_coneDesc (n : ℕ) : coneInv n ≫ coneDesc n = 𝟙 _ := by
  apply CategoryTheory.yonedaEquiv.injective
  rw [CategoryTheory.yonedaEquiv_comp, coneInv, Equiv.apply_symm_apply]
  erw [coneDesc_coneTop]
  rfl

/-- `coneDesc n ≫ coneInv n = 𝟙`: both restrict to the Kan extension unit.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem coneDesc_coneInv (n : ℕ) : coneDesc n ≫ coneInv n = 𝟙 _ := by
  apply Functor.hom_ext_of_isLeftKanExtension _ ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0}))))
  ext p ⟨a, b⟩
  change (coneInv n).app _ ((coneDesc n).app _ (((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0})))).app p
        (a, b))) = _
  rw [coneDesc_unit]
  change ((tensor AugmentedSimplexCategoryᵒᵖ).lan.obj
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0})))).map
    ((tensor AugmentedSimplexCategoryᵒᵖ).map
      ((((augToYo 0).app p.1 a).op, ((augToYo n).app p.2 b).op) :
        (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋n⦌)) ⟶ p)) (coneTop n) = _
  rw [coneTop]
  erw [← NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0}))))]
  change ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0})))).app p
    ((trivAugmentationPresheaf Δ[0]).map ((augToYo 0).app p.1 a).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{0}) _⦋0⦌),
     (trivAugmentationPresheaf (Δ[n] : SSet.{0})).map ((augToYo n).app p.2 b).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) : (Δ[n] : SSet.{0}) _⦋n⦌)) = _
  rw [augToYo_map_top, augToYo_map_top]
  rfl

end LeftConeMap

open LeftConeMap

/-- The map `Δ⁰ ⋆ Δⁿ → Δ^{n+1}` (the target `Δ[0 + n + 1]`, the ordinal sum `[0] ⊕ [n]`) induced by
`([0], [n]) ↦ [0] ⊕ [n]`: a simplex of the join goes to its map into the ordinal sum.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def leftConeToStdSimplex (n : ℕ) : leftCone (Δ[n] : SSet.{0}) ⟶ Δ[0 + n + 1] where
  app _ := TypeCat.ofHom fun x => stdSimplex.objEquiv.symm ((coneDesc n).app _ x : _)
  naturality _ _ _ := by
    ext x
    exact congrArg stdSimplex.objEquiv.symm (NatTrans.naturality_apply (coneDesc n) _ x)

/-- The isomorphism `Δ⁰ ⋆ Δⁿ ≅ Δ^{n+1}` (the target `Δ[0 + n + 1]`), whose forward map is
`leftConeToStdSimplex n`; its inverse sends the top simplex to the cone simplex on the top simplex
of `Δⁿ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def leftConeIso (n : ℕ) : leftCone (Δ[n] : SSet.{0}) ≅ Δ[0 + n + 1] where
  hom := leftConeToStdSimplex n
  inv :=
    { app _ := TypeCat.ofHom fun g => (coneInv n).app _ (stdSimplex.objEquiv g : _)
      naturality _ _ f := by
        ext g
        exact NatTrans.naturality_apply (coneInv n) (AugmentedSimplexCategory.inclusion.op.map f)
          (stdSimplex.objEquiv g : _) }
  hom_inv_id := by
    ext k z
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (coneDesc_coneInv n) (op (WithInitial.of k.unop))) z
  inv_hom_id := by
    ext k g
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (coneInv_coneDesc n) (op (WithInitial.of k.unop)))
      (stdSimplex.objEquiv g : WithInitial.of k.unop ⟶ WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋n⦌)
    exact (congrArg stdSimplex.objEquiv.symm h).trans (stdSimplex.objEquiv.symm_apply_apply g)

/-- The cone point of `Δ⁰ ⋆ Δⁿ` goes to the vertex `0` of `Δ^{n+1}`: along the first summand
inclusion `inl : [0] → [0] ⊕ [n]`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftConePoint_comp_leftConeToStdSimplex (n : ℕ) :
    leftConePoint.app (Δ[n] : SSet.{0}) ≫ leftConeToStdSimplex n =
      SSet.stdSimplex.{0}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌) := by
  ext k y
  change stdSimplex.objEquiv.symm ((coneDesc n).app _
    ((Augmented.presheafJoin.obj (trivAugmentationPresheaf Δ[0],
        trivAugmentationPresheaf (Δ[n] : SSet.{0}))).map (ρ_ (op (WithInitial.of k.unop))).hom
      (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj
        (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0})))).app
        (op (WithInitial.of k.unop), 𝟙_ _) (y, trivAugmentationPt _))) : _) = _
  erw [NatTrans.naturality_apply (coneDesc n)]
  have h := coneDesc_unit n (op (WithInitial.of k.unop), 𝟙_ _) (y, trivAugmentationPt _)
  erw [h]
  have hs : (augToYo n).app (op WithInitial.star) (trivAugmentationPt _) =
      WithInitial.starInitial.to _ := WithInitial.starInitial.hom_ext _ _
  change stdSimplex.objEquiv.symm (WithInitial.down ((ρ_ (WithInitial.of k.unop)).inv ≫
      ((augToYo 0).app (op (WithInitial.of k.unop)) y ⊗ₘ
        (augToYo n).app (op WithInitial.star) (trivAugmentationPt _)))) =
    stdSimplex.objEquiv.symm (stdSimplex.objEquiv y ≫ AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌)
  rw [hs, augToYo_app]
  congr 1

/-- The base `Δⁿ` of `Δ⁰ ⋆ Δⁿ` goes to the face of `Δ^{n+1}` missing `0`: along the second summand
inclusion `inr : [n] → [0] ⊕ [n]`, `i ↦ i + 1`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftConeIncl_comp_leftConeToStdSimplex (n : ℕ) :
    leftConeIncl.app (Δ[n] : SSet.{0}) ≫ leftConeToStdSimplex n =
      SSet.stdSimplex.{0}.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌) := by
  ext k y
  change stdSimplex.objEquiv.symm ((coneDesc n).app _
    ((Augmented.presheafJoin.obj (trivAugmentationPresheaf Δ[0],
        trivAugmentationPresheaf (Δ[n] : SSet.{0}))).map (λ_ (op (WithInitial.of k.unop))).hom
      (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj
        (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[n] : SSet.{0})))).app
        (𝟙_ _, op (WithInitial.of k.unop)) (trivAugmentationPt _, y))) : _) = _
  erw [NatTrans.naturality_apply (coneDesc n)]
  have h := coneDesc_unit n (𝟙_ _, op (WithInitial.of k.unop)) (trivAugmentationPt _, y)
  erw [h]
  have hs : (augToYo 0).app (op WithInitial.star) (trivAugmentationPt _) =
      WithInitial.starInitial.to _ := WithInitial.starInitial.hom_ext _ _
  change stdSimplex.objEquiv.symm (WithInitial.down ((λ_ (WithInitial.of k.unop)).inv ≫
      ((augToYo 0).app (op WithInitial.star) (trivAugmentationPt _) ⊗ₘ
        (augToYo n).app (op (WithInitial.of k.unop)) y))) =
    stdSimplex.objEquiv.symm (stdSimplex.objEquiv y ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌)
  rw [hs, augToYo_app]
  congr 1

section UnderSlice

variable {X : SSet.{0}}

/-- An `(n+1)`-simplex `t` of `X` whose vertex `0` is `x` is an `n`-simplex of `X_{x/}`: the map
`Δ⁰ ⋆ Δⁿ → Δ^{n+1} → X`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def underSlice.ofSimplex (x : X _⦋0⦌) (n : ℕ) (t : X _⦋0 + n + 1⦌)
    (ht : X.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌).op t = x) : (underSlice x) _⦋n⦌ :=
  ⟨leftConeToStdSimplex n ≫ yonedaEquiv.symm t, by
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [leftConePoint_comp_leftConeToStdSimplex]
    rw [yonedaEquiv_symm_naturality_left, ht, yonedaEquiv_symm_zero]⟩

/-- The image in `X` of the simplex `underSlice.ofSimplex x n t ht` of `X_{x/}` is the face of `t`
missing the vertex `0`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem underSlice.proj_ofSimplex (x : X _⦋0⦌) (n : ℕ) (t : X _⦋0 + n + 1⦌)
    (ht : X.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌).op t = x) :
    (underSlice.proj x).app _ (underSlice.ofSimplex x n t ht) =
      X.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌).op t := by
  change yonedaEquiv ((leftConeIncl.app (Δ[n] : SSet.{0}) ≫ leftConeToStdSimplex n) ≫
    yonedaEquiv.symm t) = _
  rw [leftConeIncl_comp_leftConeToStdSimplex, yonedaEquiv_symm_naturality_left,
    Equiv.apply_symm_apply]

/-- The `n`-simplices of `X_{x/}` are the `(n+1)`-simplices of `X` whose vertex `0` is `x`:
`underSlice.ofSimplex` is a bijection, its inverse restricting along `Δ^{n+1} ≅ Δ⁰ ⋆ Δⁿ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def underSlice.simplexEquiv (x : X _⦋0⦌) (n : ℕ) :
    {t : X _⦋0 + n + 1⦌ // X.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌).op t = x} ≃
      (underSlice x) _⦋n⦌ where
  toFun t := underSlice.ofSimplex x n t.1 t.2
  invFun f := ⟨yonedaEquiv ((leftConeIso n).inv ≫ f.1), by
    rw [yonedaEquiv_naturality]
    have h : SSet.stdSimplex.{0}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌) ≫
        (leftConeIso n).inv = leftConePoint.app (Δ[n] : SSet.{0}) := by
      have h' : SSet.stdSimplex.{0}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌) =
          leftConePoint.app (Δ[n] : SSet.{0}) ≫ (leftConeIso n).hom :=
        (leftConePoint_comp_leftConeToStdSimplex n).symm
      erw [h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, h]
    exact (congrArg yonedaEquiv f.2).trans (yonedaEquiv_const x)⟩
  left_inv t := by
    apply Subtype.ext
    change yonedaEquiv ((leftConeIso n).inv ≫ (leftConeIso n).hom ≫ yonedaEquiv.symm t.1) = t.1
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  right_inv f := by
    apply Subtype.ext
    change (leftConeIso n).hom ≫ yonedaEquiv.symm (yonedaEquiv ((leftConeIso n).inv ≫ f.1)) = f.1
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

/-- For `n = 0`: `inl : [0] → [0] ⊕ [0] = [1]` is the face `δ₁` (the vertex `0`).

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem inl'_zero_zero : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 1 := by
  ext i
  rw [AugmentedSimplexCategory.inl'_eval]
  fin_cases i
  rfl

/-- For `n = 0`: `inr : [0] → [0] ⊕ [0] = [1]` is the face `δ₀` (the vertex `1`).

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem inr'_zero_zero : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0 := by
  ext i
  rw [AugmentedSimplexCategory.inr'_eval]
  fin_cases i
  rfl

/-- An edge `s` of `X` with source `x` is a vertex of `X_{x/}`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def underSlice.ofEdge (x : X _⦋0⦌) (s : X _⦋1⦌) (hs : X.δ 1 s = x) : (underSlice x) _⦋0⦌ :=
  underSlice.ofSimplex x 0 s (by rw [inl'_zero_zero]; exact hs)

/-- The vertex `underSlice.ofEdge x s hs` of `X_{x/}` lies over the target of `s`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem underSlice.proj_ofEdge (x : X _⦋0⦌) (s : X _⦋1⦌) (hs : X.δ 1 s = x) :
    (underSlice.proj x).app _ (underSlice.ofEdge x s hs) = X.δ 0 s := by
  rw [underSlice.ofEdge, underSlice.proj_ofSimplex, inr'_zero_zero]
  rfl

end UnderSlice

/-- CoCartesian edges are carried along an isomorphism: if the image of `a` under `i : A ≅ B` is
`p`-coCartesian, then `a` is `i ≫ p`-coCartesian.

No printed source: plumbing for `IsCocartesianEdge`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_iso_comp {A B Y : SSet.{u}} (i : A ≅ B) (p : B ⟶ Y) (a : A _⦋1⦌)
    (h : IsCocartesianEdge p (i.hom.app _ a)) : IsCocartesianEdge (i.hom ≫ p) a := by
  intro n σ τ hσ sq
  have sq' : CommSq (σ ≫ i.hom) Λ[n + 2, 0].ι p τ := ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ i.hom) τ (congrArg (i.hom.app _) hσ) sq'
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk (l.l ≫ i.inv) ?_ ?_)
  · rw [← Category.assoc, l.fac_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, Iso.inv_hom_id_assoc, l.fac_right]

namespace AssCocartesian

open SSet.LMCocartesian

/-- A map of `Assoc⊗` whose image in `Fin∗` is inert is strongly coCartesian for `Assoc⊗ → Fin∗`: a map
`g : x ⟶ z` whose map of `Fin∗` factors through that of `f` by `β` factors uniquely as `f ≫ h`
with `h` over `β`.

See more: Lurie, Higher Algebra, Definition 4.1.1.3, named in Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isStronglyCocartesian_of_inert {x y : Assoc} (f : x ⟶ y)
    (hf : FinPointed.inert (Ass.toFinPointed.map f)) :
    Ass.toFinPointed.IsStronglyCocartesian (Ass.toFinPointed.map f) f := by
  obtain ⟨s, hs⟩ := exists_inert_section (m := x) (n := y) f.toFinPointed hf
  refine (isStronglyCocartesian_iff _ f).2 fun {z} g β hβ => ?_
  have hβ' : ∀ a, g.toFinPointed.hom.toFun a = β.hom.toFun (f.toFinPointed.hom.toFun a) :=
    fun a => (congrArg (fun φ : FinPointed.of x ⟶ _ => φ.hom.toFun a) hβ).symm
  have hnone : ∀ k, ∀ a ∈ g.fibre k, f.toFinPointed.hom.toFun (some a) ≠ none :=
    fun k a ha h => by
      have := (g.mem_fibre a k).1 ha
      rw [hβ', h] at this
      exact absurd (β.hom.map_point.symm.trans this)
        (by simp only [reduceCtorEq, not_false_eq_true])
  have hflat : ∀ (l : List (Fin x)), (∀ a ∈ l, f.toFinPointed.hom.toFun (some a) ≠ none) →
      (l.filterMap fun a => f.toFinPointed.hom.toFun (some a)).flatMap f.fibre = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hl a (List.mem_cons_self ..))
      rw [List.filterMap_cons_some (f := fun a => f.toFinPointed.hom.toFun (some a)) hj,
        List.flatMap_cons, ih fun b hb => hl b (List.mem_cons_of_mem _ hb),
        fibre_eq_singleton f s hs j, ← (hs a j).1 hj]
      rfl
  let h : y ⟶ z :=
    { toFinPointed := β
      fibre k := (g.fibre k).filterMap fun a => f.toFinPointed.hom.toFun (some a)
      nodup k := (g.nodup k).filterMap fun a a' j ha ha' =>
        ((hs a j).1 ha).trans ((hs a' j).1 ha').symm
      mem_fibre j k := by
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨a, ha, hj⟩
          have := (g.mem_fibre a k).1 ha
          rwa [hβ', hj] at this
        · intro hk
          refine ⟨s j, (g.mem_fibre _ _).2 ?_, (hs _ _).2 rfl⟩
          rw [hβ', (hs _ _).2 rfl, hk] }
  refine ⟨h, ⟨Ass.Hom.ext hβ (funext fun k => hflat _ (hnone k)), rfl⟩, ?_⟩
  rintro h₁ ⟨hc, hP⟩
  have hf' : ∀ k, (h₁.fibre k).flatMap f.fibre = g.fibre k := fun k =>
    congrArg (fun φ : x ⟶ z => Ass.Hom.fibre φ k) hc
  refine Ass.Hom.ext hP (funext fun k => ?_)
  change h₁.fibre k = (g.fibre k).filterMap fun a => f.toFinPointed.hom.toFun (some a)
  rw [← hf' k]
  have hfib : f.fibre = fun j => [s j] := funext (fibre_eq_singleton f s hs)
  rw [hfib, ← List.map_eq_flatMap, List.filterMap_map]
  conv_lhs => rw [← List.filterMap_some (l := h₁.fibre k)]
  exact List.filterMap_congr fun j _ => ((hs _ _).2 rfl).symm

/-- At every universe `u`: the edge of `N(Assoc⊗)` of a map of `Assoc⊗` over an inert map of `Fin∗` is
`N(Assoc⊗) → N(Fin∗)`-coCartesian.

See more: Lurie, Higher Algebra, Definition 4.1.1.3, named in Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_assEdge {x y : Assoc} (f : x ⟶ y)
    (hf : FinPointed.inert (Ass.toFinPointed.map f)) :
    IsCocartesianEdge assProj.{u} (ULift.up (ComposableArrows.mk₁ f)) := by
  have h := isCocartesianEdge_uliftMap_univ.{u} _ _
    (isCocartesianEdge_nerveMap _ f (isStronglyCocartesian_of_inert f hf))
  exact h

/-- At every universe `u`: every edge of `N(Assoc⊗)` over an inert map of `Fin∗` is coCartesian.

See more: Lurie, Higher Algebra, Definition 4.1.1.3, named in Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_assProj (e : assNerve.{u} _⦋1⦌)
    (he : FinPointed.inert (assProj.{u}.app _ e).down.hom) :
    IsCocartesianEdge assProj.{u} e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_assEdge f he

end AssCocartesian

end SSet

import Canon.AlgebraicTopology.SimplicialSet.Cone

/-!
# Maps out of a join

A map from the join of two simplicial sets `K` and `L` to `Y` is the same as a natural family of
simplices of `Y`: one on the join of each simplex of `K` with each simplex of `L`, empty simplices
included. Here the empty simplex is the one element of degree `-1` of the trivial augmentation.

## Main definitions

* `ComplementaryLemmas.Join.val`: the simplex that a map from a join gives on the join of two simplices.
* `ComplementaryLemmas.Join.desc`: the map from a join given by a natural family of simplices.

## Main statements

* `ComplementaryLemmas.Join.hom_ext`: maps from a join are determined by these simplices.
* `ComplementaryLemmas.Join.val_map`, `ComplementaryLemmas.Join.val_comp`, `ComplementaryLemmas.Join.val_joinRight`: the
  simplices are natural in the simplices of `K` and `L`, in `Y` and in `L`.
* `ComplementaryLemmas.Join.val_desc`: the map given by a family has this family as simplices.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion)
open MonoidalCategory.ExternalProduct

noncomputable section

namespace ComplementaryLemmas.Join

/-- A trivially augmented simplicial set has one element in degree `-1`. -/
instance (Y : SSet.{u}) :
    Subsingleton ((trivAugmentationPresheaf Y).obj (op WithInitial.star)) :=
  ⟨fun _ _ ↦ Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)⟩

/-- Maps from the simplicial set underlying a presheaf on `Δ₊` to `Y` are maps to the trivial
augmentation of `Y`. -/
def dropEquiv (P : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) (Y : SSet.{u}) :
    (SimplicialObject.Augmented.drop.obj (equivAugmentedSimplicialObject.functor.obj P) ⟶ Y) ≃
      (P ⟶ trivAugmentationPresheaf Y) where
  toFun g :=
    { app x := match x with
        | op (.of k) => g.app (op k)
        | op .star => ↾fun _ ↦ trivAugmentationPt Y
      naturality := by
        rintro ⟨x | x⟩ ⟨y | y⟩ f
        · exact g.naturality f.unop.op
        · ext; exact Subsingleton.elim _ _
        · exact (show PEmpty from f.unop).elim
        · ext; exact Subsingleton.elim _ _ }
  invFun ψ :=
    { app k := ψ.app (op (.of k.unop))
      naturality _ _ f := ψ.naturality (inclusion.map f.unop).op }
  left_inv _ := rfl
  right_inv ψ := by
    ext ⟨x | x⟩ y
    · rfl
    · exact Subsingleton.elim _ _

/-- These maps are natural in the presheaf. -/
theorem dropEquiv_comp {P P' : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} (α : P ⟶ P') {Y : SSet.{u}}
    (g : SimplicialObject.Augmented.drop.obj (equivAugmentedSimplicialObject.functor.obj P') ⟶ Y) :
    dropEquiv P Y (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map α) ≫ g) = α ≫ dropEquiv P' Y g := by
  ext ⟨x | x⟩ y
  · rfl
  · exact Subsingleton.elim _ _

variable {K L L' Y : SSet.{u}}

/-- Maps from a join are natural families of simplices. -/
def homEquiv (K L Y : SSet.{u}) : (join.obj (K, L) ⟶ Y) ≃
    ((externalProductBifunctor _ _ (Type u)).obj
      (trivAugmentationPresheaf K, trivAugmentationPresheaf L) ⟶
        tensor AugmentedSimplexCategoryᵒᵖ ⋙ trivAugmentationPresheaf Y) :=
  (dropEquiv (Augmented.presheafJoin.obj (trivAugmentationPresheaf K,
    trivAugmentationPresheaf L)) Y).trans
    (Functor.homEquivOfIsLeftKanExtension _
      ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ (Type u)).obj (trivAugmentationPresheaf K,
    trivAugmentationPresheaf L))) (trivAugmentationPresheaf Y))

/-- A pair of simplices, as an element of the external product. -/
abbrev pair {p q : AugmentedSimplexCategory} (x : (trivAugmentationPresheaf K).obj (op p))
    (y : (trivAugmentationPresheaf L).obj (op q)) :
    ((externalProductBifunctor _ _ (Type u)).obj (trivAugmentationPresheaf K,
      trivAugmentationPresheaf L)).obj (op p, op q) :=
  show (trivAugmentationPresheaf K).obj (op p) × (trivAugmentationPresheaf L).obj (op q) from (x, y)

/-- The simplex of `Y` that a map from a join gives on the join of two simplices. -/
def val (F : join.obj (K, L) ⟶ Y) {p q : AugmentedSimplexCategory}
    (x : (trivAugmentationPresheaf K).obj (op p)) (y : (trivAugmentationPresheaf L).obj (op q)) :
    (trivAugmentationPresheaf Y).obj (op (p ⊗ q)) :=
  (homEquiv K L Y F).app (op p, op q) (pair x y)

/-- The simplices on joins are natural. -/
theorem val_map (F : join.obj (K, L) ⟶ Y) {p q p' q' : AugmentedSimplexCategory} (f : p' ⟶ p)
    (g : q' ⟶ q) (x : (trivAugmentationPresheaf K).obj (op p))
    (y : (trivAugmentationPresheaf L).obj (op q)) :
    val F ((trivAugmentationPresheaf K).map f.op x) ((trivAugmentationPresheaf L).map g.op y) =
      (trivAugmentationPresheaf Y).map (f ⊗ₘ g).op (val F x y) :=
  NatTrans.naturality_apply (homEquiv K L Y F)
    ((f.op, g.op) : ((op p, op q) : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ) ⟶
      (op p', op q')) (pair x y)

/-- The simplices on joins are natural in the simplex of the first factor. -/
theorem val_map_left (F : join.obj (K, L) ⟶ Y) {p q p' : AugmentedSimplexCategory} (f : p' ⟶ p)
    (x : (trivAugmentationPresheaf K).obj (op p)) (y : (trivAugmentationPresheaf L).obj (op q)) :
    val F ((trivAugmentationPresheaf K).map f.op x) y =
      (trivAugmentationPresheaf Y).map (f ▷ q).op (val F x y) := by
  rw [← tensorHom_id, ← val_map, op_id, Functor.map_id_apply]

/-- The simplices on joins are natural in the simplex of the second factor. -/
theorem val_map_right (F : join.obj (K, L) ⟶ Y) {p q q' : AugmentedSimplexCategory} (g : q' ⟶ q)
    (x : (trivAugmentationPresheaf K).obj (op p)) (y : (trivAugmentationPresheaf L).obj (op q)) :
    val F x ((trivAugmentationPresheaf L).map g.op y) =
      (trivAugmentationPresheaf Y).map (p ◁ g).op (val F x y) := by
  rw [← id_tensorHom, ← val_map, op_id, Functor.map_id_apply]

/-- Maps from a join are equal if they agree on the joins of simplices. -/
theorem hom_ext {F G : join.obj (K, L) ⟶ Y}
    (h : ∀ (p q : AugmentedSimplexCategory) (x : (trivAugmentationPresheaf K).obj (op p))
      (y : (trivAugmentationPresheaf L).obj (op q)), val F x y = val G x y) : F = G := by
  refine (homEquiv K L Y).injective (NatTrans.ext (funext fun pq ↦ ConcreteCategory.hom_ext _ _
    fun xy ↦ ?_))
  exact h pq.1.unop pq.2.unop xy.1 xy.2

/-- Composition with a map of simplicial sets. -/
theorem val_comp {Y' : SSet.{u}} (F : join.obj (K, L) ⟶ Y) (h : Y ⟶ Y')
    {p q : AugmentedSimplexCategory} (x : (trivAugmentationPresheaf K).obj (op p))
    (y : (trivAugmentationPresheaf L).obj (op q)) :
    val (F ≫ h) x y = (trivAugmentationPresheafMap h).app (op (p ⊗ q)) (val F x y) := by
  rcases p with p | _ <;> rcases q with q | _
  · rfl
  · rfl
  · rfl
  · exact Subsingleton.elim (α := (trivAugmentationPresheaf Y').obj (op WithInitial.star)) _ _

/-- Precomposition with a map of the second factor. -/
theorem val_joinRight (g : L ⟶ L') (F : join.obj (K, L') ⟶ Y) {p q : AugmentedSimplexCategory}
    (x : (trivAugmentationPresheaf K).obj (op p)) (y : (trivAugmentationPresheaf L).obj (op q)) :
    val (join.map (X := (K, L)) (Y := (K, L')) (𝟙 K, g) ≫ F) x y =
      val F x ((trivAugmentationPresheafMap g).app (op q) y) := by
  let α : (trivAugmentationPresheaf K, trivAugmentationPresheaf L) ⟶
      (trivAugmentationPresheaf K, trivAugmentationPresheaf L') :=
    (trivAugmentationPresheafMap (𝟙 K), trivAugmentationPresheafMap g)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
      ((externalProductBifunctor _ _ _).map α)) (op p, op q)) (pair x y)
  have hK : (trivAugmentationPresheafMap (𝟙 K)).app (op p) x = x := by
    rw [trivAugmentationPresheafMap]
    simp
  let z := ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor _ _ (Type u)).obj (trivAugmentationPresheaf K,
      trivAugmentationPresheaf L))).app (op p, op q) (pair x y)
  have e := congrArg (fun ψ : Augmented.presheafJoin.obj (trivAugmentationPresheaf K,
      trivAugmentationPresheaf L) ⟶ trivAugmentationPresheaf Y ↦ ψ.app (op (p ⊗ q)) z)
    (dropEquiv_comp (Augmented.presheafJoin.map α) F)
  refine Eq.trans e ((congrArg ((dropEquiv _ Y F).app (op (p ⊗ q))) h.symm).trans ?_)
  exact congrArg (fun x' ↦ val F x' ((trivAugmentationPresheafMap g).app (op q) y)) hK

/-- The map from a join given by a natural family of simplices. -/
def desc (H : ∀ p q : AugmentedSimplexCategory, (trivAugmentationPresheaf K).obj (op p) →
      (trivAugmentationPresheaf L).obj (op q) → (trivAugmentationPresheaf Y).obj (op (p ⊗ q)))
    (hH : ∀ {p q p' q' : AugmentedSimplexCategory} (f : p' ⟶ p) (g : q' ⟶ q)
      (x : (trivAugmentationPresheaf K).obj (op p)) (y : (trivAugmentationPresheaf L).obj (op q)),
      H p' q' ((trivAugmentationPresheaf K).map f.op x) ((trivAugmentationPresheaf L).map g.op y) =
        (trivAugmentationPresheaf Y).map (f ⊗ₘ g).op (H p q x y)) : join.obj (K, L) ⟶ Y :=
  (homEquiv K L Y).symm
    { app pq := ↾fun xy ↦ H pq.1.unop pq.2.unop xy.1 xy.2
      naturality _ _ fg := ConcreteCategory.hom_ext _ _ fun xy ↦
        hH fg.1.unop fg.2.unop xy.1 xy.2 }

/-- The map from a join given by a natural family has these simplices as values. -/
theorem val_desc (H : ∀ p q : AugmentedSimplexCategory, (trivAugmentationPresheaf K).obj (op p) →
      (trivAugmentationPresheaf L).obj (op q) → (trivAugmentationPresheaf Y).obj (op (p ⊗ q)))
    (hH : ∀ {p q p' q' : AugmentedSimplexCategory} (f : p' ⟶ p) (g : q' ⟶ q)
      (x : (trivAugmentationPresheaf K).obj (op p)) (y : (trivAugmentationPresheaf L).obj (op q)),
      H p' q' ((trivAugmentationPresheaf K).map f.op x) ((trivAugmentationPresheaf L).map g.op y) =
        (trivAugmentationPresheaf Y).map (f ⊗ₘ g).op (H p q x y))
    {p q : AugmentedSimplexCategory} (x : (trivAugmentationPresheaf K).obj (op p))
    (y : (trivAugmentationPresheaf L).obj (op q)) : val (desc H hH) x y = H p q x y := by
  rw [val, desc, Equiv.apply_symm_apply]
  rfl

/-- The cone point gives the simplices on the empty simplex of `K`. -/
theorem val_rightConePoint (F : join.obj (K, Δ[0]) ⟶ Y) (m : SimplexCategory)
    (y : (Δ[0] : SSet.{u}).obj (op m)) :
    (rightConePoint.app K ≫ F).app (op m) y =
      val F (p := WithInitial.star) (q := WithInitial.of m) (trivAugmentationPt K) y := by
  refine congrArg (F.app (op m)) ?_
  exact Functor.map_id_apply (Augmented.presheafJoin.obj (trivAugmentationPresheaf K,
    trivAugmentationPresheaf Δ[0])) (op (WithInitial.of m)) _

end ComplementaryLemmas.Join

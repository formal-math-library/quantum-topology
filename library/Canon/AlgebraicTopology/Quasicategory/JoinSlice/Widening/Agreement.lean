import Canon.AlgebraicTopology.Quasicategory.JoinSlice

universe u

namespace SSet.JoinSliceAgreement

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inr)

noncomputable abbrev aug (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation _).obj X)

noncomputable abbrev augMap {X Y : SSet.{u}} (p : X ⟶ Y) : aug X ⟶ aug Y :=
  equivAugmentedSimplicialObject.inverse.map ((SimplicialObject.trivAugmentation _).map p)

local notation "⟪" X "⟫" => aug X

local notation "⟪" p "⟫ₘ" => augMap p

noncomputable def presheafJoin :
    (AugmentedSimplexCategoryᵒᵖ ⥤ Type u) × (AugmentedSimplexCategoryᵒᵖ ⥤ Type u) ⥤
      (AugmentedSimplexCategoryᵒᵖ ⥤ Type u) :=
  externalProductBifunctor _ _ _ ⋙ (tensor AugmentedSimplexCategoryᵒᵖ).lan

noncomputable def augmentedJoin :
    SSet.Augmented.{u} × SSet.Augmented.{u} ⥤ SSet.Augmented.{u} :=
  (equivAugmentedSimplicialObject.inverse.prod equivAugmentedSimplicialObject.inverse) ⋙
    presheafJoin ⋙ equivAugmentedSimplicialObject.functor

noncomputable def join : SSet.{u} × SSet.{u} ⥤ SSet.{u} :=
  ((SimplicialObject.trivAugmentation (Type u)).prod
    (SimplicialObject.trivAugmentation (Type u))) ⋙ augmentedJoin ⋙
    SimplicialObject.Augmented.drop

noncomputable def presheafJoinι (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (a b : AugmentedSimplexCategoryᵒᵖ) :=
  ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app
    ((externalProductBifunctor _ _ _).obj (P, Q))).app (a, b)

noncomputable def joinInr (Y : SSet.{u}) :
    (Functor.const SSet.{u}).obj Y ⟶ Prod.sectL SSet.{u} Y ⋙ join where
  app X :=
    { app n := ↾fun y ↦ presheafJoinι ⟪X⟫ ⟪Y⟫ (op WithInitial.star)
        (op (WithInitial.of n.unop)) (Types.terminalIso.inv PUnit.unit, y)
      naturality n m θ := by
        ext y
        refine Eq.trans ?_ (NatTrans.naturality_apply ((Functor.lanUnit (tensor _)).app
          ((externalProductBifunctor _ _ _).obj (⟪X⟫, ⟪Y⟫)))
            (((𝟙 _, inclusion.op.map θ)) : (op WithInitial.star, op (WithInitial.of n.unop)) ⟶
              (op WithInitial.star, op (WithInitial.of m.unop))) _)
        exact congrArg (fun z ↦ presheafJoinι ⟪X⟫ ⟪Y⟫ _ _ z)
          (Prod.ext (Functor.map_id_apply ⟪X⟫ _ _).symm rfl) }
  naturality X X' g := by
    ext n y
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Functor.lanUnit (tensor _)).naturality ((externalProductBifunctor _ _ _).map
        ((⟪g⟫ₘ, ⟪𝟙 Y⟫ₘ) : (⟪X⟫, ⟪Y⟫) ⟶ (⟪X'⟫, ⟪Y⟫))))
      (op WithInitial.star, op (WithInitial.of n.unop))) _)
    exact congrArg (fun z ↦ presheafJoinι ⟪X'⟫ ⟪Y⟫ _ _ z)
      (Prod.ext (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)) rfl)

def UnderHom {L C : SSet.{u}} (p : L ⟶ C) (K : SSet.{u}) : Type u :=
  {g : join.obj (K, L) ⟶ C // (joinInr L).app K ≫ g = p}

noncomputable def printedSliceOver {L C : SSet.{u}} (p : L ⟶ C) : SSet.{u} :=
  Subcomplex.toSSet (X := (SSet.stdSimplex ⋙ Prod.sectL SSet.{u} L ⋙ join).op ⋙ yoneda.obj C)
    { obj n := {g | (joinInr L).app (SSet.stdSimplex.obj n.unop) ≫ g = p}
      map θ g hg := (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ g)
        (((joinInr L).naturality (SSet.stdSimplex.map θ.unop)).symm.trans
          (Category.id_comp _))).trans hg }

instance subsingleton_terminal_type : Subsingleton (⊤_ (Type u)) :=
  Types.terminalIso.{u}.toEquiv.injective.subsingleton

noncomputable def termPt : ⊤_ (Type u) := Types.terminalIso.{u}.inv PUnit.unit

noncomputable def dropHomEquiv (P : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) (C : SSet.{u}) :
    (SimplicialObject.Augmented.drop.obj (equivAugmentedSimplicialObject.functor.obj P) ⟶ C) ≃
      (P ⟶ ⟪C⟫) where
  toFun g :=
    { app x := match x with
        | op (.of k) => g.app (op k)
        | op .star => ↾fun _ ↦ termPt
      naturality := by
        rintro ⟨x | x⟩ ⟨y | y⟩ f
        · exact g.naturality f.unop.op
        · ext; exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
        · exact (show PEmpty from f.unop).elim
        · ext; exact Subsingleton.elim (α := ⊤_ (Type u)) _ _ }
  invFun ψ :=
    { app k := ψ.app (op (.of k.unop))
      naturality _ _ f := ψ.naturality (inclusion.map f.unop).op }
  left_inv _ := rfl
  right_inv ψ := by
    ext ⟨x | x⟩ y
    · rfl
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _

abbrev extPair {P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} {a b : AugmentedSimplexCategoryᵒᵖ}
    (s : P.obj a) (y : Q.obj b) : ((externalProductBifunctor _ _ (Type u)).obj (P, Q)).obj (a, b) :=
  show P.obj a × Q.obj b from (s, y)

def idPt (n : SimplexCategory) : ⟪stdSimplex.{u}.obj n⟫.obj (op (WithInitial.of n)) :=
  stdSimplex.objEquiv.symm (𝟙 n)

def toHom (n : SimplexCategory) :
    (a : AugmentedSimplexCategoryᵒᵖ) → ⟪stdSimplex.{u}.obj n⟫.obj a → (a.unop ⟶ .of n) :=
  fun a s ↦ match a, s with
    | ⟨.of _⟩, s => (stdSimplex.objEquiv s : _ ⟶ n)
    | ⟨.star⟩, _ => WithInitial.starInitial.to _

lemma toHom_map (n : SimplexCategory) {a a' : AugmentedSimplexCategoryᵒᵖ} (f : a ⟶ a')
    (s : ⟪stdSimplex.{u}.obj n⟫.obj a) :
    toHom n a' (⟪stdSimplex.{u}.obj n⟫.map f s) = f.unop ≫ toHom n a s := by
  rcases a with ⟨a | a⟩ <;> rcases a' with ⟨a' | a'⟩
  · rfl
  · exact WithInitial.starInitial.hom_ext _ _
  · exact (show PEmpty from f.unop).elim
  · exact WithInitial.starInitial.hom_ext _ _

lemma map_toHom_idPt (n : SimplexCategory) (a : AugmentedSimplexCategoryᵒᵖ)
    (s : ⟪stdSimplex.{u}.obj n⟫.obj a) :
    ⟪stdSimplex.{u}.obj n⟫.map (toHom n a s).op (idPt n) = s := by
  rcases a with ⟨a | a⟩
  · change stdSimplex.objEquiv.symm (stdSimplex.objEquiv s ≫ 𝟙 n) = s
    rw [Category.comp_id]
    exact stdSimplex.objEquiv.symm_apply_apply s
  · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _

lemma toHom_idPt (n : SimplexCategory) : toHom.{u} n (op (WithInitial.of n)) (idPt n) = 𝟙 _ := rfl

noncomputable def dayYonedaOver (n : SimplexCategory) (L C : SSet.{u}) :
    ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫) ⟶
        tensor AugmentedSimplexCategoryᵒᵖ ⋙ ⟪C⟫) ≃
      (⟪L⟫ ⟶ ((curriedTensor AugmentedSimplexCategory).obj (.of n)).op ⋙ ⟪C⟫) where
  toFun φ :=
    { app b := ↾fun y ↦ φ.app (op (WithInitial.of n), b) (extPair (idPt n) y)
      naturality b b' g := by
        ext y
        exact NatTrans.naturality_apply φ
          ((𝟙 (op (WithInitial.of n)), g) :
            (op (WithInitial.of n), b) ⟶ (op (WithInitial.of n), b')) (extPair (idPt n) y) }
  invFun η :=
    { app ab := ↾fun sy ↦ ⟪C⟫.map (toHom n ab.1 sy.1 ▷ ab.2.unop).op (η.app ab.2 sy.2)
      naturality ab ab' fg := by
        ext ⟨s, y⟩
        change ⟪C⟫.map (toHom n ab'.1 (⟪stdSimplex.{u}.obj n⟫.map fg.1 s) ▷ ab'.2.unop).op
            (η.app ab'.2 (⟪L⟫.map fg.2 y)) =
          ⟪C⟫.map (fg.1.unop ⊗ₘ fg.2.unop).op
            (⟪C⟫.map (toHom n ab.1 s ▷ ab.2.unop).op (η.app ab.2 y))
        rw [NatTrans.naturality_apply η, toHom_map]
        change ⟪C⟫.map _ (⟪C⟫.map ((WithInitial.of n) ◁ fg.2.unop).op _) = _
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        congr 2
        rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom]
        simp only [Category.id_comp, Category.comp_id] }
  left_inv φ := by
    ext ab ⟨s, y⟩
    change ⟪C⟫.map (toHom n ab.1 s ▷ ab.2.unop).op
      (φ.app (op (WithInitial.of n), ab.2) (extPair (idPt n) y)) = _
    have h := NatTrans.naturality_apply φ
      (((toHom n ab.1 s).op, 𝟙 ab.2) : (op (WithInitial.of n), ab.2) ⟶ (ab.1, ab.2))
      (extPair (idPt n) y)
    refine h.symm.trans ?_
    change φ.app ab (⟪stdSimplex.{u}.obj n⟫.map (toHom n ab.1 s).op (idPt n),
      ⟪L⟫.map (𝟙 _) y) = _
    rw [map_toHom_idPt, Functor.map_id_apply]
    rfl
  right_inv η := by
    ext b y
    change ⟪C⟫.map (toHom n (op (WithInitial.of n)) (idPt n) ▷ b.unop).op (η.app b y) = η.app b y
    rw [toHom_idPt, id_whiskerRight, op_id, Functor.map_id_apply]

lemma dropHomEquiv_comp {P P' : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} (α : P ⟶ P') {C : SSet.{u}}
    (g : SimplicialObject.Augmented.drop.obj (equivAugmentedSimplicialObject.functor.obj P') ⟶ C) :
    dropHomEquiv P C (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map α) ≫ g) = α ≫ dropHomEquiv P' C g := by
  ext ⟨x | x⟩ y
  · rfl
  · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _

noncomputable def sliceHomEquiv (n : SimplexCategory) (L C : SSet.{u}) :
    (join.obj (stdSimplex.obj n, L) ⟶ C) ≃
      (⟪L⟫ ⟶ ((curriedTensor AugmentedSimplexCategory).obj (.of n)).op ⋙ ⟪C⟫) :=
  (dropHomEquiv (presheafJoin.obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫)) C).trans
    ((Functor.homEquivOfIsLeftKanExtension _
      ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫))) ⟪C⟫).trans
      (dayYonedaOver n L C))

lemma joinInr_comp_app (n : SimplexCategory) {L C : SSet.{u}}
    (g : join.obj (stdSimplex.obj n, L) ⟶ C) (m : SimplexCategory) (y : L.obj (op m)) :
    ((joinInr L).app (stdSimplex.obj n) ≫ g).app (op m) y =
      ⟪C⟫.map (inr (.of n) (.of m)).op ((sliceHomEquiv n L C g).app (op (.of m)) y) := by
  let f : (op (WithInitial.of n), op (WithInitial.of m)) ⟶
      (op WithInitial.star, op (WithInitial.of m)) :=
    ((WithInitial.starInitial.to (WithInitial.of n)).op, 𝟙 (op (WithInitial.of m)))
  have h := NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫))) f
    (extPair (idPt n) y)
  have e : (inr (WithInitial.of n) (WithInitial.of m)).op =
      (tensor AugmentedSimplexCategoryᵒᵖ).map f :=
    congrArg Quiver.Hom.op (Category.id_comp _)
  have hp : (extPair termPt y : ((externalProductBifunctor _ _ (Type u)).obj
      (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫)).obj (op WithInitial.star, op (WithInitial.of m))) =
      ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫)).map f
        (extPair (idPt n) y) :=
    Prod.ext (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
      (by exact (Functor.map_id_apply ⟪L⟫ (op (WithInitial.of m)) y).symm)
  change (dropHomEquiv _ C g).app (op (WithInitial.of m))
      (presheafJoinι ⟪stdSimplex.{u}.obj n⟫ ⟪L⟫ (op .star) (op (WithInitial.of m))
        (extPair termPt y)) =
    ⟪C⟫.map (inr (WithInitial.of n) (WithInitial.of m)).op ((dropHomEquiv _ C g).app _
      (presheafJoinι ⟪stdSimplex.{u}.obj n⟫ ⟪L⟫ (op (WithInitial.of n))
        (op (WithInitial.of m)) (extPair (idPt n) y)))
  refine Eq.trans (congrArg (fun z ↦ (dropHomEquiv _ C g).app (op (WithInitial.of m)) z)
    ((congrArg (presheafJoinι _ _ _ _) hp).trans h)) ?_
  rw [e]
  exact NatTrans.naturality_apply (dropHomEquiv _ C g) _ _

lemma sliceHomEquiv_cond_iff (n : SimplexCategory) {L C : SSet.{u}} (p : L ⟶ C)
    (g : join.obj (stdSimplex.obj n, L) ⟶ C) :
    (joinInr L).app (stdSimplex.obj n) ≫ g = p ↔ ∀ b σ,
      ⟪C⟫.map (inr (inclusion.obj n) b.unop).op ((sliceHomEquiv n L C g).app b σ) =
        (⟪p⟫ₘ).app b σ := by
  constructor
  · rintro h ⟨b | b⟩ σ
    · exact (joinInr_comp_app n g b σ).symm.trans (congrArg (fun q ↦ q.app (op b) σ) h)
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
  · intro h
    ext m y
    exact (joinInr_comp_app n g m.unop y).trans (h (op (.of m.unop)) y)

lemma sliceHomEquiv_naturality {m n : SimplexCategory} (θ : m ⟶ n) {L C : SSet.{u}}
    (g : join.obj (stdSimplex.obj n, L) ⟶ C) (b : AugmentedSimplexCategoryᵒᵖ) (y : ⟪L⟫.obj b) :
    (sliceHomEquiv m L C (join.map (SSet.stdSimplex.map θ, 𝟙 L) ≫ g)).app b y =
      ⟪C⟫.map (inclusion.map θ ▷ b.unop).op ((sliceHomEquiv n L C g).app b y) := by
  let φ := (externalProductBifunctor _ _ (Type u)).map
    ((⟪SSet.stdSimplex.map θ⟫ₘ, ⟪𝟙 L⟫ₘ) :
      (⟪stdSimplex.{u}.obj m⟫, ⟪L⟫) ⟶ (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫))
  let f : (op (WithInitial.of n), b) ⟶ (op (WithInitial.of m), b) := ((inclusion.map θ).op, 𝟙 b)
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality φ) (op (WithInitial.of m), b))
      (extPair (idPt m) y)
  have h2 := NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫))) f
    (extPair (idPt n) y)
  have hp : φ.app (op (WithInitial.of m), b) (extPair (idPt m) y) =
      ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫)).map f
        (extPair (idPt n) y) := by
    refine Prod.ext ?_ ?_
    · change stdSimplex.objEquiv.symm (𝟙 m ≫ θ) = stdSimplex.objEquiv.symm (θ ≫ 𝟙 n)
      rw [Category.id_comp, Category.comp_id]
    · change (⟪𝟙 L⟫ₘ).app b y = ⟪L⟫.map (𝟙 b) y
      have e : (⟪𝟙 L⟫ₘ) = 𝟙 _ := by
        simp only [augMap, CategoryTheory.Functor.map_id]
      rw [e, Functor.map_id_apply]
      rfl
  change (dropHomEquiv _ C (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ)) ≫
        g)).app (op (WithInitial.of m ⊗ b.unop))
      (presheafJoinι ⟪stdSimplex.{u}.obj m⟫ ⟪L⟫ (op (.of m)) b (extPair (idPt m) y)) =
    ⟪C⟫.map (inclusion.map θ ▷ b.unop).op ((dropHomEquiv _ C g).app (op (WithInitial.of n ⊗ b.unop))
      (presheafJoinι ⟪stdSimplex.{u}.obj n⟫ ⟪L⟫ (op (.of n)) b (extPair (idPt n) y)))
  refine Eq.trans (congrArg (fun k ↦ k.app (op (WithInitial.of m ⊗ b.unop))
    (presheafJoinι ⟪stdSimplex.{u}.obj m⟫ ⟪L⟫ (op (.of m)) b (extPair (idPt m) y)))
      (dropHomEquiv_comp ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ) g)) ?_
  refine Eq.trans (congrArg (fun z ↦ (dropHomEquiv _ C g).app (op (WithInitial.of m ⊗ b.unop)) z)
    (h1.symm.trans ((congrArg (presheafJoinι _ _ _ _) hp).trans h2))) ?_
  exact NatTrans.naturality_apply (dropHomEquiv _ C g) _ _

noncomputable def underHomEquivSliceOver {L C : SSet.{u}} (p : L ⟶ C) (n : SimplexCategory) :
    UnderHom p (stdSimplex.obj n) ≃ (sliceOver p).obj (op n) :=
  (sliceHomEquiv n L C).subtypeEquiv (sliceHomEquiv_cond_iff n p)

lemma underHomEquivSliceOver_naturality {L C : SSet.{u}} (p : L ⟶ C) {m n : SimplexCategory}
    (θ : m ⟶ n) (g : (printedSliceOver p).obj (op n)) :
    underHomEquivSliceOver p m ((printedSliceOver p).map θ.op g) =
      (sliceOver p).map θ.op (underHomEquivSliceOver p n g) := by
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
  ext y
  exact sliceHomEquiv_naturality θ g.1 b y

noncomputable def joinHomEquiv (K L C : SSet.{u}) :
    (join.obj (K, L) ⟶ C) ≃ ((externalProductBifunctor _ _ (Type u)).obj (⟪K⟫, ⟪L⟫) ⟶
      tensor AugmentedSimplexCategoryᵒᵖ ⋙ ⟪C⟫) :=
  (dropHomEquiv (presheafJoin.obj (⟪K⟫, ⟪L⟫)) C).trans
    (Functor.homEquivOfIsLeftKanExtension _
      ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ (Type u)).obj (⟪K⟫, ⟪L⟫))) ⟪C⟫)

lemma joinHomEquiv_cond_iff {K L C : SSet.{u}} (p : L ⟶ C) (g : join.obj (K, L) ⟶ C) :
    (joinInr L).app K ≫ g = p ↔ ∀ (b : AugmentedSimplexCategoryᵒᵖ) (y : ⟪L⟫.obj b),
      (joinHomEquiv K L C g).app (op .star, b) (extPair termPt y) = (⟪p⟫ₘ).app b y := by
  constructor
  · rintro h ⟨b | b⟩ y
    · exact congrArg (fun q ↦ q.app (op b) y) h
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
  · intro h
    ext m y
    exact h (op (.of m.unop)) y

lemma star_tensorHom {x b' b : AugmentedSimplexCategory} (f₁ : WithInitial.star ⟶ x)
    (f₂ : b' ⟶ b) : f₁ ⊗ₘ f₂ = f₂ ≫ inr x b := by
  have h := AugmentedSimplexCategory.inr_comp_tensorHom f₁ f₂
  rcases b' with b' | b'
  · exact (Category.id_comp (f₁ ⊗ₘ f₂)).symm.trans h
  · exact WithInitial.starInitial.hom_ext _ _

lemma star_tensorHom_star {b' b : AugmentedSimplexCategory}
    (f₁ : WithInitial.star ⟶ WithInitial.star) (f₂ : b' ⟶ b) : f₁ ⊗ₘ f₂ = f₂ := by
  rcases b' with b' | b' <;> rcases b with b | b
  · rfl
  · exact (show PEmpty from f₂).elim
  · exact WithInitial.starInitial.hom_ext _ _
  · exact WithInitial.starInitial.hom_ext _ _

noncomputable def familyEquivHom {K L C : SSet.{u}} (p : L ⟶ C) :
    {φ : (externalProductBifunctor _ _ (Type u)).obj (⟪K⟫, ⟪L⟫) ⟶
        tensor AugmentedSimplexCategoryᵒᵖ ⋙ ⟪C⟫ //
      ∀ (b : AugmentedSimplexCategoryᵒᵖ) (y : ⟪L⟫.obj b),
        φ.app (op .star, b) (extPair termPt y) = (⟪p⟫ₘ).app b y} ≃ (K ⟶ sliceOver p) where
  toFun φ :=
    { app n := ↾fun k ↦
        ⟨{ app b := ↾fun y ↦ φ.1.app (op (.of n.unop), b) (extPair k y)
           naturality b b' g := by
             ext y
             refine Eq.trans ?_ (NatTrans.naturality_apply φ.1
               ((𝟙 _, g) : (op (WithInitial.of n.unop), b) ⟶ (op (WithInitial.of n.unop), b'))
               (extPair k y))
             exact congrArg (φ.1.app _)
               (Prod.ext (by exact (Functor.map_id_apply K n k).symm) rfl) },
          fun b σ ↦ by
            let f : (op (WithInitial.of n.unop), b) ⟶ (op WithInitial.star, b) :=
              ((WithInitial.starInitial.to (WithInitial.of n.unop)).op, 𝟙 b)
            have h := NatTrans.naturality_apply φ.1 f (extPair k σ)
            have e : (inr (inclusion.obj n.unop) b.unop).op =
                (tensor AugmentedSimplexCategoryᵒᵖ).map f := by
              have e' := star_tensorHom (WithInitial.starInitial.to (WithInitial.of n.unop))
                (𝟙 b.unop)
              rw [Category.id_comp] at e'
              exact congrArg Quiver.Hom.op e'.symm
            have h3 := congrArg (fun g ↦ ⟪C⟫.map g
              (φ.1.app (op (WithInitial.of n.unop), b) (extPair k σ))) e
            have h4 : ((externalProductBifunctor _ _ (Type u)).obj (⟪K⟫, ⟪L⟫)).map f
                (extPair k σ) = extPair termPt σ :=
              Prod.ext (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
                (by exact Functor.map_id_apply ⟪L⟫ _ σ)
            exact (h3.trans h.symm).trans ((congrArg (φ.1.app _) h4).trans (φ.2 b σ))⟩
      naturality n m θ := by
        ext k
        refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
        ext y
        refine Eq.trans ?_ (NatTrans.naturality_apply φ.1
          (((inclusion.map θ.unop).op, 𝟙 b) :
            (op (WithInitial.of n.unop), b) ⟶ (op (WithInitial.of m.unop), b)) (extPair k y))
        exact congrArg (φ.1.app _) (Prod.ext rfl (Functor.map_id_apply ⟪L⟫ _ y).symm) }
  invFun f :=
    ⟨{ app ab := ↾fun ky ↦ match ab, ky with
          | (op (.of n), b), (k, y) => (f.app (op n) k).1.app b y
          | (op .star, b), (_, y) => (⟪p⟫ₘ).app b y
       naturality := by
         rintro ⟨⟨a | a⟩, b⟩ ⟨⟨a' | a'⟩, b'⟩ ⟨fa, fb⟩
         · ext ⟨k, y⟩
           let θ : a' ⟶ a := fa.unop
           let v := f.app (op a) k
           have h1 := congrArg (fun w ↦ w.1.app b' (⟪L⟫.map fb y))
             (NatTrans.naturality_apply f θ.op k)
           have h2 := congrArg (⟪C⟫.map (inclusion.map θ ▷ b'.unop).op)
             (NatTrans.naturality_apply v.1 fb y)
           have h3 := (Functor.map_comp_apply ⟪C⟫ (WithInitial.of a ◁ fb.unop).op
             (inclusion.map θ ▷ b'.unop).op (v.1.app b y)).symm
           have h4 := congrArg (fun g ↦ ⟪C⟫.map (Quiver.Hom.op g) (v.1.app b y))
             (tensorHom_def (inclusion.map θ) fb.unop).symm
           exact h1.trans (h2.trans (h3.trans h4))
         · ext ⟨k, y⟩
           let v := f.app (op a) k
           have h1 := NatTrans.naturality_apply (⟪p⟫ₘ) fb y
           have h2 := congrArg (⟪C⟫.map fb) (v.2 b y).symm
           have h3 := (Functor.map_comp_apply ⟪C⟫ (inr (inclusion.obj a) b.unop).op fb
             (v.1.app b y)).symm
           have h4 := congrArg (fun g ↦ ⟪C⟫.map (Quiver.Hom.op g) (v.1.app b y))
             (star_tensorHom fa.unop fb.unop).symm
           exact h1.trans (h2.trans (h3.trans h4))
         · exact (show PEmpty from fa.unop).elim
         · ext ⟨k, y⟩
           have h1 := NatTrans.naturality_apply (⟪p⟫ₘ) fb y
           have h2 := congrArg (fun g ↦ ⟪C⟫.map (Quiver.Hom.op g) ((⟪p⟫ₘ).app b y))
             (star_tensorHom_star fa.unop fb.unop).symm
           exact h1.trans h2 },
      fun _ _ ↦ rfl⟩
  left_inv φ := by
    refine Subtype.ext ?_
    ext ⟨⟨a | a⟩, b⟩ ⟨k, y⟩
    · rfl
    · refine (φ.2 b y).symm.trans ?_
      exact congrArg (φ.1.app _) (Prod.ext (Subsingleton.elim (α := ⊤_ (Type u)) _ _) rfl)
  right_inv f := rfl

noncomputable def underHomEquivHom {L C : SSet.{u}} (p : L ⟶ C) (K : SSet.{u}) :
    UnderHom p K ≃ (K ⟶ sliceOver p) :=
  ((joinHomEquiv K L C).subtypeEquiv (joinHomEquiv_cond_iff p)).trans (familyEquivHom p)

noncomputable def UnderHom.precomp {L C : SSet.{u}} (p : L ⟶ C) {K' K : SSet.{u}} (k : K' ⟶ K)
    (g : UnderHom p K) : UnderHom p K' :=
  ⟨join.map ((k, 𝟙 L) : (K', L) ⟶ (K, L)) ≫ g.1, by
    have h : (joinInr L).app K' ≫ join.map ((k, 𝟙 L) : (K', L) ⟶ (K, L)) = (joinInr L).app K :=
      ((joinInr L).naturality k).symm.trans (Category.id_comp _)
    have h2 : ((joinInr L).app K' ≫ join.map ((k, 𝟙 L) : (K', L) ⟶ (K, L))) ≫ g.1 = p := by
      rw [h]
      exact g.2
    exact (Category.assoc _ _ _).symm.trans h2⟩

lemma underHomEquivHom_naturality {L C : SSet.{u}} (p : L ⟶ C) {K' K : SSet.{u}} (k : K' ⟶ K)
    (g : UnderHom p K) :
    underHomEquivHom p K' (UnderHom.precomp p k g) = k ≫ underHomEquivHom p K g := by
  ext n x
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
  ext y
  let φ := (externalProductBifunctor _ _ (Type u)).map
    ((⟪k⟫ₘ, ⟪𝟙 L⟫ₘ) : (⟪K'⟫, ⟪L⟫) ⟶ (⟪K⟫, ⟪L⟫))
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality φ) (op (WithInitial.of n.unop), b))
      (extPair x y)
  have hp : φ.app (op (WithInitial.of n.unop), b) (extPair x y) = extPair (k.app n x) y := by
    refine Prod.ext rfl ?_
    change (⟪𝟙 L⟫ₘ).app b y = y
    have e : (⟪𝟙 L⟫ₘ) = 𝟙 _ := by
      simp only [augMap, CategoryTheory.Functor.map_id]
    rw [e]
    rfl
  change (dropHomEquiv _ C (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ)) ≫
        g.1)).app (op (WithInitial.of n.unop ⊗ b.unop))
      (presheafJoinι ⟪K'⟫ ⟪L⟫ (op (.of n.unop)) b (extPair x y)) =
    (dropHomEquiv _ C g.1).app (op (WithInitial.of n.unop ⊗ b.unop))
      (presheafJoinι ⟪K⟫ ⟪L⟫ (op (.of n.unop)) b (extPair (k.app n x) y))
  refine Eq.trans (congrArg (fun q ↦ q.app (op (WithInitial.of n.unop ⊗ b.unop))
    (presheafJoinι ⟪K'⟫ ⟪L⟫ (op (.of n.unop)) b (extPair x y)))
      (dropHomEquiv_comp ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ) g.1)) ?_
  exact congrArg (fun z ↦ (dropHomEquiv _ C g.1).app (op (WithInitial.of n.unop ⊗ b.unop)) z)
    (h1.symm.trans (congrArg (presheafJoinι _ _ _ _) hp))

def Homotopic {X Y : SSet.{u}} (a b : X ⟶ Y) : Prop :=
  Relation.EqvGen (fun a b : X ⟶ Y ↦ Nonempty (Homotopy a b)) a b

noncomputable def homotopyPrecomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {f g : X ⟶ Y}
    (H : Homotopy f g) : Homotopy (e ≫ f) (e ≫ g) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm e)
    (Subcomplex.isInitialBot.hom_ext _ _)

noncomputable def homotopyPostcomp {X Y Y' : SSet.{u}} {f g : X ⟶ Y} (H : Homotopy f g)
    (k : Y ⟶ Y') : Homotopy (f ≫ k) (g ≫ k) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm k)
    (Subcomplex.isInitialBot.hom_ext _ _)

lemma Homotopic.precomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {f g : X ⟶ Y} (h : Homotopic f g) :
    Homotopic (e ≫ f) (e ≫ g) := by
  induction h with
  | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp e hab.some⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma Homotopic.postcomp {X Y Y' : SSet.{u}} {f g : X ⟶ Y} (h : Homotopic f g) (k : Y ⟶ Y') :
    Homotopic (f ≫ k) (g ≫ k) := by
  induction h with
  | rel a b hab => exact .rel _ _ ⟨homotopyPostcomp hab.some k⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

def IsHomotopyEquivalence {X Y : SSet.{u}} (g : X ⟶ Y) : Prop :=
  ∃ h : Y ⟶ X, Homotopic (g ≫ h) (𝟙 X) ∧ Homotopic (h ≫ g) (𝟙 Y)

end SSet.JoinSliceAgreement

namespace SSet

open CategoryTheory Simplicial Opposite JoinSliceAgreement

noncomputable def sliceOverIsoPrinted {L C : SSet.{u}} (p : L ⟶ C) :
    sliceOver p ≅ printedSliceOver p :=
  (NatIso.ofComponents (fun n ↦ (underHomEquivSliceOver p n.unop).toIso) (fun θ ↦ by
    ext g
    exact underHomEquivSliceOver_naturality p θ.unop g)).symm

theorem nonempty_sliceOver_iso_printed {L C : SSet.{u}} (p : L ⟶ C) :
    Nonempty (sliceOver p ≅ printedSliceOver p) :=
  ⟨sliceOverIsoPrinted p⟩

theorem sliceOver_universalProperty {L C : SSet.{u}} (p : L ⟶ C) :
    ∃ e : ∀ K : SSet.{u}, UnderHom p K ≃ (K ⟶ sliceOver p),
      ∀ {K' K : SSet.{u}} (k : K' ⟶ K) (g : UnderHom p K),
        e K' (UnderHom.precomp p k g) = k ≫ e K g :=
  ⟨underHomEquivHom p, underHomEquivHom_naturality p⟩

theorem isWeakEquivalence_of_isHomotopyEquivalence {X Y : SSet.{u}} (g : X ⟶ Y)
    (hg : IsHomotopyEquivalence g) : IsWeakEquivalence g := by
  obtain ⟨h, hgh, hhg⟩ := hg
  intro K _
  refine ⟨fun a ↦ ⟨h ≫ a, ?_⟩, fun b b' hbb ↦ ?_⟩
  · have e := hgh.postcomp a
    simp only [Category.assoc, Category.id_comp] at e
    exact e
  · have e : ∀ c : Y ⟶ K, Homotopic (h ≫ g ≫ c) c := fun c ↦ by
      simpa only [Category.assoc, Category.id_comp] using hhg.postcomp c
    exact .trans _ _ _ (.symm _ _ (e b))
      (.trans _ _ _ (Homotopic.precomp h hbb) (e b'))

theorem isWeakEquivalence_iff_isHomotopyEquivalence {X Y : SSet.{u}} [KanComplex X]
    [KanComplex Y] (g : X ⟶ Y) : IsWeakEquivalence g ↔ IsHomotopyEquivalence g := by
  refine ⟨fun hg ↦ ?_, isWeakEquivalence_of_isHomotopyEquivalence g⟩
  obtain ⟨h, hgh⟩ := (hg X).1 (𝟙 X)
  refine ⟨h, hgh, (hg Y).2 (h ≫ g) (𝟙 Y) ?_⟩
  have e := (show Homotopic (g ≫ h) (𝟙 X) from hgh).postcomp g
  simp only [Category.assoc, Category.id_comp] at e
  rw [Category.comp_id]
  exact e

end SSet

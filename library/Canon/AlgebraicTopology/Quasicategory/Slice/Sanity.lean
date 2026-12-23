import Canon.AlgebraicTopology.Quasicategory.Slice
import Canon.AlgebraicTopology.SimplicialSet.Cone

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

/-- The empty simplicial set, `PEmpty` in every degree. -/
def sliceEmptySSet : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

/-- The discrete simplicial set on two points (every simplicial operator acts as the
identity). -/
def discreteBool : SSet.{u} := (Functor.const _).obj (ULift.{u} Bool)

/-- The structure maps `P_a × Q_b → (P ⋆ Q)_{a ⊕ b}` are natural in `(a, b)`.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem Augmented.presheafJoinι_naturality (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    {a a' b b' : AugmentedSimplexCategoryᵒᵖ} (θ : a ⟶ a') (φ : b ⟶ b') (x : P.obj a)
    (y : Q.obj b) :
    Augmented.presheafJoinι P Q a' b' (P.map θ x, Q.map φ y) =
      (Augmented.presheafJoin.obj (P, Q)).map (θ ⊗ₘ φ)
        (Augmented.presheafJoinι P Q a b (x, y)) := by
  have h := NatTrans.naturality_apply ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app
    ((MonoidalCategory.externalProductBifunctor _ _ _).obj (P, Q)))
      ((θ, φ) : (a, b) ⟶ (a', b')) ((x, y) : P.obj a × Q.obj b)
  refine (congrArg (fun z ↦ Augmented.presheafJoinι P Q a' b' z) ?_).trans (h.trans ?_)
  · rfl
  · rfl

/-- The joining edge `x ⋆ y` of `X ⋆ Y` (from a vertex `x` of `X` to a vertex `y` of `Y`)
has its face `d₁` (its source) at `x ∈ X ⊆ X ⋆ Y`: `joinInl` is the `0`-end of the
joining edges.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem join_δ_one_presheafJoinι (X Y : SSet.{u}) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (join.obj (X, Y)).δ 1 (Augmented.presheafJoinι ⟪X⟫ ⟪Y⟫ (op (WithInitial.of ⦋0⦌))
      (op (WithInitial.of ⦋0⦌)) (x, y) : (join.obj (X, Y)) _⦋1⦌) =
        ((joinInl X).app Y).app _ x := by
  have e : (𝟙 (op (WithInitial.of ⦋0⦌)) ⊗ₘ
      (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op :
      op (WithInitial.of ⦋1⦌) ⟶ op (WithInitial.of ⦋0⦌)) =
        (inclusion.map (SimplexCategory.δ (1 : Fin 2))).op :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have h := Augmented.presheafJoinι_naturality ⟪X⟫ ⟪Y⟫ (a := op (WithInitial.of ⦋0⦌))
    (b := op (WithInitial.of ⦋0⦌)) (𝟙 _)
      (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op x y
  rw [e] at h
  refine h.symm.trans ?_
  exact congrArg (fun z ↦ Augmented.presheafJoinι ⟪X⟫ ⟪Y⟫ _ _ z)
    (Prod.ext (Functor.map_id_apply _ _ _)
      (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)))

/-- The joining edge `x ⋆ y` of `X ⋆ Y` has its face `d₀` (its target) at
`y ∈ Y ⊆ X ⋆ Y`: `joinInr` is the `1`-end of the joining edges.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem join_δ_zero_presheafJoinι (X Y : SSet.{u}) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (join.obj (X, Y)).δ 0 (Augmented.presheafJoinι ⟪X⟫ ⟪Y⟫ (op (WithInitial.of ⦋0⦌))
      (op (WithInitial.of ⦋0⦌)) (x, y) : (join.obj (X, Y)) _⦋1⦌) =
        ((joinInr Y).app X).app _ y := by
  have e : ((WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op ⊗ₘ
      𝟙 (op (WithInitial.of ⦋0⦌)) :
      op (WithInitial.of ⦋1⦌) ⟶ op (WithInitial.of ⦋0⦌)) =
        (inclusion.map (SimplexCategory.δ (0 : Fin 2))).op :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have h := Augmented.presheafJoinι_naturality ⟪X⟫ ⟪Y⟫ (a := op (WithInitial.of ⦋0⦌))
    (b := op (WithInitial.of ⦋0⦌)) (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op
      (𝟙 _) x y
  rw [e] at h
  refine h.symm.trans ?_
  exact congrArg (fun z ↦ Augmented.presheafJoinι ⟪X⟫ ⟪Y⟫ _ _ z)
    (Prod.ext (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _))
      (Functor.map_id_apply _ _ _))

/-- The map of `Δ₊` to its terminal object `⦋0⦌`. -/
def augmentedToZero : (a : AugmentedSimplexCategory) → (a ⟶ WithInitial.of ⦋0⦌)
  | .star => WithInitial.starInitial.to _
  | .of n => (SimplexCategory.const n ⦋0⦌ 0 : n ⟶ ⦋0⦌)

/-- `⦋0⦌` is terminal in `Δ₊`. -/
theorem augmentedToZero_unique {a : AugmentedSimplexCategory} (f : a ⟶ WithInitial.of ⦋0⦌) :
    f = augmentedToZero a := by
  rcases a with n | _
  · change n ⟶ ⦋0⦌ at f
    exact SimplexCategory.eq_const_to_zero f
  · exact WithInitial.starInitial.hom_ext _ _

/-- The presheaf `Hom(−, ⦋0⦌ ⊗ ⦋0⦌) = Hom(−, ⦋1⦌)` on `Δ₊`. -/
abbrev joinSideTarget : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  yoneda.obj (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋0⦌) ⋙
    CategoryTheory.uliftFunctor.{u, 0}

/-- The side map `P ⋆ Q ⟶ Hom(−, ⦋1⦌)`, sending `P_a × Q_b` to
`a ⊕ b ⟶ ⦋0⦌ ⊕ ⦋0⦌` (the join of `P ⟶ 1` and `Q ⟶ 1`), built from the universal
property of the Kan extension. -/
noncomputable def joinSideMap (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) :
    Augmented.presheafJoin.obj (P, Q) ⟶ joinSideTarget.{u} :=
  Functor.descOfIsLeftKanExtension _ ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app
    ((MonoidalCategory.externalProductBifunctor _ _ _).obj (P, Q))) _
    { app j := ↾fun _ ↦ ULift.up (augmentedToZero j.1.unop ⊗ₘ augmentedToZero j.2.unop)
      naturality j j' g := by
        ext p
        apply ULift.ext
        change augmentedToZero j'.1.unop ⊗ₘ augmentedToZero j'.2.unop =
          (g.1.unop ⊗ₘ g.2.unop) ≫ (augmentedToZero j.1.unop ⊗ₘ augmentedToZero j.2.unop)
        rw [tensorHom_comp_tensorHom]
        congr 1 <;> exact (augmentedToZero_unique _).symm }

/-- The side map on the structure maps of the join. -/
theorem joinSideMap_presheafJoinι (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (a b : AugmentedSimplexCategoryᵒᵖ) (x : P.obj a) (y : Q.obj b) :
    (joinSideMap P Q).app (a ⊗ b) (Augmented.presheafJoinι P Q a b (x, y)) =
      ULift.up (augmentedToZero a.unop ⊗ₘ augmentedToZero b.unop) :=
  ConcreteCategory.congr_hom (Functor.descOfIsLeftKanExtension_fac_app _
    ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app
      ((MonoidalCategory.externalProductBifunctor _ _ _).obj (P, Q))) _ _ (a, b))
        ((x, y) : P.obj a × Q.obj b)

/-- The side map at `⦋n⦌`, as a map `⦋n⦌ ⟶ ⦋1⦌` of `Δ`. -/
noncomputable def joinSideEval (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (n : SimplexCategory) (t : (Augmented.presheafJoin.obj (P, Q)).obj (op (WithInitial.of n))) :
    n ⟶ ⦋1⦌ :=
  ((joinSideMap P Q).app _ t).down

/-- The side map on a joining edge. -/
theorem joinSideEval_ι (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (x : P.obj (op (WithInitial.of ⦋0⦌))) (y : Q.obj (op (WithInitial.of ⦋0⦌))) :
    joinSideEval P Q ⦋1⦌ (Augmented.presheafJoinι P Q _ _ (x, y)) =
      (augmentedToZero (WithInitial.of ⦋0⦌) ⊗ₘ augmentedToZero (WithInitial.of ⦋0⦌) :
        WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋0⦌ ⟶ _) :=
  congrArg ULift.down (joinSideMap_presheafJoinι P Q _ _ x y)

/-- The side map on the left summand. -/
theorem joinSideEval_ιl (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) (n : SimplexCategory)
    (x : P.obj (op (WithInitial.of n))) (y : Q.obj (op WithInitial.star)) :
    joinSideEval P Q n (Augmented.presheafJoinι P Q _ _ (x, y)) =
      (augmentedToZero (WithInitial.of n) ⊗ₘ augmentedToZero WithInitial.star :
        WithInitial.of n ⊗ WithInitial.star ⟶ _) :=
  congrArg ULift.down (joinSideMap_presheafJoinι P Q _ _ x y)

/-- The side map on the right summand. -/
theorem joinSideEval_ιr (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) (n : SimplexCategory)
    (x : P.obj (op WithInitial.star)) (y : Q.obj (op (WithInitial.of n))) :
    joinSideEval P Q n (Augmented.presheafJoinι P Q _ _ (x, y)) =
      (augmentedToZero WithInitial.star ⊗ₘ augmentedToZero (WithInitial.of n) :
        WithInitial.star ⊗ WithInitial.of n ⟶ _) :=
  congrArg ULift.down (joinSideMap_presheafJoinι P Q _ _ x y)

/-- The side map is natural. -/
theorem joinSideEval_map (P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) {m n : SimplexCategory}
    (f : m ⟶ n) (z : (Augmented.presheafJoin.obj (P, Q)).obj (op (WithInitial.of n))) :
    joinSideEval P Q m ((Augmented.presheafJoin.obj (P, Q)).map (inclusion.map f).op z) =
      f ≫ joinSideEval P Q n z :=
  congrArg ULift.down (NatTrans.naturality_apply (joinSideMap P Q) (inclusion.map f).op z)

/-- The inclusions `X ⟶ X ⋆ Y ⟵ Y` have disjoint images: no simplex of `X ⋆ Y` comes from
both `X` and `Y`.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem joinInl_ne_joinInr (X Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) (x : X.obj n)
    (y : Y.obj n) : ((joinInl X).app Y).app n x ≠ ((joinInr Y).app X).app n y := by
  intro h
  have e := (congrArg (fun g ↦ g.toOrderHom 0)
    (joinSideEval_ιl ⟪X⟫ ⟪Y⟫ n.unop x (Types.terminalIso.inv PUnit.unit))).symm.trans
      ((congrArg (fun t ↦ (joinSideEval ⟪X⟫ ⟪Y⟫ n.unop t).toOrderHom 0) h).trans
        (congrArg (fun g ↦ g.toOrderHom 0)
          (joinSideEval_ιr ⟪X⟫ ⟪Y⟫ n.unop (Types.terminalIso.inv PUnit.unit) y)))
  exact absurd (show (0 : Fin 2) = 1 from e) (by decide)

/-- `joinInl` agrees with the inclusion `Augmented.presheafJoinInl` of
`Canon.AlgebraicTopology.SimplicialSet.Cone` at the point of the trivial augmentation of `Y`.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem joinInl_app_app_eq_presheafJoinInl (X Y : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (x : X.obj n) :
    ((joinInl X).app Y).app n x =
      (Augmented.presheafJoinInl ⟪X⟫ ⟪Y⟫ (Types.terminalIso.inv PUnit.unit)).app
        (op (WithInitial.of n.unop)) x := by
  change _ = (Augmented.presheafJoin.obj _).map _ _
  have : (ρ_ (op (WithInitial.of n.unop) : AugmentedSimplexCategoryᵒᵖ)).hom = 𝟙 _ :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ rfl)
  rw [this]; erw [CategoryTheory.Functor.map_id]
  rfl

/-- `joinInr` agrees with the inclusion `Augmented.presheafJoinInr` of
`Canon.AlgebraicTopology.SimplicialSet.Cone` at the point of the trivial augmentation of `X`.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem joinInr_app_app_eq_presheafJoinInr (X Y : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (y : Y.obj n) :
    ((joinInr Y).app X).app n y =
      (Augmented.presheafJoinInr ⟪X⟫ ⟪Y⟫ (Types.terminalIso.inv PUnit.unit)).app
        (op (WithInitial.of n.unop)) y := by
  change _ = (Augmented.presheafJoin.obj _).map _ _
  have : (λ_ (op (WithInitial.of n.unop) : AugmentedSimplexCategoryᵒᵖ)).hom = 𝟙 _ :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ rfl)
  rw [this]; erw [CategoryTheory.Functor.map_id]
  rfl

/-- Degenerate case: the slice `f/Δ⁰` under any `f : X ⟶ Δ⁰` has exactly one `n`-simplex.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem coslice_toStdSimplexZero (X : SSet.{u}) (f : X ⟶ Δ[0]) (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((coslice f).obj n)) :=
  ⟨{ default := ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.ext₀⟩
     uniq := fun _ ↦ Subtype.ext stdSimplex.ext₀ }⟩

/-- Degenerate case: the slice `Δ⁰/f` over any `f : X ⟶ Δ⁰` has exactly one `n`-simplex.
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem slice_toStdSimplexZero (X : SSet.{u}) (f : X ⟶ Δ[0]) (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((slice f).obj n)) :=
  ⟨{ default := ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.ext₀⟩
     uniq := fun _ ↦ Subtype.ext stdSimplex.ext₀ }⟩

/-- For the discrete simplicial set `D` on two points, `𝟙_D/D` has no vertex: a cone
`D ⋆ Δ⁰ ⟶ D` under `𝟙_D` would join both points to the cone point, but `D` has no
non-degenerate edge. (Without the restriction condition there would be vertices.)
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem coslice_id_discreteBool_isEmpty : IsEmpty ((coslice (𝟙 discreteBool.{u})) _⦋0⦌) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
  let v : Δ[0] _⦋0⦌ := yonedaEquiv (𝟙 _)
  have key : ∀ b : ULift.{u} Bool, g.app _ (((joinInr Δ[0]).app discreteBool).app _ v) = b := by
    intro b
    have h1 := (congrArg (fun t ↦ g.app _ t)
      (join_δ_one_presheafJoinι discreteBool Δ[0] b v)).symm.trans
        (NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 2)).op _)
    have h0 := (congrArg (fun t ↦ g.app _ t)
      (join_δ_zero_presheafJoinι discreteBool Δ[0] b v)).symm.trans
        (NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 2)).op _)
    have hl : g.app _ (((joinInl discreteBool).app Δ[0]).app _ b) = b :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) b
    exact h0.trans (h1.symm.trans hl)
  exact absurd ((key ⟨true⟩).symm.trans (key ⟨false⟩))
    fun h ↦ absurd (congrArg ULift.down h) (by decide)

/-- For the discrete simplicial set `D` on two points, `D/𝟙_D` has no vertex: a cone
`Δ⁰ ⋆ D ⟶ D` over `𝟙_D` would join the cone point to both points, but `D` has no
non-degenerate edge. (Without the restriction condition there would be vertices.)
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem slice_id_discreteBool_isEmpty : IsEmpty ((slice (𝟙 discreteBool.{u})) _⦋0⦌) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
  let v : Δ[0] _⦋0⦌ := yonedaEquiv (𝟙 _)
  have key : ∀ b : ULift.{u} Bool, g.app _ (((joinInl Δ[0]).app discreteBool).app _ v) = b := by
    intro b
    have h1 := (congrArg (fun t ↦ g.app _ t)
      (join_δ_one_presheafJoinι Δ[0] discreteBool v b)).symm.trans
        (NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 2)).op _)
    have h0 := (congrArg (fun t ↦ g.app _ t)
      (join_δ_zero_presheafJoinι Δ[0] discreteBool v b)).symm.trans
        (NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 2)).op _)
    have hr : g.app _ (((joinInr discreteBool).app Δ[0]).app _ b) = b :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) b
    exact h1.trans (h0.symm.trans hr)
  exact absurd ((key ⟨true⟩).symm.trans (key ⟨false⟩))
    fun h ↦ absurd (congrArg ULift.down h) (by decide)

/-- `slice_id_discreteBool_isEmpty` with the discrete simplicial set on two points written out:
`D/𝟙_D` has no vertex. Fails if the restriction condition is dropped (a constant map
`Δ⁰ ⋆ D ⟶ D` would be a vertex).
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem slice_id_constBool_isEmpty :
    IsEmpty ((slice (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) : SSet.{u})))
      _⦋0⦌) :=
  slice_id_discreteBool_isEmpty

/-- Orientation of `f/A`: for the vertex `1 : Δ⁰ ⟶ Δ¹`, a cone under `1` sends both ends of
`Δ⁰ ⋆ Δ⁰` to `1` (the edge `1 → apex` of `Δ¹` is degenerate). Fails if `coslice` is built on
`Δⁿ ⋆ X` (the side map `Δ⁰ ⋆ Δ⁰ ⟶ Δ¹` is then a cone over `1` sending the first end to `0`).
Catalogue: ht-con-slice-comma-construction-for-simplicial-sets. -/
theorem coslice_const_one_vertices
    (g : (coslice (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
      _⦋0⦌) :
    g.1.app _ (((joinInl Δ[0]).app Δ[0]).app _ (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.obj₀Equiv.symm 1 ∧
      g.1.app _ (((joinInr Δ[0]).app Δ[0]).app _ (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨g, hg⟩ := g
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hl : g.app _ (((joinInl Δ[0]).app Δ[0]).app _ v) = stdSimplex.obj₀Equiv.symm 1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) v).trans
      (stdSimplex.obj₀Equiv.injective rfl)
  refine ⟨hl, ?_⟩
  let ε := g.app _ (Augmented.presheafJoinι ⟪(Δ[0] : SSet.{u})⟫ ⟪(Δ[0] : SSet.{u})⟫
    (op (WithInitial.of ⦋0⦌)) (op (WithInitial.of ⦋0⦌)) (v, v))
  have h1 := (congrArg (fun t ↦ g.app _ t) (join_δ_one_presheafJoinι Δ[0] Δ[0] v v)).symm.trans
    (NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 2)).op _)
  have h0 := (congrArg (fun t ↦ g.app _ t) (join_δ_zero_presheafJoinι Δ[0] Δ[0] v v)).symm.trans
    (NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 2)).op _)
  have e0 : (stdSimplex.objEquiv ε).toOrderHom 0 = 1 :=
    (congrArg (fun x ↦ stdSimplex.obj₀Equiv x) (h1.symm.trans hl) : _)
  have hm := (stdSimplex.objEquiv ε).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [e0] at hm
  refine h0.trans (stdSimplex.obj₀Equiv.injective ?_)
  change (stdSimplex.objEquiv ε).toOrderHom 1 = 1
  exact le_antisymm (Fin.le_last _) hm

/-- `X ⋆′ ∅ = ∅` (whereas `X ⋆ ∅ = X`): the modified join with the empty simplicial set
on the right has no simplices.
Catalogue: ht-con-the-modified-join-bifunctor-on-simplicial-sets-and-its-marke. -/
theorem modifiedJoin_empty_right (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((modifiedJoin.obj (X, sliceEmptySSet)).obj n) := by
  have hQ : ∀ b, IsEmpty ((equivAugmentedSimplicialObject.inverse.obj
      (augmentπ₀.obj sliceEmptySSet.{u})).obj b) := by
    rintro ⟨b | _⟩
    · exact ⟨fun y ↦ (y : PEmpty).elim⟩
    · exact ⟨fun c ↦ by
        obtain ⟨v, -⟩ := π₀.mk_surjective (c : π₀ sliceEmptySSet.{u})
        exact (v : PEmpty).elim⟩
  let β : (externalProductBifunctor _ _ _).obj (equivAugmentedSimplicialObject.inverse.obj
      (augmentπ₀.obj X), equivAugmentedSimplicialObject.inverse.obj
        (augmentπ₀.obj sliceEmptySSet.{u})) ⟶
      tensor AugmentedSimplexCategoryᵒᵖ ⋙ (Functor.const _).obj PEmpty.{u + 1} :=
    { app j := ↾fun p ↦ (hQ j.2).elim p.2
      naturality _ _ _ := by ext p; exact (hQ _).elim p.2 }
  exact ⟨fun z ↦ PEmpty.elim ((Functor.descOfIsLeftKanExtension _
    ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app _) _ β).app
      (op (WithInitial.of n.unop)) z)⟩

/-- `∅ ⋆′ Y = ∅`: the modified join with the empty simplicial set on the left has no
simplices.
Catalogue: ht-con-the-modified-join-bifunctor-on-simplicial-sets-and-its-marke. -/
theorem modifiedJoin_empty_left (Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((modifiedJoin.obj (sliceEmptySSet, Y)).obj n) := by
  have hP : ∀ b, IsEmpty ((equivAugmentedSimplicialObject.inverse.obj
      (augmentπ₀.obj sliceEmptySSet.{u})).obj b) := by
    rintro ⟨b | _⟩
    · exact ⟨fun y ↦ (y : PEmpty).elim⟩
    · exact ⟨fun c ↦ by
        obtain ⟨v, -⟩ := π₀.mk_surjective (c : π₀ sliceEmptySSet.{u})
        exact (v : PEmpty).elim⟩
  let β : (externalProductBifunctor _ _ _).obj (equivAugmentedSimplicialObject.inverse.obj
      (augmentπ₀.obj sliceEmptySSet.{u}), equivAugmentedSimplicialObject.inverse.obj
        (augmentπ₀.obj Y)) ⟶
      tensor AugmentedSimplexCategoryᵒᵖ ⋙ (Functor.const _).obj PEmpty.{u + 1} :=
    { app j := ↾fun p ↦ (hP j.1).elim p.1
      naturality _ _ _ := by ext p; exact (hP _).elim p.1 }
  exact ⟨fun z ↦ PEmpty.elim ((Functor.descOfIsLeftKanExtension _
    ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app _) _ β).app
      (op (WithInitial.of n.unop)) z)⟩

/-- A marked edge `x` of `X`, joined with a path component `c` of `Y`, is a marked edge of
the marked modified join `X ⋆′ Y`.
Catalogue: ht-con-the-modified-join-bifunctor-on-simplicial-sets-and-its-marke. -/
theorem Marked.modifiedJoin_marked_of_left (K : Marked.{u} × Marked.{u})
    (x : K.1.toSSet _⦋1⦌) (hx : x ∈ K.1.marked) (c : π₀ K.2.toSSet) :
    Augmented.presheafJoinι ⟪K.1.toSSet⟫₀ ⟪K.2.toSSet⟫₀ (op (WithInitial.of ⦋1⦌))
      (op WithInitial.star) (x, c) ∈ (Marked.modifiedJoin.obj K).marked :=
  Or.inr (Or.inl ⟨x, hx, c, rfl⟩)

/-- Upper bound on the marking: a joining edge `v ⋆ w` of `X ⋆′ Y` (from a vertex of `X` to
a vertex of `Y`) is never marked, whatever the markings of `X` and `Y`.
Catalogue: ht-con-the-modified-join-bifunctor-on-simplicial-sets-and-its-marke. -/
theorem Marked.modifiedJoin_joining_not_marked (K : Marked.{u} × Marked.{u})
    (v : K.1.toSSet _⦋0⦌) (w : K.2.toSSet _⦋0⦌) :
    (Augmented.presheafJoinι ⟪K.1.toSSet⟫₀ ⟪K.2.toSSet⟫₀
      (op (WithInitial.of ⦋0⦌)) (op (WithInitial.of ⦋0⦌)) (v, w) :
        (SSet.modifiedJoin.obj (K.1.toSSet, K.2.toSSet)) _⦋1⦌) ∉
      (Marked.modifiedJoin.obj K).marked := by
  set P := ⟪K.1.toSSet⟫₀
  set Q := ⟪K.2.toSSet⟫₀
  have key := joinSideEval_ι P Q v w
  rintro (⟨m, hm, f, z, hz⟩ | ⟨x, -, c, he⟩ | ⟨y, -, c, he⟩)
  · obtain rfl : m = 0 := by omega
    have h := joinSideEval_map P Q f z
    have hz' : (Augmented.presheafJoin.obj (P, Q)).map (inclusion.map f).op z =
        Augmented.presheafJoinι P Q (op (WithInitial.of ⦋0⦌)) (op (WithInitial.of ⦋0⦌))
          ((v, w) : P.obj (op (WithInitial.of ⦋0⦌)) × Q.obj (op (WithInitial.of ⦋0⦌))) :=
      hz
    rw [hz', key] at h
    have h0 := congrArg (fun g ↦ g.toOrderHom 0) h
    have h1 := congrArg (fun g ↦ g.toOrderHom 1) h
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at h0 h1
    rw [show f.toOrderHom 1 = f.toOrderHom 0 from Subsingleton.elim (α := Fin 1) _ _] at h1
    exact absurd (h0.trans h1.symm) (by decide)
  · have h := (congrArg (fun g ↦ g.toOrderHom 1) (joinSideEval_ιl P Q ⦋1⦌ x c)).symm.trans
      ((congrArg (fun t ↦ (joinSideEval P Q ⦋1⦌ t).toOrderHom 1) he).trans
        (congrArg (fun g ↦ g.toOrderHom 1) key))
    exact absurd h (by decide)
  · have h := (congrArg (fun g ↦ g.toOrderHom 0) (joinSideEval_ιr P Q ⦋1⦌ c y)).symm.trans
      ((congrArg (fun t ↦ (joinSideEval P Q ⦋1⦌ t).toOrderHom 0) he).trans
        (congrArg (fun g ↦ g.toOrderHom 0) key))
    exact absurd h (by decide)

/-- The joining edge of `(Δ⁰)♯ ⋆′ (Δ⁰)♯` is not marked, although both factors are
sharp.
Catalogue: ht-con-the-modified-join-bifunctor-on-simplicial-sets-and-its-marke. -/
theorem Marked.modifiedJoin_sharp_stdSimplex_zero_joining_not_marked
    (v w : Δ[0] _⦋0⦌) :
    (Augmented.presheafJoinι ⟪Δ[0]⟫₀ ⟪Δ[0]⟫₀
      (op (WithInitial.of ⦋0⦌)) (op (WithInitial.of ⦋0⦌)) (v, w) :
        (SSet.modifiedJoin.obj (Δ[0], Δ[0])) _⦋1⦌) ∉
      (Marked.modifiedJoin.obj (Marked.sharp Δ[0], Marked.sharp Δ[0])).marked :=
  Marked.modifiedJoin_joining_not_marked (Marked.sharp Δ[0], Marked.sharp Δ[0]) v w

/-- Upper bound on the marking: the marked edges of `X♭ ⋆′ Y♭` are exactly the degenerate
edges (in particular for `(Δⁿ)♭ ⋆′ (Δᵏ)♭ = (Δⁿ ⋆ Δᵏ)♭`).
Catalogue: ht-con-the-modified-join-bifunctor-on-simplicial-sets-and-its-marke. -/
theorem Marked.modifiedJoin_flat_marked (X Y : SSet.{u}) :
    (Marked.modifiedJoin.obj (Marked.flat X, Marked.flat Y)).marked =
      (SSet.modifiedJoin.obj (X, Y)).degenerate 1 := by
  ext e
  refine ⟨?_, fun h ↦ Or.inl h⟩
  rintro (h | ⟨x, ⟨m, hm, f, x₀, rfl⟩, c, rfl⟩ |
    ⟨y, ⟨m, hm, f, y₀, rfl⟩, c, rfl⟩)
  · exact h
  · refine ⟨m, hm, f, Augmented.presheafJoinι ⟪X⟫₀ ⟪Y⟫₀
      (op (WithInitial.of ⦋m⦌)) (op WithInitial.star) (x₀, c), ?_⟩
    have := Augmented.presheafJoinι_naturality ⟪X⟫₀ ⟪Y⟫₀
      ((inclusion.map f).op) (𝟙 (op WithInitial.star)) x₀ c
    erw [Functor.map_id_apply] at this
    exact this.symm
  · refine ⟨m, hm, f, Augmented.presheafJoinι ⟪X⟫₀ ⟪Y⟫₀
      (op WithInitial.star) (op (WithInitial.of ⦋m⦌)) (c, y₀), ?_⟩
    have := Augmented.presheafJoinι_naturality ⟪X⟫₀ ⟪Y⟫₀
      (𝟙 (op WithInitial.star)) ((inclusion.map f).op) c y₀
    erw [Functor.map_id_apply] at this
    exact this.symm

/-- Degenerate case: into a maximally marked `Y♯`, every edge of `dec_l((Δⁿ)♭, Y♯)` is
marked.
Catalogue: ht-con-d-calage. -/
theorem Marked.decalageLeft_sharp (n : ℕ) (Y : SSet.{u}) :
    ((Marked.decalageLeft n).obj (Marked.sharp Y)).marked = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Or.inr fun _ _ ↦ trivial

/-- Degenerate case: into a maximally marked `Y♯`, every edge of `dec_r(Y♯, (Δⁿ)♭)` is
marked.
Catalogue: ht-con-d-calage. -/
theorem Marked.decalageRight_sharp (n : ℕ) (Y : SSet.{u}) :
    ((Marked.decalageRight n).obj (Marked.sharp Y)).marked = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Or.inr fun _ _ ↦ trivial

/-- The `k`-simplices of `dec_l((Δⁿ)♭, X♭)` are the maps `Δⁿ ⋆′ Δᵏ ⟶ X` of
underlying simplicial sets, subject to no further condition.
Catalogue: ht-con-d-calage. -/
theorem Marked.decalageLeft_flat_obj (n k : ℕ) (X : SSet.{u}) :
    Nonempty (((Marked.decalageLeft n).obj (Marked.flat X)).toSSet _⦋k⦌ ≃
      (SSet.modifiedJoin.obj (Δ[n], Δ[k]) ⟶ X)) :=
  ⟨{ toFun α := Marked.Hom.hom α
     invFun g := ⟨g, fun _ he ↦
       degenerate_app_apply ((Marked.modifiedJoin_flat_marked Δ[n] Δ[k]).subset he) g⟩
     left_inv _ := rfl
     right_inv _ := rfl }⟩

/-- The `k`-simplices of `dec_r(X♭, (Δⁿ)♭)` are the maps `Δᵏ ⋆′ Δⁿ ⟶ X` of
underlying simplicial sets, subject to no further condition.
Catalogue: ht-con-d-calage. -/
theorem Marked.decalageRight_flat_obj (n k : ℕ) (X : SSet.{u}) :
    Nonempty (((Marked.decalageRight n).obj (Marked.flat X)).toSSet _⦋k⦌ ≃
      (SSet.modifiedJoin.obj (Δ[k], Δ[n]) ⟶ X)) :=
  ⟨{ toFun α := Marked.Hom.hom α
     invFun g := ⟨g, fun _ he ↦
       degenerate_app_apply ((Marked.modifiedJoin_flat_marked Δ[k] Δ[n]).subset he) g⟩
     left_inv _ := rfl
     right_inv _ := rfl }⟩

end SSet

import Canon.AlgebraicTopology.SimplicialSet.Cone

/-!
# The left cone on a simplex

The join of two representable presheaves on the augmented simplex category is represented by the
ordinal sum. So the left cone on a simplex is a simplex of one dimension more, whose first vertex is
the cone point and whose opposite face is the base.

## Main results

* `ComplementaryLemmas.ConeSimplex.bijective_map_joinTop`: the join of two representable presheaves.
* `ComplementaryLemmas.ConeSimplex.exists_iso_leftCone_stdSimplex`: the left cone on a simplex.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite AugmentedSimplexCategory
open MonoidalCategory.ExternalProduct

noncomputable section

namespace ComplementaryLemmas.ConeSimplex

open SSet

/-- The trivial augmentation of `Δ[n]` is represented by `⦋n⦌`. -/
def simplexRepresentableBy (n : SimplexCategory) :
    (trivAugmentationPresheaf (stdSimplex.{u}.obj n)).RepresentableBy (WithInitial.of n) where
  homEquiv {a} := match a with
    | .of k => (stdSimplex.objEquiv (n := n) (m := op k)).symm
    | .star => (Equiv.ofUnique PUnit.{1} PUnit.{u + 1}).trans Types.terminalIso.toEquiv.symm
  homEquiv_comp {a b} f g := by
    match a, b, f, g with
    | .of _, .of _, f, g => rfl
    | .star, _, _, _ => exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
    | .of _, .star, f, _ => exact (show PEmpty from f).elim

variable {P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} {a b : AugmentedSimplexCategory}

/-- The universal element of the join of two representable presheaves. -/
def joinTop (rP : P.RepresentableBy a) (rQ : Q.RepresentableBy b) :
    (Augmented.presheafJoin.obj (P, Q)).obj (op (a ⊗ b)) :=
  (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (P, Q))).app
    (op a, op b)) ((rP.homEquiv (𝟙 a), rQ.homEquiv (𝟙 b)) : P.obj (op a) × Q.obj (op b))

/-- The join of two representable presheaves is represented by the ordinal sum. -/
theorem bijective_map_joinTop (rP : P.RepresentableBy a) (rQ : Q.RepresentableBy b)
    (c : AugmentedSimplexCategory) : Function.Bijective fun f : c ⟶ a ⊗ b =>
      (Augmented.presheafJoin.obj (P, Q)).map f.op (joinTop rP rQ) := by
  let L := tensor AugmentedSimplexCategoryᵒᵖ
  let F := (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ
    (Type u)).obj (P, Q)
  let J := L.lan.obj F
  let η : F ⟶ L ⋙ J := L.lanUnit.app F
  let R : AugmentedSimplexCategoryᵒᵖ ⥤ Type u := uliftYoneda.{u}.obj (a ⊗ b)
  let κ' : F ⟶ L ⋙ R :=
    { app p := ↾fun z : P.obj p.1 × Q.obj p.2 =>
        ULift.up (rP.homEquiv.symm z.1 ⊗ₘ rQ.homEquiv.symm z.2)
      naturality p p' f := by
        ext z
        refine ULift.ext _ _ ?_
        change rP.homEquiv.symm (P.map f.1 z.1) ⊗ₘ rQ.homEquiv.symm (Q.map f.2 z.2) =
          (f.1.unop ⊗ₘ f.2.unop) ≫ (rP.homEquiv.symm z.1 ⊗ₘ rQ.homEquiv.symm z.2)
        rw [tensorHom_comp_tensorHom, rP.comp_homEquiv_symm, rQ.comp_homEquiv_symm]
        rfl }
  let κ : J ⟶ R := J.descOfIsLeftKanExtension η R κ'
  have hκ (p : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ) (z : F.obj p) :
      κ.app _ (η.app p z) = κ'.app p z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (J.descOfIsLeftKanExtension_fac η R κ') p) z
  have hη (p : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ)
      (z : P.obj p.1 × Q.obj p.2) : J.map (rP.homEquiv.symm z.1 ⊗ₘ rQ.homEquiv.symm z.2).op
        (joinTop rP rQ) = η.app p z := by
    refine (NatTrans.naturality_apply η
      (((rP.homEquiv.symm z.1).op, (rQ.homEquiv.symm z.2).op) : (op a, op b) ⟶ p)
      ((rP.homEquiv (𝟙 a), rQ.homEquiv (𝟙 b)) : P.obj (op a) × Q.obj (op b))).symm.trans
        (congrArg (η.app p) (Prod.ext ?_ ?_))
    · exact (rP.homEquiv_comp _ _).symm.trans
        ((congrArg rP.homEquiv (Category.comp_id _)).trans (Equiv.apply_symm_apply _ _))
    · exact (rQ.homEquiv_comp _ _).symm.trans
        ((congrArg rQ.homEquiv (Category.comp_id _)).trans (Equiv.apply_symm_apply _ _))
  have hid : κ ≫ { app c := ↾fun f : ULift (c.unop ⟶ a ⊗ b) => J.map f.down.op (joinTop rP rQ)
                   naturality c c' g := by
                     ext f
                     exact J.map_comp_apply f.down.op g (joinTop rP rQ) } = 𝟙 J :=
    J.hom_ext_of_isLeftKanExtension η _ _ (by
      ext p z
      refine (congrArg (fun t : ULift (_ ⟶ a ⊗ b) => J.map t.down.op (joinTop rP rQ))
        (hκ p z)).trans (hη p z))
  have htop (f : c ⟶ a ⊗ b) : κ.app _ (J.map f.op (joinTop rP rQ)) = ULift.up f := by
    refine (NatTrans.naturality_apply κ f.op (joinTop rP rQ)).trans
      ((congrArg (R.map f.op) (hκ (op a, op b) _)).trans (ULift.ext _ _ ?_))
    change f ≫ (rP.homEquiv.symm (rP.homEquiv (𝟙 a)) ⊗ₘ rQ.homEquiv.symm (rQ.homEquiv (𝟙 b))) = f
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, id_tensorHom_id, Category.comp_id]
  refine ⟨fun f g h => ?_, fun z => ⟨(κ.app _ z).down, ?_⟩⟩
  · exact ULift.up_injective ((htop f).symm.trans ((congrArg (κ.app (op c)) h).trans (htop g)))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hid (op c)) z

/-- The universal element of the join restricts to that of the second factor. -/
theorem presheafJoinInr_app (rP : P.RepresentableBy a) (rQ : Q.RepresentableBy b)
    (x : P.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) :
    (Augmented.presheafJoinInr P Q x).app (op b) (rQ.homEquiv (𝟙 b)) =
      (Augmented.presheafJoin.obj (P, Q)).map (inr a b).op (joinTop rP rQ) := by
  let J := Augmented.presheafJoin.obj (P, Q)
  let ι (p : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ)
      (z : P.obj p.1 × Q.obj p.2) : J.obj (p.1 ⊗ p.2) :=
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ _).obj (P, Q))).app p z
  have hx : P.map (WithInitial.starInitial.to a).op (rP.homEquiv (𝟙 a)) = x :=
    (rP.homEquiv_comp _ _).symm.trans ((Equiv.eq_symm_apply _).1
      (WithInitial.starInitial.hom_ext _ (rP.homEquiv.symm x)))
  have h : ι (𝟙_ _, op b) (x, rQ.homEquiv (𝟙 b)) =
      J.map (WithInitial.starInitial.to a ▷ b).op (joinTop rP rQ) :=
    (congrArg (ι _) (Prod.ext hx.symm (Q.map_id_apply _ _).symm)).trans
      (NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ _).obj (P, Q)))
          (((WithInitial.starInitial.to a).op, 𝟙 (op b)) : (op a, op b) ⟶ (𝟙_ _, op b))
          ((rP.homEquiv (𝟙 a), rQ.homEquiv (𝟙 b)) : P.obj (op a) × Q.obj (op b)))
  exact (congrArg (J.map (λ_ (op b)).hom) h).trans (J.map_comp_apply _ _ _).symm

/-- The universal element of the join restricts to that of the first factor. -/
theorem presheafJoinInl_app (rP : P.RepresentableBy a) (rQ : Q.RepresentableBy b)
    (y : Q.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) :
    (Augmented.presheafJoinInl P Q y).app (op a) (rP.homEquiv (𝟙 a)) =
      (Augmented.presheafJoin.obj (P, Q)).map (inl a b).op (joinTop rP rQ) := by
  let J := Augmented.presheafJoin.obj (P, Q)
  let ι (p : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ)
      (z : P.obj p.1 × Q.obj p.2) : J.obj (p.1 ⊗ p.2) :=
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ _).obj (P, Q))).app p z
  have hy : Q.map (WithInitial.starInitial.to b).op (rQ.homEquiv (𝟙 b)) = y :=
    (rQ.homEquiv_comp _ _).symm.trans ((Equiv.eq_symm_apply _).1
      (WithInitial.starInitial.hom_ext _ (rQ.homEquiv.symm y)))
  have h : ι (op a, 𝟙_ _) (rP.homEquiv (𝟙 a), y) =
      J.map (a ◁ WithInitial.starInitial.to b).op (joinTop rP rQ) :=
    (congrArg (ι _) (Prod.ext (P.map_id_apply _ _).symm hy.symm)).trans
      (NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ _).obj (P, Q)))
          ((𝟙 (op a), (WithInitial.starInitial.to b).op) : (op a, op b) ⟶ (op a, 𝟙_ _))
          ((rP.homEquiv (𝟙 a), rQ.homEquiv (𝟙 b)) : P.obj (op a) × Q.obj (op b)))
  exact (congrArg (J.map (ρ_ (op a)).hom) h).trans (J.map_comp_apply _ _ _).symm

/-- The left cone on a simplex is a simplex: the cone point is its first vertex and the base the
face opposite to it. -/
theorem exists_iso_leftCone_stdSimplex (n : SimplexCategory) :
    ∃ e : (stdSimplex.{u}.obj (tensorObjOf ⦋0⦌ n)) ≅ leftCone (stdSimplex.obj n),
      stdSimplex.map (inl' ⦋0⦌ n) ≫ e.hom = leftConePoint.app (stdSimplex.obj n) ∧
        stdSimplex.map (inr' ⦋0⦌ n) ≫ e.hom = leftConeIncl.app (stdSimplex.obj n) := by
  let rP := simplexRepresentableBy.{u} ⦋0⦌
  let rQ := simplexRepresentableBy.{u} n
  let e : stdSimplex.{u}.obj (tensorObjOf ⦋0⦌ n) ⟶ leftCone (stdSimplex.obj n) :=
    SSet.yonedaEquiv.symm (joinTop rP rQ)
  have : IsIso e := by
    have : ∀ k, IsIso (e.app k) := fun k => (isIso_iff_bijective _).2
      ((bijective_map_joinTop rP rQ (.of k.unop)).comp (stdSimplex.objEquiv (m := k)).bijective)
    exact NatIso.isIso_of_isIso_app e
  refine ⟨asIso e, SSet.yonedaEquiv.injective ?_, SSet.yonedaEquiv.injective ?_⟩
  · exact (presheafJoinInl_app rP rQ (trivAugmentationPt _)).symm
  · exact (presheafJoinInr_app rP rQ (trivAugmentationPt _)).symm

end ComplementaryLemmas.ConeSimplex

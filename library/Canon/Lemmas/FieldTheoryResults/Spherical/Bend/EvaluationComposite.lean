/-
The bend of a right module category against the evaluation, as a composite.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedLeftLineator
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal
import Canon.Lemmas.TensorCat.Dual.ZigzagComposite
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.EvaluationData
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.SectionLeft
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.Transpose
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.VectLineators

/-!
# The bend against the evaluation is the transpose

Let `M` be a right module category over a finite tensor category `C`, `E` a product `C ⊠ Cᵐᵒᵖ`
and `Q` a product of `M` and the identity bimodule category of `Cᵐᵒᵖ`, a bimodule category from
`Cᵐᵒᵖ`, presented as `Vect ⊠ Cᵐᵒᵖ`, to `E`. Followed by the evaluation, `Q` is the transpose of
`M`.

* `FieldTheoryResults.Spherical.nonempty_composite_evaluation`: the statement.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

section Pairs

variable (M : FinBimodCat k (FinTensorCat.vect k) C)

/-- The componentwise right action of `C × Cᵐᵒᵖ` on pairs of objects of `M` and `Cᵐᵒᵖ`. -/
@[reducible]
noncomputable def pairRightAction :
    MonoidalRightAction (C.carrier × C.mop.carrier) (M.carrier × C.mop.carrier) :=
  bendRightAction C.carrier M.carrier

/-- The left action of `Cᵐᵒᵖ` on the second component of such pairs. -/
@[reducible]
noncomputable def pairLeftAction : MonoidalLeftAction C.mop.carrier (M.carrier × C.mop.carrier) :=
  bendOuterLeftAction C.carrier M.carrier

attribute [local instance] pairRightAction pairLeftAction

/-- The two actions on pairs commute. -/
@[reducible]
noncomputable def pairBimodule :
    BimoduleCategory C.mop.carrier (C.carrier × C.mop.carrier) (M.carrier × C.mop.carrier) :=
  bendBimodule C.carrier M.carrier

/-- The identity, with values in the product of the carriers of `M` and the identity bimodule
category of `Cᵐᵒᵖ`. -/
noncomputable def toPairs :
    M.carrier × C.mop.carrier ⥤ M.carrier × (FinBimodCat.regular C.mop).carrier :=
  𝟭 (M.carrier × C.mop.carrier)

end Pairs

attribute [local instance] pairRightAction pairLeftAction pairBimodule prodLeftAction
  prodRightAction prodBimoduleCategory sectRUnitMonoidal FinTensorCat.envelopingLeftAction

/-- The left action on the second component is the componentwise action of `Vect × Cᵐᵒᵖ` through
`a ↦ (k, a)`. -/
noncomputable def unitLeftLinearOver (M : FinBimodCat k (FinTensorCat.vect k) C) :
    LeftLinearOver (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.mop.carrier) (toPairs M) where
  iso a i := (λₗ[(FinTensorCat.vect k).carrier] i.1).symm.prod (Iso.refl (a ⊗ i.2))
  naturality_left {a a'} f i := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λₗ[(FinTensorCat.vect k).carrier] i.1).inv =
      (λₗ[(FinTensorCat.vect k).carrier] i.1).inv ≫
        𝟙 (𝟙_ (FinTensorCat.vect k).carrier) ⊵ₗ i.1
    simp
  naturality_right a {i i'} g :=
    Prod.ext (MonoidalLeftAction.actionUnitIso_inv_naturality (C := (FinTensorCat.vect k).carrier)
        (D := M.carrier) g.1).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity a a' i := by
    refine Prod.ext ?_ ?_
    · exact leftUnitIso_inv_associativity (A := (FinTensorCat.vect k).carrier) i.1
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.2 ≫ (α_ a a' i.2).hom = (α_ a a' i.2).hom ≫ 𝟙 _ ≫ a ◁ 𝟙 _
      simp
  unitality i := by
    refine Prod.ext ?_ ?_
    · change (λₗ[(FinTensorCat.vect k).carrier] i.1).inv ≫
        𝟙 (𝟙_ (FinTensorCat.vect k).carrier) ⊵ₗ i.1 ≫
          (λₗ[(FinTensorCat.vect k).carrier] i.1).hom = 𝟙 _
      simp
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.2 ≫ (λ_ i.2).hom = (λ_ i.2).hom
      simp

/-- The pairs generate the product of `M` and `Cᵐᵒᵖ`, compatibly with the two actions. -/
theorem exists_linearOver_pairs {M : FinBimodCat k (FinTensorCat.vect k) C}
    {U : FinTensorCat.Product (FinTensorCat.vect k) C.mop C.mop} (hU : U.IsLeftUnit)
    {P : FinTensorCat.Product C C.mop E} {Q : FinBimodCat k C.mop E}
    (e : FinBimodCat.ExternalProduct M (FinBimodCat.regular C.mop) U P Q) :
    ∃ (lo : LeftLinearOver (𝟭 C.mop.carrier) (toPairs M ⋙ Functor.uncurry.obj e.functor))
      (r : RightLinearOver P.functor (toPairs M ⋙ Functor.uncurry.obj e.functor)),
      IsBilinearOver lo r := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  let eψ : Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.mop.carrier ⋙ U.functor ≅
      𝟭 C.mop.carrier :=
    NatIso.ofComponents ψ (fun f => hψ₁ f)
  have : NatTrans.IsMonoidal eψ.hom :=
    { unit := by
        have h : ε (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.mop.carrier ⋙ U.functor) =
            ε U.functor :=
          (congrArg (ε U.functor ≫ ·) (U.functor.map_id _)).trans (Category.comp_id _)
        exact (congrArg (· ≫ (ψ (𝟙_ C.mop.carrier)).hom) h).trans hψ₃
      tensor := fun c c' =>
        ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm }
  let r : RightLinearOver P.functor (toPairs M ⋙ Functor.uncurry.obj e.functor) :=
    { iso := fun i x => e.rightLinearOver.iso i x
      naturality_left := fun g x => e.rightLinearOver.naturality_left g x
      naturality_right := fun i _ _ f => e.rightLinearOver.naturality_right i f
      associativity := fun i x x' => e.rightLinearOver.associativity i x x'
      unitality := fun i => e.rightLinearOver.unitality i }
  have h : IsBilinearOver ((unitLeftLinearOver M).comp e.leftLinearOver) r := by
    intro a i x
    have hmid : (BimoduleCategory.middleAssocIso a i x).hom ≫
        ((unitLeftLinearOver M).iso a (i ⊙ᵣ x)).hom =
      ((unitLeftLinearOver M).iso a i).hom ⊵ᵣ x ≫
        (BimoduleCategory.middleAssocIso
          ((𝟙_ (FinTensorCat.vect k).carrier, a) :
            (FinTensorCat.vect k).carrier × C.mop.carrier) ((toPairs M).obj i) x).hom := by
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ (λₗ[(FinTensorCat.vect k).carrier] (i.1 ⊙ᵣ x.1)).inv =
          (λₗ[(FinTensorCat.vect k).carrier] i.1).inv ⊵ᵣ x.1 ≫
            (BimoduleCategory.middleAssocIso (𝟙_ (FinTensorCat.vect k).carrier) i.1 x.1).hom
        rw [Category.id_comp, ← cancel_mono
          (λₗ[(FinTensorCat.vect k).carrier] (i.1 ⊙ᵣ x.1)).hom, Iso.inv_hom_id, Category.assoc,
          BimoduleCategory.triangle_left, MonoidalRightAction.inv_hom_actionHomLeft]
      · change (α_ a i.2 x.2).hom ≫ 𝟙 _ = 𝟙 _ ▷ x.2 ≫ (α_ a i.2 x.2).hom
        simp
    simp only [LeftLinearOver.comp, Functor.comp_map, Functor.comp_obj, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft, r]
    rw [← Functor.map_comp_assoc]
    erw [hmid]
    erw [Functor.map_comp, Category.assoc, e.isBilinearOver _ _ x]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (e.rightLinearOver.naturality_left _ x))).trans (Category.assoc _ _ _)
  exact ⟨((unitLeftLinearOver M).comp e.leftLinearOver).ofIso eψ, r, h.ofIso_left eψ⟩

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction twoSidedLeftAction

/-- The identity of `C`, with values in the carrier of the evaluation. -/
noncomputable def evaluationGen (P : FinTensorCat.Product C C.mop E) :
    C.carrier ⥤ P.evaluation.carrier :=
  𝟭 C.carrier

/-- The functor of the bend extends to the product of `M` and `Cᵐᵒᵖ`. -/
theorem exists_evaluationBend_extension {M : FinBimodCat k (FinTensorCat.vect k) C}
    {A₂ : FinTensorCat.{w, w, w + 1} k}
    {U : FinTensorCat.Product (FinTensorCat.vect k) C.mop A₂}
    {P : FinTensorCat.Product C C.mop E} {Q : FinBimodCat k A₂ E}
    (e : FinBimodCat.ExternalProduct M (FinBimodCat.regular C.mop) U P Q) :
    ∃ G : Q.carrier ⥤ C.carrier ⥤ M.carrier, IsRightExactBilinear k G ∧
      Nonempty (toPairs M ⋙ Functor.uncurry.obj e.functor ⋙ G ≅
        (evaluationBendData C.carrier M.carrier).functor) := by
  let := mopPreadditiveStructure C.carrier
  let := mopLinearStructure C.carrier k
  have hl : ∀ c : C.carrier, IsRightExactLinear k (tensorLeft c) := C.tensor_bilinear.1
  have hr : ∀ c : C.carrier, IsRightExactLinear k (tensorRight c) := C.tensor_bilinear.2
  refine e.isDeligneTensorProduct.exists_bifunctor_iso_left C.isFiniteAbelian.abelian
    M.isFiniteAbelian.abelian (evaluationBendData C.carrier M.carrier).functor
    (fun i => ?_) (fun x => ⟨fun m => ?_, fun b => ?_⟩)
  · exact IsRightExactLinear.of_iso
      (F := tensorRight i.2.unmop ⋙
        (MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj i.1)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      ((hr _).comp (M.rightAction_bilinear.2 _))
  · exact IsRightExactLinear.of_iso
      (F := (unmopFunctor C.carrier ⋙ tensorLeft x) ⋙
        (MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj m)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by
        change m ⊴ᵣ (x ◁ g.unmop) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 m ⊙ᵣₘ (x ◁ g.unmop))
        rw [MonoidalRightAction.id_actionHom, Category.comp_id, Category.id_comp])
      (((isRightExactLinear_unmopFunctor C.carrier).comp (hl x)).comp
        (M.rightAction_bilinear.2 _))
  · exact IsRightExactLinear.of_iso
      (F := (MonoidalRightAction.curriedAction C.carrier M.carrier).obj (x ⊗ b.unmop))
      (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by
        change g ⊵ᵣ (x ⊗ b.unmop) ≫ 𝟙 _ = 𝟙 _ ≫ (g ⊙ᵣₘ (x ◁ 𝟙 b.unmop))
        rw [MonoidalCategory.whiskerLeft_id, MonoidalRightAction.actionHom_id, Category.comp_id,
          Category.id_comp])
      (M.rightAction_bilinear.1 _)

/-- **The bend against the evaluation**: the product of a right `C`-module category `M` and
`Cᵐᵒᵖ`, followed by the evaluation, is the transpose of `M`. -/
theorem nonempty_composite_evaluation {M : FinBimodCat k (FinTensorCat.vect k) C}
    {U : FinTensorCat.Product (FinTensorCat.vect k) C.mop C.mop} (hU : U.IsLeftUnit)
    {P : FinTensorCat.Product C C.mop E} {Q : FinBimodCat k C.mop E}
    (e : FinBimodCat.ExternalProduct M (FinBimodCat.regular C.mop) U P Q) :
    Nonempty (FinBimodCat.Composite Q P.evaluation (transpose M)) := by
  obtain ⟨lo, r, hlo⟩ := exists_linearOver_pairs hU e
  obtain ⟨G, hG, ⟨eG⟩⟩ := exists_evaluationBend_extension e
  let l : LeftLinearOver P.functor (evaluationGen P) :=
    { iso := fun x m => (P.evaluationIso x m).symm
      naturality_left := fun {x x'} f m =>
        comp_inv_eq_inv_comp (P.evaluationIso x m) (P.evaluationIso x' m)
          (P.evaluationIso_naturality_left f m)
      naturality_right := fun x {m m'} g =>
        comp_inv_eq_inv_comp (P.evaluationIso x m) (P.evaluationIso x m')
          (P.evaluationIso_naturality_right x g)
      associativity := fun x x' m =>
        leftComparison_inv_associativity (μ P.functor x x') (δ P.functor x x')
          (Functor.Monoidal.δ_μ _ _ _) _ _ _ _ (P.evaluationIso_associativity x x' m)
      unitality := fun m =>
        leftComparison_inv_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.η_ε _) _ _
          (P.evaluationIso_unitality m) }
  have hV : IsRexDense k (toPairs M ⋙ Functor.uncurry.obj e.functor) :=
    e.isDeligneTensorProduct.isRexDense
  have hV' : IsRexDense k (evaluationGen P) := isRexDense_id (k := k) (P := C.carrier)
  let _ : MonoidalLeftAction C.mop.carrier M.carrier :=
    MonoidalLeftAction.monoidalOppositeLeftAction C.carrier M.carrier
  let S : M.carrier ⥤ M.carrier × C.mop.carrier := Prod.sectL M.carrier (mop (𝟙_ C.carrier))
  let e₁ : S ⋙ (evaluationBendData C.carrier M.carrier).functor.flip.obj (𝟙_ C.carrier) ≅
      𝟭 M.carrier :=
    NatIso.ofComponents
      (fun m => (MonoidalRightAction.actionLeft C.carrier m).mapIso (λ_ (𝟙_ C.carrier)) ≪≫ ρᵣ m)
      (fun {m m'} g => by
        change (g ⊙ᵣₘ (𝟙_ C.carrier ◁ 𝟙 (𝟙_ C.carrier))) ≫
            m' ⊴ᵣ (λ_ (𝟙_ C.carrier)).hom ≫ (ρᵣ m').hom =
          (m ⊴ᵣ (λ_ (𝟙_ C.carrier)).hom ≫ (ρᵣ m).hom) ≫ g
        rw [MonoidalCategory.whiskerLeft_id, MonoidalRightAction.actionHom_id, Category.assoc,
          ← MonoidalRightAction.action_exchange_assoc,
          MonoidalRightAction.actionUnitIso_hom_naturality])
  let e₀ : (toPairs M ⋙ Functor.uncurry.obj e.functor) ⋙ G ⋙
      (Functor.whiskeringLeft C.carrier P.evaluation.carrier M.carrier).obj (evaluationGen P) ≅
      (evaluationBendData C.carrier M.carrier).functor :=
    NatIso.ofComponents
      (fun i => NatIso.ofComponents (fun x => (eG.app i).app x)
        fun g => (eG.hom.app i).naturality g)
      (fun f => NatTrans.ext (funext fun x => congrArg (fun t => t.app x) (eG.hom.naturality f)))
  obtain ⟨B, hB, ⟨eB⟩⟩ := exists_isRelativeDeligneProduct_fst E.rigid M.isFiniteAbelian.abelian
    Q.rightAction_bilinear P.evaluation.leftAction_bilinear P.isRexDense
    hV
    hV' r l
    (evaluationBendData C.carrier M.carrier) G hG e₀ (𝟙_ C.carrier) S
    (isRightExactLinear_sectL_comp_uncurry e.isDeligneTensorProduct.isRightExactBilinear
      (mop (𝟙_ C.carrier)))
    e₁ (fun _ _ Γ => nonempty_evaluationBendData_iso Γ)
  obtain ⟨T, -⟩ := BalancedFunctor.exists_leftLineator (A := C.mop.carrier)
    M.isFiniteAbelian.abelian Q.rightAction_bilinear Q.leftAction_bilinear.1
    (isRightExactBilinear_oppositeAction M).1 P.isRexDense
    hV hV' l hlo B
    (BalancedData.LeftLineator.ofIso eB (evaluationBendLineator C.carrier M.carrier))
  exact nonempty_composite_of_leftLineator (M := Q) (N := P.evaluation) (L := transpose M) B hB T

end FieldTheoryResults.Spherical

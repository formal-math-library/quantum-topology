/-
The bend of a right module category against the coevaluation, as a composite.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedRightLineator
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsSection
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal
import Canon.Lemmas.TensorCat.Dual.ZigzagComposite
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.CoevaluationData
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.Transpose
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.VectLineators

/-!
# The coevaluation against the bend of the transpose is the module category

Let `M` be a right module category over a finite tensor category `C`, `E` a product `Cᵐᵒᵖ ⊠ C`
and `Q` a product of the transpose of `M` and the identity bimodule category of `C`, a bimodule
category from `E` to `C`, presented as `Vect ⊠ C`. The coevaluation, followed by `Q`, is `M`.

* `FieldTheoryResults.Spherical.nonempty_composite_coevaluation`: the statement.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

section Pairs

variable (M : FinBimodCat k (FinTensorCat.vect k) C)

/-- The componentwise left action of `Cᵐᵒᵖ × C` on pairs of objects of `M` and `C`. -/
@[reducible]
noncomputable def copairLeftAction :
    MonoidalLeftAction (C.mop.carrier × C.carrier) (M.carrier × C.carrier) :=
  cobendLeftAction C.carrier M.carrier

/-- The right action of `C` on the second component of such pairs. -/
@[reducible]
noncomputable def copairRightAction : MonoidalRightAction C.carrier (M.carrier × C.carrier) :=
  cobendOuterRightAction C.carrier M.carrier

attribute [local instance] copairLeftAction copairRightAction

/-- The two actions on pairs commute. -/
@[reducible]
noncomputable def copairBimodule :
    BimoduleCategory (C.mop.carrier × C.carrier) C.carrier (M.carrier × C.carrier) :=
  cobendBimodule C.carrier M.carrier

/-- The identity, with values in the product of the carriers of the transpose of `M` and the
identity bimodule category of `C`. -/
noncomputable def toCopairs :
    M.carrier × C.carrier ⥤ (transpose M).carrier × (FinBimodCat.regular C).carrier :=
  𝟭 (M.carrier × C.carrier)

end Pairs

attribute [local instance] copairLeftAction copairRightAction copairBimodule prodLeftAction
  prodRightAction prodBimoduleCategory sectRUnitMonoidal FinTensorCat.envelopingRightAction

/-- The right action on the second component is the componentwise action of `Vect × C` through
`a ↦ (k, a)`. -/
noncomputable def unitRightLinearOver (M : FinBimodCat k (FinTensorCat.vect k) C) :
    RightLinearOver (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.carrier) (toCopairs M) where
  iso i a := (ρᵣ[(FinTensorCat.vect k).carrier] ((toCopairs M).obj i).1).symm.prod
    (Iso.refl (i.2 ⊗ a))
  naturality_left {i i'} g a :=
    Prod.ext (MonoidalRightAction.actionUnitIso_inv_naturality (C := (FinTensorCat.vect k).carrier)
        (D := (transpose M).carrier) g.1).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right i {a a'} f := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (ρᵣ[(FinTensorCat.vect k).carrier] ((toCopairs M).obj i).1).inv =
      (ρᵣ[(FinTensorCat.vect k).carrier] ((toCopairs M).obj i).1).inv ≫
        ((toCopairs M).obj i).1 ⊴ᵣ 𝟙 (𝟙_ (FinTensorCat.vect k).carrier)
    simp
  associativity i a a' := by
    refine Prod.ext ?_ ?_
    · exact rightUnitIso_inv_associativity (A := (FinTensorCat.vect k).carrier)
        ((toCopairs M).obj i).1
    · change 𝟙 _ ≫ i.2 ◁ 𝟙 _ ≫ (α_ i.2 a a').inv = (α_ i.2 a a').inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ a'
      simp
  unitality i := by
    refine Prod.ext ?_ ?_
    · change (ρᵣ[(FinTensorCat.vect k).carrier] ((toCopairs M).obj i).1).inv ≫
        ((toCopairs M).obj i).1 ⊴ᵣ 𝟙 (𝟙_ (FinTensorCat.vect k).carrier) ≫
          (ρᵣ[(FinTensorCat.vect k).carrier] ((toCopairs M).obj i).1).hom = 𝟙 _
      simp
    · change 𝟙 _ ≫ i.2 ◁ 𝟙 _ ≫ (ρ_ i.2).hom = (ρ_ i.2).hom
      simp

/-- The pairs generate the product of the transpose of `M` and `C`, compatibly with the two
actions. -/
theorem exists_linearOver_copairs {M : FinBimodCat k (FinTensorCat.vect k) C}
    {U : FinTensorCat.Product (FinTensorCat.vect k) C C} (hU : U.IsLeftUnit)
    {P : FinTensorCat.Product C.mop C E} {Q : FinBimodCat k E C}
    (e : FinBimodCat.ExternalProduct (transpose M) (FinBimodCat.regular C) P U Q) :
    ∃ (l : LeftLinearOver P.functor (toCopairs M ⋙ Functor.uncurry.obj e.functor))
      (ro : RightLinearOver (𝟭 C.carrier) (toCopairs M ⋙ Functor.uncurry.obj e.functor)),
      IsBilinearOver l ro := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  let eψ : Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.carrier ⋙ U.functor ≅ 𝟭 C.carrier :=
    NatIso.ofComponents ψ (fun f => hψ₁ f)
  have : NatTrans.IsMonoidal eψ.hom :=
    { unit := by
        have h : ε (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.carrier ⋙ U.functor) =
            ε U.functor :=
          (congrArg (ε U.functor ≫ ·) (U.functor.map_id _)).trans (Category.comp_id _)
        exact (congrArg (· ≫ (ψ (𝟙_ C.carrier)).hom) h).trans hψ₃
      tensor := fun c c' =>
        ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm }
  let l : LeftLinearOver P.functor (toCopairs M ⋙ Functor.uncurry.obj e.functor) :=
    { iso := fun x i => e.leftLinearOver.iso x i
      naturality_left := fun f i => e.leftLinearOver.naturality_left f i
      naturality_right := fun x _ _ g => e.leftLinearOver.naturality_right x g
      associativity := fun x x' i => e.leftLinearOver.associativity x x' i
      unitality := fun i => e.leftLinearOver.unitality i }
  have h : IsBilinearOver l ((unitRightLinearOver M).comp e.rightLinearOver) := by
    intro x i a
    let u := x ⊴ₗ ((unitRightLinearOver M).iso i a).hom
    have hmid : (toCopairs M).map (BimoduleCategory.middleAssocIso x i a).hom ≫ u =
      ((unitRightLinearOver M).iso (x ⊙ₗ i) a).hom ≫
        (BimoduleCategory.middleAssocIso x ((toCopairs M).obj i)
          ((𝟙_ (FinTensorCat.vect k).carrier, a) :
            (FinTensorCat.vect k).carrier × C.carrier)).hom := by
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ x.1 ⊴ₗ (ρᵣ[(FinTensorCat.vect k).carrier] ((toCopairs M).obj i).1).inv =
          (ρᵣ[(FinTensorCat.vect k).carrier] (x.1 ⊙ₗ ((toCopairs M).obj i).1)).inv ≫
            (BimoduleCategory.middleAssocIso x.1 ((toCopairs M).obj i).1
              (𝟙_ (FinTensorCat.vect k).carrier)).hom
        rw [Category.id_comp, ← cancel_mono
          (x.1 ⊴ₗ (ρᵣ[(FinTensorCat.vect k).carrier] ((toCopairs M).obj i).1).hom),
          MonoidalLeftAction.actionHomRight_inv_hom, Category.assoc,
          BimoduleCategory.triangle_right, Iso.inv_hom_id]
      · change (α_ x.2 i.2 a).hom ≫ x.2 ◁ 𝟙 (i.2 ⊗ a) = 𝟙 _ ≫ (α_ x.2 i.2 a).hom
        simp
    simp only [RightLinearOver.comp, Functor.comp_map, Functor.comp_obj, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp, l]
    erw [← reassoc_of% (e.leftLinearOver.naturality_right x
      ((unitRightLinearOver M).iso i a).hom)]
    erw [← Functor.map_comp_assoc, hmid]
    erw [Functor.map_comp, Category.assoc, e.isBilinearOver x _ _]
    rfl
  exact ⟨l, ((unitRightLinearOver M).comp e.rightLinearOver).ofIso eψ, h.ofIso_right eψ⟩

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction twoSidedRightAction

/-- The identity of `C`, with values in the carrier of the coevaluation. -/
noncomputable def coevaluationGen (P : FinTensorCat.Product C.mop C E) :
    C.carrier ⥤ P.coevaluation.carrier :=
  𝟭 C.carrier

/-- The functor of the bend extends to the product of the transpose of `M` and `C`. -/
theorem exists_coevaluationBend_extension {M : FinBimodCat k (FinTensorCat.vect k) C}
    {A₂ : FinTensorCat.{w, w, w + 1} k} {U : FinTensorCat.Product (FinTensorCat.vect k) C A₂}
    {P : FinTensorCat.Product C.mop C E} {Q : FinBimodCat k E A₂}
    (e : FinBimodCat.ExternalProduct (transpose M) (FinBimodCat.regular C) P U Q) :
    ∃ G : Q.carrier ⥤ C.carrier ⥤ M.carrier, IsRightExactBilinear k G ∧
      Nonempty (toCopairs M ⋙ Functor.uncurry.obj e.functor ⋙ G ≅
        bendFunctor C.carrier M.carrier) := by
  have hl : ∀ c : C.carrier, IsRightExactLinear k (tensorLeft c) := C.tensor_bilinear.1
  have hr : ∀ c : C.carrier, IsRightExactLinear k (tensorRight c) := C.tensor_bilinear.2
  refine e.isDeligneTensorProduct.exists_bifunctor_iso_left C.isFiniteAbelian.abelian
    M.isFiniteAbelian.abelian (bendFunctor C.carrier M.carrier)
    (fun i => ?_) (fun x => ⟨fun m => ?_, fun b => ?_⟩)
  · change M.carrier × C.carrier at i
    exact IsRightExactLinear.of_iso
      (F := tensorRight i.2 ⋙
        (MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj i.1)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      ((hr _).comp (M.rightAction_bilinear.2 _))
  · change M.carrier at m
    exact IsRightExactLinear.of_iso
      (F := tensorLeft x ⋙
        (MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj m)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by
        change m ⊴ᵣ (x ◁ g) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 m ⊙ᵣₘ (x ◁ g))
        rw [MonoidalRightAction.id_actionHom, Category.comp_id, Category.id_comp])
      ((hl x).comp (M.rightAction_bilinear.2 _))
  · change C.carrier at b
    exact IsRightExactLinear.of_iso
      (F := (MonoidalRightAction.curriedAction C.carrier M.carrier).obj (x ⊗ b))
      (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by
        change g ⊵ᵣ (x ⊗ b) ≫ 𝟙 _ = 𝟙 _ ≫ (g ⊙ᵣₘ (x ◁ 𝟙 b))
        rw [MonoidalCategory.whiskerLeft_id, MonoidalRightAction.actionHom_id, Category.comp_id,
          Category.id_comp])
      (M.rightAction_bilinear.1 _)

/-- **The coevaluation against the bend**: the coevaluation, followed by the product of the
transpose of a right `C`-module category `M` and `C`, is `M`. -/
theorem nonempty_composite_coevaluation {M : FinBimodCat k (FinTensorCat.vect k) C}
    {U : FinTensorCat.Product (FinTensorCat.vect k) C C} (hU : U.IsLeftUnit)
    {P : FinTensorCat.Product C.mop C E} {Q : FinBimodCat k E C}
    (e : FinBimodCat.ExternalProduct (transpose M) (FinBimodCat.regular C) P U Q) :
    Nonempty (FinBimodCat.Composite P.coevaluation Q M) := by
  obtain ⟨l, ro, hlo⟩ := exists_linearOver_copairs hU e
  obtain ⟨G, hG, ⟨eG⟩⟩ := exists_coevaluationBend_extension e
  let r : RightLinearOver P.functor (coevaluationGen P) :=
    { iso := fun m y => (P.coevaluationIso m y).symm
      naturality_left := fun {m m'} g y =>
        comp_inv_eq_inv_comp (P.coevaluationIso m y) (P.coevaluationIso m' y)
          (P.coevaluationIso_naturality_left g y)
      naturality_right := fun m {y y'} f =>
        comp_inv_eq_inv_comp (P.coevaluationIso m y) (P.coevaluationIso m y')
          (P.coevaluationIso_naturality_right m f)
      associativity := fun m y y' =>
        rightComparison_inv_associativity (μ P.functor y y') (δ P.functor y y')
          (Functor.Monoidal.δ_μ _ _ _) _ _ _ _ (P.coevaluationIso_associativity m y y')
      unitality := fun m =>
        rightComparison_inv_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.η_ε _) _ _
          (P.coevaluationIso_unitality m) }
  have hV : IsRexDense k (coevaluationGen P) := isRexDense_id (k := k) (P := C.carrier)
  have hV' : IsRexDense k (toCopairs M ⋙ Functor.uncurry.obj e.functor) :=
    e.isDeligneTensorProduct.isRexDense
  let S : M.carrier ⥤ M.carrier × C.carrier := Prod.sectL M.carrier (𝟙_ C.carrier)
  let e₁ : S ⋙ (coevaluationBendData C.carrier M.carrier).functor.obj (𝟙_ C.carrier) ≅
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
  let e₀ : coevaluationGen P ⋙ G.flip ⋙
      (Functor.whiskeringLeft (M.carrier × C.carrier) Q.carrier M.carrier).obj
        (toCopairs M ⋙ Functor.uncurry.obj e.functor) ≅
      (coevaluationBendData C.carrier M.carrier).functor :=
    NatIso.ofComponents
      (fun x => NatIso.ofComponents (fun i => (eG.app i).app x)
        fun f => congrArg (fun t => t.app x) (eG.hom.naturality f))
      (fun g => NatTrans.ext (funext fun i => (eG.hom.app i).naturality g))
  obtain ⟨B, hB, ⟨eB⟩⟩ := BalancedData.exists_isRelativeDeligneProduct E.rigid
    M.isFiniteAbelian.abelian P.coevaluation.rightAction_bilinear Q.leftAction_bilinear
    P.isRexDense hV hV' r l (coevaluationBendData C.carrier M.carrier) G.flip
    ⟨hG.2, hG.1⟩ e₀ (𝟙_ C.carrier) S
    (isRightExactLinear_sectL_comp_uncurry e.isDeligneTensorProduct.isRightExactBilinear
      (𝟙_ C.carrier))
    e₁ (fun _ _ Γ => nonempty_coevaluationBendData_iso Γ)
  obtain ⟨T, -⟩ := BalancedFunctor.exists_rightLineator (C := C.carrier)
    M.isFiniteAbelian.abelian P.coevaluation.rightAction_bilinear Q.rightAction_bilinear.1
    M.rightAction_bilinear.1 P.isRexDense hV hV' r hlo B
    (BalancedData.RightLineator.ofIso eB (coevaluationBendLineator C.carrier M.carrier))
  exact nonempty_composite_of_rightLineator (M := P.coevaluation) (N := Q) (L := M) B hB T

end FieldTheoryResults.Spherical

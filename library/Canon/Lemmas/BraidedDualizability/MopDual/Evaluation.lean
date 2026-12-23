/-
The evaluation and coevaluation bimodule categories of the duality between a tensor category
in the presentable setting and its monoidal opposite.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.ActionExtensionRight
import Canon.Lemmas.BraidedDualizability.MopDual.VectSide
import Canon.Lemmas.PrTensor.UnitFunctor
import Canon.Lemmas.TensorCat.Dual.TwoSidedAction
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The evaluation and the coevaluation bimodule categories

Let `C` be a tensor category in the presentable setting and `Cᴹᵒᵖ` its monoidal opposite.
The dual of `C` is `Cᴹᵒᵖ`; evaluation and coevaluation are both the category `C`.

* `BraidedDualizability.TensDual.evaluation P`, for a presentation `P` of `E` as `C ⊠ Cᴹᵒᵖ`:
  the left action of `E` is the extension of `(c, d) ⊙ₗ m = (c ⊗ m) ⊗ d`, and vector spaces
  act through the unit object.
* `BraidedDualizability.TensDual.coevaluation P`, for a presentation of `E` as `Cᴹᵒᵖ ⊠ C`:
  the right action of `E` is the extension of `m ⊙ᵣ (d, c) = (d ⊗ m) ⊗ c`.

The actions are determined by `evaluationIso` and `coevaluationIso`, natural and compatible
with the associativity and unit isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensDual

open PrTensor

universe u

variable {k : Type u} [Field k]

attribute [local instance] TensorCat.mopPreadditiveStructure TensorCat.mopLinearStructure

section Comparison

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] {D : Type (u + 1)}
  [Category.{u} D]

/-- The associativity law of comparison isomorphisms of a left action, solved for the
isomorphisms from that of their inverses. -/
theorem leftComparison_associativity [MonoidalLeftAction A D] {p p' q : A}
    (m : p ⊗ p' ⟶ q) (d : q ⟶ p ⊗ p') (hm : m ≫ d = 𝟙 _) {u a b c : D} (e₁₂ : q ⊙ₗ u ≅ a)
    (e' : p' ⊙ₗ u ≅ b) (e : p ⊙ₗ b ≅ c) (s : a ⟶ c)
    (h : e₁₂.inv ≫ d ⊵ₗ u ≫ (αₗ p p' u).hom = s ≫ e.inv ≫ p ⊴ₗ e'.inv) :
    (αₗ p p' u).hom ≫ p ⊴ₗ e'.hom ≫ e.hom = m ⊵ₗ u ≫ e₁₂.hom ≫ s := by
  rw [← cancel_mono (e.inv ≫ p ⊴ₗ e'.inv)]
  simp only [Category.assoc]
  rw [← h, Iso.hom_inv_id_assoc e₁₂, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hm,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.hom_inv_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- The unit law of a comparison isomorphism of a left action, solved for the isomorphism
from that of its inverse. -/
theorem leftComparison_unitality [MonoidalLeftAction A D] {q : A} (m : 𝟙_ A ⟶ q)
    (d : q ⟶ 𝟙_ A) (hm : m ≫ d = 𝟙 _) {u a : D} (e : q ⊙ₗ u ≅ a) (s : a ⟶ u)
    (h : e.inv ≫ d ⊵ₗ u ≫ (λₗ u).hom = s) : (λₗ u).hom = m ⊵ₗ u ≫ e.hom ≫ s := by
  rw [← h, Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hm,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

/-- The associativity law of comparison isomorphisms of a right action, solved for the
isomorphisms from that of their inverses. -/
theorem rightComparison_associativity [MonoidalRightAction A D] {p p' q : A}
    (m : p ⊗ p' ⟶ q) (d : q ⟶ p ⊗ p') (hm : m ≫ d = 𝟙 _) {u a b c : D} (e₁₂ : u ⊙ᵣ q ≅ a)
    (e : u ⊙ᵣ p ≅ b) (e' : b ⊙ᵣ p' ≅ c) (s : a ⟶ c)
    (h : e₁₂.inv ≫ u ⊴ᵣ d ≫ (αᵣ u p p').hom = s ≫ e'.inv ≫ e.inv ⊵ᵣ p') :
    (αᵣ u p p').hom ≫ e.hom ⊵ᵣ p' ≫ e'.hom = u ⊴ᵣ m ≫ e₁₂.hom ≫ s := by
  rw [← cancel_mono (e'.inv ≫ e.inv ⊵ᵣ p')]
  simp only [Category.assoc]
  rw [← h, Iso.hom_inv_id_assoc e₁₂, ← MonoidalRightAction.actionHomRight_comp_assoc, hm,
    MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
    MonoidalRightAction.id_actionHomLeft, Category.comp_id]

/-- The unit law of a comparison isomorphism of a right action, solved for the isomorphism
from that of its inverse. -/
theorem rightComparison_unitality [MonoidalRightAction A D] {q : A} (m : 𝟙_ A ⟶ q)
    (d : q ⟶ 𝟙_ A) (hm : m ≫ d = 𝟙 _) {u a : D} (e : u ⊙ᵣ q ≅ a) (s : a ⟶ u)
    (h : e.inv ≫ u ⊴ᵣ d ≫ (ρᵣ u).hom = s) : (ρᵣ u).hom = u ⊴ᵣ m ≫ e.hom ≫ s := by
  rw [← h, Iso.hom_inv_id_assoc, ← MonoidalRightAction.actionHomRight_comp_assoc, hm,
    MonoidalRightAction.actionHomRight_id, Category.id_comp]

end Comparison

variable {C E : TensCat k}

/-- The left action of `C × Cᴹᵒᵖ` on `C`: `(c, d) ⊙ₗ m = (c ⊗ m) ⊗ d`. -/
@[implicit_reducible]
def envelopingLeftAction (C : TensCat k) :
    MonoidalLeftAction (C.carrier × (mop C).carrier) C.carrier :=
  TensorCat.twoSidedLeftAction C.carrier

/-- The right action of `Cᴹᵒᵖ × C` on `C`: `m ⊙ᵣ (d, c) = (d ⊗ m) ⊗ c`. -/
@[implicit_reducible]
def envelopingRightAction (C : TensCat k) :
    MonoidalRightAction ((mop C).carrier × C.carrier) C.carrier :=
  TensorCat.twoSidedRightAction C.carrier

/-- Pairs act on `C` from both sides, cocontinuously and linearly in the object acted on. -/
theorem isCocontinuousLinear_twoSided (c d : C.carrier) :
    IsCocontinuousLinear k (tensorLeft c ⋙ tensorRight d) :=
  (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 c).comp k
    (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 d)

/-- The vector spaces act on `C` through the unit object, from the right. -/
theorem exists_rightAction_vect (C : TensCat k) :
    ∃ _ : MonoidalRightAction (ModuleCat.{u} k) C.carrier,
      IsCocontinuousBilinear k (MonoidalRightAction.curriedAction
        (ModuleCat.{u} k) C.carrier) := by
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  have := C.isPrTensor.preservesColimits_tensorRight
  have := C.isPrTensor.preservesColimits_tensorLeft
  have := C.isPrTensor.locallyPresentable
  have := PrTensorLemmas.hasColimits_of_isLocallyPresentable
    C.isPrTensor.locallyPresentable
  let F := PrTensorLemmas.unitFunctor k C.carrier
  have hF : IsCocontinuousLinear k F := ⟨inferInstance, inferInstance, inferInstance⟩
  let : F.Monoidal := PrTensorLemmas.unitFunctorMonoidal k C.carrier
  let := endofunctorMonoidalCategory C.carrier
  let G := MonoidalRightAction.curriedAction C.carrier C.carrier
  let : (F ⋙ G).Monoidal := inferInstance
  let R : MonoidalRightAction (ModuleCat.{u} k) C.carrier :=
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (F ⋙ G)
  refine ⟨R, fun V => ?_, fun m => ?_⟩
  · exact (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 (F.obj V)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
        (curriedTensor C.carrier).flip.obj (F.obj V) ≅ _)
  · exact (hF.comp k (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 m)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
        F ⋙ (curriedTensor C.carrier).obj m ≅ _)

/-- The vector spaces act on `C` through the unit object, from the left. -/
theorem exists_leftAction_vect (C : TensCat k) :
    ∃ _ : MonoidalLeftAction (ModuleCat.{u} k) C.carrier,
      IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction
        (ModuleCat.{u} k) C.carrier) := by
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  have := C.isPrTensor.preservesColimits_tensorRight
  have := C.isPrTensor.preservesColimits_tensorLeft
  have := C.isPrTensor.locallyPresentable
  have := PrTensorLemmas.hasColimits_of_isLocallyPresentable
    C.isPrTensor.locallyPresentable
  let F := PrTensorLemmas.unitFunctor k C.carrier
  have hF : IsCocontinuousLinear k F := ⟨inferInstance, inferInstance, inferInstance⟩
  let : F.Monoidal := PrTensorLemmas.unitFunctorMonoidal k C.carrier
  let := endofunctorMonoidalCategory C.carrier
  let G := MonoidalLeftAction.curriedActionMop C.carrier C.carrier
  let : (F ⋙ G).Monoidal := inferInstance
  let L : MonoidalLeftAction (ModuleCat.{u} k) C.carrier :=
    MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (F ⋙ G)
  refine ⟨L, fun V => ?_, fun m => ?_⟩
  · exact (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 (F.obj V)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
        (curriedTensor C.carrier).obj (F.obj V) ≅ _)
  · exact (hF.comp k (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 m)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
        F ⋙ (curriedTensor C.carrier).flip.obj m ≅ _)

section Evaluation

attribute [local instance] envelopingLeftAction

/-- The two-sided left action is cocontinuous and linear in each object of the pair. -/
theorem isCocontinuousBilinear_envelopingLeftAction (m : C.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj
      ((MonoidalLeftAction.curriedAction (C.carrier × (mop C).carrier) C.carrier).flip.obj m)) := by
  refine ⟨fun c => ?_, fun d => ?_⟩
  · refine ((isCocontinuousLinear_unmopFunctor (k := k) C.carrier).comp k
      (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 (c ⊗ m))).of_iso
      (NatIso.ofComponents (fun _ => by exact Iso.refl _) (fun {d d'} g => ?_) :
        unmopFunctor C.carrier ⋙ (curriedTensor C.carrier).obj (c ⊗ m) ≅ _)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (c ⊗ m) ◁ g.unmop = (𝟙 c ▷ m) ⊗ₘ g.unmop
    simp
  · refine ((C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 m).comp k
      (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 d.unmop)).of_iso
      (NatIso.ofComponents (fun _ => by exact Iso.refl _) (fun {c c'} f => ?_) :
        (curriedTensor C.carrier).flip.obj m ⋙ (curriedTensor C.carrier).flip.obj d.unmop ≅ _)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (f ▷ m) ▷ d.unmop = (f ▷ m) ⊗ₘ 𝟙 d.unmop
    simp

variable (P : TensCat.Product C (mop C) E)

/-- The data of the evaluation over a product `E` of `C` and its monoidal opposite: the
category `C` as a bimodule category from `E` to vector spaces, with a comparison of the
action of `E` with the two-sided action along the presentation `P`. -/
structure EvaluationData where
  /-- The left action of `E` on `C`. -/
  leftAction : MonoidalLeftAction E.carrier C.carrier
  /-- The right action of vector spaces on `C`. -/
  rightAction : MonoidalRightAction (BrTensCat.vect k).toTensCat.carrier C.carrier
  /-- The two actions commute. -/
  bimodule : TensorCat.BimoduleCategory E.carrier (BrTensCat.vect k).toTensCat.carrier C.carrier
  /-- The left action is cocontinuous and linear in each variable. -/
  leftAction_bilinear :
    IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction E.carrier C.carrier)
  /-- The right action is cocontinuous and linear in each variable. -/
  rightAction_bilinear : IsCocontinuousBilinear k
    (MonoidalRightAction.curriedAction (BrTensCat.vect k).toTensCat.carrier C.carrier)
  /-- The action of `E` extends the two-sided action. -/
  linearOver : @TensorCat.LeftLinearOver _ _ _ _ _ _ _ _ C.carrier _
    (envelopingLeftAction C) leftAction P.functor _ (𝟭 C.carrier)

/-- A product `E` of `C` and its monoidal opposite acts on `C` from the left, extending the
two-sided action, and vector spaces act from the right. -/
theorem nonempty_evaluationData : Nonempty (EvaluationData P) := by
  have hlp : IsLocallyPresentable.{u} C.carrier := C.isPrTensor.locallyPresentable
  obtain ⟨S, hS, ⟨eS⟩⟩ := exists_family P.isDeligneKellyProduct
    (MonoidalLeftAction.curriedAction (C.carrier × (mop C).carrier) C.carrier).flip
    isCocontinuousBilinear_envelopingLeftAction
  let e : P.functor ⋙ S.flip ≅
      MonoidalLeftAction.curriedAction (C.carrier × (mop C).carrier) C.carrier :=
    NatIso.ofComponents
      (fun x => NatIso.ofComponents (fun m => (eS.app m).app x)
        fun g => congrArg (fun t => t.app x) (eS.hom.naturality g))
      fun f => NatTrans.ext (funext fun m => (eS.hom.app m).naturality f)
  have hT : IsCocontinuousBilinear k S.flip :=
    ⟨(isCocontDense_tensProduct P).isCocontinuousLinear_flip S hS
      fun x => (isCocontinuousLinear_twoSided x.1 x.2.unmop).of_iso
        (e.app x ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm).symm, hS⟩
  obtain ⟨A, hA, ⟨θ⟩⟩ := exists_leftAction (isCocontDense_tensProduct P)
    E.isPrTensor.isCocontinuousBilinear_curriedTensor S.flip hT e
  obtain ⟨R, hR⟩ := exists_rightAction_vect C
  let := A
  let := R
  obtain ⟨B⟩ := nonempty_bimodule_vectRight (k := k) (P := E.carrier) (M := C.carrier) hA hR
  exact ⟨{ leftAction := A
           rightAction := R
           bimodule := B
           leftAction_bilinear := hA
           rightAction_bilinear := hR
           linearOver := θ }⟩

/-- Chosen data of the evaluation. -/
noncomputable def evaluationData : EvaluationData P :=
  (nonempty_evaluationData P).some

/-- The evaluation of the duality between `C` and its monoidal opposite, over a product `E`
of the two: the category `C`, on which `E` acts from the left by the extension of
`(c, d) ⊙ₗ m = (c ⊗ m) ⊗ d` and vector spaces from the right. -/
noncomputable def evaluation : BimodCatB E (BrTensCat.vect k).toTensCat :=
  letI := (evaluationData P).leftAction
  letI := (evaluationData P).rightAction
  { carrier := C.carrier
    leftAction := (evaluationData P).leftAction
    rightAction := (evaluationData P).rightAction
    bimodule := (evaluationData P).bimodule
    isLocallyPresentable := C.isPrTensor.locallyPresentable
    leftAction_bilinear := (evaluationData P).leftAction_bilinear
    rightAction_bilinear := (evaluationData P).rightAction_bilinear }

/-- The comparison of the action on `C` of the object `c ⊠ d` of `E` with the two-sided
action: `(c ⊠ d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d`. -/
noncomputable def evaluationIso (x : C.carrier × (mop C).carrier)
    (m : (evaluation P).carrier) :
    P.functor.obj x ⊙ₗ m ≅ ((x.1 ⊗ (m : C.carrier)) ⊗ x.2.unmop : C.carrier) :=
  letI := (evaluationData P).leftAction
  ((evaluationData P).linearOver.iso x m).symm

/-- The comparison `(c ⊠ d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d` is natural in `(c, d)`. -/
@[reassoc]
theorem evaluationIso_naturality_left {x x' : C.carrier × (mop C).carrier} (f : x ⟶ x')
    (m : (evaluation P).carrier) :
    P.functor.map f ⊵ₗ m ≫ (evaluationIso P x' m).hom =
      (evaluationIso P x m).hom ≫
        ((f.1 ▷ (m : C.carrier)) ⊗ₘ f.2.unmop :
          ((x.1 ⊗ (m : C.carrier)) ⊗ x.2.unmop : C.carrier) ⟶ _) :=
  letI := (evaluationData P).leftAction
  (CommSq.vert_inv ⟨(evaluationData P).linearOver.naturality_left f m⟩).w

/-- The comparison `(c ⊠ d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d` is natural in `m`. -/
@[reassoc]
theorem evaluationIso_naturality_right (x : C.carrier × (mop C).carrier)
    {m m' : (evaluation P).carrier} (g : m ⟶ m') :
    P.functor.obj x ⊴ₗ g ≫ (evaluationIso P x m').hom =
      (evaluationIso P x m).hom ≫
        ((x.1 ◁ (g : (m : C.carrier) ⟶ m')) ▷ x.2.unmop :
          ((x.1 ⊗ (m : C.carrier)) ⊗ x.2.unmop : C.carrier) ⟶ _) :=
  letI := (evaluationData P).leftAction
  (CommSq.vert_inv ⟨(evaluationData P).linearOver.naturality_right x g⟩).w

/-- The comparison isomorphisms are compatible with the associativity isomorphism of the
action of `E`, the tensorator of the presentation and the associators of `C`. -/
@[reassoc]
theorem evaluationIso_associativity (x x' : C.carrier × (mop C).carrier)
    (m : (evaluation P).carrier) :
    (αₗ (P.functor.obj x) (P.functor.obj x') m).hom ≫
        P.functor.obj x ⊴ₗ (evaluationIso P x' m).hom ≫
          (evaluationIso P x ((x'.1 ⊗ (m : C.carrier)) ⊗ x'.2.unmop : C.carrier)).hom =
      μ P.functor x x' ⊵ₗ m ≫ (evaluationIso P (x ⊗ x') m).hom ≫
        ((α_ ((x.1 ⊗ x'.1) ⊗ (m : C.carrier)) x'.2.unmop x.2.unmop).inv ≫
          ((α_ x.1 x'.1 (m : C.carrier)).hom ▷ x'.2.unmop ≫
            (α_ x.1 (x'.1 ⊗ (m : C.carrier)) x'.2.unmop).hom) ▷ x.2.unmop :
          (((x.1 ⊗ x'.1) ⊗ (m : C.carrier)) ⊗ (x'.2.unmop ⊗ x.2.unmop) : C.carrier) ⟶ _) :=
  letI := (evaluationData P).leftAction
  leftComparison_associativity (μ P.functor x x') (δ P.functor x x') (Functor.Monoidal.μ_δ _ _ _)
    (evaluationIso P (x ⊗ x') m) (evaluationIso P x' m) (evaluationIso P x _) _
    ((evaluationData P).linearOver.associativity x x' m)

/-- The comparison isomorphism at the unit object is compatible with the unit isomorphism
of the action of `E`, the unit of the presentation and the unitors of `C`. -/
theorem evaluationIso_unitality (m : (evaluation P).carrier) :
    (λₗ m).hom =
      ε P.functor ⊵ₗ m ≫ (evaluationIso P (𝟙_ (C.carrier × (mop C).carrier)) m).hom ≫
          ((ρ_ (𝟙_ C.carrier ⊗ (m : C.carrier))).hom ≫ (λ_ _).hom :
            ((𝟙_ C.carrier ⊗ (m : C.carrier)) ⊗ 𝟙_ C.carrier : C.carrier) ⟶ m) :=
  letI := (evaluationData P).leftAction
  leftComparison_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.ε_η _)
    (evaluationIso P (𝟙_ (C.carrier × (mop C).carrier)) m) _
    ((evaluationData P).linearOver.unitality m)

end Evaluation

section Coevaluation

attribute [local instance] envelopingRightAction
/-- The two-sided right action is cocontinuous and linear in each object of the pair. -/
theorem isCocontinuousBilinear_envelopingRightAction (m : C.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj
      ((MonoidalRightAction.curriedAction ((mop C).carrier × C.carrier) C.carrier).flip.obj m)) := by
  refine ⟨fun d => ?_, fun c => ?_⟩
  · refine (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 (d.unmop ⊗ m)).of_iso
      (NatIso.ofComponents (fun _ => by exact Iso.refl _) (fun {c c'} g => ?_) :
        (curriedTensor C.carrier).obj (d.unmop ⊗ m) ≅ _)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (d.unmop ⊗ m) ◁ g = (𝟙 d.unmop ▷ m) ⊗ₘ g
    simp
  · refine ((isCocontinuousLinear_unmopFunctor (k := k) C.carrier).comp k
      ((C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 m).comp k
        (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 c))).of_iso
      (NatIso.ofComponents (fun _ => by exact Iso.refl _) (fun {d d'} f => ?_) :
        unmopFunctor C.carrier ⋙ (curriedTensor C.carrier).flip.obj m ⋙
          (curriedTensor C.carrier).flip.obj c ≅ _)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (f.unmop ▷ m) ▷ c = (f.unmop ▷ m) ⊗ₘ 𝟙 c
    simp

variable (P : TensCat.Product (mop C) C E)

/-- The data of the coevaluation over a product `E` of the monoidal opposite of `C` and `C`:
the category `C` as a bimodule category from vector spaces to `E`, with a comparison of the
action of `E` with the two-sided action along the presentation `P`. -/
structure CoevaluationData where
  /-- The left action of vector spaces on `C`. -/
  leftAction : MonoidalLeftAction (BrTensCat.vect k).toTensCat.carrier C.carrier
  /-- The right action of `E` on `C`. -/
  rightAction : MonoidalRightAction E.carrier C.carrier
  /-- The two actions commute. -/
  bimodule : TensorCat.BimoduleCategory (BrTensCat.vect k).toTensCat.carrier E.carrier C.carrier
  /-- The left action is cocontinuous and linear in each variable. -/
  leftAction_bilinear : IsCocontinuousBilinear k
    (MonoidalLeftAction.curriedAction (BrTensCat.vect k).toTensCat.carrier C.carrier)
  /-- The right action is cocontinuous and linear in each variable. -/
  rightAction_bilinear :
    IsCocontinuousBilinear k (MonoidalRightAction.curriedAction E.carrier C.carrier)
  /-- The action of `E` extends the two-sided action. -/
  linearOver : @TensorCat.RightLinearOver _ _ _ _ _ _ _ _ C.carrier _
    (envelopingRightAction C) rightAction P.functor _ (𝟭 C.carrier)

/-- A product `E` of the monoidal opposite of `C` and `C` acts on `C` from the right,
extending the two-sided action, and vector spaces act from the left. -/
theorem nonempty_coevaluationData : Nonempty (CoevaluationData P) := by
  have hlp : IsLocallyPresentable.{u} C.carrier := C.isPrTensor.locallyPresentable
  obtain ⟨S, hS, ⟨eS⟩⟩ := exists_family P.isDeligneKellyProduct
    (MonoidalRightAction.curriedAction ((mop C).carrier × C.carrier) C.carrier).flip
    isCocontinuousBilinear_envelopingRightAction
  let e : P.functor ⋙ S.flip ≅
      MonoidalRightAction.curriedAction ((mop C).carrier × C.carrier) C.carrier :=
    NatIso.ofComponents
      (fun x => NatIso.ofComponents (fun m => (eS.app m).app x)
        fun g => congrArg (fun t => t.app x) (eS.hom.naturality g))
      fun f => NatTrans.ext (funext fun m => (eS.hom.app m).naturality f)
  have hT : IsCocontinuousBilinear k S.flip :=
    ⟨(isCocontDense_tensProduct P).isCocontinuousLinear_flip S hS
      fun x => (isCocontinuousLinear_twoSided x.1.unmop x.2).of_iso
        (e.app x ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm).symm, hS⟩
  obtain ⟨A, hA, ⟨θ⟩⟩ := exists_rightAction (isCocontDense_tensProduct P)
    E.isPrTensor.isCocontinuousBilinear_curriedTensor S.flip hT e
  obtain ⟨L, hL⟩ := exists_leftAction_vect C
  let := A
  let := L
  obtain ⟨B⟩ := nonempty_bimodule_vectLeft (k := k) (P := E.carrier) (M := C.carrier) hL hA
  exact ⟨{ leftAction := L
           rightAction := A
           bimodule := B
           leftAction_bilinear := hL
           rightAction_bilinear := hA
           linearOver := θ }⟩

/-- Chosen data of the coevaluation. -/
noncomputable def coevaluationData : CoevaluationData P :=
  (nonempty_coevaluationData P).some

/-- The coevaluation of the duality between `C` and its monoidal opposite, over a product
`E` of the opposite and `C`: the category `C`, on which `E` acts from the right by the
extension of `m ⊙ᵣ (d, c) = (d ⊗ m) ⊗ c` and vector spaces from the left. -/
noncomputable def coevaluation : BimodCatB (BrTensCat.vect k).toTensCat E :=
  letI := (coevaluationData P).leftAction
  letI := (coevaluationData P).rightAction
  { carrier := C.carrier
    leftAction := (coevaluationData P).leftAction
    rightAction := (coevaluationData P).rightAction
    bimodule := (coevaluationData P).bimodule
    isLocallyPresentable := C.isPrTensor.locallyPresentable
    leftAction_bilinear := (coevaluationData P).leftAction_bilinear
    rightAction_bilinear := (coevaluationData P).rightAction_bilinear }

/-- The comparison of the action on `C` of the object `d ⊠ c` of `E` with the two-sided
action: `m ⊙ᵣ (d ⊠ c) ≅ (d ⊗ m) ⊗ c`. -/
noncomputable def coevaluationIso (m : (coevaluation P).carrier)
    (y : (mop C).carrier × C.carrier) :
    m ⊙ᵣ P.functor.obj y ≅ ((y.1.unmop ⊗ (m : C.carrier)) ⊗ y.2 : C.carrier) :=
  letI := (coevaluationData P).rightAction
  ((coevaluationData P).linearOver.iso m y).symm

/-- The comparison `m ⊙ᵣ (d ⊠ c) ≅ (d ⊗ m) ⊗ c` is natural in `m`. -/
@[reassoc]
theorem coevaluationIso_naturality_left {m m' : (coevaluation P).carrier} (g : m ⟶ m')
    (y : (mop C).carrier × C.carrier) :
    g ⊵ᵣ P.functor.obj y ≫ (coevaluationIso P m' y).hom =
      (coevaluationIso P m y).hom ≫
        ((y.1.unmop ◁ (g : (m : C.carrier) ⟶ m')) ▷ y.2 :
          ((y.1.unmop ⊗ (m : C.carrier)) ⊗ y.2 : C.carrier) ⟶ _) :=
  letI := (coevaluationData P).rightAction
  (CommSq.vert_inv ⟨(coevaluationData P).linearOver.naturality_left g y⟩).w

/-- The comparison `m ⊙ᵣ (d ⊠ c) ≅ (d ⊗ m) ⊗ c` is natural in `(d, c)`. -/
@[reassoc]
theorem coevaluationIso_naturality_right (m : (coevaluation P).carrier)
    {y y' : (mop C).carrier × C.carrier} (f : y ⟶ y') :
    m ⊴ᵣ P.functor.map f ≫ (coevaluationIso P m y').hom =
      (coevaluationIso P m y).hom ≫
        ((f.1.unmop ▷ (m : C.carrier)) ⊗ₘ f.2 :
          ((y.1.unmop ⊗ (m : C.carrier)) ⊗ y.2 : C.carrier) ⟶ _) :=
  letI := (coevaluationData P).rightAction
  (CommSq.vert_inv ⟨(coevaluationData P).linearOver.naturality_right m f⟩).w

/-- The comparison isomorphisms are compatible with the associativity isomorphism of the
action of `E`, the tensorator of the presentation and the associators of `C`. -/
@[reassoc]
theorem coevaluationIso_associativity (m : (coevaluation P).carrier)
    (y y' : (mop C).carrier × C.carrier) :
    (αᵣ m (P.functor.obj y) (P.functor.obj y')).hom ≫
        (coevaluationIso P m y).hom ⊵ᵣ P.functor.obj y' ≫
          (coevaluationIso P ((y.1.unmop ⊗ (m : C.carrier)) ⊗ y.2 : C.carrier) y').hom =
      m ⊴ᵣ μ P.functor y y' ≫ (coevaluationIso P m (y ⊗ y')).hom ≫
        ((α_ ((y'.1.unmop ⊗ y.1.unmop) ⊗ (m : C.carrier)) y.2 y'.2).inv ≫
          ((α_ y'.1.unmop y.1.unmop (m : C.carrier)).hom ▷ y.2 ≫
            (α_ y'.1.unmop (y.1.unmop ⊗ (m : C.carrier)) y.2).hom) ▷ y'.2 :
          (((y'.1.unmop ⊗ y.1.unmop) ⊗ (m : C.carrier)) ⊗ (y.2 ⊗ y'.2) : C.carrier) ⟶ _) :=
  letI := (coevaluationData P).rightAction
  rightComparison_associativity (μ P.functor y y') (δ P.functor y y')
    (Functor.Monoidal.μ_δ _ _ _) (coevaluationIso P m (y ⊗ y')) (coevaluationIso P m y)
    (coevaluationIso P _ y') _ ((coevaluationData P).linearOver.associativity m y y')

/-- The comparison isomorphism at the unit object is compatible with the unit isomorphism
of the action of `E`, the unit of the presentation and the unitors of `C`. -/
theorem coevaluationIso_unitality (m : (coevaluation P).carrier) :
    (ρᵣ m).hom =
      m ⊴ᵣ ε P.functor ≫ (coevaluationIso P m (𝟙_ ((mop C).carrier × C.carrier))).hom ≫
          ((ρ_ (𝟙_ C.carrier ⊗ (m : C.carrier))).hom ≫ (λ_ _).hom :
            ((𝟙_ C.carrier ⊗ (m : C.carrier)) ⊗ 𝟙_ C.carrier : C.carrier) ⟶ m) :=
  letI := (coevaluationData P).rightAction
  rightComparison_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.ε_η _)
    (coevaluationIso P m (𝟙_ ((mop C).carrier × C.carrier))) _
    ((coevaluationData P).linearOver.unitality m)

end Coevaluation

end BraidedDualizability.TensDual

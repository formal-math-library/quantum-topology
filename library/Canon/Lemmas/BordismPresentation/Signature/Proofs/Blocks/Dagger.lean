/-
The transpose of the counit and the composite A in the category of a modular object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularTwists
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.PartialTrace
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Blocks.Frobenius
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Blocks.Tower
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# The transpose of the counit and the composite A

Let the trace on the category of a modular object be a multiple of the trace of a ribbon
structure, and that on its Deligne square the product trace.  Then the transpose of the counit
of `m ⊣ Δ` at `X` is the sum over the simple objects `q` of the coevaluations of `q` weighted by
the trace of the identity of `qᘁ`.  The twist II acts on two neighbouring handles by `θ` on
their middle letters, and so A sends the summand of `p` to the sum over `q` of closed loops.

## Main results

* `SignatureTheory.counitDagger_eq`: the transpose of the counit.
* `SignatureTheory.handlePair_middle`: II on two neighbouring handles.
* `SignatureTheory.handleIn_dehnTwistA`: A on the summands of a handle.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory TensorCat LinearTrace

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The loop map is a double braiding of a coevaluated object with a strand, then closed. -/
theorem loopMap_eq (θ : 𝟭 C ≅ 𝟭 C) (p q : C) :
    loopMap θ p q = 𝟙 _ ⊗≫ η_ q (qᘁ : C) ▷ (p ⊗ (pᘁ : C)) ⊗≫
      q ◁ ((β_ p (qᘁ : C)).inv ≫ (β_ (qᘁ : C) p).inv) ▷ (pᘁ : C) ⊗≫
        (q ⊗ (qᘁ : C)) ◁ rightEval θ p ⊗≫ 𝟙 _ := by
  have h₁ : p ◁ η_ q (qᘁ : C) ⊗≫ (β_ p q).hom ▷ (qᘁ : C) =
      𝟙 _ ⊗≫ η_ q (qᘁ : C) ▷ p ⊗≫ q ◁ (β_ p (qᘁ : C)).inv ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_right p (η_ q (qᘁ : C))
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    calc p ◁ η_ q (qᘁ : C) ⊗≫ (β_ p q).hom ▷ (qᘁ : C)
        = (p ◁ η_ q (qᘁ : C) ≫ (α_ p q (qᘁ : C)).inv ≫ (β_ p q).hom ▷ (qᘁ : C) ≫
            (α_ q p (qᘁ : C)).hom ≫ q ◁ (β_ p (qᘁ : C)).hom ≫ (α_ q (qᘁ : C) p).inv) ⊗≫
              q ◁ (β_ p (qᘁ : C)).inv ⊗≫ 𝟙 _ := by
          monoidal_nf
          simp [← whiskerLeft_comp_assoc]
      _ = _ := by
          rw [h]
          monoidal
  have h₂ : p ◁ (β_ (qᘁ : C) (pᘁ : C)).hom ⊗≫ rightEval θ p ▷ (qᘁ : C) =
      𝟙 _ ⊗≫ (β_ (qᘁ : C) p).inv ▷ (pᘁ : C) ⊗≫ (qᘁ : C) ◁ rightEval θ p ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_right (qᘁ : C) (rightEval θ p)
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    calc p ◁ (β_ (qᘁ : C) (pᘁ : C)).hom ⊗≫ rightEval θ p ▷ (qᘁ : C)
        = 𝟙 _ ⊗≫ (β_ (qᘁ : C) p).inv ▷ (pᘁ : C) ⊗≫
            (((α_ (qᘁ : C) p (pᘁ : C)).inv ≫ (β_ (qᘁ : C) p).hom ▷ (pᘁ : C) ≫
              (α_ p (qᘁ : C) (pᘁ : C)).hom ≫ p ◁ (β_ (qᘁ : C) (pᘁ : C)).hom ≫
                (α_ p (pᘁ : C) (qᘁ : C)).inv) ≫ rightEval θ p ▷ (qᘁ : C)) ⊗≫ 𝟙 _ := by
          monoidal_nf
          simp [← comp_whiskerRight_assoc]
      _ = _ := by
          rw [← h]
          monoidal
  calc loopMap θ p q
      = 𝟙 _ ⊗≫ (p ◁ η_ q (qᘁ : C) ⊗≫ (β_ p q).hom ▷ (qᘁ : C)) ▷ (pᘁ : C) ⊗≫
          q ◁ (p ◁ (β_ (qᘁ : C) (pᘁ : C)).hom ⊗≫ rightEval θ p ▷ (qᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [loopMap, MonoidalCategory.tensorHom_def]
        monoidal
    _ = _ := by
        rw [h₁, h₂]
        monoidal

end Loop

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [RightRigidCategory A.carrier] (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- A middle circle between the Frobeniusators acts on two neighbouring handles by a twist of
their middle letters. -/
theorem handlePair_middle (hR : (data K θ adjm adje tA t₂ t₁).IsRibbon)
    (θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier) (Y p q : A.carrier) :
    handlePair K θ adjm Y p q ≫ K.m.functor.map
        (middleApp K θ adjm adje tA t₂ t₁ ((data K θ adjm adje tA t₂ t₁).frobeniusatorLeftInv ≫
          (data K θ adjm adje tA t₂ t₁).middleCircle (twistCell θ').hom ≫
            (data K θ adjm adje tA t₂ t₁).frobeniusatorLeft) (Δ.functor.obj Y)) =
      joinStep θ' Y p q ≫ handlePair K θ adjm Y p q := by
  set η := (data K θ adjm adje tA t₂ t₁).frobeniusatorLeftInv ≫
    (data K θ adjm adje tA t₂ t₁).middleCircle (twistCell θ').hom ≫
      (data K θ adjm adje tA t₂ t₁).frobeniusatorLeft
  let N : (V.monoidal.tensorObj A A).carrier := V.box.pure (Y ⊗ p) (pᘁ : A.carrier)
  let M : A.carrier := K.m.functor.obj N
  let c : N ⟶ Δ.functor.obj Y := comulIn K θ adjm Y p
  let h : Y ⊗ (p ⊗ (pᘁ : A.carrier)) ⟶ M := (α_ Y p pᘁ).inv ≫ (K.μ (Y ⊗ p) pᘁ).hom
  let t : (pᘁ : A.carrier) ⊗ q ⟶ (pᘁ : A.carrier) ⊗ q := θ'.hom.app _
  let F : M ⊗ q ⟶ M ⊗ q := (K.μ (Y ⊗ p) pᘁ).inv ▷ q ≫ (α_ (Y ⊗ p) pᘁ q).hom ≫
    (Y ⊗ p) ◁ t ≫ (α_ (Y ⊗ p) pᘁ q).inv ≫ (K.μ (Y ⊗ p) pᘁ).hom ▷ q
  have hpair : handlePair K θ adjm Y p q = h ▷ (q ⊗ (qᘁ : A.carrier)) ≫
      handleIn K θ adjm M q ≫ K.m.functor.map (Δ.functor.map (K.m.functor.map c)) := by
    rw [reassoc_of% (handleIn_natural K θ adjm h q), ← K.m.functor.map_comp, ← Δ.functor.map_comp]
    simp [handlePair, handleIn, h, c, N, M]
  have hnat : Δ.functor.map (K.m.functor.map c) ≫
      middleApp K θ adjm adje tA t₂ t₁ η (Δ.functor.obj Y) =
        middleApp K θ adjm adje tA t₂ t₁ η N ≫ Δ.functor.map (K.m.functor.map c) :=
    NatTrans.naturality (show (K.m ≫ Δ : V.monoidal.tensorObj A A ⟶ V.monoidal.tensorObj A A) ⟶
      K.m ≫ Δ from η) c
  have hM : handleIn K θ adjm M q ≫ K.m.functor.map (middleApp K θ adjm adje tA t₂ t₁ η N) =
      ((α_ M q qᘁ).inv ≫ F ▷ (qᘁ : A.carrier) ≫ (α_ M q qᘁ).hom) ≫ handleIn K θ adjm M q := by
    have hm : comulIn K θ adjm M q ≫ middleApp K θ adjm adje tA t₂ t₁ η N =
        V.box.pureHom F (𝟙 (qᘁ : A.carrier)) ≫ comulIn K θ adjm M q :=
      comulIn_middle K θ adjm adje tA t₂ t₁ hR (twistCell θ').hom (Y ⊗ p) pᘁ q
    have hμ : (K.μ (M ⊗ q) qᘁ).hom ≫
        K.m.functor.map (V.box.pureHom F (𝟙 (qᘁ : A.carrier))) =
          F ▷ (qᘁ : A.carrier) ≫ (K.μ (M ⊗ q) qᘁ).hom := by
      rw [← tensorHom_id, K.μ_natural]
    simp only [handleIn, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← K.m.functor.map_comp, hm, K.m.functor.map_comp, reassoc_of% hμ]
  have hc : h ▷ (q ⊗ (qᘁ : A.carrier)) ≫
      (α_ M q qᘁ).inv ≫ F ▷ (qᘁ : A.carrier) ≫ (α_ M q qᘁ).hom =
        joinStep θ' Y p q ≫ h ▷ (q ⊗ (qᘁ : A.carrier)) := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
    have hF : h ▷ q ≫ F = (α_ Y p pᘁ).inv ▷ q ≫ (α_ (Y ⊗ p) pᘁ q).hom ≫ (Y ⊗ p) ◁ t ≫
        (α_ (Y ⊗ p) pᘁ q).inv ≫ (K.μ (Y ⊗ p) pᘁ).hom ▷ q := by
      simp [h, F, ← comp_whiskerRight_assoc]
    rw [hF]
    simp only [joinStep, h, t]
    monoidal
  rw [hpair]
  simp only [Category.assoc]
  rw [← K.m.functor.map_comp, hnat, K.m.functor.map_comp, reassoc_of% hM, reassoc_of% hc]

variable [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] [IsAlgClosed k]
  [IsMultifusion k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)]

omit [BraidedCategory A.carrier] [RightRigidCategory A.carrier]
  [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- The twist of a simple object is its scalar, which is not zero. -/
theorem twist_app_out (r : TensorCat.SimpleClass A.carrier) :
    θ.hom.app r.out = twistScalar k θ r.out • 𝟙 r.out ∧ twistScalar k θ r.out ≠ 0 := by
  let f : r.out ⟶ r.out := θ.hom.app r.out
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k r.out inferInstance f
  have h : twistScalar k θ r.out • 𝟙 r.out = f := endScalar_smul_self k ⟨c, hc.symm⟩
  refine ⟨h.symm, fun h0 => id_nonzero r.out ?_⟩
  rw [h0, zero_smul] at h
  have hi := θ.hom_inv_id_app r.out
  simp only [Functor.id_obj] at hi
  rw [← hi, show θ.hom.app r.out = 0 from h.symm, Limits.zero_comp]

omit [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- The twist of the dual of a simple object is the scalar of the object. -/
theorem twist_app_dual (hθ : TensorCat.IsRibbon θ) (r : TensorCat.SimpleClass A.carrier) :
    θ.hom.app ((r.out)ᘁ : A.carrier) = twistScalar k θ r.out • 𝟙 _ := by
  obtain ⟨hr, -⟩ := twist_app_out (k := k) θ r
  rw [← hθ.2 r.out]
  simp only [hr]
  have hsmul : (twistScalar k θ r.out • 𝟙 r.out : r.out ⟶ r.out)ᘁ =
      twistScalar k θ r.out • (𝟙 r.out : r.out ⟶ r.out)ᘁ := by
    simp [rightAdjointMate]
  exact hsmul.trans (congrArg (_ • ·) rightAdjointMate_id)

omit [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- The inverse twist on the product of a dual and an object, both simple: the inverse of the
double braiding times the inverse scalars. -/
theorem twist_inv_app_dual_tensor (hθ : TensorCat.IsRibbon θ)
    (p q : TensorCat.SimpleClass A.carrier) :
    (θ.inv.app (((q.out)ᘁ : A.carrier) ⊗ p.out) : ((q.out)ᘁ : A.carrier) ⊗ p.out ⟶
        ((q.out)ᘁ : A.carrier) ⊗ p.out) =
      (twistScalar k θ p.out * twistScalar k θ q.out)⁻¹ •
        ((β_ p.out ((q.out)ᘁ : A.carrier)).inv ≫ (β_ ((q.out)ᘁ : A.carrier) p.out).inv) := by
  obtain ⟨hp, hp0⟩ := twist_app_out (k := k) θ p
  have hq0 := (twist_app_out (k := k) θ q).2
  have hq' := twist_app_dual (k := k) θ hθ q
  rw [← cancel_epi (θ.hom.app (((q.out)ᘁ : A.carrier) ⊗ p.out))]
  erw [θ.hom_inv_id_app, hθ.1, hq', hp]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  simp [smul_smul]
  field_simp
  rw [one_smul]

/-- **The transpose of the counit** is the sum of the coevaluations, weighted by the traces. -/
theorem counitDagger_eq (hθ : IsTwist θ)
    (ht₂ : ∀ {x y : A.carrier} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)
    (ω : (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) → k)
    (htA : ∀ (x : A.carrier) (f : x ⟶ x), tA.tr x f = ω (ribbonTrace θ f)) (X : A.carrier) :
    (counitDagger t₂ tA adjm).app X = ∑ q : TensorCat.SimpleClass A.carrier,
      tA.tr ((q.out)ᘁ : A.carrier) (𝟙 _) •
        ((ρ_ X).inv ≫ X ◁ η_ q.out ((q.out)ᘁ : A.carrier) ≫ handleIn K θ adjm X q.out) := by
  classical
  refine tA.ext_left fun g => ?_
  obtain ⟨π, hid, -, htot⟩ := exists_comulProj K θ adjm X
  let E := adjm.homEquiv (Δ.functor.obj X) X g
  choose G hG using fun q : TensorCat.SimpleClass A.carrier =>
    (bijective_comulIn K θ adjm (X ⊗ q.out) X q.out).2 (comulIn K θ adjm X q.out ≫ E)
  have hg : ∀ q : TensorCat.SimpleClass A.carrier, handleIn K θ adjm X q.out ≫ g =
      (α_ X q.out _).inv ≫ G q ▷ ((q.out)ᘁ : A.carrier) ≫ (α_ X q.out _).hom ≫
        X ◁ rightEval θ q.out ≫ (ρ_ X).hom := fun q => by
    have h := congrArg (adjm.homEquiv _ _).symm (hG q)
    rw [adjm.homEquiv_naturality_left_symm, adjm.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, comulIn, Equiv.symm_apply_apply] at h
    simp only [handleIn, Category.assoc]
    erw [← h]
    show _ ≫ _ ≫ K.mulMap _ _ ≫ _ = _
    simp [K.mulMap_eq]
  have htr : ∀ q : TensorCat.SimpleClass A.carrier,
      t₂.tr (Δ.functor.obj X) (π q ≫ comulIn K θ adjm X q.out ≫ E) =
        tA.tr ((q.out)ᘁ : A.carrier) (𝟙 _) *
          tA.tr X (((ρ_ X).inv ≫ X ◁ η_ q.out ((q.out)ᘁ : A.carrier) ≫
            handleIn K θ adjm X q.out) ≫ g) := fun q => by
    let _ := twistedPairing θ q.out
    rw [← hG q, t₂.comm]
    simp only [Category.assoc]
    rw [hid, Category.comp_id, ht₂, mul_comm, hg]
    refine congrArg _ ((RibbonTraces.tr_eq_tr_rightPartialTrace hθ tA ω htA (G q)).trans ?_)
    refine congrArg _ ?_
    simp [Pivotal.rightPartialTrace, rightEval, Pivotal.twistedSwap_evaluation,
      Pivotal.swapEvaluation]
  refine (tr_comp_counitDaggerApp t₂ tA adjm g).trans ?_
  rw [← adjm.homEquiv_unit, tA.comm g]
  change t₂.tr _ E = _
  conv_lhs => rw [← Category.id_comp E, ← htot]
  simp only [Preadditive.sum_comp, map_sum, Category.assoc, htr, Linear.smul_comp, map_smul,
    smul_eq_mul]
  rfl

omit [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier]
  [MonoidalLinear k A.carrier] [IsAlgClosed k] [IsMultifusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- The component of A: the transpose of the counit below, II⁻¹ in the middle, the counit
above. -/
theorem app_dehnTwistA (X : A.carrier) :
    NatTrans.app (show (Δ ≫ K.m : A ⟶ A) ⟶ Δ ≫ K.m from
        (data K θ adjm adje tA t₂ t₁).dehnTwistA) X =
      K.m.functor.map (Δ.functor.map ((counitDagger t₂ tA adjm).app X)) ≫
        K.m.functor.map (middleApp K θ adjm adje tA t₂ t₁
          (data K θ adjm adje tA t₂ t₁).dehnTwistIIInv (Δ.functor.obj X)) ≫
          adjm.counit.app (K.m.functor.obj (Δ.functor.obj X)) := by
  let T : A ⟶ A := Δ ≫ K.m
  let εd : 𝟙 A ⟶ T := ofNatTrans (F := 𝟙 A) (G := Δ ≫ K.m) (counitDagger t₂ tA adjm)
  let ε : T ⟶ 𝟙 A := ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit
  let II : K.m ≫ Δ ⟶ K.m ≫ Δ := (data K θ adjm adje tA t₂ t₁).dehnTwistIIInv
  have h : (show T ⟶ T from (data K θ adjm adje tA t₂ t₁).dehnTwistA) =
      (Bicategory.leftUnitor T).inv ≫ Bicategory.whiskerRight εd T ≫
        (Bicategory.associator Δ K.m T).hom ≫
          Bicategory.whiskerLeft Δ ((Bicategory.associator K.m Δ K.m).inv ≫
            Bicategory.whiskerRight II K.m ≫ (Bicategory.associator K.m Δ K.m).hom) ≫
          (Bicategory.associator Δ K.m T).inv ≫ Bicategory.whiskerLeft T ε ≫
            (Bicategory.rightUnitor T).hom := by
    show (data K θ adjm adje tA t₂ t₁).dehnTwistA = _
    dsimp only [Bicategory.ModularObjectData.dehnTwistA, bicategoricalComp]
    bicategory
  refine (congrArg (fun t => NatTrans.app t X) h).trans ?_
  simp only [app_comp, app_whiskerLeft, app_whiskerRight, app_associator_hom, app_associator_inv,
    app_leftUnitor_inv, app_rightUnitor_hom]
  simp
  have hids : ∀ {W₀ W₁ W₂ W₃ : A.carrier} (a : W₀ ⟶ W₁) (b : W₁ ⟶ W₂) (c : W₂ ⟶ W₃),
      a ≫ 𝟙 W₁ ≫ 𝟙 W₁ ≫ b ≫ 𝟙 W₂ ≫ c = a ≫ b ≫ c := fun _ _ _ => by simp
  exact hids _ _ _

/-- **A on the summands of a handle**: closed loops, weighted by the traces. -/
theorem handleIn_dehnTwistA (hR : (data K θ adjm adje tA t₂ t₁).IsRibbon)
    (hθ : TensorCat.IsRibbon θ)
    (ht₂ : ∀ {x y : A.carrier} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)
    (ω : (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) → k)
    (htA : ∀ (x : A.carrier) (f : x ⟶ x), tA.tr x f = ω (ribbonTrace θ f))
    (X : A.carrier) (p : TensorCat.SimpleClass A.carrier) :
    handleIn K θ adjm X p.out ≫
        NatTrans.app (show (Δ ≫ K.m : A ⟶ A) ⟶ Δ ≫ K.m from
          (data K θ adjm adje tA t₂ t₁).dehnTwistA) X =
      ∑ q : TensorCat.SimpleClass A.carrier,
        (tA.tr ((q.out)ᘁ : A.carrier) (𝟙 _) *
            (twistScalar k θ p.out * twistScalar k θ q.out)⁻¹) •
          (X ◁ loopMap θ p.out q.out ≫ handleIn K θ adjm X q.out) := by
  have hII : (data K θ adjm adje tA t₂ t₁).dehnTwistIIInv =
      (data K θ adjm adje tA t₂ t₁).frobeniusatorLeftInv ≫
        (data K θ adjm adje tA t₂ t₁).middleCircle (twistCell θ.symm).hom ≫
          (data K θ adjm adje tA t₂ t₁).frobeniusatorLeft := rfl
  rw [app_dehnTwistA, counitDagger_eq K θ adjm tA t₂ hθ.1 ht₂ ω htA,
    ← reassoc_of% (handleIn_natural K θ adjm _ p.out), hII]
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Linear.smul_comp, mul_smul]
  refine Finset.sum_congr rfl fun q _ => congrArg (_ • ·) ?_
  simp only [comp_whiskerRight, Category.assoc, Functor.comp_obj, Functor.id_obj]
  rw [reassoc_of% (handleIn_natural K θ adjm (handleIn K θ adjm X q.out) p.out)]
  have hp : handleIn K θ adjm (X ⊗ (q.out ⊗ ((q.out)ᘁ : A.carrier))) p.out ≫
      K.m.functor.map (Δ.functor.map (handleIn K θ adjm X q.out)) =
        handlePair K θ adjm X q.out p.out := rfl
  rw [reassoc_of% hp,
    reassoc_of% (handlePair_middle K θ adjm adje tA t₂ t₁ hR θ.symm X q.out p.out)]
  simp only [handlePair, Category.assoc]
  erw [adjm.counit.naturality]
  have hcl := handleIn_counit K θ adjm (X ⊗ (q.out ⊗ ((q.out)ᘁ : A.carrier))) p.out
  erw [reassoc_of% hcl]
  simp only [Functor.id_map, joinStep, Iso.symm_hom, twist_inv_app_dual_tensor θ hθ p q,
    monoidalComp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]
  refine congrArg (_ • ·) ?_
  rw [loopMap_eq]
  monoidal

end BordismPresentation.SignatureTheory

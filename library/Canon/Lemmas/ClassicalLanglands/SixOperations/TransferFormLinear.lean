import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageRingComp
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormPairing

/-!
# Linearity of the composite of germs of operators on forms with operators on forms

The composite of a section of `g⁻¹D_{Y←Z}` and one of `D_{Z←X}` is balanced over `g⁻¹D_Z`, and
linear over `g⁻¹p⁻¹D_Y ≅ (g ≫ p)⁻¹D_Y` and over the operators of `X`.

## Main results

* `ClassicalLanglands.formComposite_smul`
* `ClassicalLanglands.formComposite_inverseImageAct`
* `ClassicalLanglands.formComposite_formRightAction`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

open DerivedTensor (moduleGerm)

variable {k : Type u} [Field k] [CharZero k] {X Z Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom] {g : X ⟶ Z} {p : Z ⟶ Y}

omit [Smooth X.hom] [Smooth Y.hom] in
/-- The transpose on the opens inside depends only on the open of the operator. -/
lemma transposeOn_congr {U V V' : Z.left.Opens} (e : V' = V) (h : U ≤ V') (h' : U ≤ V)
    (Q : differentialOperatorsOn Z V') (Q' : differentialOperatorsOn Z V) (hQ : HEq Q Q') :
    transposeOn h Q = transposeOn h' Q' := by
  subst e
  cases hQ
  rfl

omit [Smooth X.hom] in
/-- The right action on `D_{Y←Z}` is composition with the transpose. -/
lemma transferBimoduleLeft_act_eq' {U V : Z.left.Opens}
    (h : U ≤ (Opens.map (𝟙 Z.left.toTopCat)).obj V) (Q : differentialOperatorsOn Z V)
    (φ : (formSetting p).operators U) :
    (transferBimoduleLeft p).act h (MulOpposite.op Q) φ = formPostcompose p (transposeOn h Q) φ :=
  rfl

omit [Smooth X.hom] in
/-- The right action on `D_{Y←Z}` of an operator on an open containing `U`. -/
lemma transferBimoduleLeft_act_eq {U V : Z.left.Opens} (h : U ≤ V)
    (Q : differentialOperatorsOn Z V) (φ : (formSetting p).operators U) :
    (transferBimoduleLeft p).act (V := V) h (MulOpposite.op Q) φ =
      formPostcompose p (transposeOn h Q) φ :=
  (transferBimoduleLeft_act_eq' (V := V) h Q φ).trans
    (congrArg (fun ψ => formPostcompose p ψ φ)
      (transposeOn_congr (V' := (Opens.map (𝟙 Z.left.toTopCat)).obj V) rfl h h Q Q HEq.rfl))

omit [Smooth Y.hom] in
/-- Composition is balanced over the operators of `Z` on an open around. -/
lemma composeFormOperators_transposeOn {U : X.left.Opens} {V₀ V : Z.left.Opens}
    (h : U ≤ g.left ⁻¹ᵁ V₀) (hV : V₀ ≤ V) (P : differentialOperatorsOn Z V)
    (ψ : (formSetting g).operators U) (φ : (formSetting p).operators V₀) :
    composeFormOperators h (formPrecompose g (h.trans ((Opens.map g.left.base).map
        (homOfLE hV)).le) P ψ) φ =
      composeFormOperators h ψ (formPostcompose p (transposeOn hV P) φ) := by
  have e₁ := congrArg (fun a => composeFormOperators h a φ) (formPrecompose_map g hV h P ψ)
  have e₂ := congrArg (fun q => composeFormOperators h ψ (formPostcompose p q φ))
    (transposeOn_map hV le_rfl hV P)
  exact e₁.symm.trans ((composeFormOperators_formPrecompose h (restrictOperators Z hV P) ψ φ).trans
    e₂)

omit [Smooth X.hom] in
/-- The germs of an operator acting on a section are given by the section acted on. -/
lemma IsTransferGivenBy.smul {W W₀ : X.left.Opens} {V : Z.left.Opens} {S₀ : Y.left.Opens}
    {t : (transferGermsBimodule g p).carrier.obj (op W)} {φ : (formSetting p).operators V}
    (ht : IsTransferGivenBy g p t W₀ φ) {s : TransferScalars g p W}
    (P : differentialOperatorsOn Y S₀) (hS : V ≤ p.left ⁻¹ᵁ S₀)
    (hs : IsGivenBy g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj
      (show germSubring g.left.base _ W from s).1 W₀
      (toGerms (f := p.left.base) (P := (differentialOperatorSheaf Y).obj) hS P)) :
    IsTransferGivenBy g p (s • t) W₀ (formPrecompose p hS P φ) := by
  refine ⟨ht.1, ht.2.1, fun y hy => ?_⟩
  have h := (congrArg (moduleGerm (transferBimoduleLeft p).carrier V (g.left y) (ht.2.1 hy))
    ((formRelativeAction p).smul_toGerms hS P φ)).symm.trans
      (DerivedTensor.moduleGerm_smul (M := (transferBimoduleLeft p).carrier) (ht.2.1 hy)
        (toGerms (f := p.left.base) (P := (differentialOperatorSheaf Y).obj) hS P) φ)
  exact (congrArg₂ (fun (a : DerivedTensor.ringStalk
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj (g.left y))
    (b : DerivedTensor.stalkObj (transferBimoduleLeft p).carrier (g.left y)) => a • b)
      (hs.2.2 y hy) (ht.2.2 y hy)).trans h.symm

omit [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom] [CharZero k] in
/-- Where a section of `g⁻¹p⁻¹D_Y` is given by an operator so is its image in `(g ≫ p)⁻¹D_Y`. -/
lemma isGivenBy_germsCompHom {W W₀ : X.left.Opens} {V : Z.left.Opens} {S₀ : Y.left.Opens}
    {s : germSubring g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj W}
    (P : differentialOperatorsOn Y S₀) (hS : V ≤ p.left ⁻¹ᵁ S₀)
    (hs : IsGivenBy g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj s.1 W₀
      (toGerms (f := p.left.base) (P := (differentialOperatorSheaf Y).obj) hS P)) :
    IsGivenBy (g ≫ p).left.base (differentialOperatorSheaf Y).obj
      (germsCompHom g.left.base p.left.base (differentialOperatorSheaf Y).obj W s).1 W₀ P :=
  ⟨hs.1, fun _ hy => hS (hs.2.1 hy), fun y hy =>
    (congrArg (inverseImageStalkEquiv p.left.base (differentialOperatorSheaf Y).obj (g.left y))
      (hs.2.2 y hy)).trans
      (inverseImageStalkEquiv_germ p.left.base (differentialOperatorSheaf Y).obj (g.left y)
        (hs.2.1 hy) (toGerms (f := p.left.base) (P := (differentialOperatorSheaf Y).obj) hS P))⟩

omit [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom] [CharZero k] in
/-- Near every point a section of `g⁻¹p⁻¹D_Y` is given by an operator on `Y`. -/
lemma exists_isGivenBy_toGerms {W : X.left.Opens}
    (s : germSubring g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj W) {x : X.left}
    (hx : x ∈ W) :
    ∃ (W₀ : X.left.Opens) (V : Z.left.Opens) (S₀ : Y.left.Opens) (hS : V ≤ p.left ⁻¹ᵁ S₀)
      (P : differentialOperatorsOn Y S₀), x ∈ W₀ ∧ IsGivenBy g.left.base
        (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj s.1 W₀
        (toGerms (f := p.left.base) (P := (differentialOperatorSheaf Y).obj) hS P) := by
  have h₀ := s.2 x hx
  obtain ⟨W₁, V₁, r, hxW, hr⟩ := h₀
  have h₁ := r.2 (g.left x) (hr.2.1 hxW)
  obtain ⟨V, S₀, P, hxV, hP⟩ := h₁
  refine ⟨W₁ ⊓ g.left ⁻¹ᵁ V, V, S₀, hP.2.1, P, ⟨hxW, hxV⟩, inf_le_left.trans hr.1, inf_le_right,
    fun y hy => (hr.2.2 y hy.1).trans ?_⟩
  refine (TopCat.Presheaf.germ_res_apply (C := RingCat.{u})
    (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj
    (homOfLE hP.1) (g.left y) hy.2 r).symm.trans ?_
  exact congrArg (germHom (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj
    (g.left y) hy.2) (Subtype.ext (funext fun z => hP.2.2 z.1 z.2))

/-- **The composite is linear over `g⁻¹p⁻¹D_Y`.** -/
theorem formComposite_smul {W : X.left.Opens} (s : TransferScalars g p W)
    (t : (transferGermsBimodule g p).carrier.obj (op W)) (ψ : (formSetting g).operators W) :
    formComposite g p W (s • t) ψ = (formRelativeAction (g ≫ p)).smul
      (germsCompHom g.left.base p.left.base (differentialOperatorSheaf Y).obj W s)
      (formComposite g p W t ψ) :=
  formOperators_ext_nhds fun x hx => by
    have h₁ := exists_isGivenBy_toGerms s hx
    have h₂ := (show TransferGerms g p W from t).2 x hx
    obtain ⟨W₁, V₁, S₀, hS, P, hx₁, hs⟩ := h₁
    obtain ⟨W₂, V₂, φ, hx₂, ht⟩ := h₂
    have hle : W₁ ⊓ W₂ ≤ g.left ⁻¹ᵁ (V₁ ⊓ V₂) :=
      le_inf (inf_le_left.trans hs.2.1) (inf_le_right.trans ht.2.1)
    have hW : W₁ ⊓ W₂ ≤ W := inf_le_left.trans hs.1
    have hS' : V₁ ⊓ V₂ ≤ p.left ⁻¹ᵁ S₀ := inf_le_left.trans hS
    let φ' := (formSetting p).restrict (inf_le_right : V₁ ⊓ V₂ ≤ V₂) φ
    have ht' : IsTransferGivenBy g p t (W₁ ⊓ W₂) φ' := ht.mono inf_le_right inf_le_right hle
    have hs' : IsGivenBy g.left.base
        (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj s.1 (W₁ ⊓ W₂)
        (toGerms (f := p.left.base) (P := (differentialOperatorSheaf Y).obj) hS' P) :=
      hs.mono inf_le_left inf_le_left hle
    have hUS : W₁ ⊓ W₂ ≤ (g ≫ p).left ⁻¹ᵁ S₀ := fun y hy => hS' (hle hy)
    refine ⟨W₁ ⊓ W₂, hW, ⟨hx₁, hx₂⟩, ?_⟩
    have e₁ := restrict_formComposite (IsTransferGivenBy.smul ht' P hS' hs') hW hle ψ
    have e₂ := restrict_formComposite ht' hW hle ψ
    have e₃ : (formSetting (g ≫ p)).restrict hW ((formRelativeAction (g ≫ p)).smul
        (germsCompHom g.left.base p.left.base (differentialOperatorSheaf Y).obj W s)
        (formComposite g p W t ψ)) =
        formPrecompose (g ≫ p) hUS P
          ((formSetting (g ≫ p)).restrict hW (formComposite g p W t ψ)) :=
      (formRelativeAction (g ≫ p)).res_smul _ _ P (homOfLE hW) hUS
        (isGivenBy_germsCompHom P hS' hs')
    refine e₁.trans (Eq.trans ?_ e₃.symm)
    refine Eq.trans ?_ (congrArg (formPrecompose (g ≫ p) hUS P) e₂).symm
    exact (formPrecompose_composeFormOperators hle hS' hUS P _ φ').symm

omit [Smooth X.hom] in
/-- Germs translated on the right by an operator are given by the translated section. -/
lemma IsTransferGivenBy.inverseImageAct {W W' W₀ : X.left.Opens} {V V₁ : Z.left.Opens}
    {t : TransferGerms g p W} {φ : (formSetting p).operators V}
    (ht : IsTransferGivenBy g p t W₀ φ) (h : W ≤ W') (hV : V ≤ V₁)
    {r : germSubring g.left.base (differentialOperatorSheaf Z).obj W'}
    (Q : differentialOperatorsOn Z V₁)
    (hr : IsGivenBy g.left.base (differentialOperatorSheaf Z).obj r.1 W₀ Q) :
    IsTransferGivenBy g p (RelativeBimodule.inverseImageAct g.left.base (transferBimoduleLeft p)
      (isSheaf_transferBimoduleLeft p) h (MulOpposite.op r) t) W₀
      (formPostcompose p (transposeOn hV Q) φ) := by
  refine ⟨ht.1, ht.2.1, fun y hy => ?_⟩
  have e := RelativeBimodule.pointAct_germ (transferBimoduleLeft p) (y := g.left y) (U := V)
    (V := V₁) hV (ht.2.1 hy) Q φ
  have e₀ := congrArg (moduleGerm (transferBimoduleLeft p).carrier V (g.left y) (ht.2.1 hy))
    (transferBimoduleLeft_act_eq (p := p) hV Q φ)
  refine Eq.trans ?_ (e.trans e₀)
  exact congrArg₂ (fun (a : DerivedTensor.ringStalk (differentialOperatorSheaf Z).obj (g.left y))
      (b : DerivedTensor.stalkObj (transferBimoduleLeft p).carrier (g.left y)) =>
    RelativeBimodule.pointAct (transferBimoduleLeft p) (g.left y) a b)
      (hr.2.2 y hy) (ht.2.2 y hy)

/-- **The composite is balanced over `g⁻¹D_Z`.** -/
theorem formComposite_inverseImageAct {W W' : X.left.Opens} (h : W ≤ W')
    (r : germSubring g.left.base (differentialOperatorSheaf Z).obj W')
    (t : TransferGerms g p W) (ψ : (formSetting g).operators W) :
    formComposite g p W (RelativeBimodule.inverseImageAct g.left.base (transferBimoduleLeft p)
        (isSheaf_transferBimoduleLeft p) h (MulOpposite.op r) t) ψ =
      formComposite g p W t ((formRelativeAction g).smul
        (germRestrict g.left.base (differentialOperatorSheaf Z).obj h r) ψ) :=
  formOperators_ext_nhds fun x hx => by
    have h₁ := r.2 x (h hx)
    have h₂ := t.2 x hx
    obtain ⟨W₁, V₁, Q, hx₁, hQ⟩ := h₁
    obtain ⟨W₂, V₂, φ, hx₂, ht⟩ := h₂
    have hle : W₁ ⊓ W₂ ≤ g.left ⁻¹ᵁ (V₁ ⊓ V₂) :=
      le_inf (inf_le_left.trans hQ.2.1) (inf_le_right.trans ht.2.1)
    have hW : W₁ ⊓ W₂ ≤ W := inf_le_right.trans ht.1
    let φ' := (formSetting p).restrict (inf_le_right : V₁ ⊓ V₂ ≤ V₂) φ
    have ht' : IsTransferGivenBy g p t (W₁ ⊓ W₂) φ' := ht.mono inf_le_right inf_le_right hle
    have hr' : IsGivenBy g.left.base (differentialOperatorSheaf Z).obj
        (germRestrict g.left.base (differentialOperatorSheaf Z).obj h r).1 (W₁ ⊓ W₂) Q :=
      ⟨hW, inf_le_left.trans hQ.2.1, fun y hy => hQ.2.2 y hy.1⟩
    have hact := IsTransferGivenBy.inverseImageAct ht' h inf_le_left Q
      ⟨(inf_le_left : W₁ ⊓ W₂ ≤ W₁).trans hQ.1, inf_le_left.trans hQ.2.1,
        fun y hy => hQ.2.2 y hy.1⟩
    refine ⟨W₁ ⊓ W₂, hW, ⟨hx₁, hx₂⟩, ?_⟩
    have e₁ := restrict_formComposite hact hW hle ψ
    have e₂ := restrict_formComposite ht' hW hle ((formRelativeAction g).smul
      (germRestrict g.left.base (differentialOperatorSheaf Z).obj h r) ψ)
    have e₃ : (formSetting g).restrict hW ((formRelativeAction g).smul
        (germRestrict g.left.base (differentialOperatorSheaf Z).obj h r) ψ) =
        formPrecompose g (inf_le_left.trans hQ.2.1) Q ((formSetting g).restrict hW ψ) :=
      (formRelativeAction g).res_smul _ _ Q (homOfLE hW) (inf_le_left.trans hQ.2.1) hr'
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    refine Eq.trans ?_ (congrArg (fun a => composeFormOperators hle a φ') e₃).symm
    exact (composeFormOperators_transposeOn hle (inf_le_left : V₁ ⊓ V₂ ≤ V₁) Q
      ((formSetting g).restrict hW ψ) φ').symm

/-- **The composite is linear over the operators of `X`.** -/
theorem formComposite_formRightAction {W V : X.left.Opens}
    (h : W ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V) (Q : differentialOperatorsOn X V)
    (t : TransferGerms g p W) (ψ : (formSetting g).operators W) :
    formComposite g p W t (formRightAction g h (MulOpposite.op Q) ψ) =
      formRightAction (g ≫ p) h (MulOpposite.op Q) (formComposite g p W t ψ) :=
  formOperators_ext_nhds fun x hx => by
    have h₂ := t.2 x hx
    obtain ⟨W₂, V₂, φ, hx₂, ht⟩ := h₂
    refine ⟨W₂, ht.1, hx₂, ?_⟩
    have e₁ := restrict_formComposite ht ht.1 ht.2.1 (formRightAction g h (MulOpposite.op Q) ψ)
    have e₂ := restrict_formComposite ht ht.1 ht.2.1 ψ
    have e₃ : (formSetting g).restrict ht.1 (formRightAction g h (MulOpposite.op Q) ψ) =
        formPostcompose g (transposeOn (ht.1.trans h) Q) ((formSetting g).restrict ht.1 ψ) :=
      formRightAction_res g (homOfLE ht.1) h Q ψ
    have e₄ : (formSetting (g ≫ p)).restrict ht.1
        (formRightAction (g ≫ p) h (MulOpposite.op Q) (formComposite g p W t ψ)) =
        formPostcompose (g ≫ p) (transposeOn (ht.1.trans h) Q)
          ((formSetting (g ≫ p)).restrict ht.1 (formComposite g p W t ψ)) :=
      formRightAction_res (g ≫ p) (homOfLE ht.1) h Q _
    refine e₁.trans (Eq.trans ?_ e₄.symm)
    refine Eq.trans (congrArg (fun a => composeFormOperators ht.2.1 a φ) e₃) ?_
    refine Eq.trans ?_ (congrArg (formPostcompose (g ≫ p) (transposeOn (ht.1.trans h) Q)) e₂).symm
    exact (formPostcompose_composeFormOperators (ht.1.trans h) ht.2.1 Q
      ((formSetting g).restrict ht.1 ψ) φ).symm

end ClassicalLanglands

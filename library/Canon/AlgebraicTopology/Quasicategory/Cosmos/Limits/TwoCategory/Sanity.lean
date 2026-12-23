import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits.Pullback
import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits.TwoCategory
import Canon.Lemmas.ComplementaryLemmas.CosmosLink.Shapes
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

universe v u

namespace LimitsTwoCategorySanity

open CategoryTheory Limits Simplicial SimplicialCategory Opposite InfinityCosmos

section Lifts

open Bicategory

variable {B : Type u} [Bicategory.{v, v} B]

/-- The identity lift `(x, 𝟙)` is an absolute right lifting of `x ≫ 𝟙` through `𝟙`. -/
theorem rightLift_id_isAbsKan {c a : B} (x : c ⟶ a) :
    Nonempty (RightLift.mk (f := 𝟙 a) x (𝟙 (x ≫ 𝟙 a))).IsAbsKan :=
  ⟨fun {_} h => RightLift.IsKan.mk
    (fun s => CostructuredArrow.homMk
      ((ρ_ s.lift).inv ≫ s.counit ≫ (α_ h x (𝟙 a)).inv ≫ (ρ_ (h ≫ x)).hom) (by
        change _ ▷ 𝟙 a ≫ (α_ h x (𝟙 a)).hom ≫ h ◁ 𝟙 (x ≫ 𝟙 a) = s.counit
        bicategory))
    (fun s τ => by
      ext
      have hw : τ.left ▷ 𝟙 a ≫ (α_ h x (𝟙 a)).hom ≫ h ◁ 𝟙 (x ≫ 𝟙 a) = s.counit :=
        CostructuredArrow.w τ
      change τ.left = (ρ_ s.lift).inv ≫ s.counit ≫ (α_ h x (𝟙 a)).inv ≫ (ρ_ (h ≫ x)).hom
      rw [← hw]
      bicategory)⟩

/-- The identity lift `(x, 𝟙)` is an absolute left lifting of `x ≫ 𝟙` through `𝟙`. -/
theorem leftLift_id_isAbsKan {c a : B} (x : c ⟶ a) :
    Nonempty (LeftLift.mk (f := 𝟙 a) x (𝟙 (x ≫ 𝟙 a))).IsAbsKan :=
  ⟨fun {_} h => LeftLift.IsKan.mk
    (fun s => StructuredArrow.homMk
      ((ρ_ (h ≫ x)).inv ≫ (α_ h x (𝟙 a)).hom ≫ s.unit ≫ (ρ_ s.lift).hom) (by
        change (h ◁ 𝟙 (x ≫ 𝟙 a) ≫ (α_ h x (𝟙 a)).inv) ≫ _ ▷ 𝟙 a = s.unit
        bicategory))
    (fun s τ => by
      ext
      have hw : (h ◁ 𝟙 (x ≫ 𝟙 a) ≫ (α_ h x (𝟙 a)).inv) ≫ τ.right ▷ 𝟙 a = s.unit :=
        StructuredArrow.w τ
      change τ.right = (ρ_ (h ≫ x)).inv ≫ (α_ h x (𝟙 a)).hom ≫ s.unit ≫ (ρ_ s.lift).hom
      rw [← hw]
      bicategory)⟩

end Lifts

section Point

open MonoidalCategory

/-- `[1, X] ≅ X`: the transpose of `λ_X` is an isomorphism. -/
theorem isIso_curry_leftUnitor (X : SSet.{v}) : IsIso (MonoidalClosed.curry (λ_ X).hom) :=
  ⟨(λ_ _).inv ≫ (ihom.ev (𝟙_ SSet.{v})).app X,
    by rw [leftUnitor_inv_naturality_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      Iso.inv_hom_id],
    by rw [← MonoidalClosed.curry_natural_left, leftUnitor_naturality, Iso.hom_inv_id_assoc,
      ← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry]⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The cotensor comparison `Fun(X, A^J) ⟶ [J, Fun(X, A)]` sends the name of
`δ : X ⟶ A^J` to the transpose of the whiskered counit `J ⟶ Fun(A^J, A) ⟶ Fun(X, A)`. -/
theorem eHomEquiv_comp_cotensorComparison {J : SSet.{v}} {A X : C} (AJ : Cotensor J A)
    (δ : X ⟶ AJ.obj) :
    eHomEquiv SSet δ ≫ cotensorComparison SSet AJ.counit X =
      MonoidalClosed.curry ((ρ_ J).hom ≫ AJ.counit ≫ eHomWhiskerRight SSet δ A) := by
  rw [cotensorComparison, ← MonoidalClosed.curry_natural_left, eHomWhiskerRight,
    ← braiding_leftUnitor, Category.assoc]
  congr 1

/-- `IsConstantDiagram AJ δ` says that the cotensor comparison sends the name of `δ` to
the transpose of the constant map `J ⟶ Fun(A, A)` at `id_A`. -/
theorem isConstantDiagram_iff {J : SSet.{v}} {A : C} (AJ : Cotensor J A) (δ : A ⟶ AJ.obj) :
    IsConstantDiagram AJ δ ↔ eHomEquiv SSet δ ≫ cotensorComparison SSet AJ.counit A =
      MonoidalClosed.curry ((ρ_ J).hom ≫ SSet.const (homEquiv' A A (𝟙 A))) := by
  rw [eHomEquiv_comp_cotensorComparison, IsConstantDiagram]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (cancel_epi (ρ_ J).hom).1 (MonoidalClosed.curry_injective h)

/-- A cotensor has at most one constant diagram functor. -/
theorem IsConstantDiagram.eq {J : SSet.{v}} {A : C} {AJ : Cotensor J A} {δ δ' : A ⟶ AJ.obj}
    (h : IsConstantDiagram AJ δ) (h' : IsConstantDiagram AJ δ') : δ = δ' := by
  have := AJ.isIso_comparison A
  rw [isConstantDiagram_iff] at h h'
  apply (eHomEquiv SSet).injective
  rw [← cancel_mono (cotensorComparison SSet AJ.counit A), h, h']

/-- The cotensor `A^1 = A` of `A` by the point, with counit `1 ⟶ Fun(A, A)` naming the
automorphism `σ`. -/
noncomputable def pointCotensor (A : C) (σ : A ≅ A) : Cotensor (𝟙_ SSet.{v}) A where
  obj := A
  counit := eHomEquiv SSet σ.hom
  isIso_comparison m := by
    have e : cotensorComparison SSet (eHomEquiv SSet σ.hom) m = MonoidalClosed.curry (λ_ _).hom ≫
        (ihom (𝟙_ SSet.{v})).map (eHomWhiskerLeft SSet m σ.hom) := by
      rw [← MonoidalClosed.curry_natural_right, cotensorComparison, eHomWhiskerLeft,
        ← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc]
    have : IsIso (eHomWhiskerLeft SSet m σ.hom) :=
      ⟨eHomWhiskerLeft SSet m σ.inv,
        by rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id],
        by rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id]⟩
    have := isIso_curry_leftUnitor (sHom m A)
    rw [e]
    infer_instance

/-- A map out of the point is the constant map at its vertex. -/
theorem eq_const_unitHomEquiv {X : SSet.{v}} (f : 𝟙_ SSet.{v} ⟶ X) :
    f = SSet.const (SSet.unitHomEquiv X f) :=
  ((SSet.unitHomEquiv X).symm_apply_apply f).symm

/-- The vertex of the constant map at `v` is `v`. -/
theorem unitHomEquiv_const {X : SSet.{v}} (v : X _⦋0⦌) :
    SSet.unitHomEquiv X (SSet.const v) = v :=
  (SSet.unitHomEquiv X).apply_symm_apply v

/-- Over the point cotensor of `σ`, `𝟙 A` is the constant diagram functor iff `σ = 𝟙`. -/
theorem isConstantDiagram_pointCotensor_iff (A : C) (σ : A ≅ A) :
    IsConstantDiagram (pointCotensor A σ) (𝟙 A) ↔ σ.hom = 𝟙 A := by
  change eHomEquiv SSet σ.hom ≫ eHomWhiskerRight SSet (𝟙 A) A = SSet.const (homEquiv' A A (𝟙 A))
    ↔ _
  rw [eHomWhiskerRight_id, Category.comp_id]
  constructor
  · intro h
    apply (homEquiv' A A).injective
    have h' := congrArg (SSet.unitHomEquiv _) h
    rw [unitHomEquiv_const] at h'
    exact h'
  · intro h
    rw [h]
    exact eq_const_unitHomEquiv _

/-- The simplicial set `2` with two vertices and only degenerate higher simplices. -/
def two : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- The swap of the two vertices of `2`. -/
def swap : two ≅ two := (Functor.const SimplexCategoryᵒᵖ).mapIso
  { hom := TypeCat.ofHom not
    inv := TypeCat.ofHom not
    hom_inv_id := by
      ext b
      cases b <;> rfl
    inv_hom_id := by
      ext b
      cases b <;> rfl }

/-- The swap of `2` is not the identity. -/
theorem swap_hom_ne_id : swap.hom ≠ 𝟙 two := by
  intro h
  have h' := congrArg (fun f : two ⟶ two => f.app (op ⦋0⦌) true) h
  change false = true at h'
  exact Bool.false_ne_true h'

end Point

section Rows

open MonoidalCategory Bicategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Test (`K = 1`): every element `x : 1 ⟶ A` has a cotensor by the point, `a^1 = a`, with
`Δ = 𝟙 A`. Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem exists_isElementCotensor_point {one A : C} (h : IsTerminal one) (x : one ⟶ A) :
    ∃ (AK : Cotensor (𝟙_ SSet.{v}) A) (δ : A ⟶ AK.obj)
      (t : RightLift (B := HomotopyTwoCategory C) δ (x ≫ δ)), IsElementCotensor h AK δ x t :=
  ⟨pointCotensor A (Iso.refl A), 𝟙 A,
    _,
    ⟨(isConstantDiagram_pointCotensor_iff A (Iso.refl A)).2 rfl,
      rightLift_id_isAbsKan (B := HomotopyTwoCategory C) x⟩⟩

/-- Test (`K = 1`): every element `x : 1 ⟶ A` has a tensor by the point, `1 ⊗ a = a`, with
`Δ = 𝟙 A`. Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem exists_isElementTensor_point {one A : C} (h : IsTerminal one) (x : one ⟶ A) :
    ∃ (AK : Cotensor (𝟙_ SSet.{v}) A) (δ : A ⟶ AK.obj)
      (t : LeftLift (B := HomotopyTwoCategory C) δ (x ≫ δ)), IsElementTensor h AK δ x t :=
  ⟨pointCotensor A (Iso.refl A), 𝟙 A,
    _,
    ⟨(isConstantDiagram_pointCotensor_iff A (Iso.refl A)).2 rfl,
      leftLift_id_isAbsKan (B := HomotopyTwoCategory C) x⟩⟩

/-- Exclusion: in `sSet` the cotensor `2^1 = 2` whose counit names the swap of the two vertices
admits `𝟙` as a candidate `Δ`, through which the identity lift of a vertex is an absolute right
lifting; `𝟙` is not its constant diagram functor, so this is no cotensor of the vertex.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem exists_isCotensorOfElement_not_isElementCotensor :
    ∃ (one A : SSet.{0}) (h : IsTerminal one) (AK : Cotensor (𝟙_ SSet.{0}) A) (δ : A ⟶ AK.obj)
      (x : one ⟶ A) (t : RightLift (B := HomotopyTwoCategory SSet.{0}) δ (x ≫ δ)),
      Bicategory.IsCotensorOfElement (B := HomotopyTwoCategory SSet.{0}) δ x t ∧
        ¬ IsElementCotensor h AK δ x t := by
  refine ⟨𝟙_ SSet.{0}, two, CartesianMonoidalCategory.isTerminalTensorUnit,
    pointCotensor two swap, 𝟙 two, SSet.const (X := 𝟙_ SSet.{0}) (Y := two) true, _,
    rightLift_id_isAbsKan (B := HomotopyTwoCategory SSet.{0}) _, ?_⟩
  exact fun h => swap_hom_ne_id ((isConstantDiagram_pointCotensor_iff two swap).1 h.1)

/-- Exclusion: in `sSet` the cotensor `2^1 = 2` whose counit names the swap of the two vertices
admits `𝟙` as a candidate `Δ`, through which the identity lift of a vertex is an absolute left
lifting; `𝟙` is not its constant diagram functor, so this is no tensor of the vertex.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem exists_isTensorOfElement_not_isElementTensor :
    ∃ (one A : SSet.{0}) (h : IsTerminal one) (AK : Cotensor (𝟙_ SSet.{0}) A) (δ : A ⟶ AK.obj)
      (x : one ⟶ A) (t : LeftLift (B := HomotopyTwoCategory SSet.{0}) δ (x ≫ δ)),
      Bicategory.IsTensorOfElement (B := HomotopyTwoCategory SSet.{0}) δ x t ∧
        ¬ IsElementTensor h AK δ x t := by
  refine ⟨𝟙_ SSet.{0}, two, CartesianMonoidalCategory.isTerminalTensorUnit,
    pointCotensor two swap, 𝟙 two, SSet.const (X := 𝟙_ SSet.{0}) (Y := two) true, _,
    leftLift_id_isAbsKan (B := HomotopyTwoCategory SSet.{0}) _, ?_⟩
  exact fun h => swap_hom_ne_id ((isConstantDiagram_pointCotensor_iff two swap).1 h.1)

/-- Characterisation: a pullback is taken through the one constant diagram functor of the
cotensor `A^⌟`: two pullbacks over the same cotensor use the same `δ`.
Catalogue: ht-def-pushout-and-pullback-2. -/
theorem IsPullbackOfCospan.delta_eq {X A : C} {AK : Cotensor (Λ[2, 2] : SSet.{v}) A}
    {δ δ' : A ⟶ AK.obj} {d d' : X ⟶ AK.obj} {t : RightLift (B := HomotopyTwoCategory C) δ d}
    {t' : RightLift (B := HomotopyTwoCategory C) δ' d'} (h : IsPullbackOfCospan AK δ t)
    (h' : IsPullbackOfCospan AK δ' t') : δ = δ' :=
  IsConstantDiagram.eq h.1 h'.1

/-- Characterisation: a pushout is taken through the one constant diagram functor of the
cotensor `A^⌜`: two pushouts over the same cotensor use the same `δ`.
Catalogue: ht-def-pushout-and-pullback-2. -/
theorem IsPushoutOfSpan.delta_eq {X A : C} {AK : Cotensor (Λ[2, 0] : SSet.{v}) A}
    {δ δ' : A ⟶ AK.obj} {d d' : X ⟶ AK.obj} {t : LeftLift (B := HomotopyTwoCategory C) δ d}
    {t' : LeftLift (B := HomotopyTwoCategory C) δ' d'} (h : IsPushoutOfSpan AK δ t)
    (h' : IsPushoutOfSpan AK δ' t') : δ = δ' :=
  IsConstantDiagram.eq h.1 h'.1

end Rows

section TwoCategory

open SSet Bicategory ComplementaryLemmas ComplementaryLemmas.CosmosLink

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [IsQuasicategoricallyEnriched C]
  {A X : C} (P : ArrowObject A)

/-- Agreement: a pullback of cospans of an ∞-category is one in the homotopy 2-category, where the
cotensor with the shape of a cospan is the object of cospans.
Catalogue: ht-def-pushout-and-pullback-2. -/
theorem isPullbackOfCospan_iff (T : Cotensor (Λ[2, 2] : SSet.{v}) A) {l r : T.obj ⟶ P.obj}
    (hl : P.counit ≫ eHomWhiskerRight SSet l A = horn₂₂.ι₀₂ ≫ T.counit)
    (hr : P.counit ≫ eHomWhiskerRight SSet r A = horn₂₂.ι₁₂ ≫ T.counit)
    {δ : A ⟶ T.obj} (hδ : IsConstantDiagram T δ) {d : X ⟶ T.obj}
    (t : RightLift (B := Two C) (one δ) (one d)) :
    IsPullbackOfCospan T δ t ↔ IsPullbackOfDiagram (genericCell P) (one l) (one r) (one δ) t :=
  (and_iff_right hδ).trans ⟨fun h => ⟨⟨isWeakCommaSquare_arrow P, comp_cod_eq P T hl hr,
    isWeakCommaSquare_cospan P T hl hr⟩, exists_identityArrow P T hl hr hδ, h⟩, fun h => h.2.2⟩

/-- Agreement: a pushout of spans of an ∞-category is one in the homotopy 2-category, where the
cotensor with the shape of a span is the object of spans.
Catalogue: ht-def-pushout-and-pullback-2. -/
theorem isPushoutOfSpan_iff (T : Cotensor (Λ[2, 0] : SSet.{v}) A) {l r : T.obj ⟶ P.obj}
    (hl : P.counit ≫ eHomWhiskerRight SSet l A = horn₂₀.ι₀₁ ≫ T.counit)
    (hr : P.counit ≫ eHomWhiskerRight SSet r A = horn₂₀.ι₀₂ ≫ T.counit)
    {δ : A ⟶ T.obj} (hδ : IsConstantDiagram T δ) {d : X ⟶ T.obj}
    (t : LeftLift (B := Two C) (one δ) (one d)) :
    IsPushoutOfSpan T δ t ↔ IsPushoutOfDiagram (genericCell P) (one l) (one r) (one δ) t :=
  (and_iff_right hδ).trans ⟨fun h => ⟨⟨isWeakCommaSquare_arrow P, comp_dom_eq P T hl hr,
    isWeakCommaSquare_span P T hl hr⟩, exists_identityArrow P T hl hr hδ, h⟩, fun h => h.2.2⟩

end TwoCategory

end LimitsTwoCategorySanity

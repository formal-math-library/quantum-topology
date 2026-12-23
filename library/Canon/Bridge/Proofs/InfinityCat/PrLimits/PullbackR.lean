import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpanPreservation
import Canon.Bridge.Proofs.InfinityCat.PrLDuality.Quasicategories
import Canon.Bridge.Proofs.InfinityCat.PrLimits.MappingPullback
import Canon.Bridge.Proofs.InfinityCat.PrLimits.ModelCospan
import Canon.Lemmas.InfinityCat.CoherentOpposite
import Canon.Lemmas.InfinityCat.PrRLimits.PullbackPresentable
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# Pullbacks in `PrR`

A cospan of presentable infinity-categories and accessible functors preserving small limits is
equivalent to a cospan of isofibrations whose strict pullback is presentable, and mapping objects
into it, in `PrR` and in infinity-categories, form strict pullbacks along Kan fibrations.  So in the
opposite categories every span has a colimit, preserved by forgetting presentability (Lurie,
*Higher topos theory*, Theorem 5.5.3.18).

## Main results

* `InfinityCat.PresentableObjR.invertsEdge_ofNerve_op`: equivalences are invertible.
* `InfinityCat.PresentableObjR.hasPreservedColimit_span_op`: pullbacks in `PrR`.
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Limits HomotopicalAlgebra InfinityCat CoherentNerve
open SSet.modelCategoryQuillen

namespace CoherentNerve

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]

/-- A span in a coherent nerve consists of two morphisms out of one object. -/
theorem exists_span_eq_edgeMap
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶ SimplicialNerve C) :
    ∃ (x y z : C) (g : x ⟶ y) (g' : x ⟶ z),
      pushout.inl _ _ ≫ σ = edgeMap g ∧ pushout.inr _ _ ≫ σ = edgeMap g' := by
  have h : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve C,
      ∃ (x y : C) (g : x ⟶ y), e = edgeMap g := fun e => by
    obtain ⟨S, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    exact ⟨_, _, _, congrArg SSet.yonedaEquiv.symm (eq_ofOrderFunctor_mk₁ S)⟩
  obtain ⟨x, y, g, hg⟩ := h (pushout.inl _ _ ≫ σ)
  obtain ⟨x', z, g', hg'⟩ := h (pushout.inr _ _ ≫ σ)
  obtain rfl : x = x' := by
    have e := congrArg (intervalZero.{u + 1} ≫ ·) hg
    rw [← Category.assoc, pushout.condition, Category.assoc, hg'] at e
    simp only [intervalZero_edgeMap] at e
    have e' := congrArg SSet.yonedaEquiv e
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e'
    exact (congrArg (fun v : (SimplicialNerve C) _⦋0⦌ => v.obj ⟨⟨0⟩⟩) e').symm
  exact ⟨x, y, z, g, g', hg, hg'⟩

variable {P M N B : C} {a : P ⟶ M} {b : P ⟶ N} {f : M ⟶ B} {g : N ⟶ B}

/-- Pullbacks of mapping objects out of a square are pullbacks of those into the opposite one. -/
theorem isPullback_eHomWhiskerRight_op (h : ∀ T : C, IsPullback (eHomWhiskerLeft SSet T a)
    (eHomWhiskerLeft SSet T b) (eHomWhiskerLeft SSet T f) (eHomWhiskerLeft SSet T g)) (T : Cᵒᵖ) :
    IsPullback (eHomWhiskerRight SSet a.op T) (eHomWhiskerRight SSet b.op T)
      (eHomWhiskerRight SSet f.op T) (eHomWhiskerRight SSet g.op T) :=
  h T.unop

/-- Postcomposition that is a Kan fibration is precomposition in the opposite category. -/
theorem fibration_eHomWhiskerRight_op (h : ∀ T : C, Fibration (eHomWhiskerLeft SSet T f))
    (T : Cᵒᵖ) : Fibration (eHomWhiskerRight SSet f.op T) :=
  h T.unop

end CoherentNerve

namespace InfinityCat.PresentableObjR

/-- A presentable infinity-category as an object of `PrR`. -/
abbrev of (P : SSet.{u}) [Quasicategory P] (hP : IsPresentable.{w} P) : PresentableObjR.{w, u} :=
  ⟨P, inferInstance, hP⟩

/-- An edge of mappings between parallel morphisms lies in the mapping space. -/
theorem exists_edge_mappingSpace {A B : PresentableObjR.{w, u}} {f g : A ⟶ B}
    (h : AreNaturallyEquivalent f.1 g.1) :
    ∃ s : (sHom A B) _⦋1⦌,
      (sHom A B).δ 1 s = homEquiv' A B f ∧ (sHom A B).δ 0 s = homEquiv' A B g := by
  obtain ⟨⟨s, hs⟩, h₁, h₀⟩ := CatObj.exists_edge_mappingSpace (A := forget.{w, u}.obj A)
    (B := forget.{w, u}.obj B) (f := f.1) (g := g.1) h
  have e₁ := (congrArg Subtype.val h₁ :)
  have e₀ := (congrArg Subtype.val h₀ :)
  refine ⟨⟨s, hs, mem_fullSubcomplex_of_edge (X := sHom A.carrier B.carrier)
    (Edge.mk s e₁ e₀) ?_ ?_⟩, Subtype.ext e₁, Subtype.ext e₀⟩
  · change IsRightMap.{w} ((homEquiv' _ _).symm _)
    exact (Equiv.symm_apply_apply (homEquiv' A.carrier B.carrier) f.1).symm ▸ f.2
  · change IsRightMap.{w} ((homEquiv' _ _).symm _)
    exact (Equiv.symm_apply_apply (homEquiv' A.carrier B.carrier) g.1).symm ▸ g.2

/-- An equivalence is an invertible edge of `PrR` and of its opposite. -/
theorem invertsEdge_ofNerve_op {A B : PresentableObjR.{w, u}} (f : A ⟶ B)
    (hf : IsEquivalence f.1) :
    InvertsEdge (ofNerve PresentableObjR.{w, u}ᵒᵖ) (ComposableArrows.mk₁ f.op) := by
  obtain ⟨_, _, g, h₁, h₂⟩ := hf
  have hge : IsEquivalence g := ⟨inferInstance, inferInstance, f.1,
    AreNaturallyEquivalent.symm h₂,
    AreNaturallyEquivalent.symm h₁⟩
  let g' : B ⟶ A := ⟨g, hge.isRightMap⟩
  obtain ⟨s, hs₁, hs₀⟩ := exists_edge_mappingSpace (A := A) (B := A) (f := 𝟙 A) (g := f ≫ g') h₁
  obtain ⟨t, ht₁, ht₀⟩ := exists_edge_mappingSpace (A := B) (B := B) (f := 𝟙 B) (g := g' ≫ f)
    (AreNaturallyEquivalent.symm h₂)
  have : ∀ X Y : PresentableObjR.{w, u}ᵒᵖ, KanComplex (sHom X Y) := kanComplex_sHom_op
  obtain ⟨e, he, hinv⟩ :=
    exists_invStruct_of_homotopies (C := PresentableObjR.{w, u}ᵒᵖ) f.op g'.op t ht₁ ht₀ s hs₁ hs₀
  exact isInvertibleEdge_of_edge_eq he ((isInvertibleEdge_iff_edge e).2 ⟨hinv.some.ofEq rfl⟩)

/-- The image of a morphism under the opposite of forgetting presentability. -/
theorem underlying_oppositeFunctor_forget {A B : PresentableObjR.{w, u}} (f : A ⟶ B) :
    (CoherentNerve.underlying (CoherentNerve.oppositeFunctor forget.{w, u})).map f.op =
      (show forget.{w, u}.obj A ⟶ forget.{w, u}.obj B from f.1).op := by
  rw [underlying_map]
  exact (Equiv.symm_apply_eq _).2 rfl

/-- **Pullbacks in `PrR`, preserved by forgetting presentability.** -/
theorem hasPreservedColimit_span_op
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶
      SimplicialNerve PresentableObjR.{w, u}ᵒᵖ) :
    HasPreservedColimit (mapOfEnriched (oppositeFunctor forget.{w, u})) σ := by
  have : ∀ X Y : PresentableObjR.{w, u}ᵒᵖ, KanComplex (sHom X Y) := kanComplex_sHom_op
  have : ∀ X Y : CatObj.{u}, KanComplex (sHom X Y) := CatObj.kanComplex_sHom
  have : ∀ X Y : CatObj.{u}ᵒᵖ, KanComplex (sHom X Y) := kanComplex_sHom_op
  have : Quasicategory (SimplicialNerve PresentableObjR.{w, u}ᵒᵖ) := quasicategory_simplicialNerve
  have : Quasicategory (SimplicialNerve CatObj.{u}ᵒᵖ) := quasicategory_simplicialNerve
  obtain ⟨B₀, Y₀, Z₀, g₀, g₀', hl, hr⟩ := exists_span_eq_edgeMap σ
  obtain ⟨B, rfl⟩ : ∃ B, op B = B₀ := ⟨B₀.unop, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, op Y = Y₀ := ⟨Y₀.unop, rfl⟩
  obtain ⟨Z, rfl⟩ : ∃ Z, op Z = Z₀ := ⟨Z₀.unop, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ B, g.op = g₀ := ⟨g₀.unop, rfl⟩
  obtain ⟨g', rfl⟩ : ∃ g' : Z ⟶ B, g'.op = g₀' := ⟨g₀'.unop, rfl⟩
  obtain ⟨f, hf, hex, s, hs, hsg⟩ := g.2.exists_isEquivalence_lift B.2.2 Y.2.2
  obtain ⟨f', hf', hex', s', hs', hsg'⟩ := g'.2.exists_isEquivalence_lift B.2.2 Z.2.2
  obtain ⟨P₀, _, a₀, b₀, sq, hP, ha, hb, hz⟩ :=
    exists_isPullback_terminalPart B.2.2 Y.2.2 Z.2.2 hf hf'
  let P := of P₀ hP
  let T := of (terminalPart f : SSet.{u}) (isPresentable_terminalPart.{w} hex Y.2.2)
  let T' := of (terminalPart f' : SSet.{u}) (isPresentable_terminalPart.{w} hex' Z.2.2)
  let i : T ⟶ B := ⟨_, isRightMap_terminalPart_base hex B.2.2 Y.2.2⟩
  let i' : T' ⟶ B := ⟨_, isRightMap_terminalPart_base hex' B.2.2 Z.2.2⟩
  let a : P ⟶ T := ⟨a₀, ha⟩
  let b : P ⟶ T' := ⟨b₀, hb⟩
  let r : Y ⟶ T := ⟨s, hs.isRightMap⟩
  let r' : Z ⟶ T' := ⟨s', hs'.isRightMap⟩
  have hi' : IsIsofibration (C := T'.carrier) (D := B.carrier) i'.1 :=
    isIsofibration_terminalPart_base hex'
  have hi : IsIsofibration (C := T.carrier) (D := B.carrier) i.1 :=
    isIsofibration_terminalPart_base hex
  have w : i.op ≫ a.op = i'.op ≫ b.op :=
    congrArg Quiver.Hom.op (Subtype.ext (sq.w : a.1 ≫ i.1 = b.1 ≫ i'.1))
  refine hasPreservedColimit_span_of_invertsEdge (oppositeFunctor forget.{w, u}) w
    (isPullback_eHomWhiskerRight_op fun X => isPullback_eHomWhiskerLeft X hi'.2.2.1 sq hz)
    (fibration_eHomWhiskerRight_op fun X => fibration_eHomWhiskerLeft X hi)
    ?_ ?_ (invertsEdge_ofNerve_op r hs) (invertsEdge_ofNerve_op r' hs') σ
    (hl.trans (congrArg edgeMap (congrArg Quiver.Hom.op (Subtype.ext hsg.symm))))
    (hr.trans (congrArg edgeMap (congrArg Quiver.Hom.op (Subtype.ext hsg'.symm))))
  · rw [underlying_oppositeFunctor_forget, underlying_oppositeFunctor_forget,
      underlying_oppositeFunctor_forget, underlying_oppositeFunctor_forget]
    exact isPullback_eHomWhiskerRight_op fun X =>
      CatObj.isPullback_eHomWhiskerLeft X hi'.2.2.1 sq
  · rw [underlying_oppositeFunctor_forget]
    exact fibration_eHomWhiskerRight_op fun X => CatObj.fibration_eHomWhiskerLeft X hi

end InfinityCat.PresentableObjR

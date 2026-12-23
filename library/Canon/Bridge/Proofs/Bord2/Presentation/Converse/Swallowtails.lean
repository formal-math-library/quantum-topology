/-
The swallowtail equations from the relations of the oriented bordism computad.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Converse.Basic

/-!
# The swallowtails from the relations of the oriented computad

For the coherence paragraphs of the comparisons of the zigzags, a swallowtail relation of
`Bordism.bordTwoOrientedComputad` gives a swallowtail of the cell data; the other form is its
inverse.

## Main results

* `Canon.Bridge.OrientedDictionary.RelationsHold.swallowtails`.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Oriented
open Bordism (BordTwoOrientedGen₁ BordTwoOrientedGen₂ BordTwoOrientedRel)
open Bordism.BordTwoOriented (pt dual cap cup zigzag gen lowerCup upperCup lowerCap upperCap
  lastSlot onLast loop loopRev cosaddleAt saddleRevAt)

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {D : CellData M}

section Swallowtails

/-- The comparison of the zigzags at the negative point. -/
abbrev minusZigzagIso :
    sentence (zigzag false) ≅ zigzagSnd Oriented.ev (Oriented.coev ≫ braiding ptPlus ptMinus) :=
  zigzagIsoMinus ≪≫ ((zigzagFlip (braiding ptMinus ptPlus ≫ Oriented.ev) Oriented.coev).symm ≪≫
    zigzagSndCongr (evBraidTwice Oriented.ev).symm
      (Iso.refl (Oriented.coev ≫ braiding ptPlus ptMinus)))

/-- The coherence cells joining the cusps of the swallowtail on the turned coevaluation. -/
abbrev cupJoin : sentence (((zigzag false).tensor (.id (pt true))).comp (cup true)) ⟶
    sentence (((BinarySentence.id (dual true)).tensor (zigzag true)).comp (cup true)) :=
  (Oriented.coev ≫ braiding ptPlus ptMinus) ◁ tensorHom₂ minusZigzagIso.hom (𝟙 (𝟙 ptPlus)) ≫
    (zigzagCoevIso Oriented.ev (Oriented.coev ≫ braiding ptPlus ptMinus)).inv ≫
      (Oriented.coev ≫ braiding ptPlus ptMinus) ◁ tensorHom₂ (𝟙 (𝟙 ptMinus)) zigzagIsoPlus.inv

/-- The coherence cells joining the cusps of the swallowtail on the evaluation. -/
abbrev capJoin : sentence ((cap true).comp ((BinarySentence.id (pt true)).tensor (zigzag false))) ⟶
    sentence ((cap true).comp ((zigzag true).tensor (.id (dual true)))) :=
  tensorHom₂ (𝟙 (𝟙 ptPlus)) minusZigzagIso.hom ▷ Oriented.ev ≫
    (zigzagEvIso Oriented.ev (Oriented.coev ≫ braiding ptPlus ptMinus)).inv ≫
      tensorHom₂ zigzagIsoPlus.inv (𝟙 (𝟙 ptMinus)) ▷ Oriented.ev

/-- The joins are pastings of coherence cells. -/
theorem isPastingOf_joins : IsPastingOf (noGenerators computad.freePresentation) cupJoin ∧
    IsPastingOf (noGenerators computad.freePresentation) capJoin := by
  constructor <;>
    repeat' first
      | constructor
      | refine (IsPastingIso.tensor ?_ ?_).hom
      | refine (IsPastingIso.tensor ?_ ?_).inv

/-- The rebracketing of the value of the zigzag at the positive point. -/
abbrev plusRebracket (D : CellData M) :=
  rebracket (SymmetricMonoidalBicategoryData.rightUnitor D.plus).hom
    (tensorHom (𝟙 D.plus) (D.coev ≫ braiding D.plus D.minus))
    (SymmetricMonoidalBicategoryData.associator D.plus D.minus D.plus).inv
    (tensorHom D.ev (𝟙 D.plus)) (SymmetricMonoidalBicategoryData.leftUnitor D.plus).hom

/-- The rebracketing of the value of the zigzag at the negative point, then its comparison with
that through the first elbows. -/
abbrev minusRebracket (D : CellData M) :=
  rebracket (SymmetricMonoidalBicategoryData.rightUnitor D.minus).hom
      (tensorHom (𝟙 D.minus) D.coev)
      (SymmetricMonoidalBicategoryData.associator D.minus D.plus D.minus).inv
      (tensorHom (braiding D.minus D.plus ≫ D.ev) (𝟙 D.minus))
      (SymmetricMonoidalBicategoryData.leftUnitor D.minus).hom ≪≫
    ((zigzagFlip (braiding D.minus D.plus ≫ D.ev) D.coev).symm ≪≫
      zigzagSndCongr (evBraidTwice D.ev).symm (Iso.refl (D.coev ≫ braiding D.plus D.minus)))

/-- An arrow moved along two isomorphisms is recovered. -/
theorem cancel_conj {C : Type*} [Category C] {x y z w : C} (i : w ≅ z) (k : z ≅ x)
    (q : y ⟶ x) : ((𝟙 y ≫ q ≫ k.inv) ≫ i.inv) ≫ (i ≪≫ k).hom = q := by
  simp

section Joining

variable {x A B A' B' : M} {c : x ⟶ tensorObj A B} {f₀ f₁ f₂ : A ⟶ A'} {g₀ g₁ g₂ : B ⟶ B'}
  {c₀ : tensorObj A' B' ⟶ x}

/-- Whiskered cells on either factor about a middle cell, joined. -/
theorem join_whiskerLeft (η : f₀ ⟶ f₁) (η' : f₁ ⟶ f₂) (θ : g₀ ⟶ g₁) (θ' : g₁ ⟶ g₂) (f : A ⟶ A')
    (g : B ⟶ B') (z : c ≫ tensorHom f₂ g ⟶ c ≫ tensorHom f g₀) :
    ((𝟙 c ▷ _ ≫ c ◁ tensorHom₂ η (𝟙 g)) ≫
        (c ◁ tensorHom₂ η' (𝟙 g) ≫ z ≫ c ◁ tensorHom₂ (𝟙 f) θ)) ≫
      (𝟙 c ▷ _ ≫ c ◁ tensorHom₂ (𝟙 f) θ') =
    c ◁ tensorHom₂ (η ≫ η') (𝟙 g) ≫ z ≫ c ◁ tensorHom₂ (𝟙 f) (θ ≫ θ') := by
  rw [← Category.comp_id (𝟙 g), ← Category.comp_id (𝟙 f), HomFunctor.tensorHom₂_comp,
    HomFunctor.tensorHom₂_comp]
  simp

/-- Whiskered cells on either factor about a middle cell, joined, whiskered on the other side. -/
theorem join_whiskerRight {e : tensorObj A' B' ⟶ x} (η : f₀ ⟶ f₁) (η' : f₁ ⟶ f₂) (θ : g₀ ⟶ g₁)
    (θ' : g₁ ⟶ g₂) (f : A ⟶ A') (g : B ⟶ B')
    (z : tensorHom f g₂ ≫ e ⟶ tensorHom f₀ g ≫ e) :
    ((tensorHom₂ (𝟙 f) θ ▷ e ≫ _ ◁ 𝟙 e) ≫
        (tensorHom₂ (𝟙 f) θ' ▷ e ≫ z ≫ tensorHom₂ η (𝟙 g) ▷ e)) ≫
      (tensorHom₂ η' (𝟙 g) ▷ e ≫ _ ◁ 𝟙 e) =
    tensorHom₂ (𝟙 f) (θ ≫ θ') ▷ e ≫ z ≫ tensorHom₂ (η ≫ η') (𝟙 g) ▷ e := by
  rw [← Category.comp_id (𝟙 g), ← Category.comp_id (𝟙 f), HomFunctor.tensorHom₂_comp,
    HomFunctor.tensorHom₂_comp]
  simp

end Joining

/-- Values of the cusps with their rebracketings removed. -/
theorem cusp_values (D : CellData M) :
    (plusRebracket D).inv ≫ D.interpretation.eval₂ (cell (.cusp true)) = D.cuspPlus.hom ∧
      D.interpretation.eval₂ (cell (.cuspInv false)) ≫ (minusRebracket D).hom =
        D.cuspMinus.inv := by
  obtain ⟨e₁, -, -, e₄⟩ := eval₂_cell_cusp D
  constructor
  · exact (congrArg ((plusRebracket D).inv ≫ ·) e₁).trans (Iso.inv_hom_id_assoc _ _)
  · exact (congrArg (· ≫ (minusRebracket D).hom) e₄).trans (cancel_conj _
      ((zigzagFlip (braiding D.minus D.plus ≫ D.ev) D.coev).symm ≪≫
        zigzagSndCongr (evBraidTwice D.ev).symm
          (Iso.refl (D.coev ≫ braiding D.plus D.minus))) D.cuspMinus.inv)

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
/-- The swallowtail on the turned coevaluation, in one of its two forms. -/
theorem RelationsHold.swallowtail_cup (h : RelationsHold D) :
    let c' := D.coev ≫ braiding D.plus D.minus
    c' ◁ tensorHom₂ D.cuspMinus.inv (𝟙 (𝟙 D.plus)) ≫ (zigzagCoevIso D.ev c').inv ≫
      c' ◁ tensorHom₂ (𝟙 (𝟙 D.minus)) D.cuspPlus.hom = 𝟙 _ := by
  intro c'
  obtain ⟨φ, hφ, hv⟩ := exists_coherence isPastingOf_joins.1 D
  have r := (eval₂_append (D := D) _ _).symm.trans (h _ _ (.inr (.inl (.cup true φ hφ))))
  rw [eval₂_append, hv] at r
  obtain ⟨v₁, v₂⟩ := cusp_values D
  rw [← v₁, ← v₂]
  exact ((join_whiskerLeft (c := c') _ (minusRebracket D).hom (plusRebracket D).inv _ _ _
    (zigzagCoevIso D.ev c').inv).symm).trans r

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
/-- The swallowtail on the evaluation, in one of its two forms. -/
theorem RelationsHold.swallowtail_cap (h : RelationsHold D) :
    let c' := D.coev ≫ braiding D.plus D.minus
    tensorHom₂ (𝟙 (𝟙 D.plus)) D.cuspMinus.inv ▷ D.ev ≫ (zigzagEvIso D.ev c').inv ≫
      tensorHom₂ D.cuspPlus.hom (𝟙 (𝟙 D.minus)) ▷ D.ev = 𝟙 _ := by
  intro c'
  obtain ⟨φ, hφ, hv⟩ := exists_coherence isPastingOf_joins.2 D
  have r := (eval₂_append (D := D) _ _).symm.trans (h _ _ (.inr (.inl (.cap true φ hφ))))
  rw [eval₂_append, hv] at r
  obtain ⟨v₁, v₂⟩ := cusp_values D
  rw [← v₁, ← v₂]
  exact ((join_whiskerRight (e := D.ev) (plusRebracket D).inv _ _ (minusRebracket D).hom _ _
    (zigzagEvIso D.ev c').inv).symm).trans r

/-- A composite with an inverse isomorphism between inverse arrows, reversed. -/
theorem reversed_eq_id {C : Type*} [Category C] {x y z : C} {a : x ⟶ y} {a' : y ⟶ x} (i : z ≅ y)
    {b : z ⟶ x} {b' : x ⟶ z} (ha : a ≫ a' = 𝟙 x) (hb : b ≫ b' = 𝟙 z)
    (h : a ≫ i.inv ≫ b = 𝟙 x) : b' ≫ i.hom ≫ a' = 𝟙 x := by
  have hb' : a ≫ i.inv = b' := by
    have := congrArg (· ≫ b') h
    simpa only [Category.assoc, hb, Category.comp_id, Category.id_comp] using this
  rw [← hb', Category.assoc, Iso.inv_hom_id_assoc, ha]

/-- Whiskering on the left turns inverse cells into inverse cells. -/
theorem whiskerLeft_tensor_inverse {x A B A' B' : M} (c : x ⟶ tensorObj A B) {f f' : A ⟶ A'}
    {g g' : B ⟶ B'} {η : f ⟶ f'} {η' : f' ⟶ f} {θ : g ⟶ g'} {θ' : g' ⟶ g} (h : η ≫ η' = 𝟙 f)
    (h' : θ ≫ θ' = 𝟙 g) :
    c ◁ tensorHom₂ η θ ≫ c ◁ tensorHom₂ η' θ' = 𝟙 (c ≫ tensorHom f g) := by
  rw [← Bicategory.whiskerLeft_comp, ← HomFunctor.tensorHom₂_comp, h, h',
    HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id]

/-- Whiskering on the right turns inverse cells into inverse cells. -/
theorem whiskerRight_tensor_inverse {x A B A' B' : M} (e : tensorObj A' B' ⟶ x) {f f' : A ⟶ A'}
    {g g' : B ⟶ B'} {η : f ⟶ f'} {η' : f' ⟶ f} {θ : g ⟶ g'} {θ' : g' ⟶ g} (h : η ≫ η' = 𝟙 f)
    (h' : θ ≫ θ' = 𝟙 g) :
    tensorHom₂ η θ ▷ e ≫ tensorHom₂ η' θ' ▷ e = 𝟙 (tensorHom f g ≫ e) := by
  rw [← comp_whiskerRight, ← HomFunctor.tensorHom₂_comp, h, h', HomFunctor.tensorHom₂_id,
    id_whiskerRight]

/-- The four swallowtails hold. -/
theorem RelationsHold.swallowtails (h : RelationsHold D) :
    (D.elbowCells.swallowtail = 𝟙 _ ∧ D.elbowCells.swallowtailRev = 𝟙 _) ∧
      D.elbowCells.swallowtailEv = 𝟙 D.ev ∧ D.elbowCells.swallowtailEvRev = 𝟙 D.ev := by
  obtain ⟨⟨hp, hp'⟩, hm, hm'⟩ := h.cusp_inverse
  have hl := reversed_eq_id (zigzagCoevIso D.ev (D.coev ≫ braiding D.plus D.minus))
    (whiskerLeft_tensor_inverse _ hm' (Category.comp_id _))
    (whiskerLeft_tensor_inverse _ (Category.comp_id _) hp) h.swallowtail_cup
  have hr := reversed_eq_id (zigzagEvIso D.ev (D.coev ≫ braiding D.plus D.minus))
    (whiskerRight_tensor_inverse _ (Category.comp_id _) hm')
    (whiskerRight_tensor_inverse _ hp (Category.comp_id _)) h.swallowtail_cap
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [ElbowCells.swallowtail, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hl]
    simp
  · simp only [ElbowCells.swallowtailRev, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h.swallowtail_cup]
    simp
  · simp only [ElbowCells.swallowtailEv, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% hr]
    simp
  · simp only [ElbowCells.swallowtailEvRev, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% h.swallowtail_cap]
    simp

end Swallowtails

end Canon.Bridge.OrientedDictionary

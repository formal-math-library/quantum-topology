/-
Maps beside a line that are fixed by their loops.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PassStrand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.LineStrand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Part
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.SheetCancel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.PeelTrace

/-!
# A map beside a line and its loop

A map `T ⊗ X ⟶ T ⊗ M` that is balanced over a sheet and that the vertex of that sheet carries
from one line to the other is determined by its loop with the weights of a bubble: with the
second legs of the vertex bent and crossed, the map moves to the dual line, and the closed
vertices leave a contraction that the loop of the first line cancels.

## Main definitions

* `FieldTheoryResults.Orbifold.besideSecond`: a map beside the first of two lines.

## Main results

* `FieldTheoryResults.Orbifold.slide_above`: a contraction below is carried to one beside the first line.
* `FieldTheoryResults.Orbifold.eq_of_vertex_carries`: the uniqueness.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {T X M : C}

/-- A map beside the first of two lines, the second passing the objects. -/
def besideSecond (ov : Bool) (g : T ⊗ X ⟶ T ⊗ M) : (T ⊗ T) ⊗ X ⟶ (T ⊗ T) ⊗ M :=
  (α_ T T X).hom ≫ T ◁ (crossLeftwards ov T X).inv ≫ (α_ T X T).inv ≫ g ▷ T ≫
    (α_ T M T).hom ≫ T ◁ (crossLeftwards ov T M).hom ≫ (α_ T T M).inv

/-- Maps beside the first of two lines compose. -/
theorem besideSecond_comp (ov : Bool) {N : C} (f : T ⊗ X ⟶ T ⊗ M) (g : T ⊗ M ⟶ T ⊗ N) :
    besideSecond ov f ≫ besideSecond ov g = besideSecond ov (f ≫ g) := by
  simp [besideSecond]

/-- A plain map beside the lines. -/
theorem besideSecond_whiskerLeft (ov : Bool) (p : X ⟶ M) :
    besideSecond ov (T ◁ p) = (T ⊗ T) ◁ p := by
  simp only [besideSecond]
  rw [associator_naturality_middle_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc T (p ▷ T),
    crossLeftwards_natural_snd]
  simp

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {X M : C}

/-- A vertex carries the contraction of its sheet from the second line to the first. -/
theorem slide_above (i : Fin 2) (l : D.A ⊗ X ⟶ X) :
    (α_ D.T D.T X).hom ≫ D.T ◁ contraction (D.actAt i) l ≫ (α_ D.T D.T X).inv ≫
        vertexAt D i ▷ X =
      vertexAt D i ▷ X ≫ besideSecond (decide (i = 0)) (contraction (D.actAt i) l) := by
  have e := crossing_contraction_rev (isCrossing_line D i) l
  rw [Fin.rev_rev] at e
  have c : (decide (i.rev = 0)) = !(decide (i = 0)) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · rfl
  have d : crossLeftwards (!(decide (i = 0))) X D.T =
      (crossLeftwards (decide (i = 0)) D.T X).symm := Iso.ext (crossLeftwards_not _ _ _)
  rw [c, d] at e
  rw [← cancel_epi (α_ D.T D.T X).inv, Iso.inv_hom_id_assoc, e]
  simp [besideSecond]

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- An element acts through an action past an object as through the action. -/
theorem actLeftBy_past {A U : C} [MonObj A] (ov : Bool) (l : A ⊗ U ⟶ U) (f : A ⟶ A) (X : C) :
    actLeftBy ((α_ A X U).inv ≫ (crossLeftwards ov A X).inv ▷ U ≫ (α_ X A U).hom ≫ X ◁ l) f =
      X ◁ actLeftBy l f := by
  have e : (η[A] ≫ f) ▷ X ≫ (crossLeftwards ov A X).inv =
      (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ (η[A] ≫ f) := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, DefectTQFT.crossLeftwards_unit]
    simp
  simp only [actLeftBy]
  calc
    _ = 𝟙 _ ⊗≫ ((η[A] ≫ f) ▷ X ≫ (crossLeftwards ov A X).inv) ▷ U ⊗≫ X ◁ l := by monoidal
    _ = _ := by rw [e]; monoidal

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A contraction past an object is one with the action past it. -/
theorem contraction_past {A T U : C} [FrobeniusObj A] (ov : Bool) (r : T ⊗ A ⟶ T)
    (l : A ⊗ U ⟶ U) (X : C) :
    contraction (actFirstRight ov r X) l = (α_ T X U).hom ≫
      contraction r ((α_ A X U).inv ≫ (crossLeftwards ov A X).inv ▷ U ≫ (α_ X A U).hom ≫
        X ◁ l) ≫ (α_ T X U).inv := by
  rw [← coRight_contraction, ← coRight_contraction, coRight_actFirstRight]
  monoidal

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Actions that agree after a map give contractions that agree after it. -/
theorem contraction_congr {A P Q U : C} [FrobeniusObj A] {r r' : P ⊗ A ⟶ P} (l : A ⊗ U ⟶ U)
    {g : P ⟶ Q} (h : r ≫ g = r' ≫ g) :
    contraction r l ≫ g ▷ U = contraction r' l ≫ g ▷ U := by
  have e : ∀ r : P ⊗ A ⟶ P, contraction r l ≫ g ▷ U =
      ((ρ_ P).inv ≫ P ◁ (η[A] ≫ Δ[A]) ≫ (α_ P A A).inv ≫ (r ≫ g) ▷ A) ▷ U ≫
        (α_ Q A U).hom ≫ Q ◁ l := by
    intro r
    rw [contraction_eq]
    simp only [Category.assoc, comp_whiskerRight]
    rw [whisker_exchange]
    monoidal
  rw [e, e, h]

/-- A map balanced over a sheet that the vertex carries is determined by its loop. -/
theorem eq_of_vertex_carries (i : Fin 2) {lX : D.A ⊗ X ⟶ X} {g g' : D.T ⊗ X ⟶ D.T ⊗ M}
    (hb : IsBalancedPairing (D.actAt i) lX g) (hb' : IsBalancedPairing (D.actAt i) lX g')
    (hv : vertexAt D i ▷ X ≫ besideSecond (decide (i = 0)) g =
      (α_ D.T D.T X).hom ≫ D.T ◁ g ≫ (α_ D.T D.T M).inv ≫ vertexAt D i ▷ M)
    (hv' : vertexAt D i ▷ X ≫ besideSecond (decide (i = 0)) g' =
      (α_ D.T D.T X).hom ≫ D.T ◁ g' ≫ (α_ D.T D.T M).inv ≫ vertexAt D i ▷ M)
    (hq : loopLeft θ ((D.weightAt i.rev ≫ D.weightLeft) ▷ X ≫ g) =
      loopLeft θ ((D.weightAt i.rev ≫ D.weightLeft) ▷ X ≫ g')) : g = g' := by
  generalize hov : decide (i = 0) = ov at hv hv'
  let U : C := (D.Tᘁ : C)
  let l' : D.A ⊗ U ⟶ U := dualActRight θ (D.actAt i)
  let l : D.A ⊗ (X ⊗ U) ⟶ X ⊗ U :=
    (α_ D.A X U).inv ≫ (crossLeftwards ov D.A X).inv ▷ U ≫ (α_ X D.A U).hom ≫ X ◁ l'
  let r' : X ⊗ D.A ⟶ X := (crossLeftwards ov D.A X).hom ≫ lX
  let w : D.T ⟶ D.T := D.weightAt i.rev ≫ D.weightLeft
  let J : ∀ Y : C, Y ⊗ (D.T ⊗ U) ≅ D.T ⊗ (Y ⊗ U) := fun Y =>
    (α_ Y D.T U).symm ≪≫ whiskerRightIso (crossLeftwards ov D.T Y) U ≪≫ α_ D.T Y U
  have key : ∀ g : D.T ⊗ X ⟶ D.T ⊗ M, IsBalancedPairing (D.actAt i) lX g →
      (vertexAt D i ▷ X ≫ besideSecond ov g =
        (α_ D.T D.T X).hom ≫ D.T ◁ g ≫ (α_ D.T D.T M).inv ≫ vertexAt D i ▷ M) →
      contraction r' l' ≫ loopLeft θ (w ▷ X ≫ g) ▷ U =
        (((D.phi ^ (-2 : ℤ) : kˣ) : k) • X ◁ actLeftBy l' (D.psi.hom ≫ D.psi.hom)) ≫
          bentPast ov g := by
    intro g hb hv
    let K : X ⊗ D.T ⟶ M ⊗ D.T :=
      (crossLeftwards ov D.T X).hom ≫ g ≫ (crossLeftwards ov D.T M).inv
    have hM : (crossLeftwards ov (D.T ⊗ D.T) M).inv = (α_ D.T D.T M).hom ≫
        D.T ◁ (crossLeftwards ov D.T M).inv ≫ (α_ D.T M D.T).inv ≫
          (crossLeftwards ov D.T M).inv ▷ D.T ≫ (α_ M D.T D.T).hom := by
      rw [← cancel_epi (crossLeftwards ov (D.T ⊗ D.T) M).hom, Iso.hom_inv_id,
        crossLeftwards_tensor]
      simp
    have h₁ : (α_ X D.T D.T).inv ≫ K ▷ D.T ≫ (α_ M D.T D.T).hom =
        (crossLeftwards ov (D.T ⊗ D.T) X).hom ≫ besideSecond ov g ≫
          (crossLeftwards ov (D.T ⊗ D.T) M).inv := by
      simp [K, hM, crossLeftwards_tensor, besideSecond]
    have h₂ : passStrand ov D.T K = (crossLeftwards ov (D.T ⊗ D.T) X).hom ≫
        ((α_ D.T D.T X).hom ≫ D.T ◁ g ≫ (α_ D.T D.T M).inv) ≫
          (crossLeftwards ov (D.T ⊗ D.T) M).inv := by
      simp [K, hM, crossLeftwards_tensor, passStrand]
    have h₃ : X ◁ vertexAt D i ≫ (α_ X D.T D.T).inv ≫ K ▷ D.T ≫ (α_ M D.T D.T).hom =
        passStrand ov D.T K ≫ M ◁ vertexAt D i := by
      have n : vertexAt D i ▷ M ≫ (crossLeftwards ov (D.T ⊗ D.T) M).inv =
          (crossLeftwards ov (D.T ⊗ D.T) M).inv ≫ M ◁ vertexAt D i := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, crossLeftwards_naturality]
      rw [h₁, h₂, ← Category.assoc, crossLeftwards_naturality]
      simp only [Category.assoc]
      rw [reassoc_of% hv, n]
    have h₄ : X ◁ cornerAt D i ≫ (α_ X D.T U).inv ≫ K ▷ U ≫ (α_ M D.T U).hom =
        X ◁ cornerAt D i ≫ passStrand ov D.T (bentPast ov g) := by
      simp only [cornerAt, hov]
      exact crossClose_transfer ov θ (vertexAt D i) rfl h₃
    have hC : cornerWeight D i ▷ U ≫ cornerAt D i.rev ≫ cornerWeight D i.rev ▷ U ≫
        cornerAt D i = contraction (D.actAt i) l' := by
      have e := cornerAt_comp D i.rev
      rw [Fin.rev_rev] at e
      have w₀ := cornerWeight_rev_comp (D := D) i.rev
      rw [Fin.rev_rev] at w₀
      rw [e, ← comp_whiskerRight_assoc, w₀, id_whiskerRight, Category.id_comp]
    have h₅ : X ◁ contraction (D.actAt i) l' ≫ (α_ X D.T U).inv ≫ K ▷ U ≫ (α_ M D.T U).hom =
        X ◁ contraction (D.actAt i) l' ≫ passStrand ov D.T (bentPast ov g) := by
      rw [← hC]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [h₄]
    have jC : X ◁ contraction (D.actAt i) l' ≫ (J X).hom =
        (J X).hom ≫ contraction (D.actAt i) l := by
      have e := contraction_natural (g := 𝟙 U) (l := l') (l' := l')
        (actSecondRight_cross ov (D.actAt i) X).symm (by simp)
      rw [tensorHom_id, contraction_past, contraction_actSecondRight] at e
      rw [← cancel_mono (α_ D.T X U).inv]
      simp only [J, l, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id] at e ⊢
      rw [← cancel_epi (α_ X D.T U).hom, Iso.hom_inv_id_assoc]
      exact e.symm
    have h₆ : contraction (D.actAt i) l ≫ (α_ D.T X U).inv ≫ g ▷ U ≫ (α_ D.T M U).hom =
        contraction (D.actAt i) l ≫ D.T ◁ bentPast ov g := by
      rw [← cancel_epi (J X).hom, ← cancel_mono (J M).inv]
      simp only [Category.assoc, ← reassoc_of% jC]
      simp only [J, K, passStrand, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, comp_whiskerRight,
        Iso.hom_inv_id_assoc] at h₅ ⊢
      exact h₅
    have hr : actFirstRight ov (D.actAt i) X ≫ g = actSecondRight r' D.T ≫ g := by
      unfold IsBalancedPairing at hb
      simp only [actFirstRight, actSecondRight, r', MonoidalCategory.whiskerLeft_comp,
        Category.assoc, hb, Iso.inv_hom_id_assoc]
    have h₇ : contraction (D.actAt i) l ≫ (α_ D.T X U).inv ≫ g ▷ U =
        D.T ◁ contraction r' l' ≫ (α_ D.T X U).inv ≫ g ▷ U := by
      have e := contraction_congr l' hr
      rw [contraction_past, contraction_actSecondRight] at e
      rw [← cancel_epi (α_ D.T X U).hom]
      simpa [l] using e
    have h₈ := congrArg (fun z => loopLeft θ (w ▷ (X ⊗ U) ≫ z)) h₆
    simp only [reassoc_of% h₇] at h₈
    rw [← Category.assoc (w ▷ (X ⊗ U)), ← Category.assoc (w ▷ (X ⊗ U)),
      ← whisker_exchange, Category.assoc, loopLeft_comp_whiskerLeft,
      loopLeft_sheet, actLeftBy_past, whiskerLeft_comp_loopLeft,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      loopLeft_whiskerRight] at h₈
    exact h₈
  have e := (key g hb hv).symm.trans
    ((congrArg (fun z => contraction r' l' ≫ z ▷ U) hq).trans (key g' hb' hv'))
  simp only [Linear.smul_comp] at e
  have e₁ := (smul_right_injective _ (Units.ne_zero (D.phi ^ (-2 : ℤ)))) e
  have hi : X ◁ actLeftBy l' (D.psi.inv ≫ D.psi.inv) ≫
      X ◁ actLeftBy l' (D.psi.hom ≫ D.psi.hom) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp,
      actLeftBy_comp (dualActRight_mul D.isRibbon (D.actAt_mul i)) _
        (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_right,
      show (D.psi.inv ≫ D.psi.inv) ≫ D.psi.hom ≫ D.psi.hom = 𝟙 D.A by simp,
      actLeftBy_id (dualActRight_one D.isRibbon (D.actAt_one i)),
      MonoidalCategory.whiskerLeft_id]
  have e₂ := congrArg (fun z => X ◁ actLeftBy l' (D.psi.inv ≫ D.psi.inv) ≫ z) e₁
  simp only [reassoc_of% hi, bentPast] at e₂
  have e₃ := congrArg (transposeBack (D.Tᘁ : C) D.T)
    ((cancel_epi (crossLeftwards ov (D.Tᘁ : C) X).hom).1 e₂)
  rw [transposeBack_transpose, transposeBack_transpose] at e₃
  exact (cancel_epi (crossLeftwards ov D.T X).hom).1 e₃

end FieldTheoryResults.Orbifold

end

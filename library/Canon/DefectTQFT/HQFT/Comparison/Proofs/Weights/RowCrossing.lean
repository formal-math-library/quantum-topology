/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowTranspose
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# An object crossed past a surgery row

An object of degree `g` on the left of a surgery row goes to the right of the row moved by `g`, by
the crossings.  The mate, for the pairings with the slits, pushes the dual object through the slits
one by one by inverse pushes, and carries the mate of a morphism of rows to that of the moved one.

## Main definitions

* `DefectTQFT.SurgeryHQFT.rowCrossing`: an object crossed past a row.
* `DefectTQFT.SurgeryHQFT.slotsCrossing`: its mate.

## Main results

* `DefectTQFT.SurgeryHQFT.slotsCrossing_cons`: the mate, slit by slit.
* `DefectTQFT.SurgeryHQFT.slotsCrossing_natural`: morphisms of rows commute with it.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre
open FieldTheoryResults.SurgeryHQFT

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsIdempotentComplete C]
  {γ : Grading G C}

/-- An object of degree `g` on the left of a row, crossed to the right of the row moved by `g`. -/
def rowCrossing (an : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
    {ι : Type} (V : ι → γ.GCentre) (g : G) (U : C) (hU : γ.component g U) (r : List (G × ι)) :
    U ⊗ (rowObj (Crossing.structure' an cr) V r).1 ⟶
      (rowObj (Crossing.structure' an cr) V (r.map (moveLabel g))).1 ⊗ U :=
  ((cr g (rowObj (Crossing.structure' an cr) V r)).e U hU).hom ≫
    (rowMoveIso (Crossing.structure' an cr) V g r).inv.f ▷ U

variable (an : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type}

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- An object crossed past a row, strand by strand. -/
theorem rowCrossing_cons (V : ι → γ.GCentre) (g : G) (U : C) (hU : γ.component g U) (a : G × ι)
    (r : List (G × ι)) :
    rowCrossing an cr V g U hU (a :: r) =
      ((α_ U (cr a.1 (V a.2)).pt.1 _).inv ≫
        (((cr g (cr a.1 (V a.2)).pt).e U hU).hom ≫
          (Crossing.compObjIso an cr g a.1 (V a.2)).hom.f ▷ U) ▷
            (rowObj (Crossing.structure' an cr) V r).1 ≫ (α_ _ _ _).hom) ≫
        (cr (g * a.1) (V a.2)).pt.1 ◁ rowCrossing an cr V g U hU r ≫ (α_ _ _ _).inv := by
  let A := (cr a.1 (V a.2)).pt
  let B := rowObj (Crossing.structure' an cr) V r
  let c := (Crossing.compObjIso an cr g a.1 (V a.2)).hom.f
  let m := (rowMoveIso (Crossing.structure' an cr) V g r).inv.f
  have key : ∀ {X X' Y Y' X'' Y'' : C} (eX : U ⊗ X ≅ X' ⊗ U) (eY : U ⊗ Y ≅ Y' ⊗ U)
      (c : X' ⟶ X'') (m : Y' ⟶ Y''),
      (Crossing.tensorE eX eY).hom ≫ (c ⊗ₘ m) ▷ U =
        ((α_ U X Y).inv ≫ (eX.hom ≫ c ▷ U) ▷ Y ≫ (α_ _ _ _).hom) ≫
          X'' ◁ (eY.hom ≫ m ▷ U) ≫ (α_ _ _ _).inv := by
    intro X X' Y Y' X'' Y'' eX eY c m
    calc _ = 𝟙 _ ⊗≫ eX.hom ▷ Y ⊗≫ (X' ◁ eY.hom ≫ c ▷ (Y' ⊗ U)) ⊗≫
          X'' ◁ m ▷ U ⊗≫ 𝟙 _ := by
          simp only [Crossing.tensorE_hom, MonoidalCategory.tensorHom_def]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  have hμ := Crossing.e_δ an cr g U hU A B
  refine Eq.trans ?_ (key ((cr g A).e U hU) ((cr g B).e U hU) c m)
  refine Eq.trans ?_ (congrArg (· ≫ (c ⊗ₘ m) ▷ U) hμ)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (comp_whiskerRight (Crossing.μIso an cr g A B).inv.f (c ⊗ₘ m) U)

variable {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) (S' j)) (hi lo : ι → J) {w : ∀ g, Fin (n g) → k}
  (hw0 : ∀ g i, w g i ≠ 0)

/-- **The mate of an object crossed past a row**: the dual object `Z` on the left of the moved slits
goes to the right of the slits. -/
def slotsCrossing (g : G) (U Z : C) [ExactPairing U Z] (hU : γ.component g U) (r : List (G × ι)) :
    Z ⊗ slotsObj S S' R (dualRow hi lo (r.map (moveLabel g))) (𝟙_ C) ⟶
      slotsObj S S' R (dualRow hi lo r) (𝟙_ C) ⊗ Z :=
  letI := rowPairing hR an cr D hi lo hw0 r
  letI := rowPairing hR an cr D hi lo hw0 (r.map (moveLabel g))
  rightMate (U ⊗ (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r).1)
    (slotsObj S S' R (dualRow hi lo r) (𝟙_ C) ⊗ Z)
    ((rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (r.map (moveLabel g))).1 ⊗ U)
    (Z ⊗ slotsObj S S' R (dualRow hi lo (r.map (moveLabel g))) (𝟙_ C))
    (rowCrossing an cr (slitColour hR S S' hi lo) g U hU r)

/-- The mate at an empty row. -/
theorem slotsCrossing_nil (g : G) (U Z : C) [ExactPairing U Z] (hU : γ.component g U) :
    slotsCrossing an cr hR D hi lo hw0 g U Z hU [] = (ρ_ Z).hom ≫ (λ_ Z).inv := by
  let V := slitColour hR S S' hi lo
  have he : rowCrossing an cr V g U hU [] = (ρ_ U).hom ≫ (λ_ U).inv := by
    have h := (Crossing.IsOver.inv (f := Iso.refl (𝟙_ γ.GCentre))
      (Crossing.isOver_εIso an cr g)) U hU
    exact h.trans (Crossing.whiskerLeft_id_f_comp U (𝟙_ γ.GCentre) _)
  change rightMate (U ⊗ 𝟙_ C) (𝟙_ C ⊗ Z) (𝟙_ C ⊗ U) (Z ⊗ 𝟙_ C)
    (rowCrossing an cr V g U hU []) = _
  rw [he, rightMate_comp (Y := U) (Y' := Z), rightMate_rightUnitor_hom, rightMate_leftUnitor_inv]

variable (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _)

include hw

omit [IsIdempotentComplete C] in
/-- The mate of an object crossed past one strand is the inverse push of the dual object. -/
theorem rightMate_strandMove (g : G) (U Z : C) [ExactPairing U Z] (hU : γ.component g U)
    (hZ : γ.component g⁻¹ Z) (a : G × ι) :
    letI := strandPairing hR an cr D hi lo hw0 a
    letI : ExactPairing (cr (g * a.1) (slitColour hR S S' hi lo a.2)).pt.1
        (cutObj S S' R (dualSlit hi lo (moveLabel g a))) :=
      strandPairing hR an cr D hi lo hw0 (moveLabel g a)
    rightMate (U ⊗ (cr a.1 (slitColour hR S S' hi lo a.2)).pt.1)
        (cutObj S S' R (dualSlit hi lo a) ⊗ Z)
        ((cr (g * a.1) (slitColour hR S S' hi lo a.2)).pt.1 ⊗ U)
        (Z ⊗ cutObj S S' R (dualSlit hi lo (moveLabel g a)))
        (((cr g (cr a.1 (slitColour hR S S' hi lo a.2)).pt).e U hU).hom ≫
          (Crossing.compObjIso an cr g a.1 (slitColour hR S S' hi lo a.2)).hom.f ▷ U) =
      segInv (hR a.1⁻¹) (hR (g * a.1)⁻¹) (S (hi a.2) ⊗ S' (lo a.2)) Z hZ
        (mul_inv_rev g a.1).symm := by
  let _ := inducedPairing (R := R) D hi lo hw0 a.1⁻¹ a.2
  let _ := inducedPairing (R := R) D hi lo hw0 (g * a.1)⁻¹ a.2
  let _ := strandPairing hR an cr D hi lo hw0 a
  let _ := strandPairing hR an cr D hi lo hw0 (moveLabel g a)
  let _ := colourPairing D hi lo a.2
  set Φ := inducedCrossingIso hR an cr a.1 (S (lo a.2) ⊗ S' (hi a.2))
  set Φg := inducedCrossingIso hR an cr (g * a.1) (S (lo a.2) ⊗ S' (hi a.2))
  have he : (g * a.1)⁻¹ * g = a.1⁻¹ := by group
  have hseg := e_compObjIso_inducedCrossingIso hR an cr g a.1 (S (lo a.2) ⊗ S' (hi a.2)) U hU he
  refine (rightMate_of_square (𝟙 U) Φ.hom Φg.hom (𝟙 U) (rightMate_id _ _)
    (rightMate_inducedCrossingIso hR an cr D hi lo hw0 a)
    (rightMate_inducedCrossingIso hR an cr D hi lo hw0 (moveLabel g a)) (rightMate_id _ _)
    (square_of_natural (𝟙 U) Φ.hom Φg.hom _ _ _ _ (by simp) hseg)).trans ?_
  exact rightMate_segInv (hR (g * a.1)⁻¹) (hR a.1⁻¹) _ (S (hi a.2) ⊗ S' (lo a.2)) (hw _) (hw0 _)
    (hw _) (hw0 _) U Z hU he hZ (mul_inv_rev g a.1).symm

/-- **The mate of an object crossed past a row, slit by slit.** -/
theorem slotsCrossing_cons (g : G) (U Z : C) [ExactPairing U Z] (hU : γ.component g U)
    (hZ : γ.component g⁻¹ Z) (a : G × ι) (r : List (G × ι)) :
    slotsCrossing an cr hR D hi lo hw0 g U Z hU (a :: r) =
      (α_ Z _ _).inv ≫ slotsCrossing an cr hR D hi lo hw0 g U Z hU r ▷
          cutObj S S' R (dualSlit hi lo (moveLabel g a)) ≫ (α_ _ _ _).hom ≫
        slotsObj S S' R (dualRow hi lo r) (𝟙_ C) ◁
          segInv (hR a.1⁻¹) (hR (g * a.1)⁻¹) (S (hi a.2) ⊗ S' (lo a.2)) Z hZ
            (mul_inv_rev g a.1).symm ≫ (α_ _ _ _).inv := by
  let V := slitColour hR S S' hi lo
  let P := Crossing.structure' an cr
  let _ := strandPairing hR an cr D hi lo hw0 a
  let _ : ExactPairing (cr (g * a.1) (slitColour hR S S' hi lo a.2)).pt.1
      (cutObj S S' R (dualSlit hi lo (moveLabel g a))) :=
    strandPairing hR an cr D hi lo hw0 (moveLabel g a)
  let _ := rowPairing hR an cr D hi lo hw0 r
  let _ := rowPairing hR an cr D hi lo hw0 (r.map (moveLabel g))
  have key : ∀ {A A' P P' Y Y' M M' : C} [ExactPairing A A'] [ExactPairing P P']
      [ExactPairing Y Y'] [ExactPairing M M'] (c : U ⊗ A ⟶ P ⊗ U) (e : U ⊗ Y ⟶ M ⊗ U),
      rightMate (U ⊗ (A ⊗ Y)) ((Y' ⊗ A') ⊗ Z) ((P ⊗ M) ⊗ U) (Z ⊗ (M' ⊗ P'))
          (((α_ U A Y).inv ≫ c ▷ Y ≫ (α_ _ _ _).hom) ≫ P ◁ e ≫ (α_ _ _ _).inv) =
        (α_ Z M' P').inv ≫ rightMate (U ⊗ Y) (Y' ⊗ Z) (M ⊗ U) (Z ⊗ M') e ▷ P' ≫
          (α_ _ _ _).hom ≫ Y' ◁ rightMate (U ⊗ A) (A' ⊗ Z) (P ⊗ U) (Z ⊗ P') c ≫
            (α_ _ _ _).inv := by
    intro A A' P P' Y Y' M M' _ _ _ _ c e
    rw [rightMate_comp (Y := P ⊗ (U ⊗ Y)) (Y' := (Y' ⊗ Z) ⊗ P'),
      rightMate_comp (Y := P ⊗ (M ⊗ U)) (Y' := (Z ⊗ M') ⊗ P'), rightMate_associator_inv,
      rightMate_whiskerLeft, rightMate_firstTwo c]
    simp
  refine Eq.trans ?_ (congrArg (fun m => _ ≫ _ ≫ _ ≫ _ ◁ m ≫ _)
    (rightMate_strandMove an cr hR D hi lo hw0 hw g U Z hU hZ a))
  exact (congrArg _ (rowCrossing_cons an cr V g U hU a r)).trans
    (key (A := (cr a.1 (V a.2)).pt.1) (P := (cr (g * a.1) (V a.2)).pt.1)
      (Y := (rowObj P V r).1) (M := (rowObj P V (r.map (moveLabel g))).1) _ _)

omit hw
/-- **Morphisms of rows commute with the mate.** -/
theorem slotsCrossing_natural (g : G) (U Z : C) [ExactPairing U Z] (hU : γ.component g U)
    (i o : List (G × ι))
    (f : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) i ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) o) :
    letI := rowPairing hR an cr D hi lo hw0 i
    letI := rowPairing hR an cr D hi lo hw0 o
    letI := rowPairing hR an cr D hi lo hw0 (i.map (moveLabel g))
    letI := rowPairing hR an cr D hi lo hw0 (o.map (moveLabel g))
    Z ◁ rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (i.map (moveLabel g))).1
          (slotsObj S S' R (dualRow hi lo (i.map (moveLabel g))) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (o.map (moveLabel g))).1
          (slotsObj S S' R (dualRow hi lo (o.map (moveLabel g))) (𝟙_ C))
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g i).hom ≫
            ((Crossing.structure' an cr).action.F g).map f ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g o).inv).f ≫
        slotsCrossing an cr hR D hi lo hw0 g U Z hU i =
      slotsCrossing an cr hR D hi lo hw0 g U Z hU o ≫
        rightMate (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) i).1
          (slotsObj S S' R (dualRow hi lo i) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) o).1
          (slotsObj S S' R (dualRow hi lo o) (𝟙_ C)) f.f ▷ Z := by
  let V := slitColour hR S S' hi lo
  let P := Crossing.structure' an cr
  let _ := rowPairing hR an cr D hi lo hw0 i
  let _ := rowPairing hR an cr D hi lo hw0 o
  let _ := rowPairing hR an cr D hi lo hw0 (i.map (moveLabel g))
  let _ := rowPairing hR an cr D hi lo hw0 (o.map (moveLabel g))
  let mi := rowMoveIso P V g i
  let mo := rowMoveIso P V g o
  let F := (mi.hom ≫ (P.action.F g).map f ≫ mo.inv).f
  have hf : ((cr g (rowObj P V i)).e U hU).hom ≫ ((P.action.F g).map f).f ▷ U =
      U ◁ f.f ≫ ((cr g (rowObj P V o)).e U hU).hom :=
    Crossing.isOver_map an cr g f U hU
  have hnat : rowCrossing an cr V g U hU i ≫ F ▷ U =
      U ◁ f.f ≫ rowCrossing an cr V g U hU o := by
    have hF : mi.inv.f ≫ F = ((P.action.F g).map f).f ≫ mo.inv.f :=
      congrArg (·.f) (mi.inv_hom_id_assoc ((P.action.F g).map f ≫ mo.inv))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ U) hF).trans (comp_whiskerRight _ _ _)))).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hf)).trans (Category.assoc _ _ _)
  have hm := congrArg
    (rightMate (U ⊗ (rowObj P V i).1) (slotsObj S S' R (dualRow hi lo i) (𝟙_ C) ⊗ Z)
      ((rowObj P V (o.map (moveLabel g))).1 ⊗ U)
      (Z ⊗ slotsObj S S' R (dualRow hi lo (o.map (moveLabel g))) (𝟙_ C))) hnat
  rw [rightMate_comp (Y := (rowObj P V (i.map (moveLabel g))).1 ⊗ U)
      (Y' := Z ⊗ slotsObj S S' R (dualRow hi lo (i.map (moveLabel g))) (𝟙_ C)),
    rightMate_comp (Y := U ⊗ (rowObj P V o).1)
      (Y' := slotsObj S S' R (dualRow hi lo o) (𝟙_ C) ⊗ Z),
    rightMate_whiskerLeft, rightMate_whiskerRight] at hm
  exact hm

end DefectTQFT.SurgeryHQFT

end

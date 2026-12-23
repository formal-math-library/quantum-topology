import Canon.Lemmas.CobordismLow.Arcs
import Canon.Lemmas.CobordismLow.Companions.TensorTransfer
import Canon.Lemmas.CobordismLow.Companions.Relabel

/-!
# Cells between relabelled sheets

Two bordisms onto which sheets of one object are relabelled over the same bijection are
isomorphic by one cell, whatever the relabellings: the transfer of the isomorphism of the sheets.
These cells are closed under composition and whiskering, so that any two parallel ones are equal.

## Main definitions

* `CobordismLow.FramedTwoCell.transferIso`: transfer of isomorphisms.
* `CobordismLow.FramedTwoCell.sheetCell`: the isomorphism of two relabelled sheets.
* `CobordismLow.FramedBordism.Relabelling.after`, `compSheet`: relabelled sheets in a row.

## Main results

* `CobordismLow.FramedTwoCell.sheetCell_trans`, `sheetCell_symm`, `whiskerLeft_sheetCell`,
  `sheetCell_whiskerRight`.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

open FramedPoints
open FramedBordism (Relabelling cylinder)

variable {X X' Y Y' Z : FramedPoints}

namespace FramedBordism.Relabelling

variable {φ : X.Bijection Y} {ψ : Y.Bijection Z} {A : FramedBordism X Y} {B : FramedBordism Y Z}
  {L L' : ℝ} {hL : 0 ≤ L} {hL' : 0 ≤ L'}

/-- A relabelled sheet read from the sheet of the preimages under a bijection. -/
def after (φ : X.Bijection Y) (b : Relabelling (.refl Y) ψ (cylinder Y L hL) B) :
    Relabelling φ (φ.trans ψ) (cylinder X L hL) B :=
  ((ofPoints φ L hL).trans b).cast (Bijection.trans_refl φ) rfl

/-- Two relabelled sheets in a row. -/
def compSheet (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (b : Relabelling (.refl Y) ψ (cylinder Y L' hL') B) :
    Relabelling (.refl X) (φ.trans ψ) (cylinder X (L + L') (add_nonneg hL hL')) (A.comp B) :=
  ((ofEq (congrArg FramedBordism.toSurface (cylinder_comp_cylinder X hL hL')).symm rfl).trans
    (a.glue (after φ b))).cast (Bijection.refl_trans _) (Bijection.refl_trans _)

end FramedBordism.Relabelling

/-- Sheets of one object have one surface, whatever their lengths. -/
theorem FramedBordism.toSurface_cylinder_eq (X : FramedPoints) {L L' : ℝ} (hL : 0 ≤ L)
    (hL' : 0 ≤ L') : (cylinder X L hL).toSurface = (cylinder X L' hL').toSurface :=
  rfl

namespace FramedTwoCell

section TransferIso

variable {e : X.Bijection X'} {e' : Y.Bijection Y'} {M N P : X ⟶ Y} {M' N' P' : X' ⟶ Y'}

/-- Transfer of an isomorphism along relabellings of its source and of its target. -/
def transferIso (r : Relabelling e e' M M') (r' : Relabelling e e' N N') (p : M ≅ N) : M' ≅ N' where
  hom := transfer r r' p.hom
  inv := transfer r' r p.inv
  hom_inv_id := by rw [← transfer_comp, p.hom_inv_id, transfer_id]
  inv_hom_id := by rw [← transfer_comp, p.inv_hom_id, transfer_id]

/-- The morphism of a transferred isomorphism. -/
@[simp]
theorem transferIso_hom (r : Relabelling e e' M M') (r' : Relabelling e e' N N') (p : M ≅ N) :
    (transferIso r r' p).hom = transfer r r' p.hom :=
  rfl

end TransferIso

variable {φ φ' : X.Bijection Y} {A B C : X ⟶ Y} {L L' K K' : ℝ} {hL : 0 ≤ L} {hL' : 0 ≤ L'}
  {hK : 0 ≤ K} {hK' : 0 ≤ K'}

/-- The isomorphism of two bordisms onto which sheets of the source are relabelled over one
bijection. -/
def sheetCell (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (b : Relabelling (.refl X) φ (cylinder X L' hL') B) : A ≅ B :=
  transferIso (M := cylinder X L hL) (N := cylinder X L' hL') a b
    (shapeIso _ _ (FramedBordism.toSurface_cylinder_eq X hL hL'))

/-- The isomorphism of two relabelled sheets does not depend on the relabellings. -/
theorem sheetCell_congr (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (b : Relabelling (.refl X) φ (cylinder X L' hL') B)
    (a' : Relabelling (.refl X) φ' (cylinder X K hK) A)
    (b' : Relabelling (.refl X) φ' (cylinder X K' hK') B) : sheetCell a b = sheetCell a' b' := by
  obtain rfl : L = K := a.length_eq.trans a'.length_eq.symm
  obtain rfl : L' = K' := b.length_eq.trans b'.length_eq.symm
  exact Iso.ext (transfer_congr (a.eqOn_of_cylinder a') (b.eqOn_of_cylinder b') _)

/-- The isomorphism of a relabelled sheet with itself is the identity. -/
theorem sheetCell_self (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (a' : Relabelling (.refl X) φ (cylinder X L' hL') A) : sheetCell a a' = Iso.refl A := by
  rw [sheetCell_congr a a' a a]
  exact Iso.ext (transfer_id a)

/-- The isomorphisms of relabelled sheets compose, whatever the relabellings. -/
theorem sheetCell_trans {φ'' : X.Bijection Y} {H H' : ℝ} {hH : 0 ≤ H} {hH' : 0 ≤ H'}
    (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (b : Relabelling (.refl X) φ (cylinder X L' hL') B)
    (b' : Relabelling (.refl X) φ' (cylinder X K hK) B)
    (c : Relabelling (.refl X) φ' (cylinder X K' hK') C)
    (a' : Relabelling (.refl X) φ'' (cylinder X H hH) A)
    (c' : Relabelling (.refl X) φ'' (cylinder X H' hH') C) :
    sheetCell a b ≪≫ sheetCell b' c = sheetCell a' c' := by
  obtain rfl : L' = K := b.length_eq.trans b'.length_eq.symm
  obtain rfl : φ' = φ := b'.eq_of_cylinder_of_cylinder b
  obtain rfl : L = H := a.length_eq.trans a'.length_eq.symm
  obtain rfl : K' = H' := c.length_eq.trans c'.length_eq.symm
  rw [sheetCell_congr b' c b c, sheetCell_congr a' c' a c]
  exact Iso.ext ((transfer_comp _ _ _ _ _).symm.trans
    (congrArg _ (congrArg Iso.hom (shapeIso_trans _ _))))

/-- The isomorphisms of relabelled sheets are inverse in the two orders. -/
theorem sheetCell_symm (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (b : Relabelling (.refl X) φ (cylinder X L' hL') B) :
    (sheetCell a b).symm = sheetCell b a := by
  have h := sheetCell_trans b a a b b b
  rw [sheetCell_self b b] at h
  refine Iso.ext ?_
  rw [← cancel_mono (sheetCell a b).hom, Iso.symm_hom, Iso.inv_hom_id]
  exact (congrArg Iso.hom h).symm

/-- An identification of bordisms is the isomorphism of relabelled sheets. -/
theorem eqToHom_eq_sheetCell (h : A = B) (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (b : Relabelling (.refl X) φ (cylinder X L' hL') B) : eqToHom h = (sheetCell a b).hom := by
  subst h
  rw [sheetCell_self]
  rfl

section Whisker

variable {ψ : Y.Bijection Z} {A : X ⟶ Y} {B B' : Y ⟶ Z}

/-- The isomorphism of relabelled sheets as the transfer of that of the sheets of preimages. -/
theorem sheetCell_eq_after (φ : X.Bijection Y) (b : Relabelling (.refl Y) ψ (cylinder Y L hL) B)
    (b' : Relabelling (.refl Y) ψ (cylinder Y L' hL') B') :
    transfer (Relabelling.after φ b) (Relabelling.after φ b')
      (shapeIso (cylinder X L hL) (cylinder X L' hL')
        (FramedBordism.toSurface_cylinder_eq X hL hL')).hom = (sheetCell b b').hom :=
  ((transfer_congr (s := (Relabelling.ofPoints φ L hL).trans b)
      (s' := (Relabelling.ofPoints φ L' hL').trans b') (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
    (transfer_trans _ _ _ _ _)).trans
      (congrArg _ (transfer_shapeIso _ _ _ (FramedBordism.toSurface_cylinder_eq Y hL hL')
        fun _ _ ↦ rfl))

/-- Whiskering an isomorphism of relabelled sheets on the left gives one. -/
theorem whiskerLeft_sheetCell (a : Relabelling (.refl X) φ (cylinder X K hK) A)
    (b : Relabelling (.refl Y) ψ (cylinder Y L hL) B)
    (b' : Relabelling (.refl Y) ψ (cylinder Y L' hL') B') :
    whiskerLeftIso A (sheetCell b b') = sheetCell (a.compSheet b) (a.compSheet b') := by
  refine Iso.ext ?_
  rw [whiskerLeftIso_hom, ← sheetCell_eq_after φ b b', ← transfer_whiskerLeft a]
  have e := congrArg Iso.hom (whiskerLeft_shapeIso (M := cylinder X L hL) (N := cylinder X L' hL')
    (cylinder X K hK) (FramedBordism.toSurface_cylinder_eq X hL hL'))
  rw [whiskerLeftIso_hom] at e
  rw [e]
  have s₁ := congrArg FramedBordism.toSurface (FramedBordism.cylinder_comp_cylinder X hK hL)
  have s₂ := congrArg FramedBordism.toSurface (FramedBordism.cylinder_comp_cylinder X hK hL')
  exact (((transfer_congr (s := (Relabelling.ofEq s₁.symm rfl).trans
      (a.glue (Relabelling.after φ b))) (s' := (Relabelling.ofEq s₂.symm rfl).trans
      (a.glue (Relabelling.after φ b'))) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
    (transfer_trans _ _ _ _ _)).trans
      (congrArg _ (transfer_shapeIso _ _ _ _ fun _ _ ↦ rfl))).symm

/-- Whiskering an isomorphism of relabelled sheets on the right gives one. -/
theorem sheetCell_whiskerRight {A' : X ⟶ Y} (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (a' : Relabelling (.refl X) φ (cylinder X L' hL') A')
    (b : Relabelling (.refl Y) ψ (cylinder Y K hK) B) :
    whiskerRightIso (sheetCell a a') B = sheetCell (a.compSheet b) (a'.compSheet b) := by
  refine Iso.ext ?_
  rw [whiskerRightIso_hom, show (sheetCell a a').hom =
    transfer a a' (shapeIso _ _ (FramedBordism.toSurface_cylinder_eq X hL hL')).hom from rfl,
    ← transfer_whiskerRight a a' (Relabelling.after φ b)]
  have e := congrArg Iso.hom (shapeIso_whiskerRight (M := cylinder X L hL)
    (N := cylinder X L' hL') (C := cylinder X K hK) rfl
    (FramedBordism.toSurface_cylinder_eq X hL hL'))
  rw [whiskerRightIso_hom] at e
  rw [e]
  have s₁ := congrArg FramedBordism.toSurface (FramedBordism.cylinder_comp_cylinder X hL hK)
  have s₂ := congrArg FramedBordism.toSurface (FramedBordism.cylinder_comp_cylinder X hL' hK)
  exact (((transfer_congr (s := (Relabelling.ofEq s₁.symm rfl).trans
      (a.glue (Relabelling.after φ b))) (s' := (Relabelling.ofEq s₂.symm rfl).trans
      (a'.glue (Relabelling.after φ b))) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
    (transfer_trans _ _ _ _ _)).trans
      (congrArg _ (transfer_shapeIso _ _ _ _ fun _ _ ↦ rfl))).symm

end Whisker

end FramedTwoCell

end CobordismLow

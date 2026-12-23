/-
The colours of the coupons of the pairing, read in the word.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Homfly.GraphBasis.Proofs.Count.RingPairing
import Canon.Homfly.GraphBasis.Proofs.Pairing.Rows
import Canon.Homfly.GraphBasis.Proofs.Pairing.Word
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.FusionWeight

/-!
# The coupons of the pairing as coupons of the word

The coupons of the standard filling and of its closing take colours between the products of their
ends, the word of the pairing takes morphisms between bracketed rows.  A morphism of rows gives the
colour of either coupon, and a diagram with this colour and these ends reads it as the coupon of
the word.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.lowerLabel`, `upperLabel`: the coupons of the word.
* `SkeinStructure.GraphBasis.Pairing.lowerCouponColour`, `upperCouponColour`: their colours.

## Main results

* `SkeinStructure.GraphBasis.Pairing.map_upward_legList`: the ends on a coupon.
* `SkeinStructure.GraphBasis.Pairing.colourLabelling_lab_eq_lowerLabel`,
  `colourLabelling_lab_eq_upperLabel`
* `SkeinStructure.GraphBasis.Pairing.nonempty_obj_nest_iso`: the object of a row with known
  colours.
-/

noncomputable section

open CategoryTheory MonoidalCategory RibbonGraphB
open Canon (CouponColour CouponLabel TangleEnd)
open RibbonSkein.OtherBridge (lineObj lineObjIso labelArrow labelColour)
open RibbonDiagramB.OtherBridge (nest forgetBox)
open DGGPR.Spanning (endColour rowObj)

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u}

/-- The ends of the lower feet in the word are those on the lower coupon. -/
theorem lowerEnds_loopPairs : ∀ (G : ℕ) (l m : Fin G → C),
    lowerEnds (loopPairs G l m) = footEnds false l
  | 0, _, _ => rfl
  | G + 1, l, m => by
    simpa [lowerEnds, lowerFeet, loopPairs, footEnds, List.ofFn_succ, Fin.tail_def] using
      lowerEnds_loopPairs G (Fin.tail l) (Fin.tail m)

/-- The ends of the upper feet in the word are those on the upper coupon. -/
theorem upperEnds_loopPairs : ∀ (G : ℕ) (l m : Fin G → C),
    upperEnds (loopPairs G l m) = footEnds true m
  | 0, _, _ => rfl
  | G + 1, l, m => by
    simpa [upperEnds, upperFeet, loopPairs, footEnds, List.ofFn_succ, Fin.tail_def] using
      upperEnds_loopPairs G (Fin.tail l) (Fin.tail m)

/-- The lower row of the pairs of colours forgets the hooks. -/
theorem lowerRow_loopPairs : ∀ (G : ℕ) (l m m' : Fin G → C),
    lowerRow (loopPairs G l m) = lowerRow (loopPairs G l m')
  | 0, _, _, _ => rfl
  | G + 1, l, m, m' => by
    show FreeMonoidalCategory.tensor _ _ = FreeMonoidalCategory.tensor _ _
    rw [lowerRow_loopPairs G (Fin.tail l) (Fin.tail m) (Fin.tail m')]

/-- The upper row of the pairs of colours forgets the loops. -/
theorem upperRow_loopPairs : ∀ (G : ℕ) (l l' m : Fin G → C),
    upperRow (loopPairs G l m) = upperRow (loopPairs G l' m)
  | 0, _, _, _ => rfl
  | G + 1, l, l', m => by
    show FreeMonoidalCategory.tensor _ _ = FreeMonoidalCategory.tensor _ _
    rw [upperRow_loopPairs G (Fin.tail l) (Fin.tail l') (Fin.tail m)]

/-- The pairs of colours, hole by hole. -/
theorem loopPairs_eq_map : ∀ (G : ℕ) (l m : Fin G → C),
    loopPairs G l m = (List.finRange G).map fun j => (l j, m j)
  | 0, _, _ => rfl
  | G + 1, l, m => by
    rw [loopPairs, loopPairs_eq_map G, List.finRange_succ, List.map_cons, List.map_map]
    rfl

/-- The lines of ends of the bases on a coupon whose ribbons of the row are directed by it and
whose loops run from right to left. -/
theorem map_upward_legList (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) {G : ℕ}
    {row : List (C × Bool)} (f : Fin row.length → Fin Γ.ribbons) (g : Fin G → Fin Γ.ribbons)
    (e : Bool) (l : Fin G → C) (hf : ∀ i, col (f i) = (row.get i).1 ∧ Γ.dir (f i) = (row.get i).2)
    (hg : ∀ j, col (g j) = l j ∧ Γ.dir (g j) = false) :
    (legList f g e).map (fun b => (col b.1, Γ.upward b e)) = row ++ footEnds e l := by
  simp only [legList, footEnds, List.map_append, List.map_flatten, List.map_ofFn]
  congr 1
  · conv_rhs => rw [← List.ofFn_get row]
    refine congrArg List.ofFn (funext fun i => ?_)
    refine Prod.ext (hf i).1 ?_
    simp only [Function.comp_apply, upward, (hf i).2]
    cases e <;> cases (row.get i).2 <;> rfl
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
    simp only [Function.comp_apply, List.map_cons, List.map_nil, upward, (hg j).1, (hg j).2]
    cases e <;> rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The product of a line of ends is the object of the row. -/
theorem lineObj_eq_rowObj (s : List (TangleEnd C)) : lineObj s = rowObj s :=
  congrArg tensorList (List.map_congr_left fun a _ => by
    obtain ⟨x, b⟩ := a
    cases b <;> rfl)

/-- A label is its lines of ends and its arrow. -/
theorem eq_of_labelArrow_eq {l l' : CouponLabel C (CouponColour C)} (hb : l.bottom = l'.bottom)
    (ht : l.top = l'.top) (h : labelArrow l = labelArrow l') : l = l' := by
  obtain ⟨b, t, x⟩ := l
  obtain ⟨b', t', x'⟩ := l'
  subst hb ht
  have e : labelColour ⟨b, t, x⟩ = labelColour ⟨b, t, x'⟩ := (Arrow.mk_inj _ _).1 h
  simp only [labelColour, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at e
  exact congrArg (CouponLabel.mk b t) e

variable [BraidedCategory C] [Canon.RibbonCategory C] {G : ℕ} (row : List (TangleEnd C))

/-- The lower coupon of the word of a morphism `f`. -/
def lowerLabel (l m : Fin G → C) (f : 𝟙_ C ⟶ RibbonDiagramB.obj (nest row) ⊗ lowerLoops G l) :
    CouponLabel C (CouponColour C) :=
  ⟨_, _, lowerBox (nest row) (loopPairs G l m)
    (f ≫ RibbonDiagramB.obj (nest row) ◁ eqToHom (obj_lowerRow_loopPairs G l m).symm)⟩

/-- The upper coupon of the word of a morphism `g`. -/
def upperLabel (l m : Fin G → C) (g : RibbonDiagramB.obj (nest row) ⊗ upperLoops G m ⟶ 𝟙_ C) :
    CouponLabel C (CouponColour C) :=
  ⟨_, _, upperBox (nest row) (loopPairs G l m)
    (RibbonDiagramB.obj (nest row) ◁ eqToHom (obj_upperRow_loopPairs G l m) ≫ g)⟩

/-- The top of the lower label is the row and the lower feet. -/
theorem top_lowerLabel (l m : Fin G → C)
    (f : 𝟙_ C ⟶ RibbonDiagramB.obj (nest row) ⊗ lowerLoops G l) :
    (lowerLabel row l m f).top = row ++ footEnds false l :=
  congrArg₂ (· ++ ·) (RibbonDiagramB.OtherBridge.ends_nest row) (lowerEnds_loopPairs G l m)

/-- The bottom of the upper label is the row and the upper feet. -/
theorem bottom_upperLabel (l m : Fin G → C)
    (g : RibbonDiagramB.obj (nest row) ⊗ upperLoops G m ⟶ 𝟙_ C) :
    (upperLabel row l m g).bottom = row ++ footEnds true m :=
  congrArg₂ (· ++ ·) (RibbonDiagramB.OtherBridge.ends_nest row) (upperEnds_loopPairs G l m)

/-- Equal rows with the same morphism give the same coupon. -/
theorem mk_forgetBox_congr {X X' Y Y' : FreeMonoidalCategory (C × Bool)} (hX : X = X')
    (hY : Y = Y') {s s' t t' : List (TangleEnd C)} (hs : RibbonDiagramB.ends X = s)
    (hs' : RibbonDiagramB.ends X' = s') (ht : RibbonDiagramB.ends Y = t)
    (ht' : RibbonDiagramB.ends Y' = t') {f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y}
    {f' : RibbonDiagramB.obj X' ⟶ RibbonDiagramB.obj Y'} (hf : HEq f f') :
    CouponLabel.mk s t (forgetBox ⟨X, Y, hs, ht, f⟩) =
      CouponLabel.mk s' t' (forgetBox ⟨X', Y', hs', ht', f'⟩) := by
  subst hX hY hs hs' ht ht'
  rw [eq_of_heq hf]

/-- The lower coupon does not depend on the upper loops. -/
theorem lowerLabel_congr (l m m' : Fin G → C)
    (f : 𝟙_ C ⟶ RibbonDiagramB.obj (nest row) ⊗ lowerLoops G l) :
    lowerLabel row l m f = lowerLabel row l m' f := by
  refine mk_forgetBox_congr rfl (congrArg _ (lowerRow_loopPairs G l m m')) _ _ _ _ ?_
  simp only [whiskerLeft_eqToHom]
  exact (comp_eqToHom_heq f _).trans (comp_eqToHom_heq f _).symm

/-- The upper coupon does not depend on the lower loops. -/
theorem upperLabel_congr (l l' m : Fin G → C)
    (g : RibbonDiagramB.obj (nest row) ⊗ upperLoops G m ⟶ 𝟙_ C) :
    upperLabel row l m g = upperLabel row l' m g := by
  refine mk_forgetBox_congr (congrArg _ (upperRow_loopPairs G l l' m)) rfl _ _ _ _ ?_
  simp only [whiskerLeft_eqToHom]
  exact (eqToHom_comp_heq g _).trans (eqToHom_comp_heq g _).symm

/-- The colour of the coupon of the filling that gives the morphism `f`. -/
def lowerCouponColour (l : Fin G → C)
    (f : 𝟙_ C ⟶ RibbonDiagramB.obj (nest row) ⊗ lowerLoops G l) :
    𝟙_ C ⟶ rowObj (row ++ footEnds false l) :=
  labelColour (lowerLabel row l l f) ≫
    eqToHom ((congrArg lineObj (top_lowerLabel row l l f)).trans (lineObj_eq_rowObj _))

/-- The colour of the coupon of the closing that gives the morphism `g`. -/
def upperCouponColour (m : Fin G → C)
    (g : RibbonDiagramB.obj (nest row) ⊗ upperLoops G m ⟶ 𝟙_ C) :
    rowObj (row ++ footEnds true m) ⟶ 𝟙_ C :=
  eqToHom ((congrArg lineObj (bottom_upperLabel row m m g)).trans (lineObj_eq_rowObj _)).symm ≫
    labelColour (upperLabel row m m g)

/-- The colour of the lower coupon is the arrow of its label. -/
theorem arrow_lowerCouponColour (l m : Fin G → C)
    (f : 𝟙_ C ⟶ RibbonDiagramB.obj (nest row) ⊗ lowerLoops G l) :
    Arrow.mk (lowerCouponColour row l f) = labelArrow (lowerLabel row l m f) := by
  rw [lowerLabel_congr row l m l f]
  exact Arrow.ext rfl ((congrArg lineObj (top_lowerLabel row l l f)).trans
    (lineObj_eq_rowObj _)).symm (by
      simp [lowerCouponColour, labelArrow]
      exact (Category.id_comp _).symm)

/-- The colour of the upper coupon is the arrow of its label. -/
theorem arrow_upperCouponColour (l m : Fin G → C)
    (g : RibbonDiagramB.obj (nest row) ⊗ upperLoops G m ⟶ 𝟙_ C) :
    Arrow.mk (upperCouponColour row m g) = labelArrow (upperLabel row l m g) := by
  rw [upperLabel_congr row l m m g]
  exact Arrow.ext ((congrArg lineObj (bottom_upperLabel row m m g)).trans
    (lineObj_eq_rowObj _)).symm rfl
      (congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm)

variable {A B : Boundary C} {D : Diagram A B} {c : Fin D.graph.coupons}

/-- **A coupon with the ends and the colour of the filling is the lower coupon of the word.** -/
theorem colourLabelling_lab_eq_lowerLabel {l : Fin G → C} (m : Fin G → C)
    {f : 𝟙_ C ⟶ RibbonDiagramB.obj (nest row) ⊗ lowerLoops G l} (hb : D.ends c false = [])
    (ht : D.ends c true = row ++ footEnds false l)
    (hc : Arrow.mk (D.colouring.coupon c) = Arrow.mk (lowerCouponColour row l f)) :
    D.colourLabelling.lab c = lowerLabel row l m f :=
  eq_of_labelArrow_eq hb (ht.trans (top_lowerLabel row l m f).symm)
    ((Diagram.labelArrow_colourLabelling D c).trans (hc.trans (arrow_lowerCouponColour row l m f)))

/-- **A coupon with the ends and the colour of the closing is the upper coupon of the word.** -/
theorem colourLabelling_lab_eq_upperLabel (l : Fin G → C) {m : Fin G → C}
    {g : RibbonDiagramB.obj (nest row) ⊗ upperLoops G m ⟶ 𝟙_ C}
    (hb : D.ends c false = row ++ footEnds true m) (ht : D.ends c true = [])
    (hc : Arrow.mk (D.colouring.coupon c) = Arrow.mk (upperCouponColour row m g)) :
    D.colourLabelling.lab c = upperLabel row l m g :=
  eq_of_labelArrow_eq (hb.trans (bottom_upperLabel row l m g).symm) ht
    ((Diagram.labelArrow_colourLabelling D c).trans (hc.trans (arrow_upperCouponColour row l m g)))

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The object of a row of ends coloured from `V` is the product of their labels. -/
theorem nonempty_obj_nest_iso {ι : Type*} {V : ι → C} {dual : ι → ι}
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) : ∀ r : List (ι × Bool),
    Nonempty (RibbonDiagramB.obj (nest (r.map fun p => (V p.1, p.2))) ≅
      tensorList ((r.map fun p => if p.2 then p.1 else dual p.1).map V))
  | [] => ⟨Iso.refl _⟩
  | (i, b) :: r => by
    obtain ⟨e⟩ := nonempty_obj_nest_iso hdual r
    obtain ⟨d⟩ := hdual i
    have hd : Nonempty (RibbonDiagramB.signedObj (V i, b) ≅ V (if b then i else dual i)) := by
      cases b
      exacts [⟨d⟩, ⟨Iso.refl _⟩]
    exact ⟨(hd.some ⊗ᵢ e) ≪≫ (tensorListCons _ _).symm⟩

end SkeinStructure.GraphBasis.Pairing

end

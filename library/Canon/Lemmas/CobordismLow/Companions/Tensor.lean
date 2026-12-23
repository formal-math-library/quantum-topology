import Canon.Lemmas.Bicategory.Companions.Tensor
import Canon.Lemmas.CobordismLow.Companions.System
import Canon.Lemmas.CobordismLow.Companions.TensorTransfer
import Canon.Lemmas.CobordismLow.Transfer.DisjUnionAlgebra

/-!
# Companions and disjoint union of framed bordisms

The arcs over a disjoint union of bijections are isomorphic to the disjoint union of the arcs,
and a disjoint union of cells of relabellings is the cell of the union of the relabellings.

## Main definitions

* `CobordismLow.FramedBordism.Relabelling.sumSheet`: relabelled sheets side by side.
* `CobordismLow.FramedTwoCell.sumArcsCell`: the arcs over a union of bijections.
* `CobordismLow.FramedBordism.SquareCore.disjUnion`: cores side by side.
* `CobordismLow.FramedPoints.tensorCompanions`: the companion system with disjoint union.
-/

open CategoryTheory Bicategory Set
open scoped CategoryTheory.Prod

noncomputable section

namespace CobordismLow

open FramedPoints FramedSurface
open FramedBordism (Relabelling cylinder)

variable {X X' X'' Y Y' Y'' Z Z' W W' : FramedPoints}

namespace FramedBordism

/-- A union of two sheets has the surface of the sheet of the union. -/
theorem toSurface_cylinder_disjUnion (X X' : FramedPoints) {L L' K : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hK : 0 ≤ K) : ((cylinder X L hL).disjUnion (cylinder X' L' hL')).toSurface =
      (cylinder (X.disjUnion X') K hK).toSurface :=
  (FramedPoints.sheet_disjUnion X X').symm

namespace Relabelling

variable {φ : X.Bijection Y} {φ' : X'.Bijection Y'} {A : FramedBordism X Y}
  {A' : FramedBordism X' Y'} {L L' : ℝ} {hL : 0 ≤ L} {hL' : 0 ≤ L'}

/-- Two relabelled sheets side by side. -/
def sumSheet (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (a' : Relabelling (.refl X') φ' (cylinder X' L' hL') A') :
    Relabelling (.refl (X.disjUnion X')) (φ.disjUnion φ')
      (cylinder (X.disjUnion X') (max L L') (hL.trans (le_max_left _ _))) (A.disjUnion A') :=
  ((ofEq (toSurface_cylinder_disjUnion X X' hL hL' _).symm rfl).trans (a.disjUnion a')).cast
    ((Bijection.refl_trans _).trans (Bijection.disjUnion_refl X X')) (Bijection.refl_trans _)

end Relabelling

namespace SquareCore

variable {M : FramedBordism X Y} {N : FramedBordism X' Y'} {A : FramedBordism Z W}
  {A' : FramedBordism Z' W'}

/-- Cores side by side. -/
def disjUnion (p : SquareCore M N) (q : SquareCore A A') :
    SquareCore (M.disjUnion A) (N.disjUnion A') :=
  fun x ↦ if firstCoord x.1.2.2 < 1 / 2 then surfaceTag 0 (p.extend (surfaceUntag x))
    else surfaceTag 1 (q.extend (surfaceUntag x))

/-- The cores of two relabellings side by side form the core of their union. -/
theorem disjUnion_ofMap {φ : X.Bijection X'} {ψ : Y.Bijection Y'} {φ' : Z.Bijection Z'}
    {ψ' : W.Bijection W'} (r : Relabelling φ ψ M N) (s : Relabelling φ' ψ' A A') :
    (ofMap r.toFun : SquareCore M N).disjUnion (ofMap s.toFun : SquareCore A A') =
      ofMap (r.disjUnion s).toFun := by
  funext ⟨x, hx⟩
  simp only [SquareCore.disjUnion, ofMap]
  rcases (mem_disjUnion _ _).1 hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [if_pos (by simp [surfaceTag, firstCoord_pointTag]), surfaceUntag_surfaceTag,
      extend_of_mem _ hp, Relabelling.toFun_disjUnion_left]
    rfl
  · rw [if_neg (by norm_num [surfaceTag, firstCoord_pointTag]), surfaceUntag_surfaceTag,
      extend_of_mem _ hp, Relabelling.toFun_disjUnion_right]
    rfl

end SquareCore

end FramedBordism

/-- In a product of bicategories slides are pairs of slides. -/
theorem slideVia_prod {P Q : Type*} [Bicategory P] [Bicategory Q] {a b : P} {a' b' : Q}
    {c : a ⟶ a} {d : b ⟶ b} {c' : a' ⟶ a'} {d' : b' ⟶ b'} (e : c ≅ 𝟙 a) (e₁ : d ≅ 𝟙 b)
    (e' : c' ≅ 𝟙 a') (e₁' : d' ≅ 𝟙 b') (f : a ⟶ b) (g : a' ⟶ b') :
    (slideVia (Iso.prod e e' : (c ×ₘ c' : (a, a') ⟶ (a, a')) ≅ 𝟙 (a, a'))
      (Iso.prod e₁ e₁' : (d ×ₘ d' : (b, b') ⟶ (b, b')) ≅ 𝟙 (b, b')) (f ×ₘ g)).hom =
      ((slideVia e e₁ f).hom ×ₘ (slideVia e' e₁' g).hom) :=
  rfl

namespace FramedTwoCell

/-- A union of two shape isomorphisms is the shape isomorphism of the unions. -/
theorem sumIso_shapeIso {M M₁ : X ⟶ Y} {N N₁ : X' ⟶ Y'}
    (h : FramedBordism.toSurface M = FramedBordism.toSurface M₁)
    (h' : FramedBordism.toSurface N = FramedBordism.toSurface N₁) :
    sumIso (shapeIso M M₁ h) (shapeIso N N₁ h') = shapeIso (sumHom M N) (sumHom M₁ N₁)
      (FramedBordism.toSurface_disjUnion_congr h h') :=
  Iso.ext ((disjUnion_mk _ _).trans (congrArg mk (FramedTwoBordism.shape_disjUnion h h')))

section Sheets

variable {φ : X.Bijection Y} {φ' : X'.Bijection Y'} {A B : X ⟶ Y} {A' B' : X' ⟶ Y'}
  {L K L' K' : ℝ} {hL : 0 ≤ L} {hK : 0 ≤ K} {hL' : 0 ≤ L'} {hK' : 0 ≤ K'}

/-- A union of isomorphisms of relabelled sheets is one. -/
theorem sumIso_sheetCell (a : Relabelling (.refl X) φ (cylinder X L hL) A)
    (b : Relabelling (.refl X) φ (cylinder X K hK) B)
    (a' : Relabelling (.refl X') φ' (cylinder X' L' hL') A')
    (b' : Relabelling (.refl X') φ' (cylinder X' K' hK') B') :
    sumIso (sheetCell a b) (sheetCell a' b') = sheetCell (a.sumSheet a') (b.sumSheet b') := by
  refine Iso.ext ?_
  refine (transfer_disjUnion a b a' b' _ _).symm.trans ?_
  refine (congrArg _ (congrArg Iso.hom (sumIso_shapeIso
    (FramedBordism.toSurface_cylinder_eq X hL hK)
    (FramedBordism.toSurface_cylinder_eq X' hL' hK')))).trans ?_
  refine Eq.symm (((transfer_congr (r := a.sumSheet a') (r' := b.sumSheet b')
    (s := (Relabelling.ofEq (FramedBordism.toSurface_cylinder_disjUnion X X' hL hL' _).symm rfl :
      Relabelling _ _ (cylinder (X.disjUnion X') (max L L') (hL.trans (le_max_left _ _))) _).trans
        (a.disjUnion a'))
    (s' := (Relabelling.ofEq (FramedBordism.toSurface_cylinder_disjUnion X X' hK hK' _).symm rfl :
      Relabelling _ _ (cylinder (X.disjUnion X') (max K K') (hK.trans (le_max_left _ _))) _).trans
        (b.disjUnion b')) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
    (transfer_trans _ _ _ _ _)).trans (congrArg _ (transfer_shapeIso _ _
      (FramedBordism.toSurface_cylinder_eq (X.disjUnion X') _ _)
      (FramedBordism.toSurface_disjUnion_congr (FramedBordism.toSurface_cylinder_eq X hL hK)
        (FramedBordism.toSurface_cylinder_eq X' hL' hK')) fun _ _ ↦ rfl)))

end Sheets

/-- A union of bordisms of arcs is made of arcs over the union of the bijections. -/
theorem isArcsOver_disjUnion {φ : X.Bijection Y} {φ' : X'.Bijection Y'}
    {A : X ⟶ Y} {A' : X' ⟶ Y'} (hA : FramedBordism.IsArcsOver φ A)
    (hA' : FramedBordism.IsArcsOver φ' A') :
    FramedBordism.IsArcsOver (φ.disjUnion φ') (sumHom A A') :=
  match hA, hA' with
  | ⟨_, _, ⟨a⟩⟩, ⟨_, _, ⟨a'⟩⟩ => .of_relabelling (a.sumSheet a')

/-- The arcs over a union of bijections are isomorphic to the union of the arcs. -/
def sumArcsCell (φ : X.Bijection Y) (φ' : X'.Bijection Y') :
    sumHom (arcsHom φ) (arcsHom φ') ≅ arcsHom (φ.disjUnion φ') :=
  arcsComparison (isArcsOver_disjUnion (FramedBordism.isArcsOver_arcs φ)
    (FramedBordism.isArcsOver_arcs φ')) (FramedBordism.isArcsOver_arcs _)

/-- The comparison of a union of arcs as an isomorphism of relabelled sheets. -/
theorem sumArcsCell_eq (φ : X.Bijection Y) (φ' : X'.Bijection Y') :
    sumArcsCell φ φ' = sheetCell ((Relabelling.arcs φ).sumSheet (Relabelling.arcs φ'))
      (Relabelling.arcs (φ.disjUnion φ')) :=
  arcsComparison_eq_sheetCell _ _ _ _

/-- Where the lengths agree, the composition isomorphism of disjoint union is an
identification. -/
theorem compDisjUnionIso_arcs {φ : X.Bijection Y} {φ' : X'.Bijection Y'} (g : Y ⟶ Z)
    (g' : Y' ⟶ Z') : (compDisjUnionIso (arcsHom φ) (arcsHom φ') g g').hom =
      eqToHom (disjUnion_comp_eq (arcsHom φ) (arcsHom φ') g g'
        ((FramedBordism.length_arcs φ).trans (FramedBordism.length_arcs φ').symm)).symm :=
  compDisjUnionIso_hom_of_length_eq
    ((FramedBordism.length_arcs φ).trans (FramedBordism.length_arcs φ').symm)

/-- The sum of the sheets of two objects, as the sheet of their union. -/
def sumSheetHomIso (X X' : FramedPoints) :
    sumHom (sheetHom X) (sheetHom X') ≅ sheetHom (X.disjUnion X') :=
  shapeIso _ _ (FramedBordism.toSurface_cylinder_disjUnion X X' _ _ _)

/-- The trivialisations of the sheets of two objects side by side. -/
theorem sumSheetHomIso_trans (X X' : FramedPoints) :
    sumSheetHomIso X X' ≪≫ sheetTriv (X.disjUnion X') =
      tensorFunctor.map₂Iso (Iso.prod (sheetTriv X) (sheetTriv X') :
        (sheetHom X ×ₘ sheetHom X' : (X, X') ⟶ (X, X')) ≅ 𝟙 (X, X')) ≪≫
        tensorFunctor.mapId (X, X') := by
  refine (shapeIso_trans _ _).trans (Eq.symm ?_)
  refine Iso.ext ?_
  change ((sumIso (sheetTriv X) (sheetTriv X')) ≪≫
    eqToIso (FramedBordism.id_disjUnion_id X X')).hom = _
  rw [sheetTriv, sheetTriv, sumIso_shapeIso, eqToIso_eq_shapeIso]
  exact congrArg Iso.hom (shapeIso_trans _ _)

/-- The slide of a union is the union of the slides. -/
theorem sheetSlide_sumHom (f : X ⟶ Y) (g : X' ⟶ Y') :
    sumHom f g ◁ (sumSheetHomIso Y Y').hom ≫ (sheetSlide (sumHom f g)).hom =
      ((compDisjUnionIso f g (sheetHom Y) (sheetHom Y')).inv ≫
        sumHom₂ (sheetSlide f).hom (sheetSlide g).hom ≫
        (compDisjUnionIso (sheetHom X) (sheetHom X') f g).hom) ≫
        (sumSheetHomIso X X').hom ▷ sumHom f g := by
  refine (slideVia_change (sumSheetHomIso X X') (sumSheetHomIso Y Y') _ _ _).trans
    (congrArg (· ≫ _) ?_)
  rw [sumSheetHomIso_trans, sumSheetHomIso_trans]
  have H := map₂_slideVia tensorFunctor (Iso.prod (sheetTriv X) (sheetTriv X'))
    (Iso.prod (sheetTriv Y) (sheetTriv Y')) (f ×ₘ g)
  rw [slideVia_prod, ← sheetSlide, ← sheetSlide] at H
  exact H.symm

variable {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W} {g' : Z' ⟶ W'} {φ : X.Bijection X'}
  {ψ : Y.Bijection Y'} {φ' : Z.Bijection Z'} {ψ' : W.Bijection W'}

/-- The cell of a union of relabellings is the union of the cells. -/
theorem squareCell_disjUnion (r : Relabelling φ ψ f f') (s : Relabelling φ' ψ' g g') :
    sumHom f g ◁ (sumArcsCell ψ ψ').hom ≫
        (squareCell (f := sumHom f g) (g := sumHom f' g') (r.disjUnion s)).hom =
      (compDisjUnionIso f g (arcsHom ψ) (arcsHom ψ')).inv ≫
        sumHom₂ (squareCell r).hom (squareCell s).hom ≫
        (compDisjUnionIso (arcsHom φ) (arcsHom φ') f' g').hom ≫
        (sumArcsCell φ φ').hom ▷ sumHom f' g' := by
  set arcsSum := fun {A A' B B' : FramedPoints} (a : A.Bijection A') (b : B.Bijection B') ↦
    (Relabelling.arcs (a.disjUnion b)).cast (Bijection.disjUnion_refl A B).symm rfl
  have hsum : ∀ {A A' B B' : FramedPoints} (a : A.Bijection A') (b : B.Bijection B'),
      transfer ((Relabelling.arcs a).disjUnion (Relabelling.arcs b)) (arcsSum a b)
        (sumSheetHomIso A B).hom = (sumArcsCell a b).hom := by
    intro A A' B B' a b
    rw [sumArcsCell_eq]
    refine Eq.symm (((transfer_congr
      (r := (Relabelling.arcs a).sumSheet (Relabelling.arcs b))
      (r' := Relabelling.arcs (a.disjUnion b))
      (s := (Relabelling.ofEq (FramedBordism.toSurface_cylinder_disjUnion A B
        (zero_le_one' ℝ) (zero_le_one' ℝ) _).symm rfl : Relabelling _ _
          (cylinder (A.disjUnion B) (max 1 1) ((zero_le_one' ℝ).trans (le_max_left _ _))) _).trans
          ((Relabelling.arcs a).disjUnion (Relabelling.arcs b)))
      (s' := ((Relabelling.refl (sheetHom (A.disjUnion B))).trans (arcsSum a b)))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans (transfer_trans _ _ _ _ _)).trans
        (congrArg _ (transfer_shapeIso _ _
          (FramedBordism.toSurface_cylinder_eq (A.disjUnion B) _ _)
          (FramedBordism.toSurface_cylinder_disjUnion A B _ _ _) fun _ _ ↦ rfl)))
  have hrefl : EqOn ((Relabelling.refl f).disjUnion (Relabelling.refl g)).toFun
      (Relabelling.refl (FramedBordism.disjUnion f g)).toFun
      (FramedBordism.disjUnion f g).toSurface.carrier := Relabelling.disjUnion_refl f g
  have hcell : (squareCell (f := sumHom f g) (g := sumHom f' g') (r.disjUnion s)).hom =
      transfer (((Relabelling.refl f).disjUnion (Relabelling.refl g)).glue (arcsSum ψ ψ'))
        ((arcsSum φ φ').glue (r.disjUnion s)) (sheetSlide (sumHom f g)).hom :=
    transfer_congr (Relabelling.glue_congr (fun q hq ↦ (hrefl hq).symm) fun _ _ ↦ rfl)
      (Relabelling.glue_congr (fun _ _ ↦ rfl) fun _ _ ↦ rfl) _
  rw [hcell, ← hsum φ φ', ← hsum ψ ψ',
    ← transfer_inv _ _ (transfer_compDisjUnionIso (Relabelling.refl f) (Relabelling.refl g)
      (Relabelling.arcs ψ) (Relabelling.arcs ψ')),
    ← transfer_compDisjUnionIso (Relabelling.arcs φ) (Relabelling.arcs φ') r s,
    ← transfer_whiskerLeft ((Relabelling.refl f).disjUnion (Relabelling.refl g)),
    ← transfer_whiskerRight _ _ (r.disjUnion s)]
  rw [show sumHom₂ (squareCell r).hom (squareCell s).hom = transfer _ _
    (sumHom₂ (sheetSlide f).hom (sheetSlide g).hom) from (transfer_disjUnion _ _ _ _ _ _).symm]
  have hgeo := sheetSlide_sumHom f g
  simp only [Category.assoc] at hgeo
  exact (transfer_comp _ _ _ _ _).symm.trans ((congrArg _ hgeo).trans
    (transfer_comp_eq rfl (transfer_comp_eq rfl (transfer_comp_eq rfl rfl))))

end FramedTwoCell

namespace FramedPoints

open FramedBordism FramedTwoCell

/-- The comparison of identities agrees with the arcs over a union of identities. -/
theorem sumArcsCell_refl (X Y : FramedPoints) :
    (eqToHom (FramedBordism.id_disjUnion_id X Y) : sumHom (𝟙 X) (𝟙 Y) ⟶ 𝟙 (X.disjUnion Y)) ≫
        (unitCell (X.disjUnion Y)).hom =
      sumHom₂ (unitCell X).hom (unitCell Y).hom ≫
        (sumArcsCell (Bijection.refl X) (Bijection.refl Y)).hom ≫
        eqToHom (congrArg arcsHom (Bijection.disjUnion_refl X Y)) := by
  have h := Bijection.disjUnion_refl X Y
  rw [eqToHom_eq_sheetCell _ (((idSheet X).sumSheet (idSheet Y)).cast rfl h) (idSheet _),
    eqToHom_eq_sheetCell _ ((Relabelling.arcs _).cast rfl h) (Relabelling.arcs _),
    show sumHom₂ (unitCell X).hom (unitCell Y).hom = (sumIso (unitCell X) (unitCell Y)).hom
      from rfl]
  simp only [← Iso.trans_hom, unitCell_eq, sumArcsCell_eq]
  rw [sumIso_sheetCell, sheetCell_trans (a' := ((idSheet X).sumSheet (idSheet Y)).cast rfl h)
      (c' := Relabelling.arcs _),
    sheetCell_trans (a' := (((Relabelling.arcs (Bijection.refl X)).sumSheet
      (Relabelling.arcs (Bijection.refl Y)))).cast rfl h) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := ((idSheet X).sumSheet (idSheet Y)).cast rfl h)
      (c' := Relabelling.arcs _)]

/-- The comparisons of arcs agree with disjoint union. -/
theorem sumArcsCell_trans (φ : X.Bijection X') (φ' : X'.Bijection X'') (ψ : Y.Bijection Y')
    (ψ' : Y'.Bijection Y'') :
    (compDisjUnionIso (arcsHom φ) (arcsHom ψ) (arcsHom φ') (arcsHom ψ')).hom ≫
        (sumArcsCell φ ψ).hom ▷ sumHom (arcsHom φ') (arcsHom ψ') ≫
        arcsHom (φ.disjUnion ψ) ◁ (sumArcsCell φ' ψ').hom ≫
        (compCell (φ.disjUnion ψ) (φ'.disjUnion ψ')).hom =
      sumHom₂ (compCell φ φ').hom (compCell ψ ψ').hom ≫
        (sumArcsCell (φ.trans φ') (ψ.trans ψ')).hom ≫
        eqToHom (congrArg arcsHom (Bijection.disjUnion_trans φ φ' ψ ψ').symm) := by
  have h := Bijection.disjUnion_trans φ φ' ψ ψ'
  set a := ((Relabelling.arcs φ).compSheet (Relabelling.arcs φ')).sumSheet
    ((Relabelling.arcs ψ).compSheet (Relabelling.arcs ψ'))
  set b := ((Relabelling.arcs φ).sumSheet (Relabelling.arcs ψ)).compSheet
    ((Relabelling.arcs φ').sumSheet (Relabelling.arcs ψ'))
  rw [compDisjUnionIso_arcs, eqToHom_eq_sheetCell _ (a.cast rfl h.symm) b,
    eqToHom_eq_sheetCell _
      ((Relabelling.arcs ((φ.trans φ').disjUnion (ψ.trans ψ'))).cast rfl h.symm)
      (Relabelling.arcs _),
    show sumHom₂ (compCell φ φ').hom (compCell ψ ψ').hom =
      (sumIso (compCell φ φ') (compCell ψ ψ')).hom from rfl]
  simp only [← whiskerLeftIso_hom, ← whiskerRightIso_hom, ← Iso.trans_hom, compCell_eq,
    sumArcsCell_eq]
  rw [sumIso_sheetCell, whiskerLeft_sheetCell (Relabelling.arcs (φ.disjUnion ψ)),
    sheetCell_whiskerRight _ _ ((Relabelling.arcs φ').sumSheet (Relabelling.arcs ψ'))]
  rw [sheetCell_trans (a' := (Relabelling.arcs (φ.disjUnion ψ)).compSheet
      ((Relabelling.arcs φ').sumSheet (Relabelling.arcs ψ'))) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := b) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := a.cast rfl h.symm) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := ((((Relabelling.arcs (φ.trans φ')).sumSheet
      (Relabelling.arcs (ψ.trans ψ'))))).cast rfl h.symm) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := a.cast rfl h.symm) (c' := Relabelling.arcs _)]

variable {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W} {g' : Z' ⟶ W'} {φ : X.Bijection X'}
  {ψ : Y.Bijection Y'} {φ' : Z.Bijection Z'} {ψ' : W.Bijection W'}

/-- The cell of cores side by side is the union of the cells. -/
theorem coreCell_sum {p : SquareCore f f'} {q : SquareCore g g'} (hp : SquareCore.IsOver φ ψ p)
    (hq : SquareCore.IsOver φ' ψ' q)
    (H : SquareCore.IsOver (M := sumHom f g) (N := sumHom f' g') (φ.disjUnion φ') (ψ.disjUnion ψ')
      (p.disjUnion q)) :
    sumHom f g ◁ (sumArcsCell ψ ψ').hom ≫
        (coreCell (f := sumHom f g) (g := sumHom f' g') _ _ (p.disjUnion q) H).hom =
      (compDisjUnionIso f g (arcsHom ψ) (arcsHom ψ')).inv ≫
        sumHom₂ (coreCell φ ψ p hp).hom (coreCell φ' ψ' q hq).hom ≫
        (compDisjUnionIso (arcsHom φ) (arcsHom φ') f' g').hom ≫
        (sumArcsCell φ φ').hom ▷ sumHom f' g' := by
  obtain ⟨r, hr⟩ := id hp
  obtain ⟨s, hs⟩ := id hq
  rw [coreCell_eq H (r.disjUnion s) (by rw [hr, hs]; exact SquareCore.disjUnion_ofMap r s),
    coreCell_eq hp r hr, coreCell_eq hq s hs]
  exact squareCell_disjUnion r s

/-- The companion system of framed bordisms with disjoint union. -/
def tensorCompanions : TensorCompanions.{0, 0} FramedPoints where
  toCompanions := companions
  tensor := tensorFunctor
  sumTight φ ψ := φ.disjUnion ψ
  sumTight_refl := Bijection.disjUnion_refl
  sumTight_trans φ φ' ψ ψ' := (Bijection.disjUnion_trans φ φ' ψ ψ').symm
  sumIso := sumArcsCell
  sumIso_id := sumArcsCell_refl
  sumIso_comp := sumArcsCell_trans
  sumCore p q := p.disjUnion q
  isOver_sumCore := by
    rintro _ _ _ _ _ _ _ _ f f' g g' φ ψ φ' ψ' p q ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r.disjUnion s, SquareCore.disjUnion_ofMap r s⟩
  cell_sumCore hp hq := coreCell_sum hp hq _

end FramedPoints

end CobordismLow

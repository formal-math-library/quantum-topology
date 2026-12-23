import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Components
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.TurnedCalculus

/-!
# The vertices of the ∞-groupoid of rigid braided categories

Over a point every solidly framed box is turned into one with a constant framing, so a graphical
calculus extends to a family of calculi over the point.  The calculi of two rigid braided categories
lie in one component exactly when the values of the categories on cells are equivalent.

## Main results

* `Supplements.exists_vertex`: a rigid braided category with a graphical calculus is a vertex.
* `Supplements.mk_eq_mk_iff`: the components.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion
open FurtherTheory.RibbonTurns

noncomputable section

namespace Supplements

variable {p : SimplexCategory}

/-- The turn of a box, an isomorphism of pictures. -/
def turnIso (J : Cell) (q : turns J.dim) : PictureCell.mk J ≅ PictureCell.mk J where
  hom := turnPicture J q
  inv := turnPicture J q⁻¹
  hom_inv_id := turnPicture_comp_inv J q
  inv_hom_id := turnPicture_inv_comp J q

/-- The turn of a box as an isomorphism of solidly framed boxes over a point, from the constant
framing. -/
theorem nonempty_iso_atVertex (x : (solidFramings ⦋0⦌).Elements) (g : Matrix.rotationGroup 3) :
    ∃ q : turns x.1.unop.cell.dim, ∃ e : (solidFramings.atVertex 0 g).obj
      (op (FramedPictureCell.mk x.1.unop.cell)) ≅ x,
      e.hom.1 = (turnIso x.1.unop.cell q).hom.op := by
  obtain ⟨q, hq⟩ := exists_endRotation_eq (ContinuousMap.const _ g * x.2.1⁻¹)
  refine ⟨q, CategoryOfElements.isoMk _ _ (turnIso x.1.unop.cell q).op (Prod.ext
    (ContinuousMap.ext fun s => ?_) (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))), rfl⟩
  change (endRotation q s)⁻¹ * g = x.2.1 s
  rw [hq]
  change (g * (x.2.1 s)⁻¹)⁻¹ * g = x.2.1 s
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- Over a point the solidly framed boxes are the framed pictures: every framing is turned into a
constant one. -/
theorem isEquivalence_atVertex (g : Matrix.rotationGroup 3) :
    (solidFramings.atVertex (p := ⦋0⦌) 0 g).IsEquivalence where
  faithful := ⟨fun {J K a b} h => Quiver.Hom.unop_inj (Subtype.ext
    (congrArg (fun f => f.1.unop) h))⟩
  full := ⟨fun {J K} f => by
    have h : ∀ s, (Picture.rot f.1.unop s)⁻¹ * g = g := fun s =>
      DFunLike.congr_fun (congrArg Prod.fst f.2) s
    exact ⟨Quiver.Hom.op ⟨f.1.unop, ContinuousMap.ext fun s =>
      inv_eq_one.1 (mul_eq_right.1 (h s))⟩, rfl⟩⟩
  essSurj := ⟨fun x => by
    obtain ⟨q, e, -⟩ := nonempty_iso_atVertex x g
    exact ⟨_, ⟨e⟩⟩⟩

/-- The calculus in a turned constant framing is the calculus turned along a path to the
rotation. -/
theorem nonempty_atVertex_iso (F : (solidFramings p).Elements ⥤ SSet.{0}) (i : Fin (p.len + 1))
    (q : framePaths) :
    Nonempty (solidFramings.atVertex i (q.1 1) ⋙ F ≅
      (turnFramed q⁻¹).op ⋙ solidFramings.atVertex i 1 ⋙ F) := by
  refine ⟨NatIso.ofComponents (fun J => F.mapIso (CategoryOfElements.isoMk _ _
    (turnIso J.unop.cell (pathTurn q _)).op ?_)) fun {J K} e => ?_⟩
  · exact Prod.ext (ContinuousMap.ext fun s => inv_mul_cancel (q.1 1)) rfl
  · refine (F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map (Subtype.ext ?_))
      (F.map_comp _ _))
    refine congrArg Quiver.Hom.op ?_
    let u := e.unop.1
    change (turnPicture K.unop.cell (pathTurn q _)).comp u =
      (conjugatePicture u (pathTurn q⁻¹ _)).comp (turnPicture J.unop.cell (pathTurn q _))
    rw [conjugatePicture_pathTurn, Picture.comp_assoc, Picture.comp_assoc]
    change _ = (turnPicture K.unop.cell (pathTurn q _)).comp (u.comp
      ((turnPicture J.unop.cell (pathTurn q _)⁻¹).comp (turnPicture J.unop.cell (pathTurn q _))))
    rw [turnPicture_inv_comp, Picture.comp_id]

/-- A calculus in the constant framing `1` gives one of the same category in every constant
framing. -/
theorem exists_calculus_framing (F : (solidFramings p).Elements ⥤ SSet.{0}) (i : Fin (p.len + 1))
    (g : Matrix.rotationGroup 3) {Y : NUpleSimplicialSpace.{0} 3} (Γ : FramedPictureKanExtension Y)
    (e : Γ.G ≅ solidFramings.atVertex i 1 ⋙ F) :
    ∃ Γ' : FramedPictureKanExtension Y, Nonempty (Γ'.G ≅ solidFramings.atVertex i g ⋙ F) := by
  obtain ⟨γ⟩ := FusionFieldTheory.joined_one_rotationGroup 3 g
  obtain ⟨c⟩ := nonempty_atVertex_iso F i ⟨γ, γ.source⟩
  obtain ⟨Γ', h⟩ := exists_turnedCalculus Γ (⟨γ, γ.source⟩ : framePaths)⁻¹
  refine ⟨Γ', ⟨eqToIso h ≪≫ Functor.isoWhiskerLeft _ e ≪≫ c.symm ≪≫ eqToIso ?_⟩⟩
  exact congrArg (fun g => solidFramings.atVertex i g ⋙ F) γ.target

/-- Turning fixes the pictures of the operators of cells. -/
theorem conjugatePicture_operator_turns {J K : Cell} (e : CellOperator J K) (q : turns K.dim) :
    conjugatePicture (CellOperator.picture e) q = CellOperator.picture e := by
  set g := CellOperator.picture e
  have ht : (conjugatePicture g q).tube = g.tube := by
    rw [conjugatePicture, tube_turn_comp, tube_comp_turn]
  refine picture_ext ht (rot_conjugatePicture g rfl _) fun x hx t => ?_
  rw [ht] at hx
  have hx' : x ∈ (g.comp (turnPicture K q)).tube.U := by
    rw [tube_comp_turn]
    exact hx
  rw [conjugatePicture, frame_turn_comp _ _ hx', frame_comp_turn _ _ hx]
  have h1 : g.frame x t = 1 := congrFun (Set.indicator_of_mem hx _) t
  rw [h1, mul_one]
  exact congrArg rotationMatrix (mul_inv_cancel ((reparam g.tube.param q).1 (x.2, t)))

/-- An arrow of solidly framed boxes over an operator is that operator with constant framings, up to
turns. -/
theorem exists_operator_square {J K : BoxCell} (o : J ⟶ K) {x y}
    (f : (solidFramings ⦋0⦌).elementsMk (op (BoxCell.toPicture.obj K)) x ⟶
      (solidFramings ⦋0⦌).elementsMk (op (BoxCell.toPicture.obj J)) y)
    (hf : f.1 = (BoxCell.toPicture.map o).op) :
    ∃ (a : (solidFramings.atVertex 0 1).obj (op (BoxCell.toFramed.obj K)) ≅
        (solidFramings ⦋0⦌).elementsMk _ x)
      (b : (solidFramings.atVertex 0 1).obj (op (BoxCell.toFramed.obj J)) ≅
        (solidFramings ⦋0⦌).elementsMk _ y),
      a.hom ≫ f = (solidFramings.atVertex 0 1).map (BoxCell.toFramed.map o).op ≫ b.hom := by
  obtain ⟨q, a, ha⟩ := nonempty_iso_atVertex
    ((solidFramings ⦋0⦌).elementsMk (op (BoxCell.toPicture.obj K)) x) 1
  let r : turns J.cell.dim := reparam o.1.1 q
  have h : a.hom.1 ≫ f.1 = (BoxCell.toPicture.map o).op ≫ (turnIso J.cell r).op.hom := by
    rw [ha, hf]
    exact congrArg Quiver.Hom.op ((comp_turn (CellOperator.picture o) q).trans
      (congrArg (Picture.comp (turnPicture J.cell r)) (conjugatePicture_operator_turns o q)))
  have h₁ : (solidFramings ⦋0⦌).map ((BoxCell.toPicture.map o).op ≫ (turnIso J.cell r).op.hom)
      (ContinuousMap.const _ 1, OrderHom.const _ 0) = y :=
    (congrArg (fun k => (solidFramings ⦋0⦌).map k _) h).symm.trans (a.hom ≫ f).2
  have h₂ := (Functor.map_comp_apply (solidFramings ⦋0⦌) (BoxCell.toPicture.map o).op
    (turnIso J.cell r).op.hom _).symm.trans h₁
  refine ⟨a, CategoryOfElements.isoMk _ _ (turnIso J.cell r).op (Eq.trans (congrArg _ ?_) h₂),
    Subtype.ext h⟩
  exact ((solidFramings.atVertex 0 1).map (BoxCell.toFramed.map o).op).2.symm

/-- Every rigid braided category with a graphical calculus is a vertex of `Brd`. -/
theorem exists_vertex {Y : NUpleSimplicialSpace.{0} 3} (hY : IsKMonoidal 2 0 Y) (ha : HasAdjoints Y)
    (Γ : FramedPictureKanExtension Y) :
    ∃ (x : Brd _⦋0⦌) (Γ' : FramedPictureKanExtension Y),
      Nonempty (Γ'.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) := by
  have := isEquivalence_atVertex 1
  let E := (solidFramings.atVertex (p := ⦋0⦌) 0 1).asEquivalence
  let H := E.inverse ⋙ Γ.G
  have hH : ∀ z, SSet.KanComplex (H.obj z) := fun z => Γ.kanComplex _
  let e : Γ.G ≅ E.functor ⋙ H := Functor.isoWhiskerRight E.unitIso Γ.G
  obtain ⟨Γ', hΓ'⟩ := exists_calculus (fun k => hY.1.2.1 k.unop) Γ
    (fun J => coherentNat.kanComplex_of_kanComplex hH)
    (e.hom ≫ Functor.whiskerLeft E.functor (cobar.unit H)) fun J =>
      (isWeakEquivalence_of_isIso _).comp (cobar.isWeakEquivalence_unit_app H _)
  refine ⟨⟨cobar H, isInjectivelyFibrant_cobar hH, fun {J K} o ho x y f hf => ?_, fun i g => ?_⟩,
    Γ', ⟨eqToIso hΓ'⟩⟩
  · obtain ⟨a, b, h⟩ := exists_operator_square o f hf
    have h₁ : IsWeakEquivalence (Γ.G.map (BoxCell.toFramed.map o).op) :=
      isWeakEquivalence_map_of_component (f := o.op) Γ.isWeakEquivalence_comparison
        (isWeakEquivalence_of_isIso (Y.map (BoxCell.toIndex.map o).op))
    have h₂ : IsWeakEquivalence ((E.functor ⋙ H).map (BoxCell.toFramed.map o).op) := by
      rw [← e.inv_hom_id_app_assoc _ ((E.functor ⋙ H).map _), ← e.hom.naturality]
      exact (isWeakEquivalence_of_isIso _).comp (h₁.comp (isWeakEquivalence_of_isIso _))
    have h₃ : f = a.inv ≫ (solidFramings.atVertex 0 1).map (BoxCell.toFramed.map o).op ≫ b.hom := by
      rw [← h, Iso.inv_hom_id_assoc]
    refine isWeakEquivalence_cobar_map ?_
    rw [h₃, H.map_comp, H.map_comp]
    exact (isWeakEquivalence_of_isIso (H.mapIso a).inv).comp
      (h₂.comp (isWeakEquivalence_of_isIso (H.mapIso b).hom))
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨Γ'', c⟩ := exists_calculus_framing (cobar H) 0 g Γ' (eqToIso hΓ')
    exact ⟨Y, Γ'', hY, ha, c⟩

/-- Calculi over a point are equivalent when they are in the constant framing `1`. -/
theorem areEquivalent_of_atVertex {x y : Brd _⦋0⦌}
    (h : AreEquivalent (solidFramings.atVertex 0 1 ⋙ x.1) (solidFramings.atVertex 0 1 ⋙ y.1)) :
    AreEquivalent x.1 y.1 := by
  have := isEquivalence_atVertex 1
  let E := (solidFramings.atVertex (p := ⦋0⦌) 0 1).asEquivalence
  have k (z : Brd _⦋0⦌) (d) : SSet.KanComplex (z.1.obj d) :=
    kanComplex_of_isInjectivelyFibrant z.2.1 d
  let e (z : Brd _⦋0⦌) : E.inverse ⋙ E.functor ⋙ z.1 ≅ z.1 :=
    Functor.isoWhiskerRight E.counitIso z.1
  have h' : AreEquivalent x.1 (E.inverse ⋙ E.functor ⋙ x.1) := .of_iso (fun _ => k x _) (e x).symm
  exact (h'.trans (h.restrict E.inverse)).trans (.of_iso (k y) (e y))

/-- The values of a calculus on cells are those of the category. -/
theorem areEquivalent_values {Y : NUpleSimplicialSpace.{0} 3} (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (Γ : FramedPictureKanExtension Y) :
    AreEquivalent (BoxCell.toFramed.op ⋙ Γ.G) (BoxCell.toIndex.op ⋙ Y) :=
  .of_component (fun _ => hY _) Γ.comparison Γ.isWeakEquivalence_comparison

/-- **The components of `Brd`**: the calculi of two categories lie in one component exactly when the
values of the categories on cells are equivalent. -/
theorem mk_eq_mk_iff {Y Y' : NUpleSimplicialSpace.{0} 3} (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (hY' : ∀ k, SSet.KanComplex (Y'.obj k)) {Γ : FramedPictureKanExtension Y}
    {Γ' : FramedPictureKanExtension Y'} {x x' : Brd _⦋0⦌}
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) (e' : Γ'.G ≅ solidFramings.atVertex 0 1 ⋙ x'.1) :
    SSet.π₀.mk x = SSet.π₀.mk x' ↔
      AreEquivalent (BoxCell.toIndex.op ⋙ Y) (BoxCell.toIndex.op ⋙ Y') := by
  have k (z : Brd _⦋0⦌) (d) : SSet.KanComplex (z.1.obj d) :=
    kanComplex_of_isInjectivelyFibrant z.2.1 d
  have h : AreEquivalent Γ.G (solidFramings.atVertex 0 1 ⋙ x.1) := .of_iso (fun _ => k x _) e
  have h' : AreEquivalent Γ'.G (solidFramings.atVertex 0 1 ⋙ x'.1) := .of_iso (fun _ => k x' _) e'
  have v := areEquivalent_values hY Γ
  have v' := areEquivalent_values hY' Γ'
  refine ⟨fun hx => ?_, fun hv => mk_eq_of_areEquivalent (areEquivalent_of_atVertex ?_)⟩
  · exact ((v.symm.trans (h.restrict _)).trans (areEquivalent_values_of_mk_eq hx)).trans
      ((h'.restrict _).symm.trans v')
  · exact (h.symm.trans (.of_isHomotopyRightKanExtension Γ.kanComplex Γ'.kanComplex
      Γ.isRightKanExtension Γ'.isRightKanExtension ((v.trans hv).trans v'.symm))).trans h'

end Supplements

end

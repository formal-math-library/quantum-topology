/-
The halves of the constant circle at the member of a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedHalves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedParameters
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredPins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EmptyComponents
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairClasses
import Canon.FusionFieldTheory.Proofs.Extension.RowHomotopy

/-!
# The halves of the reference circle

The selected point has values on the two short arcs of the cap. The cut circle of the cap is joined
to the circle by a path of curves whose outer cuts have no point, and on collapsed curves these
stand still; so the values move to the two halves of the constant circle at the member, and there
their images are conjugates of the cap and the cup.

## Main results

* `FusionFieldTheory.LiftFamily.exists_rowPair_circle`: values moved from the arcs to the circle.
* `FusionFieldTheory.SelectedPointData.exists_referenceHalves`: **the halves of the reference
  circle.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open TensorCat hiding IsInvertible
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open HigherBord CobordismLow
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (Index model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast circleVertex UnitCircle)
open CobordismGeneral.Values (planeVertex)
open Canon.Bordism (frameType)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lifts proj pointIndex)
open FusionFieldTheory.CircleValue (plainCurves circleChain unitVertices)
open FusionFieldTheory.Dualizable (labelReading)
open FusionFieldTheory.Extension
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open SimplexCategory (δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- A comparison of the second 1-morphism is taken into its conjugation. -/
theorem map₂_whiskerLeft_conjugateMapCompIso {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C) {a b : B} {x y : C}
    (e₀ : Bicategory.Equivalence (F.obj a) x) (e₁ : Bicategory.Equivalence (F.obj b) y)
    {f : a ⟶ b} {g g' : b ⟶ a} {c : x ⟶ y} {d : y ⟶ x}
    (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) (η : g' ≅ g) :
    F.map₂ (Bicategory.whiskerLeft f η.hom) ≫ (conjugateMapCompIso F e₀ e₁ i j).hom =
      (conjugateMapCompIso F e₀ e₁ i (F.map₂Iso η ≪≫ j)).hom := by
  simp only [conjugateMapCompIso, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Pseudofunctor.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [Bicategory.whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc]
  rfl

/-- **Halves at isomorphic rows.** Halves read as a cap and a cup through an isomorphism of their
middle are, at rows isomorphic to theirs, read as the cap and the cup themselves. -/
theorem exists_conjugateHalves_of_iso {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C) {a b : B} {x y : C}
    (e₀ : Bicategory.Equivalence (F.obj a) x) (e₁ : Bicategory.Equivalence (F.obj b) y)
    {f f' T : a ⟶ b} {g g' : b ⟶ a} {c X X' : x ⟶ y} {d : y ⟶ x}
    (j₁ : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂ : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv)
    (m : F.map T ≅ (e₀.hom ≫ X') ≫ e₁.inv) (i : X ≅ X') {φ : c ⟶ X} {cup : X ≫ d ⟶ 𝟙 x}
    {φ' : c ⟶ X'} {cup' : X' ≫ d ⟶ 𝟙 x} (hφ : φ' = φ ≫ i.hom)
    (hcup : cup' = Bicategory.whiskerRight i.inv d ≫ cup) {cf : f ⟶ T} {cg : T ≫ g ⟶ 𝟙 a}
    (hcf : F.map₂ cf ≫ m.hom =
      j₁.hom ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft e₀.hom φ') e₁.inv)
    (hcg : F.map₂ cg ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫
        Bicategory.whiskerLeft e₀.hom (Bicategory.leftUnitor e₀.inv).inv =
      (conjugateMapCompIso F e₀ e₁ m j₂).hom ≫
        Bicategory.whiskerLeft e₀.hom (Bicategory.whiskerRight cup' e₀.inv))
    (η₁ : f' ≅ f) (η₂ : g' ≅ g) :
    ∃ (j₁' : F.map f' ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂' : F.map g' ≅ e₁.hom ≫ d ≫ e₀.inv)
      (m' : F.map T ≅ (e₀.hom ≫ X) ≫ e₁.inv),
      F.map₂ (η₁.hom ≫ cf) ≫ m'.hom =
          j₁'.hom ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft e₀.hom φ) e₁.inv ∧
        F.map₂ (Bicategory.whiskerLeft T η₂.hom ≫ cg) ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫
            Bicategory.whiskerLeft e₀.hom (Bicategory.leftUnitor e₀.inv).inv =
          (conjugateMapCompIso F e₀ e₁ m' j₂').hom ≫
            Bicategory.whiskerLeft e₀.hom (Bicategory.whiskerRight cup e₀.inv) := by
  subst hφ hcup
  let n := Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso e₀.hom i.symm) e₁.inv
  refine ⟨F.map₂Iso η₁ ≪≫ j₁, F.map₂Iso η₂ ≪≫ j₂, m ≪≫ n, ?_, ?_⟩
  · simp only [n, PrelaxFunctor.map₂_comp, Category.assoc, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      reassoc_of% hcf, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom]
    rw [← Bicategory.comp_whiskerRight, ← Bicategory.whiskerLeft_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · have hn := map₂_whiskerRight_conjugateMapCompIso F e₀ e₁ m (m ≪≫ n) (F.map₂Iso η₂ ≪≫ j₂) (𝟙 T)
      i.inv (by simp [n])
    rw [Bicategory.id_whiskerRight, PrelaxFunctor.map₂_id, Category.id_comp] at hn
    rw [PrelaxFunctor.map₂_comp, Category.assoc, hcg, ← Category.assoc,
      map₂_whiskerLeft_conjugateMapCompIso, hn, Category.assoc, ← Bicategory.whiskerLeft_comp,
      ← Bicategory.comp_whiskerRight]

namespace Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0} {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
  {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b} {V : Fa ≫ R ⟶ Fb}

/-- The row of a value lies over the value at its curve. -/
theorem IsRowValue.mapPoint_row (hW : IsStrictBoundary φ W m h₀) (h : IsRowValue W u κ V) :
    mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ := by
  obtain ⟨ω, k, -, h₁₂, -, -, hb, -⟩ := h
  rw [← h₁₂]
  refine (congrArg (mapPoint _) (congrArg (faceAt · ω) (by decide :
    SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left = δ (0 : Fin 3)))).trans
      ((hb.triangle.tail hW).1.trans ?_)
  exact congrArg ((curveCells φ m 1 0).app (op ⦋0⦌))
    ((cutsAt_cutsAt (Codiagonal.inRight ⦋1⦌ ⦋0⦌) _ κ).trans
      ((congrArg (cutsAt · κ) (by decide : Codiagonal.inRight ⦋1⦌ ⦋0⦌ ≫
        SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌)).trans (cutsAt_id κ)))

end Extension

namespace LiftFamily

open FusionFieldTheory.CircleValue (curves familyPoint powerAt)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)

/-- At a parameter the cells of curves of the family are the collapsed family there. -/
theorem familyPoint_joinCells (t : (lifts (proj C) (rowsBase u)) _⦋0⦌) :
    Functor.whiskerLeft joinIndex (familyPoint t curves) ≫ LF.joinCells =
      Functor.whiskerLeft joinIndex CircleValue.collapse ≫ LF.memberCells t := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  let V := CircleValue.collapse.app (joinIndex.obj d) ≫ LF.collapsed.app d
  let S := lifts (proj C) (rowsBase u)
  let Y := (onLevels shiftLevels ⋙ model C).obj d
  change lift (𝟙 (curves.obj (joinIndex.obj d))) (SSet.const t) ≫ (β_ _ _).hom ≫
      uncurry V = CircleValue.collapse.app (joinIndex.obj d) ≫ LF.collapsed.app d ≫
        lift (SSet.const t) (𝟙 ((ihom S).obj Y)) ≫ (ihom.ev S).app Y
  rw [uncurry_eq, ← Category.assoc (CircleValue.collapse.app _)]
  change _ = V ≫ _
  rw [← Category.assoc _ (β_ _ _).hom, ← Category.assoc, ← Category.assoc V]
  refine congrArg (· ≫ (ihom.ev S).app Y) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [SSet.comp_const]
    exact (lift_fst _ _).symm
  · simp
    exact (Category.comp_id V).symm

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {e e' a b : LabelBicat hM ((1 : ℕ) : SegalGamma)}

/-- **From the arcs to the circle.** Split values of the collapsed family at a parameter on the
two short arcs of the cap give split values of the cells of curves on the two halves of the
constant circle there at any pin of the head, through the same middle and isomorphisms of the
rows. -/
theorem exists_rowPair_circle (t : (lifts (proj C) (rowsBase u)) _⦋0⦌)
    {q : levelPoint (pinned (labelCells (model C) (1 : ℕ))) 0}
    (hq : imageAt (pinnedι _) q = headValue ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫
      (model C).map (CircleValue.headCell 1 0 0)) 0)
    (hqe : markOf (pinnedMark _) q = e.mark)
    {q' : levelPoint (pinned (labelCells (model C) (1 : ℕ))) 0}
    (hq' : imageAt (pinnedι _) q' = headValue ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫
      (model C).map (CircleValue.headCell 1 0 0)) 0)
    (hqe' : markOf (pinnedMark _) q' = e'.mark) {f : a ⟶ b} {g : b ⟶ a} {Fa : e ⟶ a} {F₁ : e ⟶ b}
    (hFa : DimensionTwo.DualPart.IsInvertible Fa) {R : a ⟶ b} {w : Fa ≫ R ≅ F₁} {cf : f ⟶ R}
    {cg : R ≫ g ⟶ 𝟙 a}
    (hVf : IsRowValue (LF.memberCells t) q
      (cutsAt (δ (2 : Fin 3)) (topCurve CircleValue.collapse planeVertex))
      (Bicategory.whiskerLeft Fa cf ≫ w.hom))
    (hVg : IsRowValue (LF.memberCells t) q
      (cutsAt (δ (0 : Fin 3)) (topCurve CircleValue.collapse planeVertex))
      (Bicategory.whiskerRight w.inv g ≫ (Bicategory.associator _ _ _).hom ≫
        Bicategory.whiskerLeft Fa cg ≫ (Bicategory.rightUnitor Fa).hom)) :
    let φK := Functor.whiskerLeft forgetLast
      (Canon.mapSpace.proj curves (lifts (proj C) (rowsBase u))) ≫ strictHom u
    let κ := circleChain (plainCurves t) (ContinuousMap.const UnitCircle PUnit.unit)
    ∃ (f' : a ⟶ b) (g' : b ⟶ a) (Fa' : e' ⟶ a) (F₁' : e' ⟶ b) (w' : Fa' ≫ R ≅ F₁')
      (η₁ : f' ≅ f) (η₂ : g' ≅ g),
      DimensionTwo.DualPart.IsInvertible Fa' ∧
      mapPoint (pinnedι _) f'.edge =
        (curveCells φK 1 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) ∧
      mapPoint (pinnedι _) g'.edge =
        (curveCells φK 1 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) ∧
      startOf f'.edge = endOf g'.edge ∧ endOf f'.edge = startOf g'.edge ∧
      IsRowValue (F := curves ⋙ tensorRight (lifts (proj C) (rowsBase u))) LF.joinCells q'
        (cutsAt (δ (2 : Fin 3)) κ)
        (Bicategory.whiskerLeft Fa' (η₁.hom ≫ cf) ≫ w'.hom) ∧
      IsRowValue (F := curves ⋙ tensorRight (lifts (proj C) (rowsBase u))) LF.joinCells q'
        (cutsAt (δ (0 : Fin 3)) κ)
        (Bicategory.whiskerRight w'.inv g' ≫ (Bicategory.associator _ _ _).hom ≫
          Bicategory.whiskerLeft Fa' (Bicategory.whiskerLeft R η₂.hom ≫ cg) ≫
            (Bicategory.rightUnitor Fa').hom) := by
  intro φK κ
  have hW := LF.isStrictBoundary_memberCells t
  -- the path from the cut circle of the cap to the circle
  let c := (((Extension.forgetColour PUnit.{1}).app (lineIndex 1 ⦋2⦌)).app (op ⦋0⦌)
    (circleVertex (ContinuousMap.const UnitCircle PUnit.unit)))
  let c₀ : (curves.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌ :=
    (curves.map (CircleValue.rowBack 1 2)).app (op ⦋0⦌) (topArcs planeVertex)
  have : SSet.KanComplex (curves.obj (lineIndex 1 ⦋2⦌)) :=
    DimensionOne.kanComplex_fieldBord_obj (frameType 1 1) _
  have hc : SSet.π₀.mk c₀ = SSet.π₀.mk c :=
    (CircleValue.π₀_mk_curves_topArcs planeVertex).trans
      (congrArg SSet.π₀.mk (Canon.Bordism.StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl))
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  have hmem : ∀ i : Fin 2, (Rotation.emptyPart (frameType 1 1)).Mem
      (cutsAt (const ⦋0⦌ ⦋2⦌ (![0, 2] i)) γ.edge) := fun i ↦
    mem_emptyPart_of_map rfl (δ (1 : Fin 2)).op _ (by
      change (Rotation.emptyPart (frameType 1 1)).Mem ((curves.obj (lineIndex 1 ⦋0⦌)).δ 1 _)
      rw [← SSet.δ_naturality_apply, γ.src_eq]
      refine cutsAt_mem_emptyPart_of_π₀_mk_eq ?_ i
      refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_maximumTop planeVertex).symm
      have e : CircleValue.rowBack 1 2 = inv (lineCell 1 2 0) :=
        IsIso.eq_inv_of_inv_hom_id (CircleValue.rowBack_rowLine 1 2)
      exact congrArg (fun k ↦ (curves.map k).app (op ⦋0⦌) (topArcs planeVertex)) e)
  let κ₁ := (CircleValue.collapse.app (lineIndex 1 ⦋2⦌)).app (op ⦋1⦌) γ.edge
  have hpt : ∀ i : Fin 2, cutsAt (F := CircleValue.collapsedCurves)
      (const ⦋0⦌ ⦋2⦌ (![0, 2] i)) κ₁ =
      ((Limits.pushout.inr (Rotation.emptyPart (frameType 1 1)).ι
        (CircleValue.toPointLines CircleValue.emptyLines)).app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (const ⦋1⦌ ⦋0⦌ 0)) := fun i ↦ by
    refine (CircleValue.cutsAt_app CircleValue.collapse _ γ.edge).trans ?_
    refine (congrArg (fun k : CircleValue.emptyLines ⟶ CircleValue.collapsedCurves ↦
      (k.app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)
      (⟨_, hmem i⟩ : (CircleValue.emptyLines.obj (lineIndex 1 ⦋0⦌)) _⦋1⦌))
        Limits.pushout.condition).trans ?_
    exact congrArg (((Limits.pushout.inr (Rotation.emptyPart (frameType 1 1)).ι
        (CircleValue.toPointLines CircleValue.emptyLines)).app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
  have hout : cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ₁ = cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ₁ :=
    (hpt 0).trans (hpt 1).symm
  have hsrc : (CircleValue.collapsedCurves.obj (lineIndex 1 ⦋2⦌)).δ 1 κ₁ =
      topCurve CircleValue.collapse planeVertex :=
    (SSet.δ_naturality_apply (CircleValue.collapse.app _) 1 γ.edge).symm.trans
      (congrArg _ γ.src_eq)
  have htgt : (CircleValue.collapsedCurves.obj (lineIndex 1 ⦋2⦌)).δ 0 κ₁ =
      imageCurve CircleValue.collapse c :=
    (SSet.δ_naturality_apply (CircleValue.collapse.app _) 0 γ.edge).symm.trans
      (congrArg _ γ.tgt_eq)
  rw [← hsrc] at hVf hVg
  obtain ⟨f', g', Fa', F₁', w', η₁, η₂, hFa', hf', hg', h₀, h₁, hv, hv'⟩ :=
    exists_rowPair_transport hW hq hqe κ₁ hout 1 (hVf.mapPoint_row hW) (hVg.mapPoint_row hW) hFa
      hVf hVg
  rw [show (1 : Fin 2).rev = 0 from rfl, htgt] at hf' hg' hv hv'
  have hout' : cutsAt (const ⦋0⦌ ⦋2⦌ 0) (imageCurve CircleValue.collapse c) =
      cutsAt (const ⦋0⦌ ⦋2⦌ 2) (imageCurve CircleValue.collapse c) := by
    let X := CircleValue.collapsedCurves
    have hcut : ∀ i : Fin 3, cutsAt (const ⦋0⦌ ⦋2⦌ i) (imageCurve CircleValue.collapse c) =
        (X.obj (lineIndex 1 ⦋0⦌)).δ 0 (cutsAt (const ⦋0⦌ ⦋2⦌ i) κ₁) := fun i ↦
      (congrArg (cutsAt (F := X) (const ⦋0⦌ ⦋2⦌ i)) htgt.symm).trans
        (SSet.δ_naturality_apply (X.map (Codiagonal.lineMap 1 (const ⦋0⦌ ⦋2⦌ i))) 0 κ₁)
    exact (hcut 0).trans ((congrArg _ hout).trans (hcut 2).symm)
  obtain ⟨Fa', F₁', w', hFa', hv, hv'⟩ := exists_repinnedHalves hW hq hq' hqe hqe' hout' hf' hg'
    h₁ h₀.symm hFa' w' _ _ hv hv'
  have hκ : ∀ θ : ⦋1⦌ ⟶ ⦋2⦌, imageCurve (familyPoint t curves) (cutsAt θ c) = cutsAt θ κ :=
    fun θ ↦ (cutsAt_imageCurve _ _ _).symm
  have himg : ∀ θ : ⦋1⦌ ⟶ ⦋2⦌,
      (curveCells (LF.collapsedTheory ≫ powerAt t (model C)) 1 1 0).app (op ⦋0⦌)
          (cutsAt θ (imageCurve CircleValue.collapse c)) =
        (curveCells φK 1 1 0).app (op ⦋0⦌) (cutsAt θ κ) := fun θ ↦ by
    rw [cutsAt_imageCurve, ← hκ]
    have h := LF.collapse_collapsedTheory t
    conv_rhs => rw [curveCells_whiskerLeft, ← h, curveCells_whiskerLeft]
    rfl
  have hrow : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {a b : LabelBicat hM ((1 : ℕ) : SegalGamma)} {Fa : e' ⟶ a}
      {R : a ⟶ b} {Fb : e' ⟶ b} {V : Fa ≫ R ⟶ Fb},
      IsRowValue (LF.memberCells t) q' (cutsAt θ (imageCurve CircleValue.collapse c)) V →
        IsRowValue (F := curves ⋙ tensorRight (lifts (proj C) (rowsBase u))) LF.joinCells q'
          (cutsAt θ κ) V := fun θ {_ _ _ _ _ _} h ↦ by
    rw [← hκ, ← isRowValue_whiskerLeft_iff (familyPoint t curves) LF.joinCells,
      LF.familyPoint_joinCells t]
    refine (isRowValue_whiskerLeft_iff CircleValue.collapse (LF.memberCells t)).2 ?_
    rwa [cutsAt_imageCurve] at h
  exact ⟨f', g', Fa', F₁', w', η₁, η₂, hFa', hf'.trans (himg _), hg'.trans (himg _), h₀, h₁,
    hrow _ hv, hrow _ hv'⟩

end LiftFamily

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}

set_option maxHeartbeats 1000000 in
-- The values carry the long types of the selected point.
/-- **The halves of the reference circle.** At the member of a selected point the two halves of
the constant circle have split values of the cells of curves, whose two cells are read as the cap
and the cup of its circle, at any pin of the head. -/
theorem SelectedPointData.exists_referenceHalves
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    {u₁ : levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ))) 0}
    {e : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (hu₁ : imageAt (pinnedι _) u₁ = headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) 0)
    (hue : markOf (pinnedMark _) u₁ = e.mark) :
    let φK := Functor.whiskerLeft forgetLast (Canon.mapSpace.proj CircleValue.curves
      (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))) ≫ strictHom u
    let κ := circleChain (plainCurves S.lifting.base) (ContinuousMap.const UnitCircle PUnit.unit)
    let Φ := partLabels hN hC ι
    ∃ (f T₁ : a ⟶ b) (g' : b ⟶ a)
      (j₁ : Φ.map f ≅ (S.e₀.hom ≫ S.cap.reading.one c) ≫ S.e₁.inv)
      (j₂ : Φ.map g' ≅ S.e₁.hom ≫ S.cap.reading.one T.evaluation ≫ S.e₀.inv)
      (m : Φ.map T₁ ≅ (S.e₀.hom ≫
        (TensorObj.tensor (S.cap.ux (FinTensorCat.vect k)) S.cap.wm).obj (S.cap.u, S.cap.v)) ≫
          S.e₁.inv)
      (cf : f ⟶ T₁) (cg : T₁ ≫ g' ⟶ 𝟙 a) (Fa : e ⟶ a) (F₁ : e ⟶ b) (w : Fa ≫ T₁ ≅ F₁),
      DimensionTwo.DualPart.IsInvertible Fa ∧
      mapPoint (pinnedι _) f.edge =
        (curveCells φK 1 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) ∧
      mapPoint (pinnedι _) g'.edge =
        (curveCells φK 1 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) ∧
      startOf f.edge = endOf g'.edge ∧ endOf f.edge = startOf g'.edge ∧
      IsRowValue (F := CircleValue.curves ⋙ tensorRight
          (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))) S.lifting.joinCells u₁
        (cutsAt (δ (2 : Fin 3)) κ)
        (Bicategory.whiskerLeft Fa cf ≫ w.hom) ∧
      IsRowValue (F := CircleValue.curves ⋙ tensorRight
          (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))) S.lifting.joinCells u₁
        (cutsAt (δ (0 : Fin 3)) κ)
        (Bicategory.whiskerRight w.inv g' ≫ (Bicategory.associator _ _ _).hom ≫
          Bicategory.whiskerLeft Fa cg ≫ (Bicategory.rightUnitor Fa).hom) ∧
      Φ.map₂ cf ≫ m.hom = j₁.hom ≫
        Bicategory.whiskerRight (Bicategory.whiskerLeft S.e₀.hom S.cap.circle) S.e₁.inv ∧
      Φ.map₂ cg ≫ (Φ.mapId a).hom ≫ S.e₀.unit.hom ≫
          Bicategory.whiskerLeft S.e₀.hom (Bicategory.leftUnitor S.e₀.inv).inv =
        (conjugateMapCompIso Φ S.e₀ S.e₁ m j₂).hom ≫ Bicategory.whiskerLeft S.e₀.hom
          (Bicategory.whiskerRight S.cap.cupCell S.e₀.inv) := by
  intro φK κ Φ
  obtain ⟨q, Fa, F₁, R₁, w, cf, cg, m, hq, hqa, hFa, hVf, hVg, hcf, hcg⟩ := S.shortArcs
  obtain ⟨f, g', Fa', F₁', w', η₁, η₂, hFa', hf, hg', h₀, h₁', hv, hv'⟩ :=
    S.lifting.exists_rowPair_circle S.lifting.base hq hqa hu₁ hue hFa hVf hVg
  obtain ⟨j₁, j₂, m', hcf', hcg'⟩ := exists_conjugateHalves_of_iso (partLabels hN hC ι) S.e₀ S.e₁
    S.j₁ S.j₂ m S.halves.iso S.halves.two_left S.halves.two_right hcf hcg η₁ η₂
  exact ⟨f, R₁, g', j₁, j₂, m', _, _, Fa', F₁', w', hFa', hf, hg', h₀, h₁', hv, hv',
    hcf', hcg'⟩

end FusionFieldTheory

end

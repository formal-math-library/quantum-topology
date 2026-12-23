/-
The value of the sphere at selected frames.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClosedSides
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SphereMember

/-!
# The value of the sphere at selected frames

In selected frames the squares over the two sides of the sphere are inverse arrows at a degenerate
end, as the identity of an object read at vector spaces has no automorphism. So the sphere lies in
the component of the point.

## Main results

* `FusionFieldTheory.Extension.π₀_mk_sphereMember_of_frames`: **the sphere has value one.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.CircleValue (curves)
open FusionFieldTheory.Dualizable (HasEdgesIn EdgeClasses separableEdges TCReading)
open FusionFieldTheory.TwoDim
open TensorCat
open scoped Bicategory

open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FusionFieldTheory.Extension

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {Fc : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {R : TCReading k (LabelBicat hN oneLabel)}
  {v : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom v)


omit [CharZero k] in
include hι in
/-- **The sphere has value one.** In selected frames the theory has the square of the sphere in the
component of the point. -/
theorem π₀_mk_sphereMember_of_frames
    {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    {zl zu zk : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hzl : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl = lowerMember)
    (hzu : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu = upperMember)
    {Fr g f₀ g₀ : a ⟶ a}
    (hfl : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = Fr.edge)
    (hgl : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = g.edge)
    (hgu : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = g.edge)
    (hfu : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = Fr.edge)
    (hf₀ : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) = f₀.edge)
    (hg₀ : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) = g₀.edge)
    (hfx : Fr.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
    {x₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 1}
    {w : (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.Cell
      x₀ (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk))
    {adjU : f₁ ⊣ f₂}
    {φ : (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.Cell
      x₀ (idArr a).edge} [IsIso φ]
    (hφ : w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) =
      φ ≫ (show (idArr a).point ⟶ (compArr f₁ f₂).point from adjU.unit))
    (hg₀L : edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2 = g₀.edge)
    {β : g₀ ⟶ f₁ ≫ f₂}
    (hβ : β = (eqToHom (congrArg HoPoint.mk hg₀L.symm) ≫
      bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) :))
    (i₀ : Fr ≅ f₀) (γ : g ≅ g₀) (θ : f₁ ≫ f₂ ⟶ f₁ ≫ f₂) [IsIso θ] (adj₂ : f₂ ⊣ f₁)
    (hlow : (HoPoint.edgeHom (p := Fr.point) (q := g.point) _ hfl hgl : Fr ⟶ g) ≫ γ.hom =
      i₀.hom ≫ (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) _ hf₀ hg₀ : f₀ ⟶ g₀))
    (hup : γ.inv ≫ (HoPoint.edgeHom (p := g.point) (q := Fr.point) _ hgu hfu : g ⟶ Fr) ≫
        (idleIso Fr hfx).hom = β ≫ θ ≫ adj₂.counit)
    (hone : adjU.unit ≫ θ ≫ adj₂.counit = 𝟙 _)
    (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
        (R.pt (FinTensorCat.vect k))) :
    SSet.π₀.mk ((G.app _).app (op ⦋0⦌) sphereMember) = SSet.π₀.mk (pointCell π 1 1) := by
  obtain ⟨w', φ', hφ', hw', harr⟩ := exists_cells_of_bracket (f := f₀) (g := g₀) h₁.symm h₂.symm
    (hf₀.symm.trans (congrArg HoArrow.src hw).symm) hg₀L.symm w φ hφ
  have hK : w' = (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) _ hf₀ hg₀ : f₀ ⟶ g₀) :=
    HoPoint.arrow_injective ((harr.trans hw).trans (HoPoint.arrow_edgeHom _ _ _).symm)
  have hβ' : β = (isoOfCell (rowComp h₁.symm h₂.symm hg₀L)).hom :=
    hβ.trans (isoOfCell_rowComp_hom h₁.symm h₂.symm hg₀L).symm
  subst hβ' hK
  obtain ⟨qd, -, -, qb, -, -, hcomp⟩ := exists_sides_of_frames hC adjU (φ := φ') hw' i₀ γ
    (θ := θ) (idleIso Fr hfx) hlow hup hone
  have : IsIso (qb.hom ≫ qd.inv) := inferInstance
  have hq : qd.inv ≫ qb.hom = 𝟙 Fr :=
    (congrArg (qd.inv ≫ ·) (((Iso.comp_inv_eq qd).1
      (eq_id_of_isIso_conjugate hι e₀ (qb.hom ≫ qd.inv))).trans (Category.id_comp _))).trans
      qd.inv_hom_id
  let t := (G.app (Local.Index.mk 1 (cellIndex 1 2))).app (op ⦋0⦌) sphereTriangle
  have hface : ∀ j : Fin 3, ((diagramCells (model (D ⋙ truncation 2 1)) _⦋1⦌).δ j).app (op ⦋0⦌) t =
      (G.app _).app (op ⦋0⦌) (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.δ j))).app (op ⦋0⦌) sphereTriangle) := fun j ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality _) (op ⦋0⦌)) sphereTriangle).symm
  exact (congrArg SSet.π₀.mk (hface 1)).symm.trans
    (π₀_mk_closedRow_eq_pointCell (Local.isSymmetricMonoidalComplete_curry_model hC) π t
      (((orientedMembers h 1).imageAt_fst_eq_value zl).trans
        ((congrArg ((G.app _).app (op ⦋0⦌)) (hzl.trans map_sphereTriangle_two.symm)).trans
          (hface 2).symm))
      (((orientedMembers h 1).imageAt_fst_eq_value zu).trans
        ((congrArg ((G.app _).app (op ⦋0⦌)) (hzu.trans map_sphereTriangle_zero.symm)).trans
          (hface 0).symm))
      hfl hgl hgu hfu hfx (hcomp.trans hq))

end FusionFieldTheory.Extension

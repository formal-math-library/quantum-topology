/-
The two sides in the frame of the selected boundary are pure and inverse.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedRows

/-!
# Pure inverse sides

Let the pinned square over the minimum be a unit of the short edges of the selected boundary up to
an invertible cell, and let the squares over the two sides be joined to it and to a moved counit
as in `FusionFieldTheory.Extension.exists_selectedFrames`, the moved counit closing the unit to
the identity. Then the classes of the sides in a part are pure and compose to an identity.

## Main results

* `FusionFieldTheory.Extension.isoOfCell_rowComp_hom`: the comparison of a row as a bracket.
* `FusionFieldTheory.Extension.isPure_and_comp_eq_id_of_frames`: **pure inverse sides.**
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

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FusionFieldTheory.Extension

/-- The comparison of a row as a cell of 1-cells is the bracket after the long side. -/
theorem isoOfCell_rowComp_hom {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h} {f : a ⟶ b}
    {g : b ⟶ c} {l : a ⟶ c} {L : levelPoint W 2} (hf : edgeOf W L 0 1 = f.edge)
    (hg : edgeOf W L 1 2 = g.edge) (hl : edgeOf W L 0 2 = l.edge) :
    (isoOfCell (rowComp hf hg hl)).hom = (eqToHom (congrArg HoPoint.mk hl.symm) ≫
      bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk hf)) (eqToHom (congrArg HoPoint.mk hg)) :) := by
  rw [rowComp]
  rfl

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D) {Fc : Set (EdgeClasses A)}
  (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}
  (R : TCReading k (LabelBicat hN oneLabel)) {E : FinTensorCat.{0, 0, 1} k}
  {M : FinBimodCat k (FinTensorCat.vect k) E}
  (hR : ∀ s t : M ⟶ M, HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
    (modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two s) (R.two t) ↔ Nontrivial (s ⟶ t))
  {v : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom v)

include P hD hFc hι hR in
/-- **Pure inverse sides.** -/
theorem isPure_and_comp_eq_id_of_frames {o : (D.obj oneLabel).Obj}
    {u' v' : ((D.obj oneLabel).homSpace o o).Obj}
    {d : (((D.obj oneLabel).homSpace o o).homSpace u' v').Obj}
    {b₀ : (((D.obj oneLabel).homSpace o o).homSpace v' u').Obj}
    {p₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    {kl kb : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hkl : imageAt (pinnedι _) kl = (G.app _).app (op ⦋0⦌) lowerMember)
    (hkb : imageAt (pinnedι _) kb = (G.app _).app (op ⦋0⦌) upperMember)
    (hp₀ : imageAt (pinnedι _) p₀ = pointCell π 0 0)
    (hm₀ : markOf (pinnedMark _) p₀ = mapPoint (Bridge.cellsMap 1
      ((toModel (D ⋙ truncation 2 1)).app oneLabel)) (labelMark o))
    (hcl : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
      (op ⦋0⦌) kl = (idleColumn p₀, idleColumn p₀))
    (hcb : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
      (op ⦋0⦌) kb = (idleColumn p₀, idleColumn p₀))
    {U V U' V' : HoPoint ((isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
      oneLabel).isPinned.segal 1)}
    (iu : U ≅ U') (iv : V ≅ V') (x : U' ⟶ V') (y : V' ⟶ U')
    (hx : HoPoint.arrow x = (labelArrow D (appendObj ⦋0⦌ _ d)).map
      ((pinnedMap (Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel))).app (op ⦋1⦌)))
    (hy : HoPoint.arrow y = (labelArrow D (appendObj ⦋0⦌ _ b₀)).map
      ((pinnedMap (Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel))).app (op ⦋1⦌)))
    (hxl : HoPoint.arrow (iu.hom ≫ x ≫ iv.inv) = HoArrow.ofEdge kl)
    (hyb : HoPoint.arrow (iv.hom ≫ y ≫ iu.inv) = HoArrow.ofEdge kb)
    {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    {zl zu zk : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hzl : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl = lowerMember)
    (hzu : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu = upperMember)
    (hlv : ∀ j : Fin 2,
      columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) =
        idleColumn (pinPoint (pointCell π 0 0)))
    (huv : ∀ j : Fin 2,
      columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) =
        idleColumn (pinPoint (pointCell π 0 0)))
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
        (R.pt (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b) (R.pt E))
    (i : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
        (e₀.hom ≫ R.one M) ≫ e₁.inv)
    (hl : ∀ {Y : M ⟶ M} (τ : 𝟙 M ⟶ Y), τ ≠ 0 → IsSplitMono τ) :
    Boundary.IsPure (hoCat.mk d) ∧ Boundary.IsPure (hoCat.mk b₀) ∧
      hoCat.homMk d ≫ hoCat.homMk b₀ = 𝟙 _ := by
  obtain ⟨w', φ', hφ', hw', harr⟩ := exists_cells_of_bracket (f := f₀) (g := g₀) h₁.symm h₂.symm
    (hf₀.symm.trans (congrArg HoArrow.src hw).symm) hg₀L.symm w φ hφ
  let K₀ : f₀ ⟶ g₀ := HoPoint.edgeHom (p := f₀.point) (q := g₀.point) _ hf₀ hg₀
  have hK : w' = K₀ := HoPoint.arrow_injective
    ((harr.trans hw).trans (HoPoint.arrow_edgeHom _ _ _).symm)
  have hβ' : β = (isoOfCell (rowComp h₁.symm h₂.symm hg₀L)).hom :=
    hβ.trans (isoOfCell_rowComp_hom h₁.symm h₂.symm hg₀L).symm
  subst hβ' hK
  obtain ⟨qd, pd, pb, qb, hd, hb, hcomp⟩ := exists_sides_of_frames hC adjU (φ := φ') hw' i₀ γ
    (θ := θ) (idleIso Fr hfx) hlow hup hone
  have hcol : ∀ {K : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) K = (idleColumn p₀, idleColumn p₀) →
      ∀ j : Fin 2, columnAt j K = degenerateColumn 1 p₀ := fun e j ↦ by
    fin_cases j
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  refine isPure_and_comp_eq_id_of_repinned_sides P hD hFc hι R hR
    (q := pinPoint (pointCell π 0 0)) (hp₀.trans (mapPoint_pinnedι_pinPoint _).symm) hm₀
    (kl' := (pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl)
    (kb' := (pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu)
    ?_ ?_ (hcol hcl) (hcol hcb) hlv huv iu iv x y hx hy hxl hyb
    ((markOf_pinPoint _).trans ha.symm) hfl hgl hgu hfu rfl rfl adjU adj₂ qd pd hd pb qb hb hcomp
    e₀ e₁ i hl
  · exact hkl.trans (((congrArg ((G.app _).app (op ⦋0⦌)) hzl.symm).trans
      ((orientedMembers h 1).imageAt_fst_eq_value zl).symm))
  · exact hkb.trans (((congrArg ((G.app _).app (op ⦋0⦌)) hzu.symm).trans
      ((orientedMembers h 1).imageAt_fst_eq_value zu).symm))

end FusionFieldTheory.Extension

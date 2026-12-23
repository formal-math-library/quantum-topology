/-
The lowered classes of the selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# The lowered classes of the selected point

At the selected point the square undoes the idle comparison to the unit of the short edges. So the
edge lowered from the values of the lifts on the two short arcs of the cap carries, up to one
comparison, the unit followed by the first half of the circle, and the value on the second short
arc is that comparison undone followed by the second half.

## Main results

* `FusionFieldTheory.SelectedPointData.idle_squareCell`: **the square is the unit.**
* `FusionFieldTheory.SelectedPointData.exists_loweredClasses`: **the two classes.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex pinned mapSpace decalage pairIndex
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open HigherBord Canon.Bordism CobordismLow TensorCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open Canon (mapSpace)
open CobordismGeneral.Values (planeVertex planeCap planeCapBoundary)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels lifts proj readCell pairIndex lineIndex)
open FusionFieldTheory.CircleValue (powerAt unitVertices headCell exactPoint cellMap curves)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open FusionFieldTheory.Extension
open SimplexCategory (σ δ const)
open scoped Bicategory

noncomputable section

universe w₂ v₂ u₂

namespace FusionFieldTheory

/-- A composite through an invertible comparison, regrouped at the composite of the middle
edges. -/
theorem lowered_regroup {B : Type u₂} [Bicategory.{w₂, v₂} B] {e a b : B} {Fa : e ⟶ a} {f R : a ⟶ b}
    {g : b ⟶ a} {F₁ : e ⟶ b} {E : e ⟶ a} (u : 𝟙 a ⟶ f ≫ g) (cf : f ⟶ R) (cg : R ≫ g ⟶ 𝟙 a)
    (w : Fa ≫ R ≅ F₁) (T : F₁ ≫ g ≅ E) {k₀ : Fa ⟶ E} {k : E ⟶ Fa}
    (h₀ : k₀ = (Bicategory.rightUnitor Fa).inv ≫ Fa ◁ u ≫ (α_ Fa f g).inv ≫
      (Fa ◁ cf ≫ w.hom) ▷ g ≫ T.hom)
    (h : w.inv ▷ g ≫ (α_ Fa R g).hom ≫ Fa ◁ cg ≫ (Bicategory.rightUnitor Fa).hom = T.hom ≫ k) :
    ∃ J : Fa ≫ R ≫ g ≅ E,
      k₀ = (Bicategory.rightUnitor Fa).inv ≫ Fa ◁ (u ≫ cf ▷ g) ≫ J.hom ∧
      k = J.inv ≫ Fa ◁ cg ≫ (Bicategory.rightUnitor Fa).hom := by
  refine ⟨(α_ Fa R g).symm ≪≫ Bicategory.whiskerRightIso w g ≪≫ T, ?_, ?_⟩
  · rw [h₀, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
    simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.associator_inv_naturality_middle_assoc]
  · simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerRightIso_inv, h,
      Iso.inv_hom_id_assoc]

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {Fc : Set (Dualizable.EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)

set_option backward.isDefEq.respectTransparency false in
include hι in
/-- **The square is the unit.** The square undoing the idle comparison, read between the short
edges, is the unit of their adjunction. -/
theorem SelectedPointData.idle_squareCell :
    (idleIso S.bottom S.bottom_edge).inv ≫ S.squareCell ≫
      (isoOfCell (Extension.rowComp h₁.symm h₂.symm S.long_edge.symm)).hom = S.adjU.unit := by
  obtain ⟨φ, hφ, hcell⟩ := S.cell_unit
  obtain ⟨w', φ', hφ', hw', harr⟩ := exists_cells_of_bracket (f := S.bottom) (g := S.long) h₁.symm
    h₂.symm (S.bottom_edge.trans (DimensionTwo.DualPart.edgeOf_self _).symm) S.long_edge S.cell φ
    hcell
  have hw : S.squareCell = w' :=
    HoPoint.arrow_injective (S.squareCell_arrow.trans (harr.trans S.cell_arrow).symm)
  rw [hw, hw', ← Category.assoc,
    Extension.eq_id_of_isIso_conjugate hι (R := S.cap.reading) S.e₀
      ((idleIso S.bottom S.bottom_edge).inv ≫ φ'), Category.id_comp]

set_option maxHeartbeats 800000 in
-- The clauses are long types.
set_option backward.isDefEq.respectTransparency false in
include hι in
/-- **The two classes.** From values of the lifts on the two short arcs of the cap: exact squares
out of and into a lowered edge, of classes the unit followed by the first half and the second half
through one comparison, and the cells of the two edges over them. -/
theorem SelectedPointData.exists_loweredClasses
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
      (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g)))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj B)
    {q : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    {e : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {Fa : e ⟶ a}
    {F₁ : e ⟶ b} {R₁ : a ⟶ b} (w : Fa ≫ R₁ ≅ F₁) (cf : f₁ ⟶ R₁) (cg : R₁ ≫ f₂ ⟶ 𝟙 a)
    (hq : imageAt (pinnedι _) q = headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (headCell 1 0 0)) 0)
    (hVf : IsRowValue (S.lifting.collapsed ≫ Functor.whiskerLeft (onLevels shiftLevels)
        (powerAt S.lifting.base (model (D ⋙ truncation 2 1)))) q
      (cutsAt (δ (2 : Fin 3)) (topCurve CircleValue.collapse planeVertex)) (Fa ◁ cf ≫ w.hom))
    (hVg : IsRowValue (S.lifting.collapsed ≫ Functor.whiskerLeft (onLevels shiftLevels)
        (powerAt S.lifting.base (model (D ⋙ truncation 2 1)))) q
      (cutsAt (δ (0 : Fin 3)) (topCurve CircleValue.collapse planeVertex))
      (w.inv ▷ f₂ ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (Bicategory.rightUnitor Fa).hom)) :
    let K := topCurve (𝟙 curves) planeVertex
    let W := S.lifting.collapsed ≫ Functor.whiskerLeft (onLevels shiftLevels)
      (powerAt S.lifting.base (model (D ⋙ truncation 2 1)))
    let Z := pinned (labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ))
    let pushed := fun i j => S.lifting.pushedBox (SSet.const S.lifting.base : Δ[0] ⟶ _) ρ i j
    ∃ (E : e ⟶ a) (J : Fa ≫ R₁ ≫ f₂ ≅ E) (k₀ k : ((Z _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (hs : edgeSource (Z _⦋1⦌) k₀ = Fa.edge) (ht : edgeTarget (Z _⦋1⦌) k₀ = E.edge)
      (hs' : edgeSource (Z _⦋1⦌) k = E.edge) (ht' : edgeTarget (Z _⦋1⦌) k = Fa.edge)
      (Θ : ((labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ) _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (τ : ((labelCells (model (D ⋙ truncation 2 1)) (1 : ℕ) _⦋1⦌) _⦋2⦌) _⦋0⦌)
      (cc : Codiagonal.CubeCells B 1 Δ[0]),
      (∀ i, columnAt i k₀ = degenerateColumn 1 (![q, pinPoint (pointCell π 0 0)] i)) ∧
      IsPinnedBox W (a := 0) (b := 1) k
        (cutsAt (σ (1 : Fin 2)) (cutsAt (δ (0 : Fin 3)) ((CircleValue.collapse.app _).app
          (op ⦋0⦌) K))) ![q, endOf f₂.edge] ∧
      (HoPoint.edgeHom (p := Fa.point) (q := E.point) k₀ hs ht : Fa ⟶ E) =
        (Bicategory.rightUnitor Fa).inv ≫ Fa ◁ (S.adjU.unit ≫ cf ▷ f₂) ≫ J.hom ∧
      (HoPoint.edgeHom (p := E.point) (q := Fa.point) k hs' ht' : E ⟶ Fa) =
        J.inv ≫ Fa ◁ cg ≫ (Bicategory.rightUnitor Fa).hom ∧
      cc.cube = readCell (q := shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌)) (𝟙 ⦋2⦌) (𝟙 ⦋1⦌)
        (SSet.const ((ρ.app (Index.mk 1 (cellIndex 2 1))).app (op ⦋0⦌) Θ)) ∧
      cc.triangle = readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋2⦌)
        (SSet.const ((ρ.app (Index.mk 1 (cellIndex 1 2))).app (op ⦋0⦌) τ)) ∧
      cc.point = exactPoint ρ pp ∧
      faceAt (δ (0 : Fin 3)) Θ = imageAt (pinnedι _) S.square ∧
      rowAt (const ⦋0⦌ ⦋1⦌ 0) Θ = mapPoint (pinnedι _) (triangleOf _ Fa.edge 0 1 1) ∧
      (SSet.const ((ρ.app (Index.mk 1 (cellIndex 2 1))).app (op ⦋0⦌) Θ) : Δ[0] ⟶ _) ≫
          (Functor.uncurry.obj B).map (cellMap 1 (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ 1)) =
        pushed 1 0 (cutsAt (σ (0 : Fin 2)) (cutsAt (δ (1 : Fin 3)) K)) ∧
      (SSet.const ((ρ.app (Index.mk 1 (cellIndex 1 2))).app (op ⦋0⦌) τ) : Δ[0] ⟶ _) ≫
          (Functor.uncurry.obj B).map (cellMap 1 (𝟙 ⦋1⦌) (δ (0 : Fin 3))) = pushed 0 1 K ∧
      rowAt (δ (1 : Fin 3)) τ = imageAt (pinnedι _) k₀ ∧
      rowAt (δ (2 : Fin 3)) τ = faceAt (δ (1 : Fin 3)) Θ := by
  intro K W Z pushed
  have hid : Functor.whiskerLeft forgetLast (𝟙 curves) ≫ strictHom u = strictHom u := by
    simp
  obtain ⟨E, T', k₀, hs, ht, Θ, τ, cc, hc, hβ, hcase, rest⟩ :=
    S.lifting.exists_loweredCubeCells ρ hC S.lifting.base hq K
      (hL.trans (curveCells_topCurve (𝟙 curves) hcut hid planeVertex).symm)
      (f := f₁) (g := f₂) (bottom := S.bottom) (long := S.long) h₁.symm h₂.symm S.long_edge.symm
      hVf (x₀ := pinPoint (pointCell π 0 0)) S.bottom_edge S.square
      (fun i => by
        fin_cases i
        exacts [congrArg Prod.fst S.square_columns, congrArg Prod.snd S.square_columns])
      S.squareCell S.squareCell_arrow
  obtain ⟨k, hs', ht', hbox, hk⟩ := hcase hVg
  rw [S.idle_squareCell hι] at hβ
  obtain ⟨J, hJ₀, hJ⟩ := lowered_regroup S.adjU.unit cf cg w T' hβ hk
  exact ⟨E, J, k₀, k, hs, ht, hs', ht', Θ, τ, cc, hc, hbox, hJ₀, hJ, rest⟩

end FusionFieldTheory

end

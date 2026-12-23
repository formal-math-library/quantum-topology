/-
The exact cubes of the family of lifts as families of cells over the parameters.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyCurves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedCubes
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionMoved

/-!
# Exact cubes of the family of lifts

A point of a power by parameters is a family of points over the parameters. So the exact cube of
the collapsed family of lifts over a square, pushed along a map of the model and restricted along
a map of parameters on which the value of the family undoes the square, is a slab and a triangle of
squares of families whose rows are exactly the boxes of the lifts with exact boxes and whose
columns are constant.

## Main definitions

* `FusionFieldTheory.Extension.powerFamilyAt`: the family of a point of a power.

## Main results

* `FusionFieldTheory.Extension.lift_uncurryFamily`: the values of a family.
* `FusionFieldTheory.LiftFamily.exists_squareFamilies`: **the exact cube as families.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat hiding cellIndex pinned decalage pairIndex
open HigherCat.Bridge
open HigherBord CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lifts proj
  pointIndex lineIndex)
open FusionFieldTheory.BicatCoslice
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{0}} {K S : SSet.{0}} {A B : SSet.{0}}

/-- The family of a point of a power. -/
def powerFamilyAt (v : ((ihom K).obj A) _⦋0⦌) : K ⟶ A :=
  lift (𝟙 K) (SSet.const v) ≫ (ihom.ev K).app A

/-- The family of an image is the family followed by the map. -/
theorem powerFamilyAt_map (f : A ⟶ B) (v : ((ihom K).obj A) _⦋0⦌) :
    powerFamilyAt (((ihom K).map f).app (op ⦋0⦌) v) = powerFamilyAt v ≫ f := by
  rw [powerFamilyAt, powerFamilyAt, Category.assoc, show (ihom.ev K).app A ≫ f =
    K ◁ (ihom K).map f ≫ (ihom.ev K).app B from ((ihom.ev K).naturality f).symm, ← Category.assoc,
    lift_whiskerLeft, SSet.const_comp]

/-- The family of a restriction is the restricted family. -/
theorem powerFamilyAt_pre (π : K ⟶ S) (v : ((ihom S).obj A) _⦋0⦌) :
    powerFamilyAt (((pre π).app A).app (op ⦋0⦌) v) = π ≫ powerFamilyAt v := by
  rw [powerFamilyAt, powerFamilyAt, ← SSet.const_comp v ((pre π).app A), ← lift_whiskerLeft,
    Category.assoc, id_tensor_pre_app_comp_ev, ← Category.assoc, lift_whiskerRight,
    Category.id_comp, ← Category.assoc π, comp_lift, Category.comp_id, SSet.comp_const]

/-- A constant of a power is the constant family. -/
theorem powerFamilyAt_constPower (T : J ⥤ SSet.{0}) {d : J} (a : (T.obj d) _⦋0⦌) :
    powerFamilyAt (((constPower T K).app d).app (op ⦋0⦌) a) = SSet.const a := by
  rw [powerFamilyAt, ← SSet.const_comp a ((constPower T K).app d), ← lift_whiskerLeft,
    Category.assoc,
    ← uncurry_eq, show (constPower T K).app d = curry (snd K (T.obj d)) from rfl, uncurry_curry,
    lift_snd]

/-- **The values of a family of a map into a power.** -/
theorem lift_uncurryFamily (V : X ⟶ Y ⋙ ihom K) {d : J} (y : (X.obj d) _⦋0⦌) :
    lift (SSet.const y) (𝟙 K) ≫ (uncurryFamily V).app d =
      powerFamilyAt ((V.app d).app (op ⦋0⦌) y) := by
  rw [powerFamilyAt, ← SSet.const_comp y (V.app d), ← lift_whiskerLeft, Category.assoc,
    ← uncurry_eq]
  change lift _ _ ≫ (β_ (X.obj d) K).hom ≫ _ = _
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, braiding_hom_fst, lift_snd, lift_fst])
    (by rw [Category.assoc, braiding_hom_snd, lift_fst, lift_snd]))

/-- 2-morphisms equal after a map of targets are equal after its composites. -/
theorem targetMap_map₂_eq_of_comp {C C' C'' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {hC' : IsSymmetricMonoidalComplete C'}
    {hC'' : IsSymmetricMonoidalComplete C''} {F : C ⟶ C'} {F' : C' ⟶ C''} {H : C ⟶ C''}
    (e : F ≫ F' = H) {a b : LabelBicat hC oneLabel} {f g : a ⟶ b} {p p' : f ⟶ g}
    (h : (targetMap hC hC' F oneLabel).map₂ p = (targetMap hC hC' F oneLabel).map₂ p') :
    (targetMap hC hC'' H oneLabel).map₂ p = (targetMap hC hC'' H oneLabel).map₂ p' := by
  subst e
  have e₁ := cellArrowOf_map₂ (hC := hC) (hC' := hC') F p
  have e₂ := cellArrowOf_map₂ (hC := hC) (hC' := hC') F p'
  have h' : (cellArrowOf hC p).map ((targetCellsMap F).app (op ⦋1⦌)) =
      (cellArrowOf hC p').map ((targetCellsMap F).app (op ⦋1⦌)) :=
    e₁.symm.trans ((congrArg (cellArrowOf hC') h).trans e₂)
  have h'' : (cellArrowOf hC p).map ((targetCellsMap (F ≫ F')).app (op ⦋1⦌)) =
      (cellArrowOf hC p').map ((targetCellsMap (F ≫ F')).app (op ⦋1⦌)) := by
    simp only [targetCellsMap, NatTrans.comp_app]
    rw [pinnedMap_cellsMap_comp_app, ← HoArrow.map_map, ← HoArrow.map_map, h']
  exact HoPoint.arrow_injective ((cellArrowOf_map₂ (hC := hC) (hC' := hC'') (F ≫ F') p).trans
    (h''.trans (cellArrowOf_map₂ (hC := hC) (hC' := hC'') (F ≫ F') p').symm))

/-- A curve cut is collapsed as cut. -/
theorem cutsAt_collapse {n n' : SimplexCategory} (θ : n' ⟶ n)
    (y : (CircleValue.curves.obj (lineIndex 1 n)) _⦋0⦌) :
    cutsAt θ ((CircleValue.collapse.app (lineIndex 1 n)).app (op ⦋0⦌) y) =
      (CircleValue.collapse.app (lineIndex 1 n')).app (op ⦋0⦌) (cutsAt θ y) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CircleValue.collapse.naturality (Codiagonal.lineMap 1 θ)) (op ⦋0⦌)) y).symm

end FusionFieldTheory.Extension

namespace FusionFieldTheory.LiftFamily

open FusionFieldTheory.Extension
open FusionFieldTheory.CircleValue (curves joinCurves exactShift shiftedCell cellMap unitVertices
  headCell)

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)
  {K : SSet.{0}} (π : K ⟶ lifts (proj C) (rowsBase u)) (ρ : model C ⟶ Functor.uncurry.obj B)

/-- The box of the lifts restricted and pushed, at a curve. -/
abbrev pushedBox (a b : ℕ) (y : (curves.obj (lineIndex 1 (Codiagonal.join ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    K ⟶ (Functor.uncurry.obj B).obj (Index.mk 1 (cellIndex (a + 1) b)) :=
  π ≫ exactShift ρ LF.joinCells (Index.mk 1 (cellIndex a b)) y ≫
    (Functor.uncurry.obj B).map (shiftedCell 1 a b)

/-- The map of powers which restricts and pushes. -/
abbrev pushPower : model C ⋙ ihom (lifts (proj C) (rowsBase u)) ⟶
    Functor.uncurry.obj B ⋙ ihom K :=
  Functor.whiskerLeft (model C) (pre π) ≫ Functor.whiskerRight ρ (ihom K)

/-- The family of an image in the restricted and pushed power. -/
theorem powerFamilyAt_pushPower {d : Index 2}
    (v : ((ihom (lifts (proj C) (rowsBase u))).obj ((model C).obj d)) _⦋0⦌) :
    powerFamilyAt (((pushPower π ρ).app d).app (op ⦋0⦌) v) = π ≫ powerFamilyAt v ≫ ρ.app d :=
  (powerFamilyAt_map (ρ.app d) _).trans ((congrArg (· ≫ ρ.app d) (powerFamilyAt_pre π v)).trans
    (Category.assoc _ _ _))

/-- **The boxes of the pushed family are those of the lifts with exact boxes.** -/
theorem powerFamilyAt_boxValue (a b : ℕ)
    (y : (curves.obj (lineIndex 1 (Codiagonal.join ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    powerFamilyAt ((boxValue (LF.collapsed ≫ Functor.whiskerLeft _ (pushPower π ρ)) 1 a b).app
        (op ⦋0⦌) ((CircleValue.collapse.app _).app (op ⦋0⦌) y)) =
      LF.pushedBox π ρ a b y := by
  rw [boxValue_whiskerLeft]
  refine (powerFamilyAt_pushPower π ρ _).trans (congrArg (π ≫ ·) ?_)
  refine (congrArg (· ≫ ρ.app _) (powerFamilyAt_map ((model C).map (shiftedCell 1 a b)) _)).trans ?_
  refine (congrArg (fun t => (t ≫ (model C).map _) ≫ ρ.app _) (lift_uncurryFamily
    (X := joinCurves) (Y := onLevels shiftLevels ⋙ model C)
    (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ LF.collapsed)
    (d := Index.mk 1 (cellIndex a b)) y).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ρ.naturality _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _))

set_option maxHeartbeats 800000 in
-- The hypothesis and the nine clauses are long types.
/-- **The exact cube as families.** Let a square between a degenerate edge and an edge on which the
collapsed family has a value be undone by the value along the parameters. Then its pushed image is
the face of a slab of families whose ends are the boxes of the lifts at the two curves, closed by a
triangle of squares with constant columns. -/
theorem exists_squareFamilies (hC : IsSymmetricMonoidalComplete C)
    (hB : Canon.IsInjectivelyFibrant (Functor.uncurry.obj B))
    (hBc : IsSymmetricMonoidalComplete (Functor.curry.obj (Functor.uncurry.obj B)))
    {a : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {bottom long : a ⟶ a} {x₀ : levelPoint (pinned (diagramCells (model C))) 0}
    (hbottom : bottom.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x₀)
    (square : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hsquare : ∀ i : Fin 2, columnAt i square = degenerateColumn 1 x₀) (cell : bottom ⟶ long)
    (hcell : cellArrowOf (Local.isSymmetricMonoidalComplete_curry_model hC) cell =
      HoArrow.ofEdge square) :
    let hS := isSymmetricMonoidalComplete_modelPower (lifts (proj C) (rowsBase u)) hC
    let Φ := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hS
      (Functor.curry.map (constPower (model C) (lifts (proj C) (rowsBase u)))) oneLabel
    let T := targetMap hS (isSymmetricMonoidalComplete_modelPower K hC)
      (Functor.curry.map (Functor.whiskerLeft (model C) (pre π))) oneLabel
    ∀ (v : Φ.map long ⟶ 𝟙 (Φ.obj a))
      {q : levelPoint (pinned (diagramCells (model C))) 0}
      (_ : imageAt (pinnedι _) q = headValue
        ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫
          (model C).map (headCell 1 0 0)) 0)
      {e : LabelBicat hS oneLabel} (P : e ⟶ Φ.obj a)
      (κ : (curves.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌),
      IsRowValue LF.collapsed (targetPin (constPower (model C) _) (m := 1) q)
          ((CircleValue.collapse.app _).app (op ⦋0⦌) κ)
          (Bicategory.whiskerLeft P v ≫ (Bicategory.rightUnitor P).hom) →
      T.map₂ (Φ.map₂ (idleIso bottom hbottom).hom ≫ (Φ.mapId a).hom) =
          T.map₂ (Φ.map₂ cell ≫ v) →
      let κ₀ := cutsAt (SimplexCategory.σ (0 : Fin 1))
        (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ)
      let Ub := Functor.uncurry.obj B
      ∃ (Θ : K ⟶ Ub.obj (Index.mk 1 (cellIndex 2 1)))
        (τ : K ⟶ Ub.obj (Index.mk 1 (cellIndex 1 2))),
        Θ ≫ Ub.map (cellMap 1 (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)) =
          LF.pushedBox π ρ 0 0 κ₀ ≫
            Ub.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))) ∧
        Θ ≫ Ub.map (cellMap 1 (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) =
          SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) square)) ∧
        Θ ≫ Ub.map (cellMap 1 (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) =
          LF.pushedBox π ρ 1 0 (cutsAt (SimplexCategory.σ (0 : Fin 2)) κ₀) ∧
        Θ ≫ Ub.map (cellMap 1 (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) =
          LF.pushedBox π ρ 1 0 (cutsAt (SimplexCategory.σ (0 : Fin 2)) κ) ∧
        τ ≫ Ub.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))) =
          Θ ≫ Ub.map (cellMap 1 (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ∧
        τ ≫ Ub.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3))) =
          LF.pushedBox π ρ 0 1 (cutsAt (SimplexCategory.σ (1 : Fin 2)) κ) ∧
        τ ≫ Ub.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))) =
          LF.pushedBox π ρ 0 1 (cutsAt (SimplexCategory.σ (1 : Fin 2)) κ₀) ∧
        τ ≫ Ub.map (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋2⦌)) =
          SSet.const ((ρ.app _).app (op ⦋0⦌) (headValue
            ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫
              (model C).map (headCell 1 0 0)) 0)) ≫
            Ub.map (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)) ∧
        τ ≫ Ub.map (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋2⦌)) =
          SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) x₀)) ≫
            Ub.map (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)) := by
  intro hS Φ T v q hq e P κ hV hA κ₀ Ub
  let S := lifts (proj C) (rowsBase u)
  let c := constPower (model C) S
  let hM' := CobordismLow.Local.isSymmetricMonoidalComplete_curry_power hB hBc K
  have hhead : ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) S).app
      (Index.mk 1 (cellIndex 0 0)) ≫ (model C ⋙ ihom S).map (headCell 1 0 0)) =
      ((unitVertices C p).app (Index.mk 1 (cellIndex 0 0)) ≫ (model C).map (headCell 1 0 0)) ≫
        c.app (Index.mk 1 (cellIndex 0 0)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (c.naturality (headCell 1 0 0)).symm).trans
      (Category.assoc _ _ _).symm)
  have hW := isStrictBoundary_of_eq LF.collapsedTheory LF.collapsed
    (unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) S) LF.collapsed_head
    LF.collapsed_tail 1
  have hu : imageAt (pinnedι _) (targetPin c (m := 1) q) = headValue
      ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) S).app
        (Index.mk 1 (cellIndex 0 0)) ≫ (model C ⋙ ihom S).map (headCell 1 0 0)) 0 := by
    rw [imageAt_targetPin, hq, hhead]
    rfl
  have hθs : edgeSource (pinned (diagramCells (model C)) _⦋1⦌) square = bottom.edge :=
    (congrArg Sigma.fst hcell).symm
  have hθt : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) square = long.edge :=
    (congrArg (fun w => w.2.1) hcell).symm
  let F := targetMarkMap (Local.isSymmetricMonoidalComplete_curry_model hC) hS
    (Functor.curry.map c) oneLabel
  have hx : (Φ.map bottom).edge = levelMap (SimplexCategory.σ (0 : Fin 1))
      (targetPin c (m := 1) x₀) :=
    (congrArg (mapPoint F.space) hbottom).trans (levelMap_mapPoint F.space _ x₀).symm
  have hθs' : edgeSource (pinned (labelCells (model C ⋙ ihom S) (1 : ℕ)) _⦋1⦌)
      (targetPin c (m := 1) square) = (Φ.map bottom).edge :=
    (edgeSource_map _ square).trans (congrArg _ hθs)
  have hθt' : edgeTarget (pinned (labelCells (model C ⋙ ihom S) (1 : ℕ)) _⦋1⦌)
      (targetPin c (m := 1) square) = (Φ.map long).edge :=
    (edgeTarget_map _ square).trans (congrArg _ hθt)
  have hθ : ∀ i : Fin 2, columnAt i (targetPin c (m := 1) square) =
      degenerateColumn 1 (targetPin c (m := 1) x₀) := fun i =>
    (columnAt_imageAt F.space i square).trans
      ((congrArg (imageAt _) (hsquare i)).trans (rowAt_imageAt F.space _ x₀).symm)
  have hcell' : Φ.map₂ cell =
      (HoPoint.edgeHom (p := (Φ.map bottom).point) (q := (Φ.map long).point)
        (targetPin c (m := 1) square) hθs' hθt' : Φ.map bottom ⟶ Φ.map long) :=
    HoPoint.arrow_injective ((cellArrowOf_map₂ (Functor.curry.map c) cell).trans
      ((congrArg (HoArrow.map _) hcell).trans ((HoArrow.map_ofEdge _ square).trans
        (HoPoint.arrow_edgeHom _ _ _).symm)))
  have hA' : T.map₂ (idleIso (Φ.map bottom) hx).hom = T.map₂
      ((HoPoint.edgeHom (p := (Φ.map bottom).point) (q := (Φ.map long).point)
        (targetPin c (m := 1) square) hθs' hθt' : Φ.map bottom ⟶ Φ.map long) ≫ v) :=
    (congrArg T.map₂ (map₂_idleIso F hbottom).symm).trans
      (hA.trans (congrArg (fun w => T.map₂ (w ≫ v)) hcell'))
  obtain ⟨Θ, τ, h₂, h₁, r₀, r₁, t₂, t₀, t₁, c₀, c₁⟩ := exists_exactCube_of_map (pushPower π ρ)
    (hM' := hM') (CobordismLow.DimensionOne.isInjectivelyFibrant_power K hB) hW hu hx
    (targetPin c (m := 1) square) hθs' hθt' (hθ 0) (hθ 1)
    (κ₀ := cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ((CircleValue.collapse.app _).app (op ⦋0⦌) κ))
    rfl hV (targetMap_map₂_eq_of_comp (hC := hS) (hC'' := hM')
      (F' := Functor.curry.map (Functor.whiskerRight ρ (ihom K)))
      (H := Functor.curry.map (pushPower π ρ)) (Functor.map_comp _ _ _).symm hA')
  simp only [cutsAt_collapse] at h₂ r₀ r₁ t₀ t₁
  refine ⟨powerFamilyAt Θ, powerFamilyAt τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (powerFamilyAt_map _ Θ).symm.trans ((congrArg powerFamilyAt h₂).trans
      ((powerFamilyAt_map _ _).trans (congrArg (· ≫ _) (LF.powerFamilyAt_boxValue π ρ 0 0 _))))
  · refine (powerFamilyAt_map _ Θ).symm.trans ((congrArg powerFamilyAt h₁).trans ?_)
    rw [imageAt_targetPin, imageAt_targetPin]
    exact (powerFamilyAt_pushPower π ρ _).trans ((congrArg (fun t => π ≫ t ≫ _)
      (powerFamilyAt_constPower (model C) _)).trans ((congrArg (π ≫ ·) (SSet.const_comp _ _)).trans
        (SSet.comp_const _ _)))
  · exact (powerFamilyAt_map _ Θ).symm.trans ((congrArg powerFamilyAt r₀).trans
      (LF.powerFamilyAt_boxValue π ρ 1 0 _))
  · exact (powerFamilyAt_map _ Θ).symm.trans ((congrArg powerFamilyAt r₁).trans
      (LF.powerFamilyAt_boxValue π ρ 1 0 _))
  · exact (powerFamilyAt_map _ τ).symm.trans ((congrArg powerFamilyAt t₂).trans
      (powerFamilyAt_map _ Θ))
  · exact (powerFamilyAt_map _ τ).symm.trans ((congrArg powerFamilyAt t₀).trans
      (LF.powerFamilyAt_boxValue π ρ 0 1 _))
  · exact (powerFamilyAt_map _ τ).symm.trans ((congrArg powerFamilyAt t₁).trans
      (LF.powerFamilyAt_boxValue π ρ 0 1 _))
  · refine (powerFamilyAt_map _ τ).symm.trans ((congrArg powerFamilyAt c₀).trans
      ((powerFamilyAt_map _ _).trans (congrArg (· ≫ _) ?_)))
    rw [hhead]
    exact (powerFamilyAt_pushPower π ρ _).trans ((congrArg (fun t => π ≫ t ≫ _)
      (powerFamilyAt_constPower (model C) _)).trans ((congrArg (π ≫ ·) (SSet.const_comp _ _)).trans
        (SSet.comp_const _ _)))
  · refine (powerFamilyAt_map _ τ).symm.trans ((congrArg powerFamilyAt c₁).trans
      ((powerFamilyAt_map _ _).trans (congrArg (· ≫ _) ?_)))
    rw [imageAt_targetPin, imageAt_targetPin]
    exact (powerFamilyAt_pushPower π ρ _).trans ((congrArg (fun t => π ≫ t ≫ _)
      (powerFamilyAt_constPower (model C) _)).trans ((congrArg (π ≫ ·) (SSet.const_comp _ _)).trans
        (SSet.comp_const _ _)))

end FusionFieldTheory.LiftFamily

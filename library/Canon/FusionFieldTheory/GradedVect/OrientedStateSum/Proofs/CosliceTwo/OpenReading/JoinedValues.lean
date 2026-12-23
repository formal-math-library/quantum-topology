/-
Values of chains joined by paths which stand still at the last vertex.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativePaths
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetCartesian
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Values joined by paths

Two values with the same base and head which are joined by paths standing still at the last vertex
are the images of values in the diagram of paths, whose head is that head along the paths.
Evaluation at an end is an equivalence, so the two values have the same dead cells, and circles
which are invertible together, and they have the same last objects.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.IsJoined`: values joined by such paths.
* `FusionFieldTheory.CosliceTwo.SquareValues.IsJoined.isDead_iff`: **the same cells are dead.**
* `FusionFieldTheory.CosliceTwo.SquareValues.IsJoined.isInvertible_circle`: circles stay
  invertible.
* `FusionFieldTheory.CosliceTwo.SquareValues.lastObj_eq_of_base_eq`: last objects depend on the
  base only.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift toUnit)
open FusionFieldTheory.Codiagonal (IsBelow)
open FusionFieldTheory.Handles (IsNullHom)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A cylinder map read on the paths in a space. -/
def pathCylinder {X X' : SSet.{0}} (h : X ⊗ Δ[1] ⟶ X') :
    (ihom Δ[1]).obj X ⊗ Δ[1] ⟶ (ihom Δ[1]).obj X' :=
  curry ((MonoidalCategoryStruct.associator _ _ _).inv ≫ (ihom.ev Δ[1]).app X ▷ Δ[1] ≫ h)

/-- At a vertex of the cylinder it is the map of paths of that vertex of the cylinder. -/
theorem lift_comp_pathCylinder {X X' : SSet.{0}} (h : X ⊗ Δ[1] ⟶ X')
    (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const v) ≫ pathCylinder h =
      (ihom Δ[1]).map (lift (𝟙 X) (SSet.const v) ≫ h) := by
  refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
  rw [uncurry_eq, ihom.ev_naturality]
  simp only [← Category.assoc]
  refine congrArg (· ≫ h) ?_
  ext n x <;> rfl

/-- It commutes with evaluation at an end. -/
theorem pathCylinder_evalVertex {X X' : SSet.{0}} (h : X ⊗ Δ[1] ⟶ X')
    (p : (Δ[1] : SSet.{0}) _⦋0⦌) :
    pathCylinder h ≫ Canon.evalVertex p X' = Canon.evalVertex p X ▷ Δ[1] ≫ h := by
  rw [Canon.comp_evalVertex, pathCylinder, uncurry_curry]
  simp only [← Category.assoc]
  refine congrArg (· ≫ h) ?_
  ext n x <;> rfl

/-- It is natural in both ends. -/
theorem map_comp_pathCylinder {X X' Y Y' : SSet.{0}} (h : X ⊗ Δ[1] ⟶ X') (k : Y ⊗ Δ[1] ⟶ Y')
    (a : X ⟶ Y) (b : X' ⟶ Y') (e : a ▷ Δ[1] ≫ k = h ≫ b) :
    (ihom Δ[1]).map a ▷ Δ[1] ≫ pathCylinder k = pathCylinder h ≫ (ihom Δ[1]).map b := by
  refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_natural_right _ _))
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ihom.ev_naturality,
    comp_whiskerRight_assoc, Category.assoc, Category.assoc]
  exact congrArg
    (fun t ↦ (MonoidalCategoryStruct.associator _ _ _).inv ≫ (ihom.ev Δ[1]).app X ▷ Δ[1] ≫ t) e

/-- 1-morphisms with the same edges are invertible together. -/
theorem isInvertible_of_edge_eq {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b a' b' : MarkedBicat h} (ha : a = a')
    (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (he : f.edge = f'.edge) (hf : IsInvertible f) :
    IsInvertible f' := by
  subst ha hb
  obtain rfl := MarkedArr.ext' he
  exact hf

namespace SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- The head along the paths. -/
def pathHead (V : SquareValues F Y) :
    decalage (firstLine.op ⋙ Canon.pathDiagram Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      firstLine.op ⋙ Canon.pathDiagram Y where
  app a := pathCylinder (V.head.app a)
  naturality _ _ u := map_comp_pathCylinder _ _ _ _ (V.head.naturality u)

/-- Two values with the same base and head, and paths between them which are constant at the
last vertex. -/
structure IsJoined (V V' : SquareValues F Y) : Prop where
  /-- The bases agree. -/
  base : V'.base = V.base
  /-- The heads agree. -/
  head : V'.head = V.head
  /-- The paths. -/
  paths : ∃ G : chainsTimes F ⟶ Canon.pathDiagram Y,
    G ≫ Canon.pathDiagram.eval Y 0 = V.value ∧ G ≫ Canon.pathDiagram.eval Y 1 = V'.value ∧
      atChain 1 F ≫ G = toUnit _ ≫ pointMapOf Y V.base ≫ constPaths Y

/-- Values in the paths, from paths of values. -/
def pathValues (V : SquareValues F Y) (G : chainsTimes F ⟶ Canon.pathDiagram Y)
    (hG : atChain 1 F ≫ G = toUnit _ ≫ pointMapOf Y V.base ≫ constPaths Y) :
    SquareValues F (Canon.pathDiagram Y) where
  value := G
  base := ((constPaths Y).app (op (zeroIndex 2))).app (op ⦋0⦌) V.base
  value_last := hG.trans (congrArg (toUnit _ ≫ ·) (pointMapOf_comp _ _))
  head := V.pathHead
  head_start a := (lift_comp_pathCylinder _ _).trans (congrArg (ihom Δ[1]).map (V.head_start a))
  head_end a := (lift_comp_pathCylinder _ _).trans
    ((congrArg (ihom Δ[1]).map (V.head_end a)).trans ((ihom Δ[1]).map_comp _ _))

/-- Values in the paths are carried by evaluation at an end to values with the same head. -/
theorem isCarried_pathValues (V : SquareValues F Y) (G : chainsTimes F ⟶ Canon.pathDiagram Y)
    (hG : atChain 1 F ≫ G = toUnit _ ≫ pointMapOf Y V.base ≫ constPaths Y)
    {U : SquareValues F Y} (e : Fin 2) (hh : U.head = V.head)
    (hU : G ≫ Canon.pathDiagram.eval Y e = U.value) :
    IsCarried (V.pathValues G hG) U (𝟙 F) (Canon.pathDiagram.eval Y e) :=
  ⟨((congrArg (· ≫ U.value) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _)).trans hU.symm,
    fun a ↦ (congrArg (fun t ↦ _ ▷ Δ[1] ≫ NatTrans.app t a) hh).trans
      (pathCylinder_evalVertex (V.head.app a) _).symm⟩

/-- Values with one base have one last object. -/
theorem lastObj_eq_of_base_eq {hW : IsMarked (pinnedMark (stepSpace Y))} {V V' : SquareValues F Y}
    (h : V'.base = V.base) {N : ℕ} (D : RectangleData F ⦋N⦌) :
    (V'.lastObj D : MarkedBicat hW) = V.lastObj D := by
  have hl : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := SimplexCategory.const_comp _ _ _
  have key : ∀ U : SquareValues F Y,
      markAt (pinnedMark (stepSpace Y)) (U.lastPoint D) 0 =
        (Y.map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op).app (op ⦋0⦌) U.base := fun U ↦
    (U.markAt_rowPoint D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) _ _ _ 0).trans
      ((U.rectValue_congr D hl rfl rfl (isBelow_self _) (isBelow_self _)).trans (U.valueAt_last _))
  exact congrArg MarkedBicat.mk ((key V').trans ((congrArg _ h).trans (key V).symm))

namespace IsJoined

variable {V V' : SquareValues F Y} (hJ : IsJoined V V') (hY : Canon.IsInjectivelyFibrant Y)
  {hr : ∀ a, IsSegalSpace ((stepSpace Y).obj a)}
  {hc : ∀ b, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj b)}

/-- Evaluation of the paths at an end is a weak equivalence of steps. -/
theorem isWeakEquivalence_eval (hY : Canon.IsInjectivelyFibrant Y) (e : Fin 2)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Canon.pathDiagram.eval Y e).app q) :=
  (Bridge.isWeakEquivalence_iff _).1
    (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval (fun d ↦ hY.kanComplex_obj d) e q)

include hY hr hc in
/-- The steps of the paths are Segal. -/
theorem isSegalSpace_paths :
    (∀ a, IsSegalSpace ((stepSpace (Canon.pathDiagram Y)).obj a)) ∧
      ∀ b, IsSegalSpace (stepSpace (Canon.pathDiagram Y) ⋙ (evaluation _ _).obj b) := by
  have hH := Canon.pathDiagram.isInjectivelyFibrant hY
  let ψ := stepSpaceMap (Canon.pathDiagram.eval Y 0)
  exact ⟨fun a ↦ (isSegalSpace_iff_of_isWeakEquivalence (ψ.app a)
      (fun _ ↦ isWeakEquivalence_eval hY 0 _) (fun _ ↦ hH.kanComplex_obj _)
      fun _ ↦ hY.kanComplex_obj _).2 (hr a),
    fun b ↦ (isSegalSpace_iff_of_isWeakEquivalence
      (Functor.whiskerRight ψ ((evaluation _ _).obj b))
      (fun _ ↦ isWeakEquivalence_eval hY 0 _) (fun _ ↦ hH.kanComplex_obj _)
      fun _ ↦ hY.kanComplex_obj _).2 (hc b)⟩

include hY in
/-- Evaluation of the paths at an end is cartesian on edges. -/
theorem isCartesianOnEdges_eval (e : Fin 2) :
    IsCartesianOnEdges (stepSpaceMap (Canon.pathDiagram.eval Y e)) := by
  have hH := Canon.pathDiagram.isInjectivelyFibrant hY
  have kY : ∀ a b, SSet.KanComplex (((stepSpace Y).obj a).obj b) := fun _ _ ↦ hY.kanComplex_obj _
  refine (isCartesianOnEdges_iff_of_square (χ := 𝟙 (stepSpace Y))
    (p := stepSpaceMap (Canon.pathDiagram.eval Y e)) (q := 𝟙 _) rfl
    (fun _ _ ↦ isWeakEquivalence_eval hY e _) (fun _ _ ↦ isWeakEquivalence_id _) kY
    (fun _ _ ↦ hH.kanComplex_obj _) kY kY).2 ?_
  exact isCartesianOnEdges_of_componentInclusion
    (fun _ _ ↦ CobordismLow.DualLink.IsComponentInclusion.of_isIso (𝟙 _)) kY
    fun _ w _ ↦ ⟨w, rfl⟩

include hJ in
/-- Both values are images of values in the paths. -/
theorem exists_pathValues :
    ∃ W : SquareValues F (Canon.pathDiagram Y),
      IsCarried W V (𝟙 F) (Canon.pathDiagram.eval Y 0) ∧
        IsCarried W V' (𝟙 F) (Canon.pathDiagram.eval Y 1) := by
  obtain ⟨G, h₀, h₁, hG⟩ := hJ.paths
  exact ⟨V.pathValues G hG, V.isCarried_pathValues G hG 0 rfl h₀,
    V.isCarried_pathValues G hG 1 hJ.head h₁⟩

include hJ hY in
/-- **Joined values have the same dead cells.** -/
theorem isDead_iff {N : ℕ} (D : RectangleData F ⦋N⦌) (i j : Fin (N + 1)) (hij : i ≤ j) :
    V.IsDead (isMarked_pinned hr hc) D i j hij ↔ V'.IsDead (isMarked_pinned hr hc) D i j hij := by
  obtain ⟨W, h₀, h₁⟩ := hJ.exists_pathValues
  obtain ⟨hr', hc'⟩ := isSegalSpace_paths hY (hr := hr) (hc := hc)
  have key : ∀ (e : Fin 2) (U : SquareValues F Y),
      IsCarried W U (𝟙 F) (Canon.pathDiagram.eval Y e) →
      (U.IsDead (isMarked_pinned hr hc) D i j hij ↔
        W.IsDead (isMarked_pinned hr' hc') D i j hij) := fun e U hU ↦ by
    have : ((pinnedMarkMap (stepSpaceMap (Canon.pathDiagram.eval Y e)) hr' hc' hr
        hc).pseudofunctor.toPrelaxFunctor.mapFunctor (W.circleObj D i)
          (W.lastObj D)).IsEquivalence :=
      isEquivalence_homFunctor_of_isCartesianOnEdges hr' hc' hr hc
        (isCartesianOnEdges_eval hY e) _ _
    exact (W.isDead_map_iff hU D i j hij).trans (IsNullHom.map_iff
      ((pinnedMarkMap (stepSpaceMap (Canon.pathDiagram.eval Y e)) hr' hc' hr
        hc).pseudofunctor.toPrelaxFunctor.mapFunctor (W.circleObj D i) (W.lastObj D)))
  exact (key 0 V h₀).trans (key 1 V' h₁).symm

include hJ hY in
/-- **Circles of joined values are invertible together.** -/
theorem isInvertible_circle {N : ℕ} (D : RectangleData F ⦋N⦌) (i : Fin (N + 1))
    (h : CobordismLow.DimensionTwo.DualPart.IsInvertible
      (V.circleHom D (isMarked_pinned hr hc) i)) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible
      (V'.circleHom D (isMarked_pinned hr hc) i) := by
  obtain ⟨W, h₀, h₁⟩ := hJ.exists_pathValues
  obtain ⟨hr', hc'⟩ := isSegalSpace_paths hY (hr := hr) (hc := hc)
  let G e := pinnedMarkMap (stepSpaceMap (Canon.pathDiagram.eval Y e)) hr' hc' hr hc
  have hEq : ∀ e a b, ((G e).pseudofunctor.toPrelaxFunctor.mapFunctor a b).IsEquivalence :=
    fun e a b ↦ isEquivalence_homFunctor_of_isCartesianOnEdges hr' hc' hr hc
      (isCartesianOnEdges_eval hY e) a b
  refine isInvertible_of_edge_eq (circleObj_map h₁ D i) (lastObj_map h₁ D)
    (edge_circleArr_map h₁ D i i le_rfl) (Dualizable.isInvertible_map (G 1).pseudofunctor
      (@Extension.isInvertible_of_map _ _ _ _ (G 0).pseudofunctor (hEq 0) _ _ _
        (isInvertible_of_edge_eq
          (circleObj_map h₀ D i).symm (lastObj_map h₀ D).symm
          (edge_circleArr_map h₀ D i i le_rfl).symm h)))

end IsJoined

end SquareValues

end FusionFieldTheory.CosliceTwo

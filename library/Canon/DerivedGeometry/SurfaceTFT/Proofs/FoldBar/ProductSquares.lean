import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Existence
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarEdges
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.SquareFamilies
import Canon.Lemmas.InfinityCat.ForgetConservative

/-!
# Squares of exterior products from sheaves on constant tuples

On a stack `Y` the sheaves on the constant tuple of `n + 2` entries act on the maps out of `[n]`
by squares of exterior products.  Their sides are the edges of the two actions on the tuples with
the last or the first entry forgotten, and their value is the sheaf on the tuple of one entry,
moved along the map that tensors all entries.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.productSquares`
* `FieldTheoryResults.SurfaceTFT.productSquares_sides`, `FieldTheoryResults.SurfaceTFT.productSquares_value`
* `FieldTheoryResults.SurfaceTFT.underlyingValue`, `FieldTheoryResults.SurfaceTFT.isEquivalence_underlyingValue`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

section Ends

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F F' : C ⥤ D} {β : F ⟶ F'} {X : C}
  {W Z S' : SSet.{u}} {π : Z ⟶ S'}

/-- If the values of a family of edges are coCartesian, so are the ends of its edges of patterns. -/
theorem isCoCartesianEdge_alongEdge_end
    {c : W ⊗ nerve (Under (F.obj X)) ⟶ (ihom (Δ[1] : SSet.{u})).obj Z}
    (hc : ∀ v, IsCoCartesianEdge π (ihomEdge (c.app _ v)))
    (x : (W ⊗ nerve (Under X) : SSet.{u}) _⦋0⦌) (i : Fin 2) :
    IsCoCartesianEdge π (ihomEdge ((alongEdge β X c ≫ arrowEnd _ i).app _ x)) := by
  match i with
  | 0 =>
    rw [alongEdge_arrowEnd_zero, NatTrans.comp_app_apply]
    exact hc _
  | 1 =>
    rw [alongEdge_arrowEnd_one, NatTrans.comp_app_apply]
    exact hc _

/-- If invertible values of an action along two transformations go to coCartesian edges, so do
the edges between the sources of its edges. -/
theorem isCoCartesianEdge_alongEdge_source [Quasicategory W] {E' : Type u} [Category.{0} E']
    {G G' : D ⥤ E'} {γ : G ⟶ G'} {c : W ⊗ nerve (Under (G.obj (F.obj X))) ⟶ Z}
    (hc : ∀ (y : W _⦋1⦌) (v : (nerve (Under (G.obj (F.obj X)))) _⦋1⦌), W.IsInvertibleEdge y →
      IsCoCartesianEdge π (c.app _ (y, v)))
    (x : (W ⊗ nerve (Under X) : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge π (ihomEdge ((alongEdge β X (alongEdge γ (F.obj X) c) ≫
      (ihom (Δ[1] : SSet.{u})).map (arrowEnd Z 0)).app _ x)) := by
  rw [alongEdge_comp_map]
  refine isCoCartesianEdge_alongEdge (fun y v hy => ?_) x
  rw [alongEdge_arrowEnd_zero]
  exact hc y _ hy

end Ends

/-- Tensoring all entries. -/
abbrev tensorAll : (DeltaN.addMarkedFirst.{u} ⋙ DeltaN.addMarked).op ⟶
    (Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (op (DeltaN.corolla 1)) :=
  NatTrans.op DeltaN.outerInterval

variable {k : Type u} [CommRing k] {S : Prestack k} (Y : PerfectOver S)
  (X : (DeltaN.{u + 1} 1)ᵒᵖ)

/-- The sheaves on the constant tuple with two further entries. -/
abbrev doubleSheaves : SSet.{u + 1} :=
  deltaSheaves Y ((DeltaN.addMarkedFirst.{u + 1} ⋙ DeltaN.addMarked).op.obj X)

/-- The squares, forgetting the first entry and then the last one. -/
abbrev squarePaths : doubleSheaves Y X ⊗ nerve (Under X) ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj
      (associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj Y)))) :=
  alongEdge forgetFirst X (alongEdge forgetLast (DeltaN.addMarkedFirst.op.obj X)
    (deltaAction Y (DeltaN.addMarked.op.obj (DeltaN.addMarkedFirst.op.obj X))))

/-- The edges to the tensor products of all entries. -/
abbrev squareArrow : doubleSheaves Y X ⊗ nerve (Under X) ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj
      (associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj Y))) :=
  alongEdge tensorAll X
    (deltaAction Y ((DeltaN.addMarkedFirst.{u + 1} ⋙ DeltaN.addMarked).op.obj X))

/-- The squares lie over the marked arrows. -/
theorem squarePaths_map : squarePaths Y X ≫ (ihom (Δ[1] : SSet.{u + 1})).map
      ((ihom (Δ[1] : SSet.{u + 1})).map
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y)))) =
    (snd _ _ ≫ nerveMap (Under.forget X)) ≫ NDelta.markedFirstArrow ≫
      (ihom (Δ[1] : SSet.{u + 1})).map NDelta.markedArrow := by
  have h₁ := alongEdge_map_eq (β := forgetLast) (X := DeltaN.addMarkedFirst.op.obj X) (e := 𝟙 _)
    ((deltaAction_proj Y _).trans (congrArg (snd _ _ ≫ ·) (Category.comp_id _).symm))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h₁
  exact (alongEdge_map_eq (β := forgetFirst) (X := X) (e := NDelta.markedArrow) h₁).trans
    (Category.assoc _ _ _).symm

/-- The edges to the products lie over the edges that tensor all entries. -/
theorem squareArrow_map : squareArrow Y X ≫ (ihom (Δ[1] : SSet.{u + 1})).map
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y))) =
    (snd _ _ ≫ nerveMap (Under.forget X)) ≫ NDelta.outerArrow := by
  have h₁ := alongEdge_map_eq (β := tensorAll) (X := X) (e := 𝟙 _)
    ((deltaAction_proj Y _).trans (congrArg (snd _ _ ≫ ·) (Category.comp_id _).symm))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h₁
  exact h₁.trans (Category.assoc _ _ _).symm

/-- The edges of an action along two transformations start at the moved action. -/
theorem alongEdge_alongEdge_arrowEnd_zero {C D E' : Type (u + 1)} [Category.{0} C] [Category.{0} D]
    [Category.{0} E'] {F F' : C ⥤ D} (β : F ⟶ F') {G G' : D ⥤ E'} (γ : G ⟶ G') (x : C)
    {W Z : SSet.{u + 1}} (c : W ⊗ nerve (Under (G.obj (F.obj x))) ⟶ Z) :
    alongEdge β x (alongEdge γ (F.obj x) c) ≫ arrowEnd _ 0 ≫ arrowEnd Z 0 =
      W ◁ nerveMap (Under.post (F ⋙ G)) ≫ c := by
  rw [← Category.assoc, alongEdge_arrowEnd_zero, Category.assoc, alongEdge_arrowEnd_zero,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

/-- The edges to the products start at the corners of the squares. -/
theorem squareArrow_start : squareArrow Y X ≫ arrowEnd _ 0 =
    squarePaths Y X ≫ arrowEnd _ 0 ≫ arrowEnd _ 0 :=
  (alongEdge_arrowEnd_zero _).trans (alongEdge_alongEdge_arrowEnd_zero forgetFirst forgetLast X
    (deltaAction Y (DeltaN.addMarked.op.obj (DeltaN.addMarkedFirst.op.obj X)))).symm

/-- Sheaves on a prestack form a monoidal infinity-category over `Δᵒᵖ`. -/
theorem isDeltaMonoidal_qc (Z : Prestack k) :
    IsDeltaMonoidal 1 (associativeMonoidal (qcProj Z)) :=
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Z
  isDeltaMonoidal_associativeMonoidal _

/-- The edges of the sheaves on constant tuples form squares of exterior products. -/
theorem isSquareData_product : IsSquareData (snd _ _ ≫ nerveMap (Under.forget X))
    (squarePaths Y X) (squareArrow Y X)
    (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y))) := by
  have := quasicategory_sheaves (S := S) ((constantAt Y).obj ((DeltaN.cut 1).obj
    (DeltaN.addMarked.op.obj (DeltaN.addMarkedFirst.op.obj X))))
  exact
    { paths_map := squarePaths_map Y X
      paths_end := isCoCartesianEdge_alongEdge_end
        (isCoCartesianEdge_alongEdge_deltaAction Y forgetLast (DeltaN.addMarkedFirst.op.obj X))
      paths_source := @isCoCartesianEdge_alongEdge_source _ _ _ _ _ _ _ _ _ _ _ _ this _ _ _ _ _ _
        (isCoCartesianEdge_deltaAction Y
          (DeltaN.addMarked.op.obj (DeltaN.addMarkedFirst.op.obj X)))
      arrow_start := squareArrow_start Y X
      arrow_map := squareArrow_map Y X
      arrow := isCoCartesianEdge_alongEdge_deltaAction Y tensorAll X }

/-- **The squares of exterior products of the sheaves on constant tuples.** -/
def productSquares : doubleSheaves Y X ⊗ nerve (Under X) ⟶
    exteriorSquares (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y))) :=
  squareFamily (isSquareData_product Y X) (isDeltaMonoidal_qc _).isCoCartesianFibration

/-- **The sides of the squares are the edges of the two actions.** -/
theorem productSquares_sides :
    productSquares Y X ≫ exteriorSquares.sides _ =
      CartesianMonoidalCategory.lift
        ((sheaves S).map ((constantAt Y).map ((DeltaN.cut 1).map
          (forgetLast.app (DeltaN.addMarkedFirst.op.obj X)))) ▷ _ ≫ rightEdge Y X)
        ((sheaves S).map ((constantAt Y).map ((DeltaN.cut 1).map
          (DeltaN.addMarked.op.map (forgetFirst.app X)))) ▷ _ ≫ leftEdge Y X) := by
  refine (squareFamily_sides _ _).trans (congrArg₂ CartesianMonoidalCategory.lift ?_ ?_)
  · refine (alongEdge_comp_map _ _).trans ?_
    refine (congrArg (alongEdge forgetFirst X) (alongEdge_deltaAction_arrowEnd_one Y forgetLast
      (DeltaN.addMarkedFirst.op.obj X))).trans ?_
    exact (whiskerRight_alongEdge _ _).symm
  · refine (alongEdge_arrowEnd_one _).trans ?_
    refine Eq.trans ?_ (alongEdge_deltaAction_natural Y forgetLast (forgetFirst.app X)).symm
    rfl

/-- **The squares are natural in the object.** -/
theorem productSquares_natural {X' : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ X') :
    (sheaves S).map ((constantAt Y).map ((DeltaN.cut 1).map
        ((DeltaN.addMarkedFirst.{u + 1} ⋙ DeltaN.addMarked).op.map f))) ▷ _ ≫
        productSquares Y X' =
      doubleSheaves Y X ◁ nerveMap (Under.map f) ≫ productSquares Y X := by
  refine exteriorSquares_hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (squareFamily_squaresToPaths _ _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (squareFamily_squaresToPaths _ _)).symm.trans
      (Category.assoc _ _ _).symm)
    refine (whiskerRight_alongEdge _ _).trans ?_
    refine (congrArg (alongEdge forgetFirst X') (alongEdge_deltaAction_natural Y forgetLast
      (DeltaN.addMarkedFirst.op.map f))).trans ?_
    exact (whiskerLeft_alongEdge f _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (squareFamily_squaresToArrows _ _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (squareFamily_squaresToArrows _ _)).symm.trans
      (Category.assoc _ _ _).symm)
    exact alongEdge_deltaAction_natural Y tensorAll f

/-- The sheaves on the tuple of one entry, as sheaves on the stack. -/
def underlyingValue : deltaSheaves Y (op (DeltaN.corolla 1)) ⟶
    (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y))) :
      SSet.{u + 1}) :=
  Subcomplex.lift
    (lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (op (DeltaN.corolla 1)))))) ≫
      deltaAction Y (op (DeltaN.corolla 1)))
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (deltaAction_proj Y _)).trans ((lift_snd_assoc _ _ _).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))))

/-- **The value of the squares tensors all entries.** -/
theorem productSquares_value :
    productSquares Y X ≫ exteriorSquares.value _ =
      (fst _ _ ≫ (sheaves S).map ((constantAt Y).map ((DeltaN.cut 1).map (tensorAll.app X))) ≫
        underlyingValue Y) ≫ (deltaUnderlying 1 _).ι := by
  refine (squareFamily_value _ _).trans ?_
  refine (alongEdge_arrowEnd_one _).trans ?_
  have e : nerveMap (Under.post (X := X)
      ((Functor.const (DeltaN.{u + 1} 1)ᵒᵖ).obj (op (DeltaN.corolla 1)))) =
      SSet.const (nerveEquiv.symm (Under.mk (𝟙 (op (DeltaN.corolla.{u + 1} 1))))) := by
    refine Eq.trans ?_ (nerveMap_const _)
    exact congrArg nerveMap (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)
  have h : nerveMap (Under.post ((Functor.const (DeltaN.{u + 1} 1)ᵒᵖ).obj (op (DeltaN.corolla 1))) ⋙
        Under.map (tensorAll.app X)) =
      SSet.const (nerveEquiv.symm (Under.mk (𝟙 (op (DeltaN.corolla.{u + 1} 1))))) ≫
        nerveMap (Under.map (tensorAll.app X)) :=
    congrArg (· ≫ nerveMap (Under.map (tensorAll.app X))) e
  rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (deltaAction_map Y (tensorAll.app X)).symm).trans ?_
  simp only [underlyingValue, Category.assoc, Subcomplex.lift_ι]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ deltaAction Y _) ?_
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The sheaves on the tuple of one entry are the sheaves on the stack. -/
theorem isEquivalence_underlyingValue : InfinityCat.IsEquivalence (underlyingValue Y) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := animatedAlgebras.quasicategory k
  let P := (simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y)
  let q₀ := qcProj ((PerfectOver.forget S).obj Y)
  let c := (DeltaN.cut.{u + 1} 1).obj (op (DeltaN.corolla 1))
  have := isIso_associativeUnderlying q₀
  have e : underlyingValue Y ≫ associativeUnderlying q₀ =
      constantValue P (simplicialModuleFamilyProj k) (𝟙 c) := by
    refine (cancel_mono (underlying q₀).ι).1 ?_
    refine Eq.trans ?_ (constantValue_ι P (q := simplicialModuleFamilyProj k) (𝟙 c)).symm
    rw [Category.assoc, associativeUnderlying, Subcomplex.lift_ι, ← Category.assoc, underlyingValue,
      Subcomplex.lift_ι, deltaAction, Category.assoc, pullback.lift_fst]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ constantSections P _ c) ?_)
    refine (lift_whiskerLeft _ _ _).trans (congrArg (lift _) ?_)
    refine (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ ?_))
    exact congrArg Under.mk ((DeltaN.cut 1).map_id (op (DeltaN.corolla 1)))
  have := quasicategory_sheaves (S := S) ((constantAt Y).obj c)
  have : Quasicategory (underlying q₀ : SSet.{u + 1}) :=
    (isEquivalence_constantValue_id P hq c).2.1
  have := (isDeltaMonoidal_qc ((PerfectOver.forget S).obj Y)).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal q₀) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  refine InfinityCat.IsEquivalence.of_comp_right (isEquivalence_of_isIso (associativeUnderlying q₀))
      ?_
  rw [e]
  exact isEquivalence_constantValue_id P hq c

end FieldTheoryResults.SurfaceTFT

end

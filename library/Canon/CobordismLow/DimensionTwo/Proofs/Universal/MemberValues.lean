import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoundary
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint

/-!
# The values of the members of a family at their faces

A map out of a diagram, restricted along a family of configurations at one parameter, has at a
face the value at the bordism that the family gives there.  So bordisms in one component give
values in one component, and a box without critical points has an invertible value.

## Main results

* `CobordismLow.DimensionTwo.DualPart.cellValue_member`
* `CobordismLow.DimensionTwo.DualPart.π₀_mk_cellValue_member`
* `CobordismLow.DimensionTwo.DualPart.isIso_ofEdge_cellValue_member`, and `_of_π₀_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.Generation (vertexApp noCriticalSub)
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Z : Local.Diagram 2} {s : LowerSet (Local.Face 1 Local.pairIndex)} {L : SSet.{0}}
  (w : (Local.part s).toDiagram ⋙ tensorRight L ⟶ Y) (t : L _⦋0⦌) (y : (mapSpace Y Z) _⦋0⦌)
  {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}

/-- The value of a member at a face is the value at the bordism over the parameter there. -/
theorem cellValue_member
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s) :
    cellValue ((mapSpace.precomp (Local.insertParam (Local.part s).toDiagram t ≫ w) Z).app
        (op ⦋0⦌) y) α β h =
      (vertexApp y (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌)
        ((w.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) (⟨pairFace α β, h⟩, t)) := by
  refine congrArg (fun q ↦ (y.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) q) ?_
  refine Prod.ext (congrArg (fun q : L _⦋0⦌ ↦ (w.app (Local.Index.mk 1 (cellIndex a b))).app
      (op ⦋0⦌) (⟨pairFace α β, h⟩, q)) ?_)
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  exact (congrArg (fun f ↦ L.map f t) (Subsingleton.elim _ (𝟙 _))).trans
    (ConcreteCategory.congr_hom (L.map_id (op ⦋0⦌)) t)

/-- Bordisms in one component have values in one component: if the members at two parameters
are joined at a face, so are their values there. -/
theorem π₀_mk_cellValue_member
    {h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s}
    {z : (Y.obj (Local.Index.mk 1 (cellIndex a b))) _⦋0⦌}
    (hz : SSet.π₀.mk ((w.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌)
      (⟨pairFace α β, h⟩, t)) = SSet.π₀.mk z) :
    SSet.π₀.mk (cellValue ((mapSpace.precomp (Local.insertParam (Local.part s).toDiagram t ≫ w)
        Z).app (op ⦋0⦌) y) α β h) =
      SSet.π₀.mk ((vertexApp y (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) z) := by
  rw [cellValue_member]
  have e := congrArg (SSet.mapπ₀ (vertexApp y (Local.Index.mk 1 (cellIndex a b)))) hz
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e

/-- A box in the component of one without critical points has an invertible value. -/
theorem isIso_ofEdge_cellValue_member_of_π₀_eq {β : ⦋1⦌ ⟶ ⦋2⦌}
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {h : Local.face (d := Local.Index.mk 1 (cellIndex a 1)) (pairFace α β) ∈ s}
    (g : noCriticalSub.toDiagram ⟶ Y)
    {z : (noCriticalSub.toDiagram.obj (Local.Index.mk 1 (cellIndex a 1))) _⦋0⦌}
    (hz : SSet.π₀.mk ((w.app (Local.Index.mk 1 (cellIndex a 1))).app (op ⦋0⦌)
        (⟨pairFace α β, h⟩, t)) =
      SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex a 1))).app (op ⦋0⦌) z)) :
    (HoArrow.ofEdge (cellValue ((mapSpace.precomp
      (Local.insertParam (Local.part s).toDiagram t ≫ w) Z).app (op ⦋0⦌) y) α β h)).IsIso := by
  let d := Local.Index.mk 1 (cellIndex a 1)
  obtain ⟨c, hc⟩ := Generation.exists_π₀_mk_value_degeneracy g y z
  rw [← π₀_mk_cellValue_member w t y hz] at hc
  let σ' : cellIndex a 1 ⟶ cellIndex a 0 := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋a⦌, SimplexCategory.σ (0 : Fin 1)) :
      ((⦋a⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋0⦌))
  let e : cellIndex a 0 ⟶ (Slices.appendLast.obj (Slices.forgetLast.obj d)).2.unop :=
    fun i ↦ match i with
      | 0 => 𝟙 ⦋a⦌
      | 1 => SimplexCategory.const ⦋0⦌ ⦋0⦌ 0
  have key : Slices.appendLastAdjunction.counit.app d =
      ((𝟙 _, e.op) : Slices.appendLast.obj (Slices.forgetLast.obj d) ⟶
        Local.Index.mk 1 (cellIndex a 0)) ≫ Local.vertexIndex 1 σ' := by
    refine Prod.ext (Category.comp_id _).symm (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    match i with
    | 0 => rfl
    | 1 => exact SimplexCategory.isTerminalZero.hom_ext _ _
  rw [key, Functor.map_comp, NatTrans.comp_app_apply] at hc
  exact Generation.isIso_ofEdge_of_π₀_mk_eq_σ
    (fun m ↦ (isSegalSpace_cells_row hZ (1 : ℕ) (op ⦋a⦌)).kanComplex_obj (op ⦋m⦌)) hc.symm

/-- **A box without critical points has an invertible value.** -/
theorem isIso_ofEdge_cellValue_member {β : ⦋1⦌ ⟶ ⦋2⦌}
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {h : Local.face (d := Local.Index.mk 1 (cellIndex a 1)) (pairFace α β) ∈ s}
    (g : noCriticalSub.toDiagram ⟶ Y)
    {z : (noCriticalSub.toDiagram.obj (Local.Index.mk 1 (cellIndex a 1))) _⦋0⦌}
    (hz : (w.app (Local.Index.mk 1 (cellIndex a 1))).app (op ⦋0⦌) (⟨pairFace α β, h⟩, t) =
      (g.app (Local.Index.mk 1 (cellIndex a 1))).app (op ⦋0⦌) z) :
    (HoArrow.ofEdge (cellValue ((mapSpace.precomp
      (Local.insertParam (Local.part s).toDiagram t ≫ w) Z).app (op ⦋0⦌) y) α β h)).IsIso :=
  isIso_ofEdge_cellValue_member_of_π₀_eq w t y hZ g (congrArg SSet.π₀.mk hz)

end CobordismLow.DimensionTwo.DualPart

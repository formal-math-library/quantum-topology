import Canon.CobordismGeneral.Values.Proofs.LowerUnits.PlanarCells
import Canon.CobordismGeneral.Values.Proofs.LowerUnits.TargetUnits
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.CornerPath
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# Regular members and their degenerate boxes

A plane grid and a curve at the one parameter give members read in the two directions.  Members
at the ends of a path of grids and curves lie in one component.  An edge in the first direction
over which the curve misses the box is idle, a box over which it has no turn is degenerate in the
second direction.

## Main definitions

* `CobordismGeneral.Values.planeMember`: the members.

## Main results

* `CobordismGeneral.Values.π₀_mk_planeMember_app`, `π₀_mk_ofHom_planeMember`: the ends of paths.
* `CobordismGeneral.Values.hasIdleEdge_planeMember`, `exists_degenerateBox_planeMember`.
-/

open CategoryTheory MonoidalCategory Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Generation
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace)
open CobordismLow.Sites (intervalReading)
open scoped Simplicial

noncomputable section

namespace CobordismGeneral.Values

/-- The one simplex of parameters. -/
def pointReading : DimensionOne.SimplexReading (Δ[0] : SSet.{0}) PUnit where
  read _ _ := ContinuousMap.const _ ⟨⟩
  read_map _ _ _ _ := rfl

variable {j c : ℕ} {σ : ℝ} (B₀ : FramingSpace (c + 2) (j + 3))
  (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3))) (hc : c ≤ j + 1) (hσ : |σ| = 1)
  (Q : CriticalData (j + 3) → Prop)

section Members

variable {k : Fin 2 → SimplexCategory} {X : Local.Diagram 2}
  (ρ : X ⟶ Local.corep (Local.Index.mk 1 k)) {D : MovingGrid PUnit fun r ↦ (k r).len}
  {f : ℝ × PUnit → ℝ} (hf : IsSmoothAlongFibres f univ)
  (hρ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsTransverse (faceGrid (k := k) D ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) f)

/-- **The member of a plane grid and a curve.** -/
def planeMember : X ⟶ planeReading j ⋙ (criticalSub Q).toDiagram :=
  Local.insertParam X (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{0}) _⦋0⦌) ≫
    planeMap B₀ tag₀ hc hσ hf ρ hρ pointReading Q

/-- The simplices of a member. -/
theorem planeMember_app {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l) :
    ((((planeMember B₀ tag₀ hc hσ Q ρ hf hρ).app d).app l x).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      cellFamily B₀ tag₀ hc hσ hf (hρ x) (ContinuousMap.const _ ⟨⟩) (a := l.unop) :=
  rfl

variable {Dt : MovingGrid unitInterval fun r ↦ (k r).len} {ft : ℝ × unitInterval → ℝ}
  (hft : IsSmoothAlongFibres ft univ)
  (hρt : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsTransverse (faceGrid (k := k) Dt ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) ft)

/-- At a constant parameter a path of grids and curves gives the member there. -/
theorem planeMap_eq_planeMember {v : unitInterval}
    (hD : ∀ r y, D.lo r y ⟨⟩ = Dt.lo r y v ∧ D.hi r y ⟨⟩ = Dt.hi r y v)
    (he : ∀ Y, f (Y, ⟨⟩) = ft (Y, v)) {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (y : ((X ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
    (hy : ∀ s, edgeParam y.2 s = v) :
    ((planeMap B₀ tag₀ hc hσ hft ρ hρt intervalReading Q).app d).app l y =
      ((planeMember B₀ tag₀ hc hσ Q ρ hf hρ).app d).app l y.1 := by
  refine Subtype.ext (cellFamily_congr B₀ tag₀ hc hσ hft (hρt y.1) _ hf (hρ y.1)
    (ContinuousMap.const _ ⟨⟩) rfl (funext fun r ↦ IntervalFamily.ext
      (funext fun i ↦ funext fun s ↦ ?_) (funext fun i ↦ funext fun s ↦ ?_)) fun Y s ↦ ?_)
  · exact (congrArg (fun t ↦ Dt.lo r _ t) (hy s)).trans (hD r _).1.symm
  · exact (congrArg (fun t ↦ Dt.hi r _ t) (hy s)).trans (hD r _).2.symm
  · exact (he Y).trans (congrArg (fun t ↦ ft (Y, t)) (hy s)).symm

variable {D' : MovingGrid PUnit fun r ↦ (k r).len} {f' : ℝ × PUnit → ℝ}
  (hf' : IsSmoothAlongFibres f' univ)
  (hρ' : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsTransverse (faceGrid (k := k) D' ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) f')
  (hD : ∀ r y, D.lo r y ⟨⟩ = Dt.lo r y 0 ∧ D.hi r y ⟨⟩ = Dt.hi r y 0)
  (he : ∀ Y, f (Y, ⟨⟩) = ft (Y, 0))
  (hD' : ∀ r y, D'.lo r y ⟨⟩ = Dt.lo r y 1 ∧ D'.hi r y ⟨⟩ = Dt.hi r y 1)
  (he' : ∀ Y, f' (Y, ⟨⟩) = ft (Y, 1))

include hD he in
/-- A path starts at the member at zero. -/
theorem ι₀_planeMap (d : Local.Index 2) :
    SSet.ι₀ ≫ (planeMap B₀ tag₀ hc hσ hft ρ hρt intervalReading Q).app d =
      (planeMember B₀ tag₀ hc hσ Q ρ hf hρ).app d :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    planeMap_eq_planeMember B₀ tag₀ hc hσ Q ρ hf hρ hft hρt hD he
      (((SSet.ι₀ : X.obj d ⟶ _).app l x) : ((X ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
      fun s ↦ Subtype.ext (edgeParam_ι₀ x s)

include hD' he' in
/-- It ends at the member at one. -/
theorem ι₁_planeMap (d : Local.Index 2) :
    SSet.ι₁ ≫ (planeMap B₀ tag₀ hc hσ hft ρ hρt intervalReading Q).app d =
      (planeMember B₀ tag₀ hc hσ Q ρ hf' hρ').app d :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    planeMap_eq_planeMember B₀ tag₀ hc hσ Q ρ hf' hρ' hft hρt hD' he'
      (((SSet.ι₁ : X.obj d ⟶ _).app l x) : ((X ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
      fun s ↦ Subtype.ext (edgeParam_ι₁ x s)

include hft hρt hD he hD' he' in
/-- **The values of the members at the ends of a path lie in one component.** -/
theorem π₀_mk_planeMember_app {d : Local.Index 2} (x : (X.obj d) _⦋0⦌) :
    SSet.π₀.mk (((planeMember B₀ tag₀ hc hσ Q ρ hf hρ).app d).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((planeMember B₀ tag₀ hc hσ Q ρ hf' hρ').app d).app (op ⦋0⦌) x) :=
  (IsHomotopic.of_homotopy _ (ι₀_planeMap B₀ tag₀ hc hσ Q ρ hf hρ hft hρt hD he d)
    (ι₁_planeMap B₀ tag₀ hc hσ Q ρ hft hρt hf' hρ' hD' he' d)).π₀_mk_eq x

include hft hρt hD he hD' he' in
/-- **The members at the ends of a path lie in one component.** -/
theorem π₀_mk_ofHom_planeMember :
    SSet.π₀.mk (mapSpace.ofHom (planeMember B₀ tag₀ hc hσ Q ρ hf hρ)) =
      SSet.π₀.mk (mapSpace.ofHom (planeMember B₀ tag₀ hc hσ Q ρ hf' hρ')) :=
  mapSpace.π₀_mk_ofHom_of_homotopy (planeMap B₀ tag₀ hc hσ hft ρ hρt intervalReading Q)
    (ι₀_planeMap B₀ tag₀ hc hσ Q ρ hf hρ hft hρt hD he)
    (ι₁_planeMap B₀ tag₀ hc hσ Q ρ hft hρt hf' hρ' hD' he')

end Members

section Boxes

variable {s : LowerSet (Local.Face 1 Local.pairIndex)}
  {D : MovingGrid PUnit fun r ↦ (Local.pairIndex r).len} {f : ℝ × PUnit → ℝ}
  (hf : IsSmoothAlongFibres f univ)
  (hρ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (x : ((Local.part s).toDiagram.obj d).obj l),
    (colour (k := Local.pairIndex) (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)).isSome →
      IsTransverse (faceGrid (k := Local.pairIndex) D
        (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) f)

/-- **An edge of a member whose box the curve misses is idle.** -/
theorem hasIdleEdge_planeMember (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋0⦌ ⟶ ⦋2⦌) (h)
    (hmiss : ∀ p t, t ∈ (faceGrid (k := Local.pairIndex) D (pairFace α β)).span p →
      1 / 100 ≤ |t 1 - f (t 0, p)|) :
    HasIdleEdge (planeMember B₀ tag₀ hc hσ Q (Local.part s).ι hf hρ) α β h := by
  obtain ⟨x, hx⟩ := exists_degenerate_planeMap B₀ tag₀ hc hσ hf (Local.part s).ι hρ pointReading Q
    (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))))
    (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
        ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))))
    0 (Category.id_comp _) (fun r hr ↦ by
      obtain rfl : r = 1 := by omega
      exact SimplexCategory.isTerminalZero.hom_ext _ _)
    (((Local.insertParam (Local.part s).toDiagram _).app _).app (op ⦋0⦌) ⟨pairFace α β, h⟩)
    fun ho ↦ isTransverse_wholeGrid_of_missed 0 (hρ (l := op ⦋0⦌) ⟨pairFace α β, h⟩ ho) hmiss
  exact ⟨x, hx.symm⟩

/-- **A box of a member over which the curve has no turn is degenerate in the second direction.** -/
theorem exists_degenerateBox_planeMember (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋1⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace α β) ∈ s)
    (hturn : ∀ p t, t ∈ (faceGrid (k := Local.pairIndex) D (pairFace α β)).span p →
      deriv (fun Y ↦ f (Y, p)) (t 0) = 0 → 1 / 100 ≤ |t 1 - f (t 0, p)|) :
    ∃ z, SSet.π₀.mk (((planeMember B₀ tag₀ hc hσ Q (Local.part s).ι hf hρ).app
        (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
      SSet.π₀.mk (((degenerateBoxes (planeReading j ⋙ (criticalSub Q).toDiagram)).app
        (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := by
  let d₀ := (Slices.forgetLast 1 ⋙ Slices.appendLast 1).obj (Local.Index.mk 1 (cellIndex 1 1))
  let θ : d₀.2.unop ⟶ (cellIndex 1 1) := fun i ↦ match i with
    | 0 => 𝟙 (⦋1⦌ : SimplexCategory)
    | 1 => SimplexCategory.δ (0 : Fin 2)
  obtain ⟨x, hx⟩ := exists_degenerate_planeMap B₀ tag₀ hc hσ hf (Local.part s).ι hρ pointReading Q
    ((Slices.appendLastAdjunction 1).counit.app (Local.Index.mk 1 (cellIndex 1 1)))
    (d₀ := d₀) (Prod.mkHom (𝟙 _) θ.op) 1 (Category.id_comp _) (fun r hr ↦ by
      obtain rfl : r = 0 := by omega
      rfl)
    (((Local.insertParam (Local.part s).toDiagram _).app _).app (op ⦋0⦌) ⟨pairFace α β, h⟩)
    fun ho ↦ (hρ (l := op ⦋0⦌) ⟨pairFace α β, h⟩ ho).wholeSecond hturn
  exact ⟨x, hx.symm⟩

end Boxes

end CobordismGeneral.Values

end

import Canon.CobordismProgram.Noncompact.Proofs.Oriented.BaseEvaluation
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.ReversedPairs

/-!
# The caps as a family of discs

A cap has nothing over the intervals at either end of the direction of 1-morphisms, so the caps
over orbits, read backwards, are a family on the shape of a 2-morphism with unital sides.

## Main definitions

* `CobordismProgram.Oriented.cellFamily y hy`: the family of a cell with unital sides.
* `CobordismProgram.Oriented.orbitCapDiscs h`: the family of the caps over orbits.

## Main results

* `CobordismProgram.Oriented.cellFamily_eq`: the cell restricts to the family.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (Index unitIndex)
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (revIndex revMap_of_ne)
open CartesianMonoidalCategory (lift snd)

noncomputable section

namespace CobordismProgram.Oriented

section CellFamily

variable {K : SSet.{0}} {A : Index 2 ⥤ SSet.{0}} (y : paramSets K (⊤ : Subfunctor cellMaps) ⟶ A)

/-- The value of a cell at a map. -/
def cellAt {e : Index 2} (f : cellTop ⟶ e) : K ⟶ A.obj e :=
  lift (SSet.const (Y := discrete.obj ((⊤ : Subfunctor cellMaps).toFunctor.obj e)) ⟨f, trivial⟩)
    (𝟙 K) ≫ y.app e

/-- The value at a composite is moved. -/
theorem cellAt_comp {e e' : Index 2} (f : cellTop ⟶ e) (g : e ⟶ e') :
    cellAt y (f ≫ g) = cellAt y f ≫ A.map g := by
  rw [cellAt, cellAt, Category.assoc, ← y.naturality, ← Category.assoc]
  congr 1

/-- The sides of the direction of 1-morphisms of a cell are unital. -/
abbrev HasUnitalSides : Prop :=
  ∀ (e : Index 2) (u u' : cellTop ⟶ e) (v : Fin 2), u.2 = u'.2 →
    (∀ j, (u.2.unop 0).toOrderHom j = v) → cellAt y u = cellAt y u'

variable {y} (hy : HasUnitalSides y)

include hy in
/-- **The family of a cell with unital sides.** -/
def cellFamily : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ A where
  app w := cellAt y (topHom w)
  naturality w w' f := by
    refine (Category.id_comp _).trans ?_
    show cellAt y (topHom w') = cellAt y (topHom w) ≫ A.map (unitalCellIndex.map f)
    rw [← cellAt_comp]
    obtain ⟨g, e, h | ⟨v, hv, -⟩⟩ := topHom_comp f
    · rw [e, h]
      rfl
    · rw [e]
      obtain ⟨b, ⟨g', a⟩, hw⟩ := w'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
      exact hy _ (topHom (place b (some v))) _ v rfl
        fun j ↦ (topHom_mem_faceMaps b (some v)).2 v rfl j

/-- The cell restricts to its family. -/
theorem cellFamily_eq :
    shapeMap K ⊤ ≫ Functor.whiskerLeft unitalCellIndex y =
      constPoint (onShape ⊤) ≫ cellFamily hy := by
  ext w L z
  rfl

end CellFamily

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells

variable {L : SimplexCategoryᵒᵖ}

/-- **A cap has nothing over an end of the direction of 1-morphisms.** -/
theorem capSimplex_map_congr (x : (frameParams 2).obj L) {e : Index 2}
    (u u' : Index.mk 1 unitIndex ⟶ e) (v : Fin 2) (h : u.2 = u'.2)
    (hv : ∀ j, (u.2.unop 0).toOrderHom j = v) :
    ((fieldBord labelType).map u).app L (capSimplex x) =
      ((fieldBord labelType).map u').app L (capSimplex x) := by
  have empty : ∀ w : Index.mk 1 unitIndex ⟶ e, (∀ j, (w.2.unop 0).toOrderHom j = v) →
      ∀ β p, p ∉ ((capSimplex x).family.reindex (Bridge.toCanonGamma.map w.1).toFun
        (fun i ↦ (w.2.unop i).toOrderHom) (𝟙 _)).part β := fun w hw β p ⟨hbox, γ, _, hp⟩ ↦ by
    obtain ⟨z, -, hz⟩ := (mem_total_capLabelled _ _ _).1
      (mem_iUnion.2 ⟨γ, hp⟩ : (p.1, Canon.TopologicalSimplex.map (𝟙 _) p.2) ∈
        (capSimplex x).family.total)
    have h0 : p.1.2 0 = 0 := (congrArg (fun q : Bordism.Ambient 2 ↦ q.2 0) hz).symm
    obtain ⟨h1, h2⟩ := hbox 0
    simp [IntervalGrid.reindex, IntervalFamily.reindex, capLabelled,
      Patches.IsPlaced.labelled, Patches.IsPlaced.family, MovingGrid.grid, Sites.standardGrid,
      Sites.Exchange.boxGrid, hw, timeParam, h0] at h1 h2
    split_ifs at h1 h2 <;> linarith
  refine (Opens.fieldBord_map_apply u _).trans (Eq.trans ?_ (Opens.fieldBord_map_apply u' _).symm)
  refine StructuredFamily.eq_of_value_eq ?_ fun p hp _ ↦ ?_
  · refine BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩)
    · show (capSimplex x).family.intervals.reindex (fun i ↦ (u.2.unop i).toOrderHom) _ = _
      rw [h]
      rfl
    · exact absurd hp (empty u hv β p)
    · exact absurd hp (empty u' (h ▸ hv) β p)
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact absurd hβ (empty u hv β p)

variable {P : SSet.{0}} [ModObj (extComplex SO₂) P] [IsModHom (extComplex SO₂) (𝟙 P)]
  (h : P ⟶ frameParams 2) [IsModHom (extComplex SO₂) h]

/-- The caps over orbits, read backwards, have unital sides. -/
theorem hasUnitalSides_revCapOrbits : HasUnitalSides (revCapOrbits h) := by
  intro e u u' v hu hv
  ext L z
  induction z using Quot.ind with
  | _ p =>
    refine congrArg (fun c ↦ (PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram P
      (backIndex.obj e)).app L (c, p)) (Subtype.ext ?_)
    refine capSimplex_map_congr (h.app L p) _ _ v ?_ fun j ↦ ?_
    · exact congrArg (fun a ↦ cellTopIso.inv.2 ≫ a)
        (congrArg (fun a : cellTop.2 ⟶ e.2 ↦ (CobordismGeneral.Values.revMap 1 a.unop).op) hu)
    · show (cellTopIso.inv.2.unop 0).toOrderHom
        ((CobordismGeneral.Values.revMap 1 u.2.unop 0).toOrderHom j) = v
      rw [revMap_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
      refine (congrArg (cellTopIso.inv.2.unop 0).toOrderHom (hv j)).trans ?_
      rfl

/-- **The caps over orbits as a family of discs.** -/
def orbitCapDiscs :
    (Functor.const (Ends × UnitalArrowShape)).obj (orbitSSet (extComplex SO₂) P) ⟶
    unitalCellIndex ⋙ backIndex ⋙ PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram P :=
  cellFamily (hasUnitalSides_revCapOrbits h)

end CobordismProgram.Oriented

end

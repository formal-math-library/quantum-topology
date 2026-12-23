/-
The triangle and the square of lifted strict values over an interval.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.TriangleChains
import Canon.FusionFieldTheory.Proofs.RotationSphere.TriangleArrows

/-!
# Lifted values over an interval as arrows of rows

Let `W` be shifted cells, natural in curves, with first column at a point and outer faces exactly
the rows of `φ`. A family of curves over one interval whose ends come from the level at no labels
gives triangles of rows, whose last sides are the values of `φ` on the curves, and squares from
the long sides of the triangles to a constant row. So the values of `φ` on the curves, with any
pins of their ends, carry arrows of pinned rows into one pinned row, and the path of the arrows
is the long side of the triangle along a homotopy which fixes the last side.

## Main definitions

* `FusionFieldTheory.CircleValue.edgeTriangle`, `edgeSquare`: the triangle and the square.

## Main results

* `FusionFieldTheory.CircleValue.exists_lineArrows`: the arrows.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge (pinned pinnedι vertexApp)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex diagramCells labelCells)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels shiftHead shiftTail joinIndex
  joinRight lineIndex lineMap)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- A line read as a row. -/
def rowLine (r a : ℕ) : lineIndex r ⦋a⦌ ⟶ forgetLast.obj (Local.Index.mk r (cellIndex a 0)) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 ⦋a⦌)

/-- The level at no labels into that at one. -/
def emptyLine (a : SimplexCategory) : lineIndex 0 a ⟶ lineIndex 1 a :=
  (SegalGamma.unitHom (1 : ℕ), 𝟙 _)

/-- Lines from the level at no labels are natural in the simplices. -/
theorem emptyLine_lineMap {a b : SimplexCategory} (θ : a ⟶ b) :
    emptyLine b ≫ lineMap 1 θ = lineMap 0 θ ≫ emptyLine a :=
  Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Constant maps out of a point are told apart by their values. -/
theorem const_point_inj {Y : SSet.{0}} {a b : Y _⦋0⦌}
    (h : (SSet.const a : Δ[0] ⟶ Y) = SSet.const b) : a = b := by
  have ha : ∀ c : Y _⦋0⦌, (SSet.const c : Δ[0] ⟶ Y).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = c := fun c ↦ by
    change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c = c
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    rfl
  exact (ha a).symm.trans ((congrArg (fun t : (Δ[0] : SSet.{0}) ⟶ Y ↦ t.app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) h).trans (ha b))

variable {F : Local.Diagram 1} {M : Local.Diagram 2}

/-- Two maps of a diagram before a third. -/
theorem map_map_assoc {a b c : Local.Index 1} (f : a ⟶ b) (g : b ⟶ c) {X : SSet.{0}}
    (h : F.obj c ⟶ X) : F.map f ≫ F.map g ≫ h = F.map (f ≫ g) ≫ h :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (F.map_comp f g).symm)

/-- Two maps of a diagram at a vertex. -/
theorem map_app_app {a b c : Local.Index 1} (f : a ⟶ b) (g : b ⟶ c) (x : (F.obj a) _⦋0⦌) :
    (F.map g).app (op ⦋0⦌) ((F.map f).app (op ⦋0⦌) x) = (F.map (f ≫ g)).app (op ⦋0⦌) x :=
  (ConcreteCategory.congr_hom (congrArg (fun t : F.obj a ⟶ F.obj c ↦ t.app (op ⦋0⦌))
    (F.map_comp f g)) x).symm

variable (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M) {S : SSet.{0}}

/-- The triangle over an interval: the head, then the two vertices. -/
def edgeTriangle (κ : S ⟶ F.obj (lineIndex 1 ⦋1⦌)) : S ⟶ (diagramCells M _⦋2⦌) _⦋0⦌ :=
  κ ≫ F.map (lineMap 1 (SimplexCategory.σ (0 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌)) ≫ shiftedValue W 1 1 0

/-- The square over an interval: from the long side to the end. -/
def edgeSquare (κ : S ⟶ F.obj (lineIndex 1 ⦋1⦌)) : S ⟶ (diagramCells M _⦋1⦌) _⦋1⦌ :=
  κ ≫ F.map (squareIndex 1) ≫ shiftedValue W 1 0 1

variable {W} (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)

/-- The point at the head. -/
def headPoint : ((diagramCells M _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  ((z.app (Local.Index.mk 1 (cellIndex 0 0))) ≫ M.map (headCell 1 0 0)).app (op ⦋0⦌) PUnit.unit

variable (hhead : ∀ d, W.app d ≫ M.map ((NatTrans.prod (𝟙 (𝟭 SegalGamma))
    (NatTrans.op shiftHead)).app d) = toUnit _ ≫ z.app d)
  {φ : forgetLast ⋙ F ⟶ M}
  (htail : W ≫ Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftTail)) M =
    Functor.whiskerRight joinRight F ≫ φ)

include hhead in
/-- The first column of values is constant at the head. -/
theorem shiftedValue_headColumn {T : SSet.{0}} (b : ℕ)
    (σ : T ⟶ F.obj (joinIndex.obj (Local.Index.mk 1 (cellIndex 0 b)))) :
    σ ≫ shiftedValue W 1 0 b ≫ vertexApp (diagramCells M) (op ⦋1⦌) (op ⦋b⦌) (0 : Fin 2) =
      SSet.const (((diagramCells M _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)
        (headPoint z)) := by
  let χ : Local.Index.mk 1 (cellIndex 0 0) ⟶ Local.Index.mk 1 (cellIndex 0 b) :=
    cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)
  have hz : z.app (Local.Index.mk 1 (cellIndex 0 b)) ≫ M.map (headCell 1 0 b) =
      (z.app (Local.Index.mk 1 (cellIndex 0 0)) ≫ M.map (headCell 1 0 0)) ≫ M.map χ := by
    rw [← (Category.id_comp (z.app (Local.Index.mk 1 (cellIndex 0 b)))).symm.trans
      (Category.id_comp _)]
    refine (congrArg (· ≫ _) ((Category.id_comp _).symm.trans (z.naturality χ))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (z.app _ ≫ ·) ?_
    refine (M.map_comp _ _).symm.trans ((congrArg M.map ?_).trans (M.map_comp _ _))
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    · exact (Category.id_comp (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)).trans
        (Category.comp_id (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)).symm
  refine (congrArg (σ ≫ ·) (shiftedValue_head W z hhead 0 b)).trans ?_
  refine (congrArg (fun t ↦ σ ≫ toUnit _ ≫ t) hz).trans ?_
  rw [← Category.assoc, toUnit_unique (σ ≫ toUnit _) (toUnit T)]
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  change (M.map χ).app n ((z.app _ ≫ M.map (headCell 1 0 0)).app n PUnit.unit) = _
  rw [show ((z.app _ ≫ M.map (headCell 1 0 0)).app n) PUnit.unit =
    (M.obj _).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (headPoint z) from
      ConcreteCategory.congr_hom ((z.app _ ≫ M.map (headCell 1 0 0)).naturality
        (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit]
  exact ConcreteCategory.congr_hom ((M.map χ).naturality
    (SimplexCategory.const n.unop ⦋0⦌ 0).op) (headPoint z)

include htail in
/-- The outer faces of values are the rows of `φ`. -/
theorem shiftedValue_outer {T : SSet.{0}} (r a b : ℕ)
    (σ : T ⟶ F.obj (joinIndex.obj (Local.Index.mk r (cellIndex a b)))) :
    σ ≫ shiftedValue W r a b ≫ M.map (cellMap r (SimplexCategory.δ (0 : Fin (a + 2))) (𝟙 ⦋b⦌)) =
      σ ≫ F.map (joinRight.app (Local.Index.mk r (cellIndex a b))) ≫
        φ.app (Local.Index.mk r (cellIndex a b)) := by
  rw [shiftedValue_tail]
  exact congrArg (σ ≫ ·) (congrArg (fun t ↦ NatTrans.app t _) htail)

include htail in
/-- The outer face at a degenerate second index is the degenerate row. -/
theorem shiftedValue_outerPoint {T : SSet.{0}} (r b : ℕ)
    (σ : T ⟶ F.obj (joinIndex.obj (Local.Index.mk r (cellIndex 0 b))))
    {e : (F.obj (lineIndex r ⦋0⦌)) _⦋0⦌}
    (hσ : σ ≫ F.map (joinRight.app (Local.Index.mk r (cellIndex 0 b))) =
      SSet.const e ≫ F.map (rowLine r 0 ≫
        forgetLast.map (cellMap r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)))) :
    σ ≫ shiftedValue W r 0 b ≫ M.map (cellMap r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋b⦌)) =
      SSet.const ((M.map (cellMap r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
        ((φ.app (Local.Index.mk r (cellIndex 0 0))).app (op ⦋0⦌)
          ((F.map (rowLine r 0)).app (op ⦋0⦌) e))) := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by decide,
    shiftedValue_outer htail, ← Category.assoc, hσ, Category.assoc, F.map_comp, Category.assoc]
  refine (congrArg (fun t ↦ SSet.const e ≫ F.map (rowLine r 0) ≫ t) (φ.naturality _)).trans ?_
  rw [← Category.assoc, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.const_comp]

variable (hF : Canon.IsInjectivelyFibrant M)
  (hrows : ∀ a, IsSegalSpace ((diagramCells M).obj a))
  (hS : IsSegalSpace (diagramCells M ⋙ (evaluation _ _).obj (op ⦋0⦌)))
  (hzero : ∀ a : ℕ, HigherCat.IsWeakEquivalence (toUnit (M.obj (Local.Index.mk 0 (cellIndex a 0)))))

include hF hzero in
/-- Over no labels a row is joined to the degenerate row at its end, fixing the end. -/
theorem exists_zeroPath (f : ((labelCells M 0 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ∃ γ : Δ[1] ⟶ (labelCells M 0 _⦋1⦌) _⦋0⦌,
      intervalVertex 0 ≫ γ = SSet.const f ∧
        intervalVertex 1 ≫ γ = SSet.const
          ((((labelCells M 0).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)).app _
            ((endMap M 0 1).app _ f)) ∧
        γ ≫ endMap M 0 1 = SSet.const ((endMap M 0 1).app _ f) := by
  have := fibration_endMap 0 hF 1
  have : ∀ a : ℕ, SSet.KanComplex ((labelCells M 0 _⦋a⦌) _⦋0⦌) := fun a ↦ hF.kanComplex_obj _
  have hw : HigherCat.IsWeakEquivalence (endMap M 0 1) := by
    refine HigherCat.IsWeakEquivalence.of_comp_right (hzero 0) ?_
    exact (toUnit_unique (endMap M 0 1 ≫ toUnit _) (toUnit _)) ▸ hzero 1
  let z₁ := (endMap M 0 1).app _ f
  let g := (((labelCells M 0).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)).app _ z₁
  have hg : (endMap M 0 1).app _ g = z₁ := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _),
      op_id, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨γ, hγ, hγv⟩ := SSet.exists_lift_of_family
    (((Bridge.isWeakEquivalence_iff _).2 hw).rlp_of_fibration)
    (fun i : Fin 2 ↦ intervalVertex i) (fun i ↦ SSet.const (![f, g] i)) (SSet.const z₁)
    (fun i ↦ by
      rw [SSet.const_comp, SSet.comp_const]
      refine congrArg SSet.const ?_
      fin_cases i
      · rfl
      · exact hg)
    (fun i j n w w' h ↦ by
      obtain rfl : i = j := congrArg (fun r : (Δ[1] : SSet.{0}).obj n ↦
        SSet.stdSimplex.asOrderHom r 0) h
      rfl)
  exact ⟨γ, hγ 0, hγ 1, hγv⟩

variable (κ : S ⟶ F.obj (lineIndex 1 ⦋1⦌)) (ζ : Fin 2 → (F.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌)
  (hκ : ∀ i : Fin 2, κ ≫ F.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
    SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ i)))

include hκ in
/-- A family read along a map through an end is constant. -/
theorem comp_map_end {n : SimplexCategory} (i : Fin 2) :
    κ ≫ F.map (lineMap 1 (SimplexCategory.const n ⦋1⦌ i)) = SSet.const
      ((F.map (lineMap 1 (SimplexCategory.const n ⦋0⦌ 0))).app (op ⦋0⦌)
        ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ i))) := by
  rw [show lineMap 1 (SimplexCategory.const n ⦋1⦌ i) =
      lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ lineMap 1 (SimplexCategory.const n ⦋0⦌ 0) from
    Prod.ext (Category.id_comp _).symm (Quiver.Hom.unop_inj (funext fun _ ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))),
    F.map_comp, ← Category.assoc, hκ, SSet.const_comp]

include hhead htail hF hrows hS hzero hκ in
/-- **The arrows of lifted values over intervals.** With any pins `y` of the values at the ends,
pinned values `τ` of `φ` on the curves carry arrows into a pinned row over the value at the end:
the pinned square of the interval, moved along the long sides of the triangles. -/
theorem exists_lineArrows (y : Fin 2 → ((pinned (diagramCells M) _⦋0⦌) _⦋0⦌) _⦋0⦌)
    (hy : ∀ i, (((pinnedι (diagramCells M)).app (op ⦋0⦌)).app (op ⦋0⦌)).app _ (y i) =
      (φ.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌)
        ((F.map (rowLine 1 0)).app (op ⦋0⦌) ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ i))))
    (τ : S ⟶ (pinned (diagramCells M) _⦋1⦌) _⦋0⦌)
    (hτ : τ ≫ ((pinnedι (diagramCells M)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      κ ≫ F.map (rowLine 1 1) ≫ φ.app (Local.Index.mk 1 (cellIndex 1 0)))
    (hτv : ∀ i : Fin 2,
      τ ≫ vertexApp (pinned (diagramCells M)) (op ⦋1⦌) (op ⦋0⦌) i = SSet.const (y i)) :
    ∃ (q : ((pinned (diagramCells M) _⦋0⦌) _⦋0⦌) _⦋0⦌)
      (d : ((pinned (diagramCells M) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (Φ : S ⟶ RotationSphere.arrowsInto (pinned (diagramCells M) _⦋1⦌) d)
      (γ : Δ[1] ⟶ (diagramCells M _⦋1⦌) _⦋0⦌)
      (G : Δ[1] ⊗ S ⟶ (diagramCells M _⦋2⦌) _⦋0⦌)
      (H : Δ[1] ⊗ S ⟶ (pinned (diagramCells M) _⦋1⦌) _⦋0⦌),
      Φ ≫ hoPullback.snd _ _ = τ ∧
      (((pinnedι (diagramCells M)).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d =
        (shiftedValue W 1 0 0).app (op ⦋0⦌)
          ((F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
            ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ 1))) ∧
      (∀ i : Fin 2, (vertexApp (pinned (diagramCells M)) (op ⦋1⦌) (op ⦋0⦌) i).app _ d =
        ![q, y 1] i) ∧
      Φ ≫ hoPullback.fst _ _ ≫ ((pinnedι (diagramCells M)).app (op ⦋1⦌)).app (op ⦋1⦌) =
        edgeSquare W κ ∧
      (∀ i : Fin 2,
        Φ ≫ hoPullback.fst _ _ ≫ vertexApp (pinned (diagramCells M)) (op ⦋1⦌) (op ⦋1⦌) i =
          SSet.const (((pinned (diagramCells M) _⦋0⦌).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q, y 1] i))) ∧
      Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)) ∧
      H ≫ ((pinnedι (diagramCells M)).app (op ⦋1⦌)).app (op ⦋0⦌) = G ≫ sideFace M 1 1 ∧
      pathSpace.incl S 0 ≫ G = edgeTriangle W κ ∧
      pathSpace.incl S 1 ≫ G =
        edgeTriangle W κ ≫ sideFace M 1 0 ≫ RotationSphere.firstDegenerate M ∧
      G ≫ sideFace M 1 2 = fst _ _ ≫ γ ∧
      G ≫ sideFace M 1 0 = snd _ _ ≫ edgeTriangle W κ ≫ sideFace M 1 0 ∧
      H ≫ vertexApp (pinned (diagramCells M)) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
        SSet.const (y 1) ∧
      intervalVertex 0 ≫ γ = SSet.const ((shiftedValue W 1 0 0).app (op ⦋0⦌)
        ((F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
          ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ 0)))) ∧
      SSet.π₀.mk q = SSet.π₀.mk (y 0) := by
  let deg (i : Fin 2) := (F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
    ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ i))
  let ι₀ := ((pinnedι (diagramCells M)).app (op ⦋0⦌)).app (op ⦋0⦌)
  let x := headPoint z
  -- the ends of a row at an end
  have hdeg₀ : ∀ i, (endMap M 1 0).app _ ((shiftedValue W 1 0 0).app (op ⦋0⦌) (deg i)) = x :=
    fun i ↦ by
      refine (const_point_inj ((SSet.const_comp (deg i) _).symm.trans
        (shiftedValue_headColumn z hhead 0 (SSet.const (deg i) : Δ[0] ⟶ _)))).trans ?_
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
      rfl
  have hdeg₁ : ∀ i, (endMap M 1 1).app _ ((shiftedValue W 1 0 0).app (op ⦋0⦌) (deg i)) =
      ι₀.app _ (y i) := fun i ↦ by
    have hs : (SSet.const (deg i) : Δ[0] ⟶ _) ≫
        F.map (joinRight.app (Local.Index.mk 1 (cellIndex 0 0))) =
        SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ i)) ≫ F.map (rowLine 1 0 ≫
          forgetLast.map (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))) := by
      refine (congrArg (· ≫ F.map (joinRight.app _)) (SSet.const_comp _ _).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (SSet.const _ ≫ ·) ?_))
      refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
      refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun k ↦ ?_))
      fin_cases k
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    refine (const_point_inj ((SSet.const_comp (deg i) _).symm.trans
      (shiftedValue_outerPoint htail 1 0 (SSet.const (deg i) : Δ[0] ⟶ _) hs))).trans
      (Eq.trans ?_ (hy i).symm)
    rw [show cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from
      Prod.ext rfl (Quiver.Hom.unop_inj (funext fun k ↦ by
        fin_cases k <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
          Subsingleton.elim (α := Fin 1) _ _)))), M.map_id]
    rfl
  -- the path of the first sides comes from no labels
  let f₀ := (shiftedValue W 0 0 0).app (op ⦋0⦌)
    ((F.map (lineMap 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) (ζ 0))
  let u₁ (a : ℕ) : (labelCells M 0 _⦋a⦌) _⦋0⦌ ⟶ (diagramCells M _⦋a⦌) _⦋0⦌ :=
    M.map ((SegalGamma.unitHom (1 : ℕ), 𝟙 _) :
      Local.Index.mk 0 (cellIndex a 0) ⟶ Local.Index.mk 1 (cellIndex a 0))
  have hu₁ : ∀ {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌),
      u₁ a ≫ ((diagramCells M).map θ.op).app (op ⦋0⦌) =
        ((labelCells M 0).map θ.op).app (op ⦋0⦌) ≫ u₁ b := fun θ ↦ by
    refine (M.map_comp _ _).symm.trans (Eq.trans (congrArg M.map ?_) (M.map_comp _ _))
    exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hf₀ : (u₁ 1).app _ f₀ = (shiftedValue W 1 0 0).app (op ⦋0⦌) (deg 0) := by
    have h := congrArg (fun t ↦ t.app (op ⦋0⦌)
      ((F.map (lineMap 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) (ζ 0)))
        (shiftedValue_label W (r := 0) (r' := 1) (SegalGamma.unitHom (1 : ℕ)) 0 0)
    refine h.trans (congrArg ((shiftedValue W 1 0 0).app (op ⦋0⦌)) ?_)
    refine (map_app_app _ _ (ζ 0)).trans (Eq.trans ?_ (map_app_app _ _ (ζ 0)).symm)
    refine congrArg (fun t ↦ (F.map t).app (op ⦋0⦌) (ζ 0)) ?_
    refine Eq.trans ?_ (emptyLine_lineMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).symm
    exact congrArg (lineMap 0 _ ≫ ·) (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k <;> rfl)))))
  obtain ⟨γ₀, hγ₀, hγ₁, hγv⟩ := exists_zeroPath hF hzero f₀
  have hend : (u₁ 0).app _ ((endMap M 0 1).app _ f₀) = ι₀.app _ (y 0) := by
    rw [← hdeg₁ 0, ← hf₀]
    exact (ConcreteCategory.congr_hom (congrArg
      (fun t : (labelCells M 0 _⦋1⦌) _⦋0⦌ ⟶ (diagramCells M _⦋0⦌) _⦋0⦌ ↦ t.app (op ⦋0⦌))
      (hu₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))) f₀).symm
  -- the sides
  have hT : edgeTriangle W κ ≫ sideFace M 1 2 =
      SSet.const ((shiftedValue W 1 0 0).app (op ⦋0⦌) (deg 0)) := by
    refine ((Category.assoc _ _ _).trans (congrArg (κ ≫ ·) (Category.assoc _ _ _))).trans ?_
    refine (congrArg (fun t ↦ κ ≫ F.map _ ≫ t) (shiftedValue_side W 0)).trans ?_
    change κ ≫ F.map _ ≫ F.map _ ≫ shiftedValue W 1 0 0 = _
    refine (congrArg (κ ≫ ·) ((map_map_assoc _ _ _).trans (congrArg (fun t ↦ F.map t ≫ _)
      (show lineMap 1 (SimplexCategory.σ (0 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌) ≫
        joinIndex.map (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) =
          lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) from
        Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun _ ↦
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by
            fin_cases k <;> rfl)))))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (comp_map_end κ ζ hκ _)).trans
      (SSet.const_comp _ _))
  have hQ₁ : edgeSquare W κ ≫ (diagramCells M _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      SSet.const ((shiftedValue W 1 0 0).app (op ⦋0⦌) (deg 1)) := by
    refine ((Category.assoc _ _ _).trans (congrArg (κ ≫ ·) (Category.assoc _ _ _))).trans ?_
    refine (congrArg (fun t ↦ κ ≫ F.map _ ≫ t) (shiftedValue_row W (1 : Fin 2))).trans ?_
    change κ ≫ F.map _ ≫ F.map _ ≫ shiftedValue W 1 0 0 = _
    refine (congrArg (κ ≫ ·) ((map_map_assoc _ _ _).trans (congrArg (fun t ↦ F.map t ≫ _)
      (show squareIndex 1 ≫
        joinIndex.map (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) =
          lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) from
        Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun _ ↦
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by
            fin_cases k <;> rfl)))))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (comp_map_end κ ζ hκ _)).trans
      (SSet.const_comp _ _))
  have hQ₀ : edgeSquare W κ ≫ (diagramCells M _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      edgeTriangle W κ ≫ sideFace M 1 1 := by
    refine ((Category.assoc _ _ _).trans (congrArg (κ ≫ ·) (Category.assoc _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (κ ≫ ·) (Category.assoc _ _ _))).symm
    refine congrArg (κ ≫ ·) ((congrArg (F.map _ ≫ ·) (shiftedValue_row W (0 : Fin 2))).trans
      (Eq.trans ?_ (congrArg (F.map _ ≫ ·) (shiftedValue_side W 1)).symm))
    refine (map_map_assoc _ _ _).trans (Eq.trans ?_ (map_map_assoc _ _ _).symm)
    exact congrArg (fun t ↦ F.map t ≫ _) (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k <;> rfl)))))
  have hT₀ : edgeTriangle W κ ≫ sideFace M 1 0 =
      κ ≫ F.map (rowLine 1 1) ≫ φ.app (Local.Index.mk 1 (cellIndex 1 0)) := by
    refine ((Category.assoc _ _ _).trans (congrArg (κ ≫ ·) (Category.assoc _ _ _))).trans ?_
    refine congrArg (κ ≫ ·) ?_
    refine (shiftedValue_outer htail 1 1 0 (F.map _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.app _) ((F.map_comp _ _).symm.trans
      (congrArg F.map (Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))))
    fin_cases i
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k <;> rfl))
  have hQv : ∀ i : Fin 2, edgeSquare W κ ≫ vertexApp (diagramCells M) (op ⦋1⦌) (op ⦋1⦌) i =
      SSet.const (((diagramCells M _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _
        (![x, ι₀.app _ (y 1)] i)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)).trans
        (shiftedValue_headColumn z hhead 1 (κ ≫ F.map (squareIndex 1)))
    · have hs : (κ ≫ F.map (squareIndex 1)) ≫
          F.map (joinRight.app (Local.Index.mk 1 (cellIndex 0 1))) =
          SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ 1)) ≫ F.map (rowLine 1 0 ≫
            forgetLast.map (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))) := by
        rw [← hκ 1, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
        refine congrArg (fun t ↦ κ ≫ F.map t) 
          (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
        fin_cases i
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k; rfl))
      refine (((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)).trans
        (shiftedValue_outerPoint htail 1 1 (κ ≫ F.map (squareIndex 1)) hs)).trans ?_
      exact congrArg (fun w ↦ SSet.const (((diagramCells M _⦋0⦌).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) w)) (hy 1).symm
  have hγ₀' : intervalVertex 0 ≫ γ₀ ≫ u₁ 1 =
      SSet.const ((shiftedValue W 1 0 0).app (op ⦋0⦌) (deg 0)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u₁ 1) hγ₀).trans
      ((SSet.const_comp f₀ _).trans (congrArg SSet.const hf₀)))
  have hγ₁' : intervalVertex 1 ≫ γ₀ ≫ u₁ 1 = SSet.const
      ((((diagramCells M).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)).app _
        (ι₀.app _ (y 0))) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u₁ 1) hγ₁).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
    refine Eq.trans ?_ (congrArg _ hend)
    exact (ConcreteCategory.congr_hom (congrArg
      (fun t : (labelCells M 0 _⦋0⦌) _⦋0⦌ ⟶ (diagramCells M _⦋1⦌) _⦋0⦌ ↦ t.app (op ⦋0⦌))
      (hu₁ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))) ((endMap M 0 1).app _ f₀)).symm
  have hγv' : (γ₀ ≫ u₁ 1) ≫ endMap M 1 1 = SSet.const (ι₀.app _ (y 0)) :=
    (Category.assoc _ _ _).trans ((congrArg (γ₀ ≫ ·) (hu₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u₁ 0) hγv).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const hend)))))
  obtain ⟨q, d, Φ, G, H, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    RotationSphere.exists_arrowsInto_of_triangle hF hrows hS (edgeTriangle W κ)
      (γ₀ ≫ u₁ 1) y hT (hdeg₀ 0) hγ₀' hγ₁' hγv'
      τ (hτ.trans hT₀.symm) hτv (edgeSquare W κ) hQ₀ hQ₁ hQv
      (Fin.forall_fin_two.2 ⟨hdeg₀ 1, hdeg₁ 1⟩)
  exact ⟨q, d, Φ, γ₀ ≫ u₁ 1, G, H, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hγ₀', h₁₃⟩

end FusionFieldTheory.CircleValue

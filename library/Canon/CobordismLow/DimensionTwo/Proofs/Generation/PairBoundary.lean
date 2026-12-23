import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Degenerate

/-!
# Values on bordisms without critical points

A bordism without critical points is joined to one that is degenerate in the last direction.  So
whatever the target, the value of a map of diagrams at such a bordism lies in the component of a
degeneracy: as a cell in the last direction it is invertible.

## Main results

* `CobordismLow.DimensionTwo.Generation.exists_π₀_mk_value_degeneracy`
* `CobordismLow.DimensionTwo.Generation.isIso_ofEdge_of_π₀_mk_eq_σ`: such a value is an invertible
  arrow.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.Generation

variable {X Z : Local.Diagram 2} {d : Local.Index 2}

/-- A vertex of a mapping space as a map at an index. -/
def vertexApp (y : (mapSpace X Z) _⦋0⦌) (d : Local.Index 2) : X.obj d ⟶ Z.obj d :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (mapSpace.idSimplex (op ⦋0⦌))) ≫ y.app d

/-- The maps at the indices commute with the maps of the diagrams. -/
theorem vertexApp_naturality (y : (mapSpace X Z) _⦋0⦌) {d d' : Local.Index 2} (a : d ⟶ d') :
    X.map a ≫ vertexApp y d' = vertexApp y d ≫ Z.map a := by
  rw [vertexApp, vertexApp, Category.assoc, ← Category.assoc (X.map a)]
  refine Eq.trans ?_ (congrArg (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const _) ≫ ·)
    (y.naturality a))
  rw [← Category.assoc]
  refine congrArg (· ≫ y.app d') ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- **The value at a bordism without critical points lies in the component of a degeneracy in
the last direction.** -/
theorem exists_π₀_mk_value_degeneracy (g : noCriticalSub.toDiagram ⟶ X)
    (y : (mapSpace X Z) _⦋0⦌) (z : (noCriticalSub.toDiagram.obj d) _⦋0⦌) :
    ∃ c : (Z.obj (Slices.appendLast.obj (Slices.forgetLast.obj d))) _⦋0⦌,
      SSet.π₀.mk ((Z.map (Slices.appendLastAdjunction.counit.app d)).app (op ⦋0⦌) c) =
        SSet.π₀.mk ((vertexApp y d).app (op ⦋0⦌) ((g.app d).app (op ⦋0⦌) z)) := by
  obtain ⟨z', hz⟩ := Slices.exists_π₀_mk_degeneracy d z
  refine ⟨(vertexApp y _).app _ ((g.app _).app _ z'), ?_⟩
  have h := congrArg (SSet.mapπ₀ (g.app d ≫ vertexApp y d)) hz
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans (congrArg SSet.π₀.mk ?_) h
  have e := congrArg (fun t ↦ t.app (op ⦋0⦌))
    (show (g.app _ ≫ vertexApp y _) ≫ Z.map (Slices.appendLastAdjunction.counit.app d) =
        noCriticalSub.toDiagram.map (Slices.appendLastAdjunction.counit.app d) ≫
          g.app d ≫ vertexApp y d by
      rw [Category.assoc, ← vertexApp_naturality, ← Category.assoc, ← g.naturality,
        Category.assoc]
      rfl)
  exact ConcreteCategory.congr_hom e z'

/-- An arrow in the component of a degenerate one is invertible. -/
theorem isIso_ofEdge_of_π₀_mk_eq_σ {W : SimplicialObject SSet.{0}}
    (hW : ∀ m : ℕ, SSet.KanComplex (W _⦋m⦌)) {e : (W _⦋1⦌) _⦋0⦌} {x : (W _⦋0⦌) _⦋0⦌}
    (h : SSet.π₀.mk e = SSet.π₀.mk ((W.σ 0).app (op ⦋0⦌) x)) : (HoArrow.ofEdge e).IsIso :=
  (HoArrow.isIso_ofEdge_iff e).2
    ((isInvertible_congr_of_π₀_mk_eq hW h).2 (isInvertible_σ_zero W x))

end CobordismLow.DimensionTwo.Generation

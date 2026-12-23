import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit

/-!
# Edges with a right adjoint

For targets without duals a 1-morphism may have one adjoint and no further ones.  An edge of a
bisimplicial space is a left adjoint edge when it is, up to a path, the left adjoint of an
adjunction cell.  Such an edge has a right adjoint in the homotopy bicategory of the pinned
space, and the left short edge of a square carrying a unit is one.

## Main results

* `CobordismProgram.Noncompact.IsLeftAdjointEdge`, with `congr`.
* `CobordismProgram.Noncompact.exists_rightAdjoint`
* `CobordismProgram.Noncompact.isLeftAdjointEdge_of_isUnitSquare`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart

namespace CobordismProgram.Noncompact

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

variable (Y) in
/-- The 1-morphism is, up to a path, the left adjoint of an adjunction cell. -/
def IsLeftAdjointEdge (f : levelPoint Y 1) : Prop :=
  ∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
    SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk f

/-- The property only depends on the path component. -/
theorem IsLeftAdjointEdge.congr {f g : levelPoint Y 1} (e : SSet.π₀.mk f = SSet.π₀.mk g)
    (hf : IsLeftAdjointEdge Y f) : IsLeftAdjointEdge Y g := by
  obtain ⟨ω, h, h'⟩ := hf
  exact ⟨ω, h, h'.trans e⟩

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows hcols in
/-- A pinned edge over a left adjoint edge has a right adjoint in the homotopy bicategory. -/
theorem exists_rightAdjoint (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} (c : a ⟶ b)
    (hadj : IsLeftAdjointEdge Y (mapPoint (pinnedι Y) c.edge)) :
    ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction c g) := by
  let h := isMarked_pinned hrows hcols
  obtain ⟨z, hz, hzc⟩ := hadj
  obtain ⟨w, hw, -, hw₂⟩ := exists_isAdjunctionCell_reverseFirst hrows hcols hc₂ hz
  let φ := (pinnedReverse Y).hom
  let ψ : reverseFirst.obj (pinned (reverseFirst.obj Y)) ⟶ pinned Y :=
    reverseFirst.map (pinnedReverse Y).inv ≫ unreverse (pinned Y)
  have hψφ : antiPoint ψ (antiPoint φ c.edge) = c.edge :=
    congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj (pinned Y) =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c.edge) (pinnedReverse Y).hom_inv_id
  have hι : mapPoint (pinnedι (reverseFirst.obj Y)) (antiPoint φ c.edge) =
      mapPoint (pinnedι Y) c.edge :=
    congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj Y =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c.edge) (pinnedReverse_hom_comp_pinnedι Y)
  let hR := isPinned_pinned (isSegalSpace_reverseFirst_row hrows)
    (isSegalSpace_reverseFirst_column hcols)
  obtain ⟨ω, α, β, _, _, η, ε, -, hω, hd⟩ :=
    exists_pinned_adjunction (isSegalSpace_reverseFirst_row hrows)
      (isSegalSpace_reverseFirst_column hcols) hc₂ hw (antiPoint φ c.edge)
      ((congrArg SSet.π₀.mk hι).trans (hw₂.trans hzc).symm)
  obtain ⟨A, B, _, _, η', ε', hd'⟩ :=
    IsPinned.exists_isTriangleData_antiMap ψ hR h.isPinned hd
  obtain ⟨a', b', f, g, hf, -, ⟨adj⟩⟩ := exists_adjunction (h := h) hd'
  have e : SSet.π₀.mk f.edge = SSet.π₀.mk c.edge := by
    rw [hf, ← IsPinned.antiPoint_edgeOf ψ ω (by decide)]
    exact (π₀_mk_app_eq ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)) hω).trans (congrArg SSet.π₀.mk hψφ)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a' = a := f.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.start_eq)
  obtain rfl : b' = b := f.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.end_eq)
  obtain ⟨i⟩ : Nonempty (MarkedArr.point f ≅ MarkedArr.point c) := HoPoint.nonempty_iso_of_π₀_eq e
  exact ⟨g, ⟨adj.ofIsoLeft (isoOfCell i)⟩⟩

variable {hrows hcols}

/-- The left short edge of a square carrying a unit is a left adjoint edge. -/
theorem isLeftAdjointEdge_of_isUnitSquare {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z) (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) :
    IsLeftAdjointEdge Y (edgeOf Y z 0 1) := by
  obtain ⟨L, _, _, _, _, _, f, _, α, _, _, adj, rfl, -, -, hα, -, -, -⟩ := hU
  obtain ⟨ω, hω, hf, -⟩ := exists_isAdjunctionCell adj
  refine ⟨_, UnitCounitCell.map (pinnedι Y) hω, ?_⟩
  rw [π₀_mk_edgeOf_map (pinnedι Y), hf, SSet.mapπ₀_mk, ← IsPinned.mapPoint_edgeOf]
  exact (π₀_mapPoint_eq_of_iso hrows hcols hc₁ (asIso α)).symm

end CobordismProgram.Noncompact

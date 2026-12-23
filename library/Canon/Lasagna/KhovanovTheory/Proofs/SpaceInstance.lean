/-
Khovanov homology of links in space over a field, as a theory for lasagna algebras.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.FullTurn

/-!
# Khovanov homology as a theory of links in space

For every choice of state orders, the Khovanov groups of chosen charts over a field form a
`Lasagna.GlTwo.SpaceTheory`.  Every other chart of a link computes it too, compatibly with the
maps of cobordisms and with the quantum degree.

## Main definitions and results

* `Lasagna.GlTwo.khovanovSpace`: the theory.
* `Lasagna.GlTwo.chartEquiv`: the isomorphism with the groups of any chart.
* `Lasagna.GlTwo.chartEquiv_map`, `Lasagna.GlTwo.map_chartEquiv_part`: it carries the maps to
  those read in the charts, and the parts to the parts.
-/

noncomputable section

open scoped TensorProduct

namespace Lasagna.GlTwo

/-- Khovanov homology over a field as a homology of links in space. -/
def khovanovSpace (so : StateOrders) (k : Type) [Field k] : SpaceTheory k where
  space L h := ModuleCat.of k (k ⊗[ℤ] khTotal so (chart L).record.diagram h)
  part L h j := (khPart so (chart L).record.diagram h j).baseChange k
  part_isInternal' L h := isInternal_khPart_baseChange so k (chart L).record.diagram h
  map {L M} S h := (chart L).map so (chart M) k S h
  map_isotopic' {L M} _ _ e := funext fun h =>
    congrArg (fun v : khTotal so (chart L).record.diagram h →ₗ[ℤ]
      khTotal so (chart M).record.diagram h => v.baseChange k)
      (congrFun ((chart L).value_isotopic so (chart M) e) h)
  map_cylinder' L h := (chart L).map_cylinder so k h
  map_stack' {L M N} S T h := (chart L).map_stack so (chart M) (chart N) k S T h
  map_part' {L M} S h j := (chart L).map_part_le so (chart M) k S h j
  map_toSphere' {_ _ _} f g {L M} S T hS hT e := funext fun h =>
    congrArg (fun v : khTotal so (chart L).record.diagram h →ₗ[ℤ]
      khTotal so (chart M).record.diagram h => v.baseChange k)
      (congrFun ((chart L).value_toSphere so (chart M) f g S T hS hT e) h)
  map_turn' {L} _ _ e h :=
    (congrArg (fun v : khTotal so (chart L).record.diagram h →ₗ[ℤ]
      khTotal so (chart L).record.diagram h => v.baseChange k)
      ((chart L).value_turn so e h)).trans LinearMap.baseChange_id

variable (so : StateOrders) (k : Type) [Field k] {L M : SpaceLink}

/-- The homology of a link, computed in any chart. -/
def chartEquiv (c : Chart L) (h : ℤ) :
    (khovanovSpace so k).space L h ≃ₗ[k] k ⊗[ℤ] khTotal so c.record.diagram h :=
  LinearEquiv.ofLinearMap ((chart L).map so c k (Knot.LinkCobordism.cylinder L.2) h)
    (c.map so (chart L) k (Knot.LinkCobordism.cylinder L.2) h)
    (c.map_change so k h (chart L)) ((chart L).map_change so k h c)

/-- In any charts a cobordism acts by its value there. -/
theorem chartEquiv_map (c : Chart L) (d : Chart M) (S : Knot.LinkCobordism L.2 M.2) (h : ℤ)
    (x : (khovanovSpace so k).space L h) :
    chartEquiv so k d h ((khovanovSpace so k).map S h x) =
      c.map so d k S h (chartEquiv so k c h x) := by
  refine (LinearMap.congr_fun ((chart L).map_stack so (chart M) d k S
    (Knot.LinkCobordism.cylinder M.2) h) x).symm.trans (Eq.trans ?_
      (LinearMap.congr_fun ((chart L).map_stack so c d k
        (Knot.LinkCobordism.cylinder L.2) S h) x))
  rw [Chart.map, (chart L).value_isotopic so d
    ((Knot.LinkCobordism.isotopic_stack_cylinder S).symm.comp
      (Knot.LinkCobordism.isotopic_cylinder_stack S)), ← Chart.map]

/-- The quantum parts correspond. -/
theorem map_chartEquiv_part (c : Chart L) (h j : ℤ) :
    ((khovanovSpace so k).part L h j).map (chartEquiv so k c h).toLinearMap =
      (khPart so c.record.diagram h j).baseChange k := by
  have h0 : ∀ (c d : Chart L), ((khPart so c.record.diagram h j).baseChange k).map
      (c.map so d k (Knot.LinkCobordism.cylinder L.2) h) ≤
        (khPart so d.record.diagram h j).baseChange k := fun c d => by
    simpa only [c.eulerCharacteristic_cylinder, add_zero] using
      c.map_part_le so d k (Knot.LinkCobordism.cylinder L.2) h j
  refine le_antisymm (h0 (chart L) c) fun y hy => ⟨(chartEquiv so k c h).symm y,
    h0 c (chart L) ⟨y, hy, rfl⟩, (chartEquiv so k c h).apply_symm_apply y⟩

end Lasagna.GlTwo

end

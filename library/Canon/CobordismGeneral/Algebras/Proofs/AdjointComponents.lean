import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells

/-!
# Adjoints and components

A map of double simplicial spaces to complete rows carries adjoints of a 1-morphism to adjoints of
every 1-morphism in the component of its image.

## Main results

* `CobordismGeneral.Algebras.exists_isAdjointPair_right_of_π₀_eq`,
  `exists_isAdjointPair_left_of_π₀_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.DimensionTwo.DualPart (π₀_eq_of_isIso_arrow)

namespace CobordismGeneral.Algebras

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')
  (hc : IsCompleteSegalSpace (Y' _⦋1⦌)) {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
  {f' : ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌}
  (h : SSet.π₀.mk (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = SSet.π₀.mk f')

include hc h in
/-- An invertible arrow at the image may be replaced by one at any point of the same component. -/
theorem exists_isIso_arrow_of_π₀_eq {g : ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌} (e : HoArrow (Y' _⦋1⦌))
    (he : e.IsIso) (hs : e.src = ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
    (ht : e.tgt = g) : ∃ e' : HoArrow (Y' _⦋1⦌), e'.IsIso ∧ e'.src = f' ∧ e'.tgt = g := by
  have := hc.1.1 0
  exact Bridge.exists_isIso_of_π₀_eq (h.symm.trans
    (((congrArg SSet.π₀.mk hs).symm.trans (π₀_eq_of_isIso_arrow hc e he)).trans
      (congrArg SSet.π₀.mk ht)))

include hc h in
/-- A map to complete rows carries right adjoints to every 1-morphism in the component of the
image. -/
theorem exists_isAdjointPair_right_of_π₀_eq
    (hf : ∃ r, AdmitsAdjoints.IsAdjointPair Y f r) :
    ∃ r, AdmitsAdjoints.IsAdjointPair Y' f' r := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨ω, hω, ⟨e, he, hs, ht⟩, hr'⟩ :=
    exists_simplex_edges_map φ (fun _ hω => UnitCounitCell.map φ hω) 1 2 2 3 f r hr
  exact ⟨_, ω, hω, exists_isIso_arrow_of_π₀_eq φ hc h e he hs ht, hr'⟩

include hc h in
/-- A map to complete rows carries left adjoints to every 1-morphism in the component of the
image. -/
theorem exists_isAdjointPair_left_of_π₀_eq
    (hf : ∃ l, AdmitsAdjoints.IsAdjointPair Y l f) :
    ∃ l, AdmitsAdjoints.IsAdjointPair Y' l f' := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨ω, hω, hl', ⟨e, he, hs, ht⟩⟩ :=
    exists_simplex_edges_map φ (fun _ hω => UnitCounitCell.map φ hω) 1 2 2 3 l f hl
  exact ⟨_, ω, hω, hl', exists_isIso_arrow_of_π₀_eq φ hc h e he hs ht⟩

end CobordismGeneral.Algebras

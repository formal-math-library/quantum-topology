import Canon.CategoryTheory.Presentable.DGCategory.LinearFunctor
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Data

/-!
# Coherent linear functors are linear

A linear functor between infinity-categories that are left tensored over a monoidal one, in the
sense of maps over the simplex category, has a comparison `F(c · m) ⟶ c · F(m)` that is invertible
and respects the associativity and the unit of the two actions.

## Main results

* `ComplementaryLemmas.CoherentModules.isOplaxLinear_linearHomotopy`: the laws.
* `ComplementaryLemmas.CoherentModules.exists_linearFunctors_eq`: it is an object of the linear functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace ComplementaryLemmas

namespace CoherentModules

variable {A M M' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : M' ⟶ A} {F : M ⟶ M'}
  (hF : IsLinearFunctor p r r' F)
  {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
    (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T)
  {e : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (he : IsMonoidalUnit p e)
  {S : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
    (tensoredUnderlying p r : SSet.{u})} (h : IsLeftTensored p r) (hS : IsActionFunctor p r S)
  {S' : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r' : SSet.{u}) ⟶
    (tensoredUnderlying p r' : SSet.{u})} (h' : IsLeftTensored p r') (hS' : IsActionFunctor p r' S')

/-- The comparison of a linear functor respects the associativity and the unit. -/
theorem isOplaxLinear_linearHomotopy : IsOplaxLinear (𝟙 _) (leftAction hT he h hS)
    (leftAction hT he h' hS') hF.underlying
      (linearHomotopy hF h h' (actionData h hS) (actionData h' hS')).h where
  associativity v w vw m hvw := by
    obtain rfl : lift v w ≫ (monoidalData hT he).tensor = vw := by
      simpa only [Category.comp_id] using hvw
    simp only [Category.comp_id]
    obtain ⟨s, t, q, hs⟩ := linearHomotopy_associativity hF h h' (tensorData hT) (actionData h hS)
      (actionData h' hS') v w m
    exact ⟨s, t, q, hs⟩
  unit e' m hem := by
    obtain rfl : e' = SSet.const (monoidalData hT he).unit := by
      simpa only [Category.comp_id] using hem
    exact linearHomotopy_unitality hF h h' (actionData h hS) (actionData h' hS') (unitData he) m

open comparedFunctors in
/-- **Coherent linear functors are linear functors**: every linear functor between left-tensored
infinity-categories is an object of the infinity-category of linear functors between the actions. -/
theorem exists_linearFunctors_eq {P : ((tensoredUnderlying p r : SSet.{u}) ⟶
    (tensoredUnderlying p r' : SSet.{u})) → Prop} (hP : P hF.underlying) :
    ∃ x ∈ (linearFunctors P (leftAction hT he h hS) (leftAction hT he h' hS')).obj (.op ⦋0⦌),
      functor x = hF.underlying := by
  let H := linearHomotopy hF h h' (actionData h hS) (actionData h' hS')
  obtain ⟨x, hx, hH⟩ := exists_eq (a := (leftAction hT he h hS).act)
    (a' := (leftAction hT he h' hS').act) hF.underlying H
  refine ⟨x, mem_linearFunctors.2 ⟨hx.symm ▸ hP, componentwiseInvertible_congr hH.symm
    (linearHomotopy_invertible hF h h' (actionData h hS) (actionData h' hS')), ?_⟩, hx⟩
  rw [hH, hx]
  exact isOplaxLinear_linearHomotopy hF hT he h hS h' hS'

end CoherentModules

end ComplementaryLemmas

/-
The renormalised invariant of closed ribbon graphs with a projective colour.
-/
import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Lemmas.CGP.RenormalizedUnique

/-!
# The domain and the values of `F'`

In the source the invariant `F'` is a function on the closed ribbon graphs with at least one edge
coloured by a projective module `P`, whose value is the modified trace of the endomorphism of `P`
got by cutting this edge.  `CGP.IsRenormalizedValue` is a relation between a graph and a number,
and it speaks of one expression that presents the graph and of one cut.  It is shown here that it is
the graph of the function of the source, defined on these graphs and on no others, and that the
value can be read off every cut.

## Main results

* `Checks.RenormalizedValue.existsUnique_isRenormalizedValue_iff`: the domain of `F'`.
* `Checks.RenormalizedValue.isRenormalizedValue_iff_of_closure`: the value is that of every cut.
-/

open CategoryTheory MonoidalCategory RibbonGraphB CGP
open QuantumGroup QuantumGroup.UnrolledSl2

noncomputable section

namespace Checks.RenormalizedValue

variable {r : ℕ} [NeZero r]

/-- **The domain of `F'`.**  For `r ≥ 2` a closed ribbon graph has one and only one value of `F'`
exactly when one of its ribbons is coloured by a projective module. -/
theorem existsUnique_isRenormalizedValue_iff (hr : 2 ≤ r)
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty) :
    (∃! x : ℂ, IsRenormalizedValue r Λ x) ↔ ∃ ρ, Projective (Λ.colouring.ribbon ρ) := by
  constructor
  · rintro ⟨x, hx, -⟩
    by_contra hne
    push Not at hne
    refine not_isRenormalizedValue_of_forall_not_isProjective (fun V hV => ?_) x hx
    obtain ⟨z, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩ := hV
    exact hne ρ
  · intro h
    have : r.AtLeastTwo := ⟨hr⟩
    obtain ⟨t, ht⟩ := exists_isModifiedTrace r
    obtain ⟨E, D, x, hD, hDΛ, hx⟩ :=
      exists_isRenormalizedValue_of_projective (wordsAreDrawn r) ht Λ h
    have hv : IsRenormalizedValue r Λ x := ⟨hr, t, ht, E, ⟨D, hD, hDΛ⟩, hx⟩
    exact ⟨x, hv, fun y hy => hy.unique hv⟩

/-- **The value of every cut.**  Let the closed ribbon graph `Λ` be the closure, up to isotopy, of a
graph `T` with one incoming and one outgoing end, both coloured by the projective module `P`.  Then
`F'(Λ)` is the modified trace of the endomorphism `F(T)` of `P`, and no other number. -/
theorem isRenormalizedValue_iff_of_closure (hr : 2 ≤ r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) {P : WeightModuleB r} (hP : isProjective (WeightModuleB r) P)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (P, true))
      (FreeMonoidalCategory.of (P, true))}
    {D Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    (hD : D.figure = T.closure.figure) (hDΛ : D.IsDeformableTo Λ) (x : ℂ) :
    IsRenormalizedValue r Λ x ↔
      x = t ⟨P, hP⟩ (RibbonDiagramB.eval (WeightModuleB.twist r) T) := by
  have h := (isRenormalizedValue_of_figure_eq_closure hr hP hD ht).of_isDeformableTo hDΛ
  exact ⟨fun hx => hx.unique h, fun hx => hx ▸ h⟩

end Checks.RenormalizedValue

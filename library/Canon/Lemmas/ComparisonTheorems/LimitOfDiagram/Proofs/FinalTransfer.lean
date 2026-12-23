import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction

/-!
# Final objects along equivalences over a base

Two maps over a base that are homotopic over it are naturally equivalent if the projection is
conservative, because the tracks of the homotopy lie over degenerate edges.  So a map over a base
with an inverse up to homotopy over the base is an equivalence, and an equivalence preserves and
reflects final objects.

See more: Lurie, *Higher topos theory*, Section 1.2.12.

## Main results

* `ComparisonTheorems.LimitOfDiagram.isStronglyFinal_app_iff_of_isEquivalence`
* `ComparisonTheorems.LimitOfDiagram.isEquivalence_of_inverse_over`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.altSliceOver

namespace ComparisonTheorems.LimitOfDiagram

variable {X Y S : SSet.{u}}

/-- **An equivalence preserves and reflects strongly final vertices.** -/
theorem isStronglyFinal_app_iff_of_isEquivalence {f : X ⟶ Y} (hf : IsEquivalence f)
    (x : X _⦋0⦌) : IsStronglyFinal (f.app _ x) ↔ IsStronglyFinal x := by
  rw [isStronglyFinal_iff_isStronglyInitial_op, isStronglyFinal_iff_isStronglyInitial_op]
  exact ⟨hf.op.isStronglyInitial_of_app, hf.op.isStronglyInitial_app⟩

/-- Maps that are homotopic over the base of a conservative projection are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isHomotopicOver {π : Y ⟶ S} (hπ : IsConservative π)
    {f g : X ⟶ Y} (h : IsHomotopicOver π f g) : AreNaturallyEquivalent f g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨H, h₀, h₁, fun x => hπ _ ?_⟩
  refine isInvertibleEdge_of_edge_eq (f := Edge.id (π.app _ (f.app _ x))) ?_
    (isInvertibleEdge_id _)
  have e : (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) ≫ π = SSet.const (π.app _ (f.app _ x)) := by
    rw [Category.assoc, hH, lift_fst_assoc, const_comp]
    rfl
  refine Eq.trans ?_ (yonedaEquiv_comp _ π)
  rw [e]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op _) (Subsingleton.elim _ _)

/-- **A map over a base with an inverse up to homotopies over the base is an equivalence**, if both
projections are conservative. -/
theorem isEquivalence_of_inverse_over [Quasicategory X] [Quasicategory Y] {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsConservative p) (hq : IsConservative q) {f : X ⟶ Y} {g : Y ⟶ X} {d : Y ⟶ Y}
    (h : IsHomotopicOver p (f ≫ g) (𝟙 X)) (h₁ : IsHomotopicOver q (g ≫ f) d)
    (h₂ : IsHomotopicOver q (𝟙 Y) d) : IsEquivalence f :=
  ⟨inferInstance, inferInstance, g, (areNaturallyEquivalent_of_isHomotopicOver hp h).symm,
    (areNaturallyEquivalent_of_isHomotopicOver hq h₁).trans
      (areNaturallyEquivalent_of_isHomotopicOver hq h₂).symm⟩

end ComparisonTheorems.LimitOfDiagram

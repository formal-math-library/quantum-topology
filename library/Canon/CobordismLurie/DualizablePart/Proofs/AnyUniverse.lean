import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse.Ascent
import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse.AscentDuals
import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse.Cover

/-!
# The universal part with duals in any universe

For a symmetric monoidal `(∞, n)`-category in any universe the simplices whose vertices are values
of functors from small categories with duals form the universal part with duals: its countable
diagrams lie in parts with duals of small targets, so it is complete and has duals, and every
functor from a category with duals in that universe takes its values in it.

## Main results

* `CobordismLurie.DualizablePart.isWeakEquivalence_funPostcomp_dualPartIncl`
* `CobordismLurie.DualizablePart.exists_universalPart_any_universe`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie.AnyUniverse

noncomputable section

namespace CobordismLurie.DualizablePart

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The part with duals is a union of path components of every level. -/
theorem isPathComponentInclusion_dualPartIncl (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPathComponentInclusion (((dualPartIncl C).app m).app K) :=
  ⟨(isComponentInclusion_dualPartIncl C m K).injective,
    (isComponentInclusion_dualPartIncl C m K).mem_range⟩

/-- Functors from categories with duals factor through the part with duals. -/
theorem isWeakEquivalence_funPostcomp_dualPartIncl (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D) :
    IsWeakEquivalence ((funPostcomp D (dualPartIncl C)).app (op fun _ => ⦋0⦌)) := by
  refine isWeakEquivalence_funPostcomp_of_small_models hC isPathComponentInclusion_dualPartIncl ?_
    hD hd
  intro Y C₀ e hC₀ B₀ hB₀ hd₀ Z d x
  obtain ⟨Q, i, hQ, hQd, huniv, hi, -⟩ := exists_universal_part_with_duals_proved n hn C₀ hC₀
  obtain ⟨q, hq⟩ := value_mem_range_of_isWeakEquivalence hi (huniv B₀ hB₀ hd₀) Z d x
  refine mem_range_dualPartIncl_of_isDualValue C
    ⟨Q, Functor.whiskerRight i _ ≫ e.hom ≫ Y.curriedIncl, hQ, hQd,
      (ULift.up q : ULift.{u, 0} _), congrArg SSet.π₀.mk ?_⟩
  exact congrArg (fun t => (((e.hom ≫ Y.curriedIncl).app d.1).app d.2).app (op ⦋0⦌)
    (ULift.up t : ULift.{u, 0} _)) hq

/-- **The universal part with duals in any universe**, deduced from the one of small targets. -/
theorem exists_universalPart_any_universe (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : Cfd ⟶ C),
      IsSymmetricMonoidalComplete Cfd ∧ HasDuals Cfd ∧
      (∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n, IsSymmetricMonoidalComplete D → HasDuals D →
        IsWeakEquivalence ((funPostcomp D i).app (op fun _ => ⦋0⦌))) ∧
      ∀ m K, IsPathComponentInclusion ((i.app m).app K) := by
  have hK : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => (hC.2 m).2.1 K.unop
  refine ⟨dualPartGamma C, dualPartIncl C, ?_, ?_, fun D hD hd =>
    isWeakEquivalence_funPostcomp_dualPartIncl hn hC hD hd, isPathComponentInclusion_dualPartIncl⟩
  · refine isSymmetricMonoidalComplete_of_cover (kanComplex_dualPartGamma C hK) fun W f hW => ?_
    obtain ⟨U, h, g, hU, e⟩ := exists_cover_dualPart hn hC W f hW
    exact ⟨U, h, g, hU.1, e⟩
  · refine hasDuals_of_cover fun W f hW => ?_
    obtain ⟨U, h, g, hU, e⟩ := exists_cover_dualPart hn hC W f hW
    exact ⟨U, h, g, hU.2, e⟩

end CobordismLurie.DualizablePart

end

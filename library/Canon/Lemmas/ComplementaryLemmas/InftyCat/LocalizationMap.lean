import Canon.Lemmas.ComplementaryLemmas.InftyCat.LocalizationVertices
import Canon.Lemmas.FurtherTheory.RelativeLocalization.Extension

/-!
# Maps between localizations

A map of simplicial sets that inverts a class of edges factors through the localization of its
source at this class that glues coherent isomorphisms. So a map that respects two classes of edges
extends to the localizations.

## Main results

* `ComplementaryLemmas.exists_relativeLocalization_desc`: the factorisation.
* `ComplementaryLemmas.exists_isLocalization_map`: the extension.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

open InfinityCat

variable {X : SSet.{u}} (W : Set (X _⦋1⦌))

/-- **A map that inverts the class factors through the unit of the localization.** -/
theorem exists_relativeLocalization_desc {E : SSet.{u}} [Quasicategory E] (g : X ⟶ E)
    (hg : ∀ e ∈ W, InvertsEdge g e) :
    ∃ G : relativeLocalization (terminal.from X) W ⟶ E,
      relativeLocalization.unit (terminal.from X) W ≫ G = g := by
  have hempty (Z : SSet.{u}) :
      IsInitial (Z ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})) :=
    isInitialOfNotNonempty fun ⟨z⟩ => z.2.2
  have hE : InnerFibration (terminal.from E) := inferInstance
  obtain ⟨H, -, hH, -⟩ := FurtherTheory.RelativeLocalization.exists_extension_rel
    (terminal.from X) W (terminal.from E) (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    ((hempty _).to E) (fst X Δ[0] ≫ g) ((hempty _).hom_ext _ _) (terminal.hom_ext _ _)
    (terminal.hom_ext _ _) fun e he _ => hg e he.1
  refine ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ H, ?_⟩
  have h : relativeLocalization.unit (terminal.from X) W ≫
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) =
        lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫
          relativeLocalization.unit (terminal.from X) W ▷ Δ[0] := by
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from X)]
  rw [← Category.assoc, h, Category.assoc, hH, lift_fst_assoc, Category.id_comp]

/-- **A map that respects two classes of edges extends to their localizations**, which add no
objects and identify none. -/
theorem exists_isLocalization_map {Y : SSet.{u}} (V : Set (Y _⦋1⦌)) (f : Y ⟶ X)
    (hf : ∀ e ∈ V, f.app _ e ∈ W) :
    ∃ (L M : SSet.{u}) (i : X ⟶ L) (j : Y ⟶ M) (g : M ⟶ L), IsLocalization i W ∧
      Function.Bijective (i.app (op ⦋0⦌)) ∧ IsLocalization j V ∧
        Function.Bijective (j.app (op ⦋0⦌)) ∧ j ≫ g = f ≫ i := by
  have hi := isLocalization_unit W
  have := hi.1
  obtain ⟨g, hg⟩ := exists_relativeLocalization_desc V
    (f ≫ relativeLocalization.unit (terminal.from X) W) fun e he =>
      (invertsEdge_iff (relativeLocalization.unit (terminal.from X) W) _).2
        (invertsEdges_relativeLocalization_unit (terminal.from X) W _
          ⟨hf e he, SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)⟩)
  exact ⟨_, _, _, _, g, hi, FurtherTheory.RelativeLocalization.bijective_unit_app_zero _ W,
    isLocalization_unit V, FurtherTheory.RelativeLocalization.bijective_unit_app_zero _ V, hg⟩

end ComplementaryLemmas

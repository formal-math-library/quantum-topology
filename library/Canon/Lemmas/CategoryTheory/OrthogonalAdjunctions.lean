import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Objects with one component in an orthogonal family of adjunctions

Let `l i ⊣ r i` be adjunctions with invertible units such that `r i` kills the image of `l j` for
`i ≠ j` and the `r i` together are an equivalence with the product, as for sheaves split by
weights.  Then the component `j` of an object is a retract of it, and the object is its component
`j` as soon as this is seen by a functor that is left inverse to all `l i`, such as restriction
along a section.

## Main results

* `CategoryTheory.Adjunction.exists_retraction_counit_app`: components are retracts.
* `CategoryTheory.Adjunction.isIso_counit_app_of_isIso_map`: one component.
-/

universe w

namespace CategoryTheory.Adjunction

open Limits

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  {ι : Type w} {l : ι → D ⥤ C} {r : ι → C ⥤ D} (adj : ∀ i, l i ⊣ r i) [∀ i, IsIso (adj i).unit]
  [(Functor.pi' r).IsEquivalence]

omit [HasZeroMorphisms C] [∀ i, IsIso (adj i).unit] in
/-- **Components are retracts.** -/
theorem exists_retraction_counit_app (X : C) (j : ι) :
    ∃ π : X ⟶ (l j).obj ((r j).obj X), (adj j).counit.app X ≫ π = 𝟙 _ := by
  classical
  let f : ∀ i, (r i).obj X ⟶ (r i).obj ((l j).obj ((r j).obj X)) := fun i =>
    if h : i = j then h.symm ▸ (adj j).unit.app ((r j).obj X) else 0
  refine ⟨(Functor.pi' r).preimage f, ((adj j).homEquiv _ _).injective ?_⟩
  have hf : (r j).map ((Functor.pi' r).preimage f) = (adj j).unit.app ((r j).obj X) :=
    (congrFun ((Functor.pi' r).map_preimage f) j).trans (dif_pos rfl)
  rw [(adj j).homEquiv_unit, (adj j).homEquiv_unit, Functor.map_comp, ← Category.assoc,
    (adj j).right_triangle_components, Category.id_comp]
  exact hf.trans ((Category.comp_id _).symm.trans (congrArg _ ((r j).map_id _).symm))

/-- **An object with one component comes from it**: if a functor left inverse to all `l i` makes
the counit of the component `j` invertible, it is invertible. -/
theorem isIso_counit_app_of_isIso_map
    (horth : ∀ i j, i ≠ j → ∀ Y, IsZero ((r i).obj ((l j).obj Y))) {B : Type*} [Category B]
    [HasZeroMorphisms B] (E : C ⥤ B) [E.PreservesZeroMorphisms]
    (hE : ∀ i Y, IsZero (E.obj ((l i).obj Y)) → IsZero Y) {X : C} {j : ι}
    (hj : IsIso (E.map ((adj j).counit.app X))) : IsIso ((adj j).counit.app X) := by
  obtain ⟨π, hπ⟩ := exists_retraction_counit_app adj X j
  have hπ' : IsIso (E.map π) := by
    have : IsIso (E.map ((adj j).counit.app X) ≫ E.map π) := by
      rw [← E.map_comp, hπ, E.map_id]
      exact (Iso.refl _).isIso_hom
    exact IsIso.of_isIso_comp_left (E.map ((adj j).counit.app X)) _
  have hzero : ∀ i, i ≠ j → IsZero ((r i).obj X) := fun i hi => hE i _ <| by
    obtain ⟨π', hπ₁⟩ := exists_retraction_counit_app adj X i
    have h₀ : (adj i).counit.app X ≫ π = 0 :=
      ((adj i).homEquiv _ _).injective ((horth i j hi _).eq_of_tgt _ _)
    refine (IsZero.iff_id_eq_zero _).2 ((E.map_id _).symm.trans ((congrArg E.map hπ₁.symm).trans ?_))
    rw [E.map_comp, (cancel_mono (E.map π)).1
      (show E.map ((adj i).counit.app X) ≫ E.map π = 0 ≫ E.map π by
        rw [← E.map_comp, h₀, E.map_zero, zero_comp]), zero_comp]
  have : IsIso ((Functor.pi' r).map ((adj j).counit.app X)) := (isIso_pi_iff _).2 fun i => by
    by_cases h : i = j
    · subst h
      have : IsIso ((adj i).unit.app ((r i).obj X) ≫ (r i).map ((adj i).counit.app X)) := by
        rw [(adj i).right_triangle_components]
        exact (Iso.refl _).isIso_hom
      change IsIso ((r i).map ((adj i).counit.app X))
      exact IsIso.of_isIso_comp_left ((adj i).unit.app ((r i).obj X)) _
    · exact ⟨(hzero i h).to_ _, (horth i j h _).eq_of_src _ _, (hzero i h).eq_of_src _ _⟩
  exact isIso_of_reflects_iso _ (Functor.pi' r)

end CategoryTheory.Adjunction

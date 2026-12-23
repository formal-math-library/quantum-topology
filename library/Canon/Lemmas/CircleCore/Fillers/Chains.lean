/-
Simplices with given faces in a Segal space.
-/
import Canon.Lemmas.CircleCore.Fillers.Boxes
import Canon.Lemmas.CircleCore.Fillers.Shapes

/-!
# Simplices with given faces

In an injectively fibrant diagram of Segal spaces a simplex can be chosen with given faces opposite
to the vertices in any set that contains the first and the last vertex but not all of them.

## Main results

* `AdditionalLemmas.CircleCore.rlp_toFaces_opposite`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)

noncomputable section

namespace AdditionalLemmas.CircleCore

section Flip

variable {C E : Type} [SmallCategory C] [SmallCategory E] {Z : C ⥤ E ⥤ SSet.{u}}

/-- An injectively fibrant diagram of diagrams is injectively fibrant in the first direction. -/
theorem isInjectivelyFibrant_flip_obj (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z)) (e : E) :
    IsInjectivelyFibrant (Z.flip.obj e) := by
  refine isInjectivelyFibrant_obj (isInjectivelyFibrant_of_iso
    (isInjectivelyFibrant_comp hZ (Prod.braiding E C))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => ?_)) e
  exact (Category.comp_id _).trans
    (((Z.map f.2).naturality f.1).symm.trans (Category.id_comp _).symm)

end Flip

/-- The faces of a simplex opposite to given vertices. -/
abbrev opposite {n : ℕ} {ι : Type} (v : ι → Fin (n + 2)) (j : ι) : op ⦋n + 1⦌ ⟶ op ⦋n⦌ :=
  (SimplexCategory.δ (v j)).op

/-- The faces opposite to the first, the last and further vertices generate the faces before and
after another vertex and those opposite to the given ones. -/
theorem faceShape_opposite {n : ℕ} {ι : Type} {v : ι → Fin (n + 2)} (h₀ : ∃ j, v j = 0)
    (h₁ : ∃ j, v j = Fin.last _) {p : Fin (n + 2)} (hp : ∀ j, v j ≠ p) :
    faceShape.{u} (opposite v) = Checks.FunctorSpace.splitShape p (Set.range v) := by
  ext d x
  have key (j : ι) : (∃ t : op ⦋n⦌ ⟶ d, (SimplexCategory.δ (v j)).op ≫ t = x.down) ↔
      ∀ t, x.down.unop.toOrderHom t ≠ v j := by
    refine ⟨?_, fun h => ⟨(SimplexCategory.factor_δ x.down.unop (v j)).op, Quiver.Hom.unop_inj
      (SimplexCategory.factor_δ_spec _ (v j) h)⟩⟩
    rintro ⟨t, ht⟩ i
    rw [← ht]
    exact Fin.succAbove_ne _ _
  constructor
  · rintro ⟨j, t, h⟩
    exact .inr (.inr ⟨v j, ⟨j, rfl⟩, (key j).1 ⟨t, h⟩⟩)
  · rintro (h | h | ⟨_, ⟨j, rfl⟩, h⟩)
    · obtain ⟨j, hj⟩ := h₁
      refine ⟨j, (key j).2 fun t e => hp j (le_antisymm ?_ ?_)⟩
      · exact e ▸ h t
      · exact hj ▸ Fin.le_last p
    · obtain ⟨j, hj⟩ := h₀
      refine ⟨j, (key j).2 fun t e => hp j (le_antisymm ?_ ?_)⟩
      · exact hj ▸ Fin.zero_le p
      · exact e ▸ h t
    · exact ⟨j, (key j).2 h⟩

/-- **Simplices with given faces.** -/
theorem rlp_toFaces_opposite {E : Type} [SmallCategory E] {Z : SimplexCategoryᵒᵖ ⥤ E ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z)) (hS : ∀ e, IsSegalSpace (Z.flip.obj e))
    {n : ℕ} {ι : Type} {v : ι → Fin (n + 2)} (h₀ : ∃ j, v j = 0) (h₁ : ∃ j, v j = Fin.last _)
    {p : Fin (n + 2)} (hp : ∀ j, v j ≠ p) :
    (monomorphisms (E ⥤ SSet.{u})).rlp (toFaces Z (opposite v)) :=
  rlp_toFaces hZ fun e => isWeakEquivalence_toFaces e (by
    rw [faceShape_opposite h₀ h₁ hp]
    exact Checks.FunctorSpace.rlp_res_splitShape
      (hasFibrantRestrictions (isInjectivelyFibrant_flip_obj hZ e)) (hS e) p
      fun ⟨j, hj⟩ => hp j hj)

end AdditionalLemmas.CircleCore

end

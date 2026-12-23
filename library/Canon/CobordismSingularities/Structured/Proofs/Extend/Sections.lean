import Canon.CobordismSingularities.Test.Proofs.Equivalences
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Sections of maps with extensions

A map of simplicial sets over whose simplices every compatible choice on the faces extends has a
section: data attached to the simplices may be chosen compatibly with the faces.

## Main results

* `CobordismSingularities.Extend.exists_section`: the section.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat

noncomputable section

namespace CobordismSingularities.Extend

variable {T B : SSet.{u}} (π : T ⟶ B)

/-- Compatible simplices over the faces extend to a simplex over the given one, and every vertex
has a simplex over it. -/
def HasExtensions : Prop :=
  (∀ x : B _⦋0⦌, ∃ y : T _⦋0⦌, π.app _ y = x) ∧
    ∀ (n : ℕ) (x : B _⦋n + 1⦌) (t : Fin (n + 2) → T _⦋n⦌), (∀ i, π.app _ (t i) = B.δ i x) →
      (∀ (m : ℕ) (f g : ⦋m⦌ ⟶ ⦋n⦌) (i j : Fin (n + 2)),
        f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j → T.map f.op (t i) = T.map g.op (t j)) →
      ∃ y : T _⦋n + 1⦌, π.app _ y = x ∧ ∀ i, T.δ i y = t i

variable {π}

/-- **A map over whose simplices choices on the faces extend has a section.** -/
theorem exists_section (h : HasExtensions π) : ∃ s : B ⟶ T, s ≫ π = 𝟙 B := by
  have hI : SSet.modelCategoryQuillen.I.rlp π := by
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a b} sq => ?_⟩
    cases n with
    | zero =>
      obtain ⟨y, hy⟩ := h.1 (SSet.yonedaEquiv b)
      exact ⟨⟨{ l := SSet.yonedaEquiv.symm y
                fac_left := SSet.boundary.hom_ext₀
                fac_right := by rw [SSet.yonedaEquiv_symm_comp, hy, Equiv.symm_apply_apply] }⟩⟩
    | succ n =>
      have hc : ∀ (m : ℕ) (f g : ⦋m⦌ ⟶ ⦋n⦌) (i j : Fin (n + 2)),
          f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j →
          T.map f.op (SSet.yonedaEquiv (SSet.boundary.ι i ≫ a)) =
            T.map g.op (SSet.yonedaEquiv (SSet.boundary.ι j ≫ a)) := by
        intro m f g i j e
        rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← Category.assoc,
          ← Category.assoc]
        congr 2
        rw [← cancel_mono (SSet.boundary (n + 1)).ι, Category.assoc, Category.assoc,
          SSet.boundary.ι_ι, SSet.boundary.ι_ι]
        exact ((SSet.stdSimplex.map_comp f (SimplexCategory.δ i)).symm.trans
          (congrArg SSet.stdSimplex.map e)).trans (SSet.stdSimplex.map_comp g _)
      have hb : ∀ i, π.app _ (SSet.yonedaEquiv (SSet.boundary.ι i ≫ a)) =
          B.δ i (SSet.yonedaEquiv b) := fun i => by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, SSet.boundary.ι_ι_assoc,
          SSet.stdSimplex.yonedaEquiv_δ_comp]
      obtain ⟨y, hy, hy'⟩ := h.2 n _ _ hb hc
      refine ⟨⟨{ l := SSet.yonedaEquiv.symm y, fac_left := ?_, fac_right := ?_ }⟩⟩
      · refine SSet.boundary.hom_ext fun i => ?_
        rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hy',
          Equiv.symm_apply_apply]
      · rw [SSet.yonedaEquiv_symm_comp, hy, Equiv.symm_apply_apply]
  rw [← SSet.rlp_monomorphisms] at hI
  have : HasLiftingProperty (⊥ : B.Subcomplex).ι π :=
    hI _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to T) (⊥ : B.Subcomplex).ι π (𝟙 B) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

end CobordismSingularities.Extend

/-
Natural equivalences times a fixed simplicial set.
-/
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.ForgetConservative

/-!
# Natural equivalences times a fixed simplicial set

## Main results

* `InfinityCat.AreNaturallyEquivalentOver.whiskerRight_comp`: maps naturally equivalent over a
  base stay so after multiplying with a simplicial set and composing with a map over a map of
  the bases.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Naturally equivalent maps over a base `B` have naturally equivalent images under a family of
maps, over a map from the product of `B` with the parameters. -/
theorem AreNaturallyEquivalentOver.whiskerRight_comp {K X L V B S : SSet.{u}} {b : X ⟶ B}
    {q : V ⟶ S} [InnerFibration q] {f g : K ⟶ X} (h : AreNaturallyEquivalentOver b f g)
    (Ψ : X ⊗ L ⟶ V) (γ : B ⊗ L ⟶ S) (hΨ : Ψ ≫ q = b ▷ L ≫ γ) :
    AreNaturallyEquivalentOver q (f ▷ L ≫ Ψ) (g ▷ L ≫ Ψ) := by
  obtain ⟨H, h₀, h₁, hH, hi⟩ := h.exists_invertibleTransformation
  let T : (K ⊗ L) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ L :=
    lift (lift (fst _ _ ≫ fst K L) (snd _ _)) (fst _ _ ≫ snd K L)
  refine areNaturallyEquivalentOver_of_transformation (T ≫ H ▷ L ≫ Ψ)
    (by rw [← h₀]; rfl) (by rw [← h₁]; rfl) ?_ fun z => ?_
  · rw [Category.assoc, Category.assoc, Category.assoc, hΨ, ← comp_whiskerRight_assoc, hH,
      comp_whiskerRight, comp_whiskerRight]
    rfl
  · refine isInvertibleEdge_of_edge_eq ?_
      ((isInvertibleEdge_tensor (hi z.1) (isInvertibleEdge_id z.2)).map Ψ)
    have e : lift (SSet.const z) (𝟙 Δ[1]) ≫ T ≫ H ▷ L =
        lift (lift (SSet.const z.1) (𝟙 Δ[1]) ≫ H) (SSet.const z.2) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rfl
      · rfl
    rw [reassoc_of% e, SSet.yonedaEquiv_comp]
    exact congrArg (Ψ.app _) (Prod.ext rfl
      (const_app_one (A := (Δ[1] : SSet.{u})) z.2 (SSet.yonedaEquiv (𝟙 Δ[1]))).symm)

end InfinityCat

end

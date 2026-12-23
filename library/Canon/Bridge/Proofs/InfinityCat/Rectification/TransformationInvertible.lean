/-
Invertible components of transformations.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.TransformationComposite
import Canon.Bridge.Proofs.InfinityCat.Segal.FibreInvertible
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Invertible components of transformations

Two transformations out of one map compare the maps at their ends as soon as the first is
invertible, by a transformation invertible wherever the second one is.

## Main results

* `InfinityCat.exists_transformation_between`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

noncomputable section

variable {B X : SSet.{u}} [Quasicategory X]

variable {C : Type u} [Category.{0} C] {π : X ⟶ nerve C} {β : B ⟶ nerve C}

/-- An invertible transformation and a transformation, with one start, give a transformation
between their ends, invertible where the second is. -/
theorem exists_transformation_between {F G : B ⟶ X} (H K : B ⊗ Δ[1] ⟶ X)
    (h : ι₀ ≫ H = ι₀ ≫ K) (hF : ι₁ ≫ H = F) (hG : ι₁ ≫ K = G)
    (hH : H ≫ π = fst _ _ ≫ β) (hK : K ≫ π = fst _ _ ≫ β) (hi : IsInvertibleTransformation H) :
    ∃ L : B ⊗ Δ[1] ⟶ X, ι₀ ≫ L = F ∧ ι₁ ≫ L = G ∧ L ≫ π = fst _ _ ≫ β ∧
      ∀ v, IsEquivalenceEdge_o (Edge.mk' (track K v)) →
        IsEquivalenceEdge_o (Edge.mk' (track L v)) := by
  have hb₀ : (ι₀ ≫ H) ≫ π = β := by rw [Category.assoc, hH, ι₀_fst_assoc]
  have hb₁ : F ≫ π = β := by rw [← hF, Category.assoc, hH, ι₁_fst_assoc]
  have := innerFibration_of_quasicategory_nerve π
  obtain ⟨R, hR₀, hR₁, hRπ, hR⟩ := (AreNaturallyEquivalentOver.symm_of_nerve (π := π)
    (areNaturallyEquivalentOver_of_transformation (F := ι₀ ≫ H) (G := F) H rfl hF
      (by rw [hb₀, hH]) hi)).exists_invertibleTransformation
  obtain ⟨L, hL₀, hL₁, hLπ, hL⟩ := exists_composite_transformation R K hR₀ (hR₁.trans h) hRπ
    (by rw [hK, hb₁])
  exact ⟨L, hL₀, hL₁.trans hG, by rw [hLπ, hb₁],
    fun v hv => hL v ((isInvertibleTransformation_iff_edges R).1 hR v) hv⟩

end

end InfinityCat

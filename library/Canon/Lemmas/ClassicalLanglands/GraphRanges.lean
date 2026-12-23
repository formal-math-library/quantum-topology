import Canon.ClassicalLanglands.DiscAroundTuple
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The union of the graphs of a tuple as a set

For a separated `X` the ideal of the graphs is supported on the union of their images, and the
images pull back along a map of test schemes to the images of the composed graphs.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S S' : Over B} {ι : Type v}

/-- For a separated `X` the ideal of the graphs is supported on the union of their images. -/
theorem coe_support_graphsIdeal [Fintype ι] [IsSeparated X.hom] (x : ι → (S ⟶ X)) :
    ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom)) =
      ⋃ i, Set.range (pullback.lift (x i).left (𝟙 S.left) (by simp) :
        S.left ⟶ pullback X.hom S.hom) := by
  classical
  set σ := fun i ↦ (pullback.lift (x i).left (𝟙 S.left) (by simp) :
    S.left ⟶ pullback X.hom S.hom)
  have hσ : ∀ i, ((σ i).ker.support : Set ↑(pullback X.hom S.hom)) = Set.range (σ i) := by
    intro i
    have : IsClosedImmersion (σ i ≫ pullback.snd X.hom S.hom) := by
      rw [pullback.lift_snd]
      infer_instance
    have := IsClosedImmersion.of_comp (σ i) (pullback.snd X.hom S.hom)
    rw [Scheme.Hom.support_ker, (σ i).isClosedEmbedding.isClosed_range.closure_eq]
  have hprod : ∀ s : Finset ι, ((∏ i ∈ s, (σ i).ker).support : Set _) =
      ⋃ i ∈ s, Set.range (σ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul,
        TopologicalSpace.Closeds.coe_sup, hσ a, ih]
      simp
  simpa [graphsIdeal, σ] using hprod Finset.univ

/-- The image of the graph of a composed point is the preimage of the image of the graph. -/
theorem range_graph_comp (a : S' ⟶ S) (p : S ⟶ X) :
    Set.range (pullback.lift (a ≫ p).left (𝟙 S'.left) (by simp) :
        S'.left ⟶ pullback X.hom S'.hom) =
      (X ◁ a).left ⁻¹' Set.range (pullback.lift p.left (𝟙 S.left) (by simp) :
        S.left ⟶ pullback X.hom S.hom) := by
  have h₁ : IsPullback (pullback.map X.hom S'.hom X.hom S.hom (𝟙 _) a.left (𝟙 _) (by simp)
        (by simp)) (pullback.snd X.hom S'.hom) (pullback.snd X.hom S.hom) a.left :=
    IsPullback.of_right
      (by simpa [pullback.map, pullback.lift_fst] using IsPullback.of_hasPullback X.hom S'.hom)
      (by simp [pullback.map, pullback.lift_snd]) (IsPullback.of_hasPullback X.hom S.hom)
  have h₂ : IsPullback (pullback.lift (a ≫ p).left (𝟙 S'.left) (by simp) :
        S'.left ⟶ pullback X.hom S'.hom) a.left (X ◁ a).left
      (pullback.lift p.left (𝟙 S.left) (by simp)) := by
    refine (IsPullback.of_right (t := h₁.flip) ?_ ?_)
    · rw [pullback.lift_snd, pullback.lift_snd]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    · apply pullback.hom_ext <;>
        simp [pullback.lift_fst, pullback.lift_snd,
          pullback.lift_snd_assoc]
  rw [← h₂.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr h₂.isoPullback.hom.surjective, Set.image_univ]
  exact Scheme.Pullback.range_fst _ _

end ClassicalLanglands

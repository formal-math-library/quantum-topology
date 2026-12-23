/-
The twists of the holes do not change the component of a bracketing.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.ModelTwists
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry

/-!
# The hole twists and the graph of moves

Composing a parametrisation with the twist of a hole is applying a homeomorphism of the surface
which moves every class of standard markings within its component.  So the markings of a bracketing
in the two parametrisations lie in one component.

## Main results

* `BordismPresentation.GenusZero.treeConnected_of_classImage`.
* `BordismPresentation.GenusZero.treeConnected_holeTwist`: composing a parametrisation with the
  twist of a hole keeps the component.
-/

open scoped Manifold ContDiff
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Φ Ψ : ℂ → S} {t : Bracketing Unit}

/-- If a homeomorphism carries one parametrisation to another on the points of a bracketing's
marking and moves every class within its component, the two markings lie in one component. -/
theorem treeConnected_of_classImage (h : homeoGroup X.orientation (∅ : Set S)) {D : Set ℂ}
    (hC : ∀ C ∈ treeCircles t, C ⊆ D) (hp : treePoints t ⊆ D) (hA : ∀ A ∈ treeSeams t, A ⊆ D)
    (hh : ∀ z ∈ D, (h : S ≃ₜ S) (Φ z) = Ψ z)
    (hr : ∀ a : StandardMarkingClass X, (planarMoveGraph X).Reachable a (classImage h a)) :
    TreeConnected X Φ t Ψ t := by
  intro M M' hM hM' hT hT'
  have himg : ∀ A ⊆ D, (h : S ≃ₜ S) '' (Φ '' A) = Ψ '' A := fun A hAD => by
    rw [image_image]
    exact image_congr fun z hz => hh z (hAD hz)
  have he : M' = imageMarking h M := by
    refine Marking.ext ?_ ?_ ?_
    · show M'.curves = (fun c => (h : S ≃ₜ S) '' c) '' M.curves
      rw [hT.curves_eq, hT'.curves_eq, image_image]
      exact image_congr fun C hC' => (himg C (hC C hC')).symm
    · show M'.points = (h : S ≃ₜ S) '' M.points
      rw [hT.points_eq, hT'.points_eq, himg _ hp]
    · show M'.seams = (fun A => (h : S ≃ₜ S) '' A) '' M.seams
      rw [hT.seams_eq, hT'.seams_eq, image_image]
      exact image_congr fun A hA' => (himg A (hA A hA')).symm
  subst he
  exact hr (stdVertex M hM)

/-- The curves and points of a bracketing lie in the closed model. -/
theorem treeCircles_points_subset (ht : size t = k) :
    (∀ C ∈ treeCircles t, C ⊆ modelDisc k) ∧ treePoints t ⊆ modelDisc k := by
  subst ht
  refine ⟨fun C hC => (treeCircle_subset hC).trans modelRegion_subset_modelDisc,
    treePoints_subset.trans (sUnion_subset fun C hC => ?_)⟩
  exact (treeCircle_subset hC).trans modelRegion_subset_modelDisc

/-- **The twist of a hole keeps the component.**  The markings of a bracketing in a
parametrisation and in its composite with the twist of a hole lie in one component. -/
theorem treeConnected_holeTwist (hΦ : IsParam X k Φ) {j : ℕ} (hj : j < k) (ht : size t = k) :
    TreeConnected X Φ t (Φ ∘ holeTwist k j) t := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · intro M M' hM hM' hT hT'
    have hp : pieces 0 t = [] := by
      cases t with
      | leaf a => rfl
      | join l r =>
        have := one_le_size l
        have := one_le_size r
        rw [size_join] at ht
        omega
    have he : M = M' := Marking.ext
      (by rw [hT.curves_eq, hT'.curves_eq]; simp [treeCircles, hp])
      (by rw [hT.points_eq, hT'.points_eq]; simp [treePoints, hp])
      (by rw [hT.seams_eq, hT'.seams_eq]; simp [treeSeams, hp])
    subst he
    exact SimpleGraph.Reachable.refl _
  obtain ⟨h, hh, hr⟩ := exists_reachable_holeTwist hΦ hk hj
  obtain ⟨hC, hp⟩ := treeCircles_points_subset ht
  exact treeConnected_of_classImage h hC hp (fun A hA => ht ▸ treeSeam_subset hA) hh hr

end BordismPresentation.GenusZero

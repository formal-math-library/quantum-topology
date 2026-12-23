/-
Volumes of manifolds whose balls about a point map isometrically.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.HausdorffVolumeOn
import Canon.Lemmas.Hyperbolic.IsometryLift
import Canon.Lemmas.MeasureTheory.DisjointTranslates

/-!
# Distance preserving maps of balls and the volume

If for every radius the closed ball about a point of a complete hyperbolic manifold maps into
another one keeping the distances, the volume of the first manifold is at most that of the second:
the volumes are the Hausdorff measures, and the balls exhaust the first manifold.

## Main results

* `Hyperbolic.volume_le_of_forall_exists_isometricOn`: the comparison of the volumes.
-/

noncomputable section

open Metric Set

namespace Hyperbolic

/-- The volume of a structure is the Hausdorff measure for the distance of the structure: both are
the volume of a set with one point in each orbit. -/
theorem CompleteStructure.volume_eq_hausdorffVolume_manifoldDist {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) :
    S.volume = @hausdorffVolume 3 X S.metricSpace.toEMetricSpace := by
  have : ContinuousConstSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.continuous⟩
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) fun p => by
      obtain ⟨ρ, hρ, hρ'⟩ := S.exists_pos_forall_mem_dist_lt p
      refine ⟨ball p (ρ / 2), ball_mem_nhds p (half_pos hρ), fun γ ⟨_, ⟨q, hq, rfl⟩, hγq⟩ =>
        Subtype.ext (hρ' γ γ.2 ?_)⟩
      calc dist p (γ • p) ≤ dist p (γ • q) + dist (γ • q) (γ • p) := dist_triangle _ _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add (dist_comm p (γ • q) ▸ mem_ball.1 hγq)
          ((γ.1.dist_eq q p).trans_lt (mem_ball.1 hq))
        _ = ρ := add_halves ρ
  have huniq : ∀ a ∈ F, ∀ γ : S.Γ, γ • a ∈ F → γ = 1 := fun a ha γ hγ =>
    (hF a).unique hγ (by rwa [one_smul])
  have hinj : InjOn S.proj F := fun a ha b hb hab => by
    obtain ⟨γ, hγ, hγa⟩ := S.proj_eq_iff_exists_mem.1 hab
    have h1 : γ = 1 := congrArg Subtype.val (huniq a ha ⟨γ, hγ⟩ (by
      show γ a ∈ F
      rwa [hγa]))
    rw [← hγa, h1]
    rfl
  have hsurj : S.proj '' F = univ := eq_univ_of_forall fun y => by
    obtain ⟨p, rfl⟩ := S.proj_surj y
    obtain ⟨γ, hγ, -⟩ := hF p
    exact ⟨γ • p, hγ, S.proj_apply_of_mem γ.2 p⟩
  have hvol : S.volume = MeasureTheory.volume F := by
    refine le_antisymm (S.volume_le_of_forall_exists_mem hFm fun p => ?_)
      (le_iSup₂_of_le F ⟨hFm, fun g hg hg1 => disjoint_left.2 ?_⟩ le_rfl)
    · obtain ⟨γ, hγ, -⟩ := hF p
      exact ⟨γ, γ.2, hγ⟩
    · rintro _ ⟨a, ha, rfl⟩ hga
      exact hg1 (congrArg Subtype.val (huniq a ha ⟨g, hg⟩ hga))
  rw [hvol, UpperHalfSpace.volume_eq_euclideanHausdorffMeasure]
  exact (@hausdorffVolume_eq_of_locally_isometric UpperHalfSpace X _ _ _ _ S.metricSpace 3 S.proj
    (fun p => S.locIsoOn_proj p (mem_univ p)) F hFm hinj hsurj).symm

/-- If for every radius the closed ball about `x` in `S` has a map into `T` keeping the
distances, the volume of `S` is at most the volume of `T`. -/
theorem volume_le_of_forall_exists_isometricOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (S : CompleteStructure X) (T : CompleteStructure Y) (x : X)
    (h : ∀ r : ℝ, ∃ f : X → Y, ∀ p q, S.manifoldDist x p ≤ r → S.manifoldDist x q ≤ r →
      T.manifoldDist (f p) (f q) = S.manifoldDist p q) : S.volume ≤ T.volume := by
  let _ := S.metricSpace
  let _ := T.metricSpace
  rw [S.volume_eq_hausdorffVolume_manifoldDist, T.volume_eq_hausdorffVolume_manifoldDist,
    ← hausdorffVolumeOn_univ,
    ← iUnion_closedBall_nat x, hausdorffVolumeOn_iUnion_of_monotone 3
      fun m n hmn => closedBall_subset_closedBall (Nat.cast_le.2 hmn)]
  refine iSup_le fun n => ?_
  obtain ⟨f, hf⟩ := h n
  have hd : ∀ p ∈ closedBall x (n : ℝ), ∀ q ∈ closedBall x (n : ℝ),
      dist (f p) (f q) = dist p q := fun p hp q hq =>
    hf p q (mem_closedBall'.1 hp) (mem_closedBall'.1 hq)
  set A := closedBall x (n : ℝ) with hA
  -- the inverse of `f` on the image of the ball keeps the distances
  rcases isEmpty_or_nonempty A with hA0 | hA0
  · simp [Set.isEmpty_coe_sort.1 hA0, hausdorffVolumeOn]
  have : Nonempty X := ⟨x⟩
  set g := Function.invFunOn f A
  have hg : ∀ y ∈ f '' A, g y ∈ A ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hLip : LipschitzOnWith 1 g (f '' A) := LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
    rw [NNReal.coe_one, one_mul, ← hd _ (hg y hy).1 _ (hg y' hy').1, (hg y hy).2, (hg y' hy').2]
  have hsub : A ⊆ g '' (f '' A) := fun p hp => by
    refine ⟨f p, mem_image_of_mem f hp, dist_le_zero.1 (le_of_eq ?_)⟩
    rw [← hd _ (hg _ (mem_image_of_mem f hp)).1 _ hp, (hg _ (mem_image_of_mem f hp)).2, dist_self]
  calc hausdorffVolumeOn 3 A ≤ hausdorffVolumeOn 3 (g '' (f '' A)) :=
        hausdorffVolumeOn_mono 3 hsub
    _ ≤ _ := hausdorffVolumeOn_image_le 3 hLip
    _ ≤ _ := by
      rw [ENNReal.coe_one, one_pow, one_mul, ← hausdorffVolumeOn_univ]
      exact hausdorffVolumeOn_mono 3 (subset_univ _)

end Hyperbolic

/-
The library's notion of preserving orientation agrees with local degree one in homology: the proof.
-/
import Canon.FurtherNotions.SolidTorusOrientation.Statements
import Canon.Lemmas.LocalDegree.TranslationInvariant
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Orientation and the local degree in homology: the proof

## Main results

* `ComparisonTheorems.LocalDegree.preservesOrientation_iff_hasLocalDegree_one_proved`: a map preserves
  orientation at a point exactly when its local degree there is one.
-/

open AlgebraicTopology CategoryTheory Filter Metric Set TopManifold Topology

namespace ComparisonTheorems.LocalDegree

-- the norms on `ℂ` and `ℝ` that the statement uses
attribute [local instance 1100] NormedField.toNormedCommRing Real.normedCommRing

/-- **To preserve orientation is to have the local degree one in homology.**

Route: the argument of the text.  Excision, which moves the class `μ_x` into a neighbourhood of `x`,
is `homologyAlong.bijective_map`, and that the local groups are infinite cyclic is
`homologyAlong.exists_bijective_smul_singleton`.  The retraction of the punctured ball onto a
sphere is `nonempty_homotopyEquiv_ball_diff_sphere`.  The boundary map, which carries the local
degree to the map `y ↦ g y - g x` of the punctured ball, is used in `homologyMap_sub_eq_of_map_eq`.
The Hopf degree theorem is `homotopic_of_homology_map_eq`.  Departures: the degree of a map of
spheres is not named, the maps `y ↦ g y - g x` and `y ↦ y - x` being compared in homology; and the
case `n = 1`, which the Hopf degree theorem does not cover, is
`isOrientationPreservingAt_of_map_eq_of_finrank_eq_one`. -/
theorem preservesOrientation_iff_hasLocalDegree_one_proved :
    (∀ n : ℕ, 1 ≤ n →
      Nonempty (relativeHomology ℤ (univ : Set (EuclideanSpace ℝ (Fin n))) {0}ᶜ (subset_univ _) n
        ≃ₗ[ℤ] ℤ) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r),
        IsIso (localHomologyMap ⟨Subtype.val, continuous_subtype_val⟩
          (⟨x, mem_ball_self hr⟩ : ball x r) x (fun _ h => Subtype.ext h) n)) ∧
      ∀ (μ : LocalOrientation ℤ n (EuclideanSpace ℝ (Fin n)) 0)
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
        (∀ r > 0, ContinuousOn g (ball x r) → (∀ y ∈ ball x r, y ≠ x → g y ≠ g x) →
          ∃! d : ℤ, Published3.HasLocalDegree (translationOrientation μ) (translationOrientation μ)
            g x d) ∧
        (IsOrientationPreservingAt g x ↔
          Published3.HasLocalDegree (translationOrientation μ) (translationOrientation μ) g x 1)) ∧
    ∀ (μ : LocalOrientation ℤ 4 (EuclideanSpace ℝ (Fin 4)) 0)
      (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      (∀ (r θ : ℝ) (w : closedBall (0 : ℂ) 1), 0 < r →
        F !₂[r, θ, (w : ℂ).re, (w : ℂ).im] =
          r • (ν (Circle.exp θ, w) : EuclideanSpace ℝ (Fin 4))) →
      (Knot.PreservesOrientation ν ↔ ∀ r θ x y : ℝ, 0 < r → x ^ 2 + y ^ 2 < 1 →
        Published3.HasLocalDegree (translationOrientation μ) (translationOrientation μ) F
          !₂[r, θ, x, y] 1) := by
  refine ⟨fun n _ => ⟨?_, fun x r hr => ?_, fun μ g x => ⟨fun r hr hc hgx => ?_, ?_⟩⟩,
    fun μ ν F hF => ?_⟩
  · obtain ⟨α, hα⟩ := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n) ▸
      homologyAlong.exists_bijective_smul_singleton ℤ (0 : EuclideanSpace ℝ (Fin n))
    exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ α) hα).symm⟩
  · exact (ConcreteCategory.isIso_iff_bijective _).2 (homologyAlong.bijective_map ℤ _
      isOpen_ball.isOpenEmbedding_subtypeVal ⟨x, mem_ball_self hr⟩ n)
  · exact existsUnique_hasLocalDegree finrank_euclideanSpace_fin (fun _ => rfl) isOpen_ball
      (mem_ball_self hr) hc fun y hy h => by_contra fun hne => hgx y hy hne h
  · exact isOrientationPreservingAt_iff_hasLocalDegree finrank_euclideanSpace_fin (fun _ => rfl) g x
  · -- near the points over the interior, `F` is the map tested by `Knot.PreservesOrientation`
    have hnear {u : EuclideanSpace ℝ (Fin 4)} (h0 : 0 < u 0) (h1 : u 2 ^ 2 + u 3 ^ 2 < 1) :
        (fun v : EuclideanSpace ℝ (Fin 4) => v 0 •
          (ν (Circle.exp (v 1), Knot.discPoint ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 u]
            F := by
      have hO : IsOpen {v : EuclideanSpace ℝ (Fin 4) | 0 < v 0 ∧ v 2 ^ 2 + v 3 ^ 2 < 1} :=
        (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
      filter_upwards [hO.mem_nhds ⟨h0, h1⟩] with v ⟨hv0, hv1⟩
      have hw : ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 := by
        rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq]
        exact le_of_lt hv1
      have hd : (Knot.discPoint ⟨v 2, v 3⟩ : ℂ) = ⟨v 2, v 3⟩ := by
        simp [Knot.discPoint, max_eq_left hw]
      rw [← hF _ _ _ hv0, hd]
      exact congrArg F (by ext i; fin_cases i <;> rfl)
    have hdeg := isOrientationPreservingAt_iff_hasLocalDegree (μ := translationOrientation μ)
      finrank_euclideanSpace_fin (fun _ => rfl) F
    refine ⟨fun h r θ x y hr hxy => (hdeg _).1 ((h _ hr hxy).congr (hnear hr hxy)),
      fun h u h0 h1 => ((hdeg _).2 ?_).congr (hnear h0 h1).symm⟩
    convert h (u 0) (u 1) (u 2) (u 3) h0 h1 using 1
    ext i; fin_cases i <;> rfl

end ComparisonTheorems.LocalDegree

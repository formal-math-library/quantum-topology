/-
Each ball of bridge data is the body of the model with its axis.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.LinkSet
import Canon.Lemmas.BranchedCover.BridgeTangle

/-!
# The two balls of bridge data

The bridges over either family of arcs of bridge data with `g + 1` arcs make, in their ball, a
copy of the body of the model with the axis in it.

## Main statements

* `BranchedCover.BridgeModel.BridgeData.exists_homeomorph_body_upper`,
  `BranchedCover.BridgeModel.BridgeData.exists_homeomorph_body_lower`: the homeomorphisms.
-/

open Set Metric

noncomputable section

namespace BranchedCover.BridgeModel

/-- Bridges over plane arcs, at the height of their ends, are the axis of the model. -/
theorem exists_homeomorph_body_dir {g : ℕ} (A : Fin (g + 1) → Set ℂ)
    (E : Fin (g + 1) → Bool → ℂ) (hA : ∀ i, Jordan.IsArc (A i) (E i false) (E i true))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P = range fun e : Fin (g + 1) × Bool => dir (E e.1 e.2)) :
    ∃ Ψ : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Ψ ⁻¹' closedBall 0 1 = body g ∧ Ψ ⁻¹' ball 0 1 = openBody g ∧
      (∀ i, Ψ '' ({q | q.1 = 0 ∧ q.2 ∈ Icc (leftEnd g i) (rightEnd g i)}) =
        bridgeSet (bridgeHeight P) (dir '' A i)) ∧
      (∀ i, Ψ (0, leftEnd g i) = dir (E i false)) ∧
      (∀ i, Ψ (0, rightEnd g i) = dir (E i true)) ∧
      Ψ '' ({q | q.1 = 0} ∩ body g) = bridgeSet (bridgeHeight P) (dir '' ⋃ i, A i) := by
  set d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    ⟨dir z, mem_sphere_zero_iff_norm.2 (norm_dir z)⟩
  have hdinj : Function.Injective d := fun z w h => dir_injective (congrArg Subtype.val h)
  have hval : ∀ S : Set ℂ, Subtype.val '' (d '' S) = dir '' S := fun S => by rw [image_image]
  obtain ⟨p, hp⟩ : ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ i, p ∉ d '' A i := by
    refine ⟨⟨EuclideanSpace.single 2 1, by simp⟩, fun i => ?_⟩
    rintro ⟨z, -, h⟩
    have h2 : dir z 2 = 1 := by
      rw [show dir z = EuclideanSpace.single 2 1 from congrArg Subtype.val h]
      simp
    linarith [dir_two_neg z]
  obtain ⟨Ψ, h1, h2, h3, h4, h5, h6⟩ := exists_homeomorph_body_bridges (fun i => d '' A i)
    (fun i => d (E i false)) (fun i => d (E i true))
    (fun i => (hA i).image (continuous_dir.subtype_mk _).continuousOn hdinj.injOn)
    (fun i j hij => (disjoint_image_iff hdinj).2 (hd hij)) hp
    (h := bridgeHeight P) (continuous_bridgeHeight P).continuousOn
    (fun i σ _ => bridgeHeight_mem_Ico P σ) fun i σ hσ => by
      obtain ⟨z, hz, rfl⟩ := hσ
      rw [bridgeHeight_eq_zero_iff (hP ▸ (finite_range _).isClosed) (hP ▸ range_nonempty _),
        hdinj.eq_iff, hdinj.eq_iff, hP]
      constructor
      · rintro ⟨⟨j, c⟩, hjc⟩
        obtain rfl : E j c = z := dir_injective hjc
        have hjA : E j c ∈ A j := by
          cases c
          exacts [(hA j).left_mem, (hA j).right_mem]
        obtain rfl : j = i := by_contra fun h => disjoint_left.1 (hd h) hjA hz
        cases c <;> simp
      · rintro (rfl | rfl)
        exacts [⟨(i, false), rfl⟩, ⟨(i, true), rfl⟩]
  refine ⟨Ψ, h1, h2, fun i => by rw [h3, hval], h4, h5, ?_⟩
  rw [h6, image_iUnion, image_iUnion]
  simp only [hval]

namespace BridgeData

variable {g : ℕ} (D : BridgeData (g + 1))

/-- The ball with the upper bridges is the body with its axis. -/
theorem exists_homeomorph_body_upper :
    ∃ Ψ : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Ψ ⁻¹' closedBall 0 1 = body g ∧ Ψ ⁻¹' ball 0 1 = openBody g ∧
      (∀ i, Ψ '' ({q | q.1 = 0 ∧ q.2 ∈ Icc (leftEnd g i) (rightEnd g i)}) =
        bridgeSet (bridgeHeight D.points) (dir '' D.upper i)) ∧
      (∀ i, Ψ (0, leftEnd g i) = dir (D.upperEnd i false)) ∧
      (∀ i, Ψ (0, rightEnd g i) = dir (D.upperEnd i true)) ∧
      Ψ '' ({q | q.1 = 0} ∩ body g) = D.bridges D.upper :=
  exists_homeomorph_body_dir _ _ D.isArc_upper D.disjoint_upper rfl

/-- The ball with the lower bridges is the body with its axis. -/
theorem exists_homeomorph_body_lower :
    ∃ Ψ : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Ψ ⁻¹' closedBall 0 1 = body g ∧ Ψ ⁻¹' ball 0 1 = openBody g ∧
      (∀ i, Ψ '' ({q | q.1 = 0 ∧ q.2 ∈ Icc (leftEnd g i) (rightEnd g i)}) =
        bridgeSet (bridgeHeight D.points) (dir '' D.lower i)) ∧
      (∀ i, Ψ (0, leftEnd g i) = dir (D.lowerEnd i false)) ∧
      (∀ i, Ψ (0, rightEnd g i) = dir (D.lowerEnd i true)) ∧
      Ψ '' ({q | q.1 = 0} ∩ body g) = D.bridges D.lower := by
  refine exists_homeomorph_body_dir _ _ D.isArc_lower D.disjoint_lower ?_
  have h := congrArg (dir '' ·) D.ends_eq
  simp only [← range_comp] at h
  exact h

end BridgeData

end BranchedCover.BridgeModel

/-
Curves whose images are given disjoint tame knots.
-/
import Canon.Knot.Tame

/-!
# Parametrisations of tame links

## Main results

* `BranchedCover.exists_isEmbedding_iUnion`: finitely many disjoint tame knots are the images of the
  circles under an embedding of as many circles.
* `Knot.IsTame.exists_isEmbedding`: the case of one knot.
-/

open Set Topology Metric

namespace BranchedCover

/-- Finitely many disjoint tame knots of the 3-sphere are the images of the circles under an
embedding of as many circles. -/
theorem exists_isEmbedding_iUnion {n : ℕ}
    {K : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) (ht : ∀ i, Knot.IsTame (K i)) :
    ∃ γ : Fin n × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding γ ∧
      range γ = ⋃ i, K i ∧ ∀ i, Knot.IsTame (range fun z => γ (i, z)) := by
  have hK := ht
  choose ν hν hνK _ using ht
  let γ : Fin n × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q =>
    ν q.1 (q.2, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hr : ∀ i, range (fun z => γ (i, z)) = K i := fun i => by
    rw [← hνK i]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, congrArg (ν i) (Prod.ext rfl (Subtype.ext (Eq.symm hw)))⟩
  have hc : Continuous γ := continuous_prod_of_discrete_left.2 fun i =>
    (hν i).continuous.comp (by fun_prop)
  have hi : Function.Injective γ := by
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) ((hr i).subset ⟨z, rfl⟩) ((hr j).subset ⟨w, h.symm⟩)
    exact Prod.ext rfl (congrArg Prod.fst ((hν i).injective h))
  refine ⟨γ, (hc.isClosedEmbedding hi).isEmbedding, ?_, fun i => (hr i).symm ▸ hK i⟩
  ext x
  simp only [← hr, mem_iUnion, mem_range, Prod.exists]

/-- A tame knot is the image of an embedding of one circle. -/
theorem _root_.Knot.IsTame.exists_isEmbedding
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : Knot.IsTame K) :
    ∃ γ : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding γ ∧
      range γ = K ∧ ∀ i, Knot.IsTame (range fun z => γ (i, z)) := by
  have h := exists_isEmbedding_iUnion (n := 1) (K := fun _ => K)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => hK
  rwa [iUnion_const] at h

end BranchedCover

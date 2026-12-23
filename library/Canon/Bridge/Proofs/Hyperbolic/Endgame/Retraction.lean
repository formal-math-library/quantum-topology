import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.HeightChange

/-!
# A retraction onto a horoball truncation

Lowering the points of the cusps to the heights of truncation retracts the orbit space onto the
truncation, for any number of cusps.

Route: height change on the cusp ends.

## Main results

* `Canon.IsHoroballTruncationBy.exists_leftInverse`: the retraction.
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

variable {ι M : Type*} [Finite ι] [TopologicalSpace M]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

/-- The inclusion of a truncation in the orbit space has a continuous left inverse. -/
theorem IsHoroballTruncationBy.exists_leftInverse (H : IsHoroballTruncationBy Γ g h a b j e) :
    ∃ r : C(MulAction.orbitRel.Quotient Γ UpperHalfSpace3, M), ∀ x, r (j x) = x := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  have hinj := hE.isOpenEmbedding.injective
  set low := changeHeight η E fun i t => min t (h i)
  have hlow : Continuous low := continuousOn_univ.1 <|
    continuousOn_changeHeight hE.isOpenEmbedding hE.eta_lt
      (fun i => hE.isClosed_image i _ (hE.eta_lt i)) (fun i _ _ ht => min_eq_left ht)
      (fun i _ _ _ => by fun_prop) fun i _ hp _ => lt_min hp (hE.eta_lt i)
  have hrange : ∀ y, low y ∈ range j ∧ (y ∈ range j → low y = y) := fun y => by
    simp only [low]
    by_cases hy : ∃ i p, η i < p.2 ∧ E i p = y
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [changeHeight_apply _ hinj hp, hE.mem_range_iff (lt_min hp (hE.eta_lt i))]
      exact ⟨min_le_right _ _, fun hr => by
        show E i (p.1, min p.2 (h i)) = E i p
        rw [min_eq_left ((hE.mem_range_iff hp).1 hr)]⟩
    · push Not at hy
      rw [changeHeight_of_notMem _ hy]
      refine ⟨?_, fun _ => rfl⟩
      rw [hE.range_eq, mem_compl_iff, mem_iUnion]
      rintro ⟨i, p, hp, rfl⟩
      exact hy i p ((hE.eta_lt i).trans hp) rfl
  refine ⟨⟨fun y => H.isEmbedding.toHomeomorph.symm ⟨_, (hrange y).1⟩,
    H.isEmbedding.toHomeomorph.symm.continuous.comp (hlow.subtype_mk _)⟩, fun x => ?_⟩
  refine H.isEmbedding.injective ?_
  refine (congrArg Subtype.val (H.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, _⟩)).trans ?_
  exact (hrange (j x)).2 (mem_range_self x)

end Canon

end

/-
Surgery on the Y-clasper with twisted leaves gives a manifold which is not simply connected.
-/
import Canon.Lemmas.Clasper.IcosahedralMeridian
import Canon.Lemmas.Clasper.SphereCocycle

/-!
# The fundamental group of the surgery along the Y-clasper with twisted leaves

The six cores of the solid tori of `Clasper.twistedY` are those of the flat Y-clasper, as the
twist fixes the cores.  Their cocycle `Clasper.exists_isCocycleOn_coreComplement` gives a
homomorphism of the group of the link onto a group of permutations of five letters which kills
the six parallels, so it factors through the group of the surgered manifold; it is not trivial on
a meridian.  So that manifold is not simply connected.

## Main results

* `Clasper.not_simplyConnectedSpace_of_isOrientedDehnSurgery_twistedY`: the conclusion.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Clasper

/-- The chart of a constituent of the Y-clasper with twisted leaves at a point of the parallel or
of the core of a place, in the model space. -/
theorem twistedYChart_place (v : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3) (p : ℝ × ℂ) :
    twistedYChart (endConstituent v) (slotRot (endSlot v) p) =
      Sum.elim (fun k : Fin 3 => slotRot k (stdFlip false (leafTwist p)))
        (Sum.elim (fun _ => p) fun x => slotRot x.2 p) v := by
  rcases v with k | d | ⟨i, k⟩
  · show slotRot k (stdFlip false (leafTwist (slotRot 0 p))) = _
    rw [slotRot_zero]
    rfl
  · exact d.elim0
  · rfl

/-- A point of the model space lies on one of the cores of the Y-clasper with twisted leaves if
and only if one of the six levels vanishes at it. -/
theorem exists_place_eq_iff (p : ℝ × ℂ) :
    (∃ (v : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3) (t : ℝ),
      twistedYChart (endConstituent v) (slotRot (endSlot v) (stdTube (t, 0))) = p) ↔
      ∃ x, wallLevel x p = 0 := by
  constructor
  · rintro ⟨v, t, rfl⟩
    rw [twistedYChart_place]
    rcases v with k | d | ⟨i, k⟩
    · refine ⟨(k, true), (wallLevel_true_eq_zero_iff k _).2 ⟨t, ?_⟩⟩
      simp [leafTwist_stdTube_zero]
    · exact d.elim0
    · exact ⟨(k, false), (wallLevel_false_eq_zero_iff k _).2 ⟨t, rfl⟩⟩
  · rintro ⟨⟨k, b⟩, hx⟩
    cases b
    · obtain ⟨t, rfl⟩ := (wallLevel_false_eq_zero_iff k _).1 hx
      exact ⟨Sum.inr (Sum.inr (0, k)), t, twistedYChart_place _ _⟩
    · obtain ⟨t, rfl⟩ := (wallLevel_true_eq_zero_iff k _).1 hx
      refine ⟨Sum.inl k, t, (twistedYChart_place _ _).trans ?_⟩
      simp [leafTwist_stdTube_zero]

variable {ρ : ℂ → ℂ} {c : ℕ} {e : Fin c ≃ Fin 3 × Bool}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c} {T : Knot.Tube L}

/-- **Surgery on the Y-clasper with twisted leaves is not simply connected.**  Let `T` be the
tube of the six solid tori of the Y-clasper with twisted leaves in its atlas, for a disc
compression `ρ`, listed in any order.  No manifold obtained from the sphere by surgery along `T`,
framed by the parallels, is simply connected. -/
theorem not_simplyConnectedSpace_of_isOrientedDehnSurgery_twistedY (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j =
      placeTube (fun a => modelToSphere ∘ twistedYChart a) ρ (flatYEnds.symm (e j)))
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) oN) : ¬ SimplyConnectedSpace N := by
  obtain ⟨Ψ, hΨ, hP⟩ := exists_isCocycleOn_coreComplement
  obtain ⟨m, hm, hm01, hmE, -, hval⟩ := exists_leafMeridian hΨ hP 0
  refine not_simplyConnectedSpace_of_isCocycleOn
    (fun j p => twistedYChart (endConstituent (flatYEnds.symm (e j)))
      (slotRot (endSlot (flatYEnds.symm (e j))) p))
    (fun j t w hw => ?_) (fun p => ?_) hΨ (fun j hj => ?_) hm hm01 hmE hval hs
  · rw [hT j]
    exact placeTube_of_norm_le_one _ hρ _ t hw
  · rw [mem_ofPred_eq, ← not_exists_not]
    simp only [not_ne_iff]
    rw [← exists_place_eq_iff, not_exists]
    exact ⟨fun h j t hp => h (flatYEnds.symm (e j)) ⟨t, hp⟩, fun h v ⟨t, hp⟩ =>
      h (e.symm (flatYEnds v)) t (by rwa [Equiv.apply_symm_apply, Equiv.symm_apply_apply])⟩
  · simp only [twistedYChart_place] at hj ⊢
    generalize flatYEnds.symm (e j) = v at hj ⊢
    rcases v with k | d | ⟨i, k⟩
    · exact segOn_leafParallel hΨ hP k fun t => hj t
    · exact d.elim0
    · exact segOn_nodeParallel hΨ hP k fun t => hj t

end Clasper

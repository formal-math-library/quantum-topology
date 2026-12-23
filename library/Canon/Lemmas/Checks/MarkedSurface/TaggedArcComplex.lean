/-
The tagged arc complex of a surface without punctures.
-/
import Canon.Lemmas.Surface.StandardGenerators.DiscSign
import Canon.MarkedSurface.TaggedArc.Complex

/-!
# The tagged arc complex without punctures

Fomin, Shapiro and Thurston note after the definition of the tagged arc complex (Definition 7.7)
that in the absence of punctures it is the arc complex.  This holds for the complexes of the
library: every arc carries exactly one tagged arc, and simplices correspond.

## Main results

* `Checks.exists_isPuncture_of_cutsOut`: an arc that cuts out a once-punctured monogon needs a
  puncture.
* `Checks.exists_equiv_mem_taggedArcComplex_iff`: without punctures the two complexes agree.
-/

open Set Metric MarkedSurface
open scoped Manifold

namespace Checks

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- If an arc cuts out a once-punctured monogon, the surface has a puncture: the marked point
inside the monogon. -/
theorem exists_isPuncture_of_cutsOut {a : Arc (𝓡∂ 2) M} (h : a.CutsOutOncePuncturedMonogon) :
    ∃ p, IsPuncture (𝓡∂ 2) M p := by
  classical
  obtain ⟨C, -, e, he, hC, hcard⟩ := h
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hcard
  obtain ⟨⟨⟨z, rfl⟩, hM⟩, hpC⟩ : p ∈ (range e ∩ ↑M) \ C := hp ▸ rfl
  have hz : (z : ℂ) ∈ ball (0 : ℂ) 1 := by
    refine (mem_closedBall.1 z.2).lt_of_ne fun h => hpC ?_
    rw [← hC]
    exact mem_image_of_mem e h
  let j : ℂ → S := fun w => if hw : w ∈ closedBall (0 : ℂ) 1 then e ⟨w, hw⟩ else e z
  have hj : ∀ w : closedBall (0 : ℂ) 1, j w = e w := fun w => dif_pos w.2
  refine ⟨e z, hM, hj z ▸ Surface.isInteriorPoint_of_injOn_disc ?_ ?_ hz⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (he.continuous.congr fun w => (hj w).symm)
  · intro v hv w hw hvw
    exact congrArg Subtype.val (he.injective ((hj ⟨v, hv⟩).symm.trans (hvw.trans (hj ⟨w, hw⟩))))

/-- **The tagged arc complex without punctures.** If no marked point lies in the interior of the
surface, forgetting the tags is a bijection from tagged arcs to arcs, and a set of tagged arcs is a
simplex of the tagged arc complex exactly when the set of its arcs is one of the arc complex. -/
theorem exists_equiv_mem_taggedArcComplex_iff (hM : ∀ p, ¬ IsPuncture (𝓡∂ 2) M p) :
    ∃ φ : TaggedArc (𝓡∂ 2) M ≃ Arc (𝓡∂ 2) M, (∀ α, φ α = α.arc) ∧
      ∀ s : Finset (TaggedArc (𝓡∂ 2) M),
        s ∈ taggedArcComplex (𝓡∂ 2) M ↔ s.map φ.toEmbedding ∈ arcComplex (𝓡∂ 2) M := by
  have hn : ∀ α : TaggedArc (𝓡∂ 2) M, α.notched = ∅ := fun α =>
    eq_empty_of_forall_notMem fun p hp => hM p (α.notched_subset hp).2
  let φ : TaggedArc (𝓡∂ 2) M ≃ Arc (𝓡∂ 2) M :=
    { toFun := TaggedArc.arc
      invFun := fun a => ⟨a, ∅, empty_subset _, fun h =>
        (exists_isPuncture_of_cutsOut h).elim hM⟩
      left_inv := fun α => TaggedArc.ext rfl (hn α).symm
      right_inv := fun _ => rfl }
  have hends : ∀ a : Arc (𝓡∂ 2) M, a.ends.Nonempty := by
    rintro ⟨⟨C, ⟨γ, -, rfl, h0, -⟩, hC⟩⟩
    exact ⟨γ 0, mem_range_self 0, h0⟩
  have hc : ∀ α β : TaggedArc (𝓡∂ 2) M, α.Compatible β ↔ α.arc.Compatible β.arc := fun α β =>
    ⟨fun h => h.1, fun h => ⟨h, fun _ p _ _ => by simp [hn], fun _ =>
      (hends α.arc).imp fun p hp => ⟨hp, by simp [hn]⟩⟩⟩
  refine ⟨φ, fun _ => rfl, fun s => ?_⟩
  have h : (s.map φ.toEmbedding : Set (Arc (𝓡∂ 2) M)) = φ '' s := Finset.coe_map _ _
  refine and_congr (Finset.map_nonempty).symm ?_
  rw [h, φ.injective.injOn.pairwise_image]
  exact forall₅_congr fun α _ β _ _ => hc α β

end Checks

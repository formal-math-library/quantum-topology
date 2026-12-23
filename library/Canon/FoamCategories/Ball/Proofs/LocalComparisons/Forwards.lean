/-
The passage between two drawings of one link carries segments forwards.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Shrunk
import Canon.Lemmas.FloerLinks.SameLink.FinalStage
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Match

/-!
# Forwards between drawings

Two drawings of one oriented link differ by a homeomorphism of the plane that carries the
segments of the first forwards along those of the second.

## Main results

* `FloerLinks.InnerMoves.carriesForwards_of_draws`: the segments are carried forwards.
-/

open Set Filter Topology GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {D D' : DrawnDiagram} {n : ℕ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Forwards.**  The homeomorphism between two drawings of one link carries segments forwards. -/
theorem carriesForwards_of_draws {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L k)
    (hd' : Draws D' L k') : CarriesForwards D D' (k.trans k'.symm) := by
  obtain ⟨comp, u, H⟩ := DrawingCode.exists_isTracing hd
  obtain ⟨comp', u', H'⟩ := DrawingCode.exists_isTracing hd'
  intro a t ht hfree
  set g := k.trans k'.symm with hg
  have hgk : ∀ x, k' (g x) = k x := fun x => k'.apply_symm_apply _
  -- the point on a segment that goes on
  obtain ⟨e₀, he₀⟩ := mem_iUnion.1 hfree.1
  obtain ⟨s₀, hs₀, hes₀⟩ := mem_segment_iff.1 he₀
  obtain ⟨e, s, hs, hes, hL⟩ : ∃ e s, s ∈ Ico (0 : ℝ) 1 ∧ g (point D a t) = point D' e s ∧
      L (comp a) (u a t) = L (comp' e) (u' e s) := by
    have hL : L (comp a) (u a t) = L (comp' e₀) (u' e₀ s₀) := by
      by_contra hne
      have hproj : planeProj (L (comp a) (u a t)) = planeProj (L (comp' e₀) (u' e₀ s₀)) := by
        rw [H.proj a t (Ioo_subset_Icc_self ht), H'.proj e₀ s₀ hs₀]
        exact (hgk (point D a t)).symm.trans (congrArg k' hes₀.symm)
      obtain ⟨c, -, -, hX⟩ := H'.exists_crossing_of_isDouble hs₀
        ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨_, _, rfl⟩, hne, hproj⟩
      refine hfree.2 c ?_
      rw [← hes₀]
      exact hX
    rcases hs₀.2.lt_or_eq with h | h
    · exact ⟨e₀, s₀, ⟨hs₀.1, h⟩, hes₀.symm, hL⟩
    · refine ⟨D'.succEdge e₀, 0, ⟨le_rfl, one_pos⟩, ?_, ?_⟩
      · rw [← hes₀, h, point_one, point_zero, D'.tail_succEdge]
      · rw [hL, h, H'.next e₀ _ (D'.tail_succEdge e₀)]
  refine ⟨e, s, hs, hes, ?_⟩
  obtain ⟨hcomp, i, hi⟩ := L.injective hL
  have hlo : u' e s < u' e 1 :=
    H'.strictMonoOn e (Ico_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) hs.2
  have hcont : ContinuousAt (fun x => u a x - i * (2 * Real.pi)) t :=
    ((H.continuousOn a).continuousAt (Icc_mem_nhds ht.1 ht.2)).sub continuousAt_const
  filter_upwards [Ioo_mem_nhdsGT ht.2, (hcont.eventually_lt continuousAt_const
    (show u a t - i * (2 * Real.pi) < u' e 1 by linarith)).filter_mono nhdsWithin_le_nhds]
    with x hx hx1
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨(ht.1.trans hx.1).le, hx.2.le⟩
  have hxt := H.strictMonoOn a (Ioo_subset_Icc_self ht) hxI hx.1
  obtain ⟨s', hs', hs'x⟩ := H'.exists_param e (Ico_subset_Icc_self hs)
    (right_mem_Icc.2 zero_le_one) hs.2.le (r := u a x - i * (2 * Real.pi))
    ⟨by linarith, hx1.le⟩
  refine ⟨s', ⟨hs'.1.lt_of_ne fun h => ?_, hs'.2⟩, k'.injective ?_⟩
  · rw [← h] at hs'x
    linarith
  · rw [hgk, ← show _ = k' (point D' e s') from H'.proj e s' ⟨hs.1.trans hs'.1, hs'.2⟩,
      ← show _ = k (point D a x) from H.proj a x hxI, hs'x, hcomp]
    exact congrArg planeProj (((L.periodic _).sub_int_mul_eq i).symm)

end FloerLinks.InnerMoves

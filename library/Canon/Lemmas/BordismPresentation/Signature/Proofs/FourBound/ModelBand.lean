/-
The band of saddles of the dotted model over an end of its low part.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandOrbits
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.FlowEndModel
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.ModelBoxes

/-!
# The band of the dotted model

Over an end of the low part of the dotted model the zeros of index two form a band of saddles up
to the ball of radius three: the sides of their boxes cross the slice, each orbit of the slice
reaches the unit sphere or runs down a core into one of them, and their cocores reach the sphere.

## Main results

* `BordismPresentation.Signature.exists_isFlowBand_model`: the band.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Canon hiding ClosedOrientedManifold
open Canon.DottedModel (field flow lowPair pairRadius cylinder)
open Canon.FlowHandle

noncomputable section

namespace BordismPresentation.Signature

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ}

/-- An orbit through a box off its stable plane reaches the sphere. -/
theorem exists_norm_flow_modelBox (j : Fin k) {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 2)
    (h2 : ‖q.2‖ ≤ pairRadius) (hq : q.2 ≠ 0) : ∃ t, ‖flow k t (modelBox j q)‖ = 1 := by
  refine (DottedModel.exists_norm_eq_one_or
    ((norm_modelBox_lt_one j h1 h2).trans (by norm_num))
    (DottedModel.place_ne_zero _ _)).resolve_right ?_
  rintro ⟨i, p, hp, e, -, hv, -⟩
  obtain ⟨hc, -⟩ := highPoint_mem_cylinder h1 h2
  obtain rfl : j = i := Fin.ext (DottedModel.eq_of_place_mem_column
    (DottedModel.mem_column_of_cylinder hc.1 hc.2)
    (DottedModel.mem_column_of_cylinder hp.1 hp.2) e)
  have h := congrArg (DottedModel.unplace (j : ℕ)) e
  rw [modelBox, DottedModel.unplace_place, DottedModel.unplace_place] at h
  exact hq (by rw [← hv, ← h]; rfl)

/-- The ball of radius three is the low part with the moved cocores. -/
theorem ball_diff_lowBasin :
    ball (0 : E4) 3 \ lowBasin (flow k) 0 (fun i : Fin k => lowPair i) =
      ⋃ j : Fin k, range fun y : ℂ => boxExtend (flow k) (modelBox j) (0, y) := by
  have e : (⋃ j : Fin k, range fun y : ℂ => boxExtend (flow k) (modelBox j) (0, y)) =
      {x | ∃ j : Fin k, ∃ y : ℂ, boxExtend (flow k) (modelBox j) (0, y) = x} := by
    ext x
    simp
  rw [← lowBasin_union_cocores, e, union_sdiff_left, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨j, y, rfl⟩ h
  have hd := boxFlow_boxShift_mem (show ((0 : ℂ), y) ∈ boxOrbits by simp [boxOrbits])
  set p := boxFlow (-boxShift ((0 : ℂ), y)) ((0 : ℂ), y) with hp
  have h' := DottedModel.flow_mem_lowBasin h (-boxShift ((0 : ℂ), y))
  rw [boxExtend, ← hp, (DottedModel.isFlowOf_flow k).neg_apply] at h'
  refine (DottedModel.mem_lowBasin_iff.1 h').2 j ?_
  rw [show p = ((0 : ℂ), p.2) from Prod.ext (by simp [p]) rfl]
  exact modelBox_mem_pairBowl j (hd.2.le.trans DottedModel.two_le_pairRadius)

/-- Over an end of the low part of the model its zeros of index two are a band of saddles up to
the ball of radius three and its sphere. -/
theorem exists_isFlowBand_model {Y : BordismB.ClosedOrientedManifold 3} {K : Set E4}
    {κ : Y.carrier → E4}
    (hA : IsFlowEnd (flow k) (field k) (Manifold.Orientation.euclidean 4)
      (lowBasin (flow k) 0 fun j : Fin k => lowPair j) K κ)
    (hlow : ∀ j : Fin k, lowPair j ∈ K \ range κ) :
    ∃ (n : ℕ) (c : Fin n → ℂ × ℂ → E4),
      IsFlowBand (Y' := BordismB.ClosedOrientedManifold.sphere 3) (flow k)
        (lowBasin (flow k) 0 fun j : Fin k => lowPair j) (ball 0 3) κ
        (Subtype.val : (BordismB.ClosedOrientedManifold.sphere 3).carrier → E4) c := by
  have hφ := DottedModel.isFlowOf_flow k
  refine ⟨k, fun j => modelBox (j : ℕ), isFlowBox_modelBox, fun i j hij =>
    disjoint_modelBox fun h => hij (Fin.ext h), fun x hx => mem_ball_zero_iff.2
      (DottedModel.mem_lowBasin_iff.1 hx).1, ball_diff_lowBasin, fun j u w hu hw => ?_,
    fun i j p p' h1 h2 h1' h2' t h => ?_, fun y => ?_, fun j u hu => ?_⟩
  · obtain ⟨s, -, hs⟩ := modelBox_escapes j hu hw.le hA.isCompact hA.subset
    obtain ⟨⟨t, y⟩, h⟩ := hA.mem_range (modelBox_mem_lowBasin j hu hw.le) hs
    exact ⟨t, y, h⟩
  · rcases le_total 0 t with ht | ht
    · exact eq_of_flow_modelBox h1 (h2.trans one_le_two) h1' (h2'.trans one_le_two) ht h
    · obtain ⟨e1, e2⟩ := eq_of_flow_modelBox (i := j) (j := i) h1' (h2'.trans one_le_two) h1
        (h2.trans one_le_two) (neg_nonneg.2 ht) (by rw [← h, hφ.neg_apply])
      exact ⟨e1.symm, e2.symm⟩
  · have hy0 : κ y ≠ 0 := fun e => zero_ne_one (α := ℝ)
      (congrArg Prod.fst (hA.injective (a₁ := ((0 : ℝ), y)) (a₂ := ((1 : ℝ), y))
        (by simp only [e, DottedModel.flow_eq_self DottedModel.field_zero])))
    have hv : ∀ j : Fin k,
        ¬ Tendsto (fun t => flow k t (κ y)) atTop (𝓝 (lowPair (j : ℕ))) := fun j h => by
      obtain ⟨t, ht, ht0⟩ := ((h.eventually (hA.isOpen_diff.mem_nhds (hlow j))).and
        (eventually_gt_atTop 0)).exists
      exact (hA.diff_eq.symm.subset ⟨(t, y), ht0, rfl⟩).2 ht.1
    obtain ⟨z, hz, t, ht⟩ :=
      DottedModel.mem_surgeryOrbits (hA.mem y) hy0 hv
    rcases hz with ⟨q, -, rfl⟩ | hz
    · exact .inl ⟨-t, q, by rw [← ht, hφ.neg_apply]⟩
    · obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hz
      refine .inr ⟨i, unitPoint θ, norm_unitPoint θ, -t, ?_⟩
      rw [← ht, hφ.neg_apply]
      simp [DottedModel.solidTorus, DottedBirth.torus, modelBox]
  · obtain ⟨t, ht⟩ := exists_norm_flow_modelBox j (q := (0, u)) (by simp)
      (by rw [hu]; linarith [DottedModel.two_le_pairRadius])
      (norm_ne_zero_iff.1 (by rw [hu]; norm_num))
    exact ⟨t, ⟨flow k t (modelBox j (0, u)), mem_sphere_zero_iff_norm.2 ht⟩, rfl⟩

end BordismPresentation.Signature

end

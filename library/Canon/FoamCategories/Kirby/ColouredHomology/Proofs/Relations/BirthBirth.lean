/-
Two births, one after the other.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Storeys

/-!
# Two births

The stack of two layers of births consists of the graphs of the old parallels, of the lengthened
arc of the first pair and of the arc of the second.  With the lengthened arc stretched it is made
of graphs and rises, so two pairs born in either order have homotopic pictures and equal maps.

## Main definitions and results

* `FoamCat.KirbyColour.birthBirthCurve`, `FoamCat.KirbyColour.IsLayer.isStacked_birth_birth`.
* `FoamCat.KirbyColour.birthMap_comp_comm`: two births commute.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i i' : Fin n} {j j' : ℕ}

/-- The components of the curves of two storeys: old parallels and two pairs. -/
def twoPairComp (i i' : Fin n) : Parallel m ⊕ Bool → Fin n :=
  Sum.elim Sigma.fst fun t => if t then i' else i

/-- The curves of two births, the arc of the first pair lengthened by `L`. -/
def birthBirthCurve (i : Fin n) (j j' : ℕ) (hj : j ≤ m i) (L : ℝ → ℝ)
    (p : Parallel m → ℝ → ℝ) (l y : ℝ → ℝ) (p' : Parallel (addPair m i) → ℝ → ℝ)
    (l' y' : ℝ → ℝ) : Parallel m ⊕ Bool → ℝ → ℝ × ℝ
  | .inl x => graphCurve 2 x.2 (gluePath (newNumber i j x) (p x) (p' (newParallel i j x)))
  | .inr false => riseCurve j (fun w => l (L w)) fun w =>
      longPlace j y (p' (pairParallel hj true)) (p' (pairParallel hj false)) (L w)
  | .inr true => riseCurve j' (fun w => 1 + l' w) y'

namespace IsLayer

variable {p : Parallel m → ℝ → ℝ} {l y : ℝ → ℝ} {p' : Parallel (addPair m i) → ℝ → ℝ}
  {l' y' : ℝ → ℝ} (h : IsLayer m i j p l y) (h' : IsLayer (addPair m i) i' j' p' l' y')

include h h'

/-- The pieces of the lengthened arc are the paths of the pair. -/
theorem birthBirth_pair (t : Bool) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    birthBirthCurve i j j' h.le (fun w => 2 * w) p l y p' l' y' (.inr false)
        (pairParam j t v) =
      (1 + orient (pairParallel h.le t).2 v,
        p' (pairParallel h.le t) (orient (pairParallel h.le t).2 v)) := by
  cases t <;> simp only [birthBirthCurve, riseCurve, pairParallel_val, if_true, if_false,
    Bool.false_eq_true, arcParam_pairParam_true, arcParam_pairParam_false]
  · obtain ⟨h0, h1⟩ := orient_mem j hv
    have ha : |(-1 - orient j v)| = 1 + orient j v := by rw [abs_of_neg] <;> linarith
    rw [h.level_eq _ (by rw [ha]; linarith), ha, longPlace, h.place_left _ (by linarith),
      h'.path_early _ (-1 - orient j v - 1) (by linarith)]
    simp [pairParallel_val]
  · obtain ⟨h0, h1⟩ := orient_mem (j + 1) hv
    have ha : |1 + orient (j + 1) v| = 1 + orient (j + 1) v := abs_of_pos (by linarith)
    rw [h.level_eq _ (by rw [ha]; linarith), ha, longPlace, h.place_right _ (by linarith),
      h'.path_early _ (-(1 + orient (j + 1) v) - 1) (by linarith)]
    simp [pairParallel_val]

/-- **Two layers of births stack.** -/
theorem isStacked_birth_birth :
    IsStacked 1 1 (twoPairComp (m := m) i i') (layerComp i) (layerComp i')
      (birthBirthCurve i j j' h.le (fun w => 2 * w) p l y p' l' y') (layerCurve j p l y)
      (layerCurve j' p' l' y') (fun β => β.elim (.inr false) .inl)
      (fun β => β.elim (arcInner j) fun x => orientMap x.2 x.2 0 (1 / 2))
      (fun γ => γ.elim (.inr true) fun b =>
        (splitParallel h.le b).elim .inl fun _ => .inr false)
      (fun γ => γ.elim (fun v => v) fun b =>
        (splitParallel h.le b).elim (fun x => orientMap b.2 x.2 (1 / 2) (1 / 2))
          (pairParam j)) := by
  have hnew : ∀ x : Parallel m, parallelSign (newParallel i j x).2 = parallelSign x.2 :=
    parallelSign_newNumber i j
  have hhalf : ∀ (q r : ℕ), parallelSign q = parallelSign r →
      0 < parallelSign r * ((1 / 2 : ℝ) * parallelSign q) := fun q r e => by
    rw [e, mul_left_comm, parallelSign_mul_self]; norm_num
  refine ⟨fun α => ?_, fun β => ?_, fun γ => ?_, fun β => ?_, fun γ => ?_, fun β v => ?_,
    fun γ v => ?_, fun β v hv => ?_, fun γ v hv => ?_, fun β v hv => ?_, fun γ v hv => ?_,
    fun α u hu => ?_, fun β v hv e => ?_, fun γ v hv e => ?_, fun β v hv e => ?_,
    fun γ v hv e => ?_, fun β γ v w hv hw hc e e' e'' => ?_⟩
  · rcases α with x | ⟨_ | _⟩
    · exact contDiff_graphCurve (contDiff_gluePath (h.contDiff_path x) (h'.contDiff_path _))
    · exact contDiff_riseCurve (h.contDiff_level.comp (contDiff_const.mul contDiff_id))
        ((contDiff_longPlace h.contDiff_place (h'.contDiff_path _) (h'.contDiff_path _)).comp
          (contDiff_const.mul contDiff_id))
    · exact contDiff_riseCurve (contDiff_const.add h'.contDiff_level) h'.contDiff_place
  · rcases β with _ | x <;> rfl
  · rcases γ with _ | b
    · rfl
    · rcases exists_old_or_pair h.le b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new]; rfl
      · simp only [Option.elim, splitParallel_pair]; rfl
  · rcases β with _ | x <;> exact fun v => (hasDerivAt_orientMap ..).differentiableAt
  · rcases γ with _ | b
    · exact differentiable_id
    · rcases exists_old_or_pair h.le b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact fun v => (hasDerivAt_orientMap ..).differentiableAt
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        exact differentiable_pairParam j t
  · rcases β with _ | x <;> exact deriv_orientMap_pos (hhalf _ _ rfl) v
  · rcases γ with _ | b
    · exact isParameterChange_id.deriv_pos v
    · rcases exists_old_or_pair h.le b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact deriv_orientMap_pos (hhalf _ _ (hnew x)) v
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        exact deriv_pairParam_pos j t v
  · rcases β with _ | x <;>
      exact orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv
  · rcases γ with _ | b
    · exact hv
    · rcases exists_old_or_pair h.le b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl]
        exact orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        exact pairParam_mem j t v hv
  · rcases β with _ | x
    · simp only [Option.elim, birthBirthCurve, riseCurve, layerCurve, arcParam_arcInner]
      rw [(longPlace_eventuallyEq (j := j) (h'.path_early (pairParallel h.le true))
        (h'.path_early (pairParallel h.le false))
        (lt_of_le_of_lt (abs_arcParam_le j hv) (by norm_num))).eq_of_nhds]
    · simp only [Option.elim, birthBirthCurve, graphCurve, layerCurve, orient_orientMap, zero_add]
      rw [show 2 * (1 / 2 * orient x.2 v) = orient x.2 v by ring,
        gluePath_of_le (k := newNumber i j x) (h'.path_early (newParallel i j x))
          (by linarith [(orient_mem x.2 hv).2])]
  · rcases γ with _ | b
    · simp [birthBirthCurve, riseCurve, layerCurve]
    · rcases exists_old_or_pair h.le b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl, birthBirthCurve, graphCurve,
          layerCurve, orient_orientMap]
        rw [show 2 * (1 / 2 + 1 / 2 * orient (newParallel i j x).2 v) =
            1 + orient (newParallel i j x).2 v by ring,
          gluePath_of_ge (fun v hv => h.path_late x v hv)
            (by linarith [(orient_mem (newParallel i j x).2 hv).1]), add_sub_cancel_left]
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, layerCurve]
        exact h.birthBirth_pair h' t hv
  · rcases α with x | ⟨_ | _⟩
    · obtain ⟨h0, h1⟩ := orient_mem x.2 hu
      rcases le_or_gt (orient x.2 u) (1 / 2) with ho | ho
      · refine .inl ⟨some x, orient x.2 (2 * orient x.2 u),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, orientMap, orient_orient]
        rw [show (0 : ℝ) + 1 / 2 * (2 * orient x.2 u) = orient x.2 u by ring, orient_orient]
      · refine .inr ⟨some (newParallel i j x),
          orient (newParallel i j x).2 (2 * orient x.2 u - 1),
          orient_mem _ ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · simp only [Option.elim, splitParallel_new]; rfl
        · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, orient_orient]
          rw [show (1 / 2 : ℝ) + 1 / 2 * (2 * orient x.2 u - 1) = orient x.2 u by ring,
            orient_orient]
    · obtain ⟨h0, h1⟩ := orient_mem (j + 1) hu
      rcases lt_or_ge (orient (j + 1) u) (1 / 4) with ho | ho
      · refine .inr ⟨some (pairParallel h.le false), orient j (1 - 4 * orient (j + 1) u),
          orient_mem _ ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · simp only [Option.elim, splitParallel_pair]; rfl
        · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, pairParam, orientMap,
            orient_orient]
          rw [show 1 / 4 + -(1 / 4) * (1 - 4 * orient (j + 1) u) = orient (j + 1) u by ring,
            orient_orient]
      rcases le_or_gt (orient (j + 1) u) (3 / 4) with ho' | ho'
      · refine .inl ⟨none, orient (j + 1) (2 * orient (j + 1) u - 1 / 2),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, arcInner, orientMap, orient_orient]
        rw [show (1 / 4 : ℝ) + 1 / 2 * (2 * orient (j + 1) u - 1 / 2) = orient (j + 1) u by ring,
          orient_orient]
      · refine .inr ⟨some (pairParallel h.le true), orient (j + 1) (4 * orient (j + 1) u - 3),
          orient_mem _ ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · simp only [Option.elim, splitParallel_pair]; rfl
        · simp only [Option.elim, splitParallel_pair, Sum.elim_inr, pairParam, orientMap,
            orient_orient]
          rw [show 3 / 4 + 1 / 4 * (4 * orient (j + 1) u - 3) = orient (j + 1) u by ring,
            orient_orient]
    · exact .inr ⟨none, u, hu, rfl, rfl⟩
  · rcases β with _ | x
    · simp only [layerCurve] at e
      linarith [h.level_pos (arcParam j v)]
    · simp only [layerCurve] at e
      simp only [Option.elim, orientMap, e, mul_zero, add_zero]
      exact (eq_orient_of_orient_eq e).symm
  · rcases γ with _ | b
    · rfl
    · simp only [layerCurve] at e
      rcases exists_old_or_pair h.le b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, e]
        norm_num
        rw [← orient_congr (hnew x)]
        exact (eq_orient_of_orient_eq e).symm
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e <;>
          simp only [pairParam, orientMap, e] <;> norm_num
        · rw [orient_succ, sub_zero]
          exact (eq_orient_of_orient_eq e).symm
        · exact (eq_orient_of_orient_eq e).symm
  · rcases β with _ | x
    · simp only [Option.elim, arcInner, orientMap]
      obtain ⟨h0, h1⟩ := orient_mem (j + 1) (show v ∈ Icc (0 : ℝ) 1 by
        rcases hv with rfl | rfl <;> simp)
      exact orient_mem_Ioo _ ⟨by linarith, by linarith⟩
    · simp only [layerCurve] at e
      simp only [Option.elim, orientMap, e]
      exact orient_mem_Ioo _ ⟨by norm_num, by norm_num⟩
  · rcases γ with _ | b
    · simp only [layerCurve] at e
      linarith [h'.level_pos (arcParam j' v)]
    · simp only [layerCurve] at e
      rcases exists_old_or_pair h.le b with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · simp only [Option.elim, splitParallel_new, Sum.elim_inl, orientMap, e]
        exact orient_mem_Ioo _ ⟨by norm_num, by norm_num⟩
      · simp only [Option.elim, splitParallel_pair, Sum.elim_inr]
        cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e <;>
          simp only [pairParam, orientMap, e] <;> exact orient_mem_Ioo _ ⟨by norm_num, by norm_num⟩
  · rcases γ with _ | b
    · simp only [layerCurve] at e'
      linarith [h'.level_pos (arcParam j' w)]
    simp only [layerCurve] at e'
    rcases β with _ | x
    · simp only [layerCurve, layerComp, Option.elim] at e e'' hc
      simp only [Option.elim]
      rw [e', h'.path_early b 0 (by norm_num)] at e''
      obtain ⟨t, ho, he⟩ : ∃ t : Bool, orient (j + 1) v = (if t then 1 else 0) ∧
          y (arcParam j v) = copyRadius (if t then j + 1 else j) := by
        rcases arcParam_end j hv with ha | ha
        · exact ⟨false, by rw [arcParam] at ha; simp only [Bool.false_eq_true, if_false]; linarith,
            by rw [ha]; exact h.place_left _ (by norm_num)⟩
        · exact ⟨true, by rw [arcParam] at ha; simp only [if_true]; linarith,
            by rw [ha]; exact h.place_right _ (by norm_num)⟩
      have hb : b = pairParallel h.le t := parallel_ext hc.symm
        (Lasagna.Strand.copyRadius_injective (e''.symm.trans he))
      subst hb
      simp only [splitParallel_pair, Sum.elim_inr, true_and]
      cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at e' ho <;>
        simp only [arcInner, pairParam, orientMap, e', ho] <;> norm_num
    · simp only [layerCurve, layerComp, Option.elim] at e e'' hc
      simp only [Option.elim]
      rw [e, e', h.path_late x 1 (by norm_num), h'.path_early b 0 (by norm_num)] at e''
      have hb : b = newParallel i j x :=
        parallel_ext hc.symm (Lasagna.Strand.copyRadius_injective e'').symm
      subst hb
      simp only [splitParallel_new, Sum.elim_inl, orientMap, e, e']
      norm_num

end IsLayer

end FoamCat.KirbyColour

end

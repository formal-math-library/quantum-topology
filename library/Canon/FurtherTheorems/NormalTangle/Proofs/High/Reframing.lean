/-
Framed tangles on the same curves.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Contraction
import Canon.Lemmas.FieldTheoryResults.FramedCurves.FramedSystem

/-!
# Changing the bases along given curves

In a cube of dimension at least four, two framed tangles on the same curves are isotopic if their
bases have the same turnings.

## Main results

* `FieldTheoryResults.FramedCurves.IsFramedSystem.isIsotopic_of_hasTurning`
-/

open Set Function Matrix
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves.IsFramedSystem

variable {k : ℕ} {a b : List Bool} {α β : Type*} {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
  {A : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {V W : α ⊕ β → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- **Changing the bases.**  Two framed tangles on the same curves are isotopic if their bases have
the same turnings. -/
theorem isIsotopic_of_hasTurning [Finite α] [Finite β] (hk : 2 ≤ k) (hV : IsFramedSystem e A V)
    (hW : IsFramedSystem e A W) (hr : ∀ i, ∃ r, HasTurning (fun t => completion (V i t)) r ∧
      HasTurning (fun t => completion (W i t)) r) {M N : FramedCurves k a b}
    (hM : IsTracedBy M A V) (hN : IsTracedBy N A W) : M.IsIsotopic N := by
  have hVl : ∀ i t, LinearIndependent ℝ (V i t) := fun i t =>
    hV.motion.linearIndependent_frame i (0, t)
  have hWl : ∀ i t, LinearIndependent ℝ (W i t) := fun i t =>
    hW.motion.linearIndependent_frame i (0, t)
  have hVc : ∀ i, Continuous (V i) := fun i =>
    (hV.motion.continuous_frame i).comp (Continuous.prodMk_right 0)
  have hWc : ∀ i, Continuous (W i) := fun i =>
    (hW.motion.continuous_frame i).comp (Continuous.prodMk_right 0)
  let K : α ⊕ β → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i t => transition (V i t) (W i t)
  have hK : ∀ i t, K i t ∈ DetPos (Fin (k + 1)) ∧ recombine (W i t) (K i t) = V i t := fun i t =>
    recombine_transition (u := deriv (A i) t) (hWl i t) (hV.motion.inner_frame i 0 t)
      (hW.motion.inner_frame i 0 t) (hV.inner_cross_pos i t) (hW.inner_cross_pos i t)
  have hKc : ∀ i, Continuous (K i) := fun i =>
    continuous_transition (hVc i) (hWc i) (hVl i) (hWl i)
  have hKout : ∀ i ε u, 0 ≤ u → K (.inl i) (beyond ε u) = 1 := fun i ε u hu => by
    have h1 := hWl (.inl i) (beyond ε u)
    simp only [K]
    rw [hV.hasEndFrames i ε u hu, ← hW.hasEndFrames i ε u hu, transition_self h1]
  have hper : ∀ j, Periodic (K (.inr j)) 1 := fun j t => by
    have h1 : V (.inr j) (t + 1) = V (.inr j) t := hV.motion.frame_periodic (.inr j) 0 t
    have h2 : W (.inr j) (t + 1) = W (.inr j) t := hW.motion.frame_periodic (.inr j) 0 t
    simp only [K, h1, h2]
  have h0 : ∀ i, K i 0 = 1 ∧ K i 1 = 1 ∨ K i 1 = K i 0 ∧ W i 1 = W i 0 := fun i => by
    rcases i with i | j
    · have h1 := hKout i false 0 le_rfl
      have h2 := hKout i true 0 le_rfl
      simp only [beyond, cond_false, cond_true, neg_zero, add_zero] at h1 h2
      exact .inl ⟨h1, h2⟩
    · have h1 := hW.motion.frame_periodic (.inr j) 0 0
      simp only [Sum.elim_inr, zero_add] at h1
      exact .inr ⟨by simpa using hper j 0, h1⟩
  choose r hrV hrW using hr
  have hJ := fun i => exists_deformation (n := k + 1) (by omega)
    (Φ := fun t => completion (W i t)) (continuousOn_completion.comp_continuous (hWc i) (hWl i))
    (fun t => completion_mem (hWl i t)) (hKc i) (fun t => (hK i t).1)
    ((h0 i).elim (fun h => h.2.trans h.1.symm) And.left)
    ((h0 i).imp And.left fun h => congrArg completion h.2) (hrW i) (by
      simpa only [← completion_recombine (hK i _).1, (hK i _).2] using hrV i)
  choose J hJc hJp hJ0 hJ1 hJe using hJ
  -- the deformation for all parameters
  let J' : α ⊕ β → ℝ × ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i x =>
    J i (x.1, i.elim (fun _ => (projIcc (0 : ℝ) 1 zero_le_one x.2 : ℝ)) fun _ => Int.fract x.2)
  have hJ'c : ∀ i, Continuous (J' i) := fun i => by
    rcases i with i | j
    · exact (hJc _).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
    · exact ContinuousOn.comp_fract (f := fun x : ℝ × ℝ => fun u => J (.inr j) (x.1, u))
        ((hJc (.inr j)).comp (by fun_prop)).continuousOn continuous_snd fun x => (hJe _ x.1).1.symm
  have hclip : ∀ ε u, 0 ≤ u → (projIcc (0 : ℝ) 1 zero_le_one (beyond ε u) : ℝ) = beyond ε 0 := by
    intro ε u hu
    cases ε
    · simp [beyond, projIcc_of_le_left zero_le_one (neg_nonpos.2 hu)]
    · simp [beyond, projIcc_of_right_le zero_le_one (le_add_of_nonneg_right hu)]
  have hJ'out : ∀ i ε s u, 0 ≤ u → J' (.inl i) (s, beyond ε u) = 1 := fun i ε s u hu => by
    have h1 := hKout i false 0 le_rfl
    simp only [beyond, cond_false, neg_zero] at h1
    show J (.inl i) (s, _) = 1
    rw [hclip ε u hu]
    cases ε
    · simpa [beyond] using (hJe (.inl i) s).2 h1
    · simpa [beyond] using (hJe (.inl i) s).1.trans ((hJe (.inl i) s).2 h1)
  have hJ'0 : ∀ i t, J' i (0, t) = K i t := fun i t => by
    rcases i with i | j
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [← hJ0 _ _ (Ioo_subset_Icc_self ht)]
        exact congrArg (fun u : Icc (0 : ℝ) 1 => J (.inl i) (0, (u : ℝ)))
          (projIcc_of_mem _ (Ioo_subset_Icc_self ht))
      · obtain ⟨ε, u, hu, rfl⟩ := exists_beyond_eq ht
        rw [hJ'out i ε 0 u hu, hKout i ε u hu]
    · show J (.inr j) (0, Int.fract t) = _
      rw [hJ0 _ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
      exact (congrArg _ (by simp [Int.self_sub_floor])).trans ((hper j).sub_int_mul_eq ⌊t⌋)
  let U : α ⊕ β → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) := fun i x =>
    recombine (W i x.2) (J' i x)
  have hU : IsFramedMotion period (fun i x => A i x.2) U := {
    toIsMovingSystem := hV.motion.toIsMovingSystem
    continuous_frame := fun i => continuous_recombine ((hWc i).comp continuous_snd) (hJ'c i)
    frame_periodic := fun i s t => by
      rcases i with i | j
      · simp
      · have h1 : W (.inr j) (t + 1) = W (.inr j) t := hW.motion.frame_periodic (.inr j) 0 t
        simp only [U, J', Sum.elim_inr, Int.fract_add_one, h1]
    linearIndependent_frame := fun i x => linearIndependent_recombine (hWl i _) (ne_of_gt (hJp i _))
    inner_frame := fun i s t j => inner_recombine (hW.motion.inner_frame i 0 t) j }
  obtain ⟨P, hP⟩ := hV.exists_hasEnds
  refine isIsotopic_of_isFramedMotion (e := e) hU (fun _ => hP) (fun s i ε u hu => ?_) ?_ ?_
  · simp only [U, hJ'out i ε s u hu, recombine_one]
    exact hW.hasEndFrames i ε u hu
  · simpa only [U, hJ'0, (hK _ _).2] using hM
  · simpa only [U, J', hJ1, recombine_one] using hN

end FieldTheoryResults.FramedCurves.IsFramedSystem

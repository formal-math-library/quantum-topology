/-
Blackboard framings along straight lines.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Interpolation
import Canon.Lemmas.FieldTheoryResults.FramedCurves.PlaneFrames

/-!
# Arcs joined by straight lines

If straight lines join arcs to others without double points, and the projections to the plane of the
row and the height never stop, the blackboard framings are carried along.

## Main results

* `FieldTheoryResults.FramedCurves.IsDirect.isIsotopic`
-/

open Set Filter Topology Function
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {α β : Type*}
  {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
  {P Q : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
  {A G : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}

theorem place_add (r t u : ℝ) :
    (place r (t + u) : EuclideanSpace ℝ (Fin (k + 2))) = place r t + u • up k := by
  rw [place_eq, place_eq r t]
  module

theorem turned_outward_ne_zero (z : Fin a.length ⊕ Fin b.length) :
    turned (outward z : EuclideanSpace ℝ (Fin (k + 2))) ≠ 0 := fun h => by
  have h1 := (turned_eq_zero_iff.1 h).1
  rw [HasEnds.outward_apply_height] at h1
  rcases z with r | r <;> simp at h1

/-- Straight lines join the arcs of `A` to those of `G` without double points inside the cube, and
in projection to the plane of the row and the height the arcs do not stop there. Of the circles,
which `β` numbers, nothing is asked. -/
structure IsDirect (A G : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  turned_ne i : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
    turned (deriv (A (.inl i)) t + r • (deriv (G (.inl i)) t - deriv (A (.inl i)) t)) ≠ 0
  eq_of_eq i j : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t', ∀ r ∈ Icc (0 : ℝ) 1,
    A (.inl i) t + r • (G (.inl i) t - A (.inl i) t) =
      A (.inl j) t' + r • (G (.inl j) t' - A (.inl j) t') → i = j ∧ t = t'

namespace IsDirect

variable [IsEmpty β] (h : IsDirect A G) (hA : ∀ i, ContDiff ℝ ∞ (A i))
  (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hEA : HasEnds e P A) (hEG : HasEnds e Q G)
include h hA hG hEA hEG

theorem turned_velocity_ne (i : α ⊕ β) (x : ℝ × ℝ) :
    turned (velocity (lineMotion A G) i x) ≠ 0 := by
  have hτ : Real.smoothTransition x.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rcases i with i | i
  · by_cases ht : x.2 ∈ Ioo (0 : ℝ) 1
    · rw [velocity, deriv_lineMotion ((hA _).differentiable (by simp))
        ((hG _).differentiable (by simp))]
      exact h.turned_ne i _ ht _ hτ
    · obtain ⟨ε, u, hu, hx⟩ := exists_beyond_eq ht
      obtain ⟨c, hc, h1⟩ := (hEA.interpolate hEG hτ).exists_deriv_beyond (i := i)
        (((hA _).add (((hG _).sub (hA _)).const_smul _)).differentiable (by simp)) ε
      have h2 : velocity (lineMotion A G) (.inl i) x = _ := hx ▸ h1 u hu
      rw [h2, turned_smul, turned_smul]
      refine smul_ne_zero hc.ne' (smul_ne_zero ?_ (turned_outward_ne_zero _))
      cases ε <;> simp
  · exact isEmptyElim i

theorem isMovingSystem [Finite α] : IsMovingSystem (fun _ => 0) (lineMotion A G) := by
  have hτ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨fun i => ?_, fun i s t => by rw [add_zero], fun i s t h0 => ?_, fun i j s t t' heq => ?_,
    fun R => ?_⟩
  · exact ((hA i).comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (((hG i).comp contDiff_snd).sub ((hA i).comp contDiff_snd)))
  · refine h.turned_velocity_ne hA hG hEA hEG i (s, t) ?_
    rw [show velocity (lineMotion A G) i (s, t) = 0 from h0]
    simp [turned]
  · rcases i with i | i
    · rcases j with j | j
      · suffices i = j ∧ t = t' from ⟨congrArg _ this.1, 0, by simp [this.2]⟩
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · exact h.eq_of_eq i j t ht t' _ (hτ s) heq
        by_cases ht' : t' ∈ Ioo (0 : ℝ) 1
        · exact (h.eq_of_eq j i t' ht' t _ (hτ s) heq.symm).imp Eq.symm Eq.symm
        exact (hEA.interpolate hEG (hτ s)).eq_of_eq ht ht' heq
      · exact isEmptyElim j
    · exact isEmptyElim i
  · obtain ⟨R', hR'⟩ := hEA.exists_bound hEG R
    refine ⟨R', fun i s t _ hR => ⟨0, ?_⟩⟩
    rcases i with i | i
    · simpa using hR' i t _ (hτ s) hR
    · exact isEmptyElim i

variable {M N : FramedCurves k a b} [Finite α]

theorem exists_isBlackboard (hM : M.carrier = ⋃ i, range (A i)) (hB : M.IsBlackboard) :
    ∃ N : FramedCurves k a b, N.IsBlackboard ∧ (N.carrier = ⋃ i, range (G i)) ∧
      M.IsIsotopic N := by
  have := FramedCurves.exists_isBlackboard (h.isMovingSystem hA hG hEA hEG)
    (fun s => hEA.interpolate hEG
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩)
    (h.turned_velocity_ne hA hG hEA hEG) hB (by simpa [lineMotion] using hM)
  simpa [lineMotion] using this

/-- **Straight lines carry blackboard framings along.** -/
theorem isIsotopic (hM : M.carrier = ⋃ i, range (A i)) (hB : M.IsBlackboard)
    (hN : N.carrier = ⋃ i, range (G i)) (hB' : N.IsBlackboard) : M.IsIsotopic N := by
  obtain ⟨N', h1, h2, h3⟩ := h.exists_isBlackboard hA hG hEA hEG hM hB
  have h4 := (h.isMovingSystem hA hG hEA hEG).freeze 1
  exact h3.trans (hEG.isIsotopic_of_isBlackboard (by simpa [lineMotion] using h4) h2 h1 hN hB')

end IsDirect

end FieldTheoryResults.FramedCurves

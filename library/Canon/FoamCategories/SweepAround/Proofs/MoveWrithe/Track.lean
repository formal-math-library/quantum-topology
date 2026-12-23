/-
Tracks of pieces of a moving link between two points that rest.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tracks

A track is given by two continuous choices of parameters of one component of a moving link over
two points of space that rest; it is the piece of the component between them at every time.  A
resting point of the link that is off the track at first stays off it, so two tracks that are off
the ends of one another never meet.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.IsTrack`: a track.
* `FloerLinks.OnePigment.MoveWrithe.trackPoint`: its points.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.IsTrack.apply_ne`: tracks stay apart.
-/

noncomputable section

open Set
open scoped Manifold

namespace FloerLinks.OnePigment.MoveWrithe

variable {n : ℕ} {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {i j : Fin n} {α β α' β' ρ : ℝ → ℝ} {P Q P' Q' R : EuclideanSpace ℝ (Fin 3)}

/-- The point at `s` between the parameters `α t` and `β t`. -/
def trackPoint (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (α β : ℝ → ℝ) (t s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Φ t i (α t + s * (β t - α t))

/-- The parameters are continuous and over the two resting points. -/
structure IsTrack (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (α β : ℝ → ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) : Prop where
  continuousOn_start : ContinuousOn α (Icc 0 1)
  continuousOn_stop : ContinuousOn β (Icc 0 1)
  start_eq : ∀ t ∈ Icc (0 : ℝ) 1, Φ t i (α t) = P
  stop_eq : ∀ t ∈ Icc (0 : ℝ) 1, Φ t i (β t) = Q

/-- Continuous functions without a common value keep their order. -/
theorem lt_iff_lt_zero_of_ne {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ g t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : f t < g t ↔ f 0 < g 0 := by
  have key : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, f s ≠ g s) → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      f a < g a → f b < g b := by
    intro f g hf hg hne a ha b hb h
    by_contra hb'
    obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value₂ ha hb hf hg h.le (not_lt.1 hb')
    exact hne s hs e
  exact ⟨key hf hg hne t ht 0 (left_mem_Icc.2 zero_le_one),
    key hf hg hne 0 (left_mem_Icc.2 zero_le_one) t ht⟩

/-- A number between two is one of the values of the segment. -/
theorem exists_of_mem_uIcc {a b x : ℝ} (h : x ∈ uIcc a b) :
    ∃ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) = x := by
  rw [← segment_eq_uIcc, segment_eq_image'] at h
  exact h

/-- The values of the segment lie between the two. -/
theorem mem_uIcc_of_mem {a b s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : a + s * (b - a) ∈ uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image']
  exact ⟨s, hs, rfl⟩

namespace IsTrack

variable (h : IsTrack Φ i α β P Q)
include h

theorem apply_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : trackPoint Φ i α β t 0 = P := by
  simp [trackPoint, h.start_eq t ht]

theorem apply_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : trackPoint Φ i α β t 1 = Q := by
  simp [trackPoint, h.stop_eq t ht]

/-- A track is continuous. -/
theorem continuousOn (hΦ : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2) :
    ContinuousOn (fun p : ℝ × ℝ => trackPoint Φ i α β p.1 p.2) (Icc 0 1 ×ˢ univ) := by
  have hα : ContinuousOn (fun p : ℝ × ℝ => α p.1) (Icc 0 1 ×ˢ univ) :=
    h.continuousOn_start.comp continuousOn_fst fun p hp => hp.1
  have hβ : ContinuousOn (fun p : ℝ × ℝ => β p.1) (Icc 0 1 ×ˢ univ) :=
    h.continuousOn_stop.comp continuousOn_fst fun p hp => hp.1
  exact (hΦ i).comp_continuousOn
    (continuousOn_fst.prodMk (hα.add (continuousOn_snd.mul (hβ.sub hα))))

/-- **A resting point off the track at first stays off it.** -/
theorem apply_ne_point (hρ : ContinuousOn ρ (Icc 0 1))
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, Φ t j (ρ t) = R)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, trackPoint Φ i α β 0 s ≠ R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    trackPoint Φ i α β t s ≠ R := by
  intro e
  have h00 := left_mem_Icc.2 (zero_le_one' ℝ)
  have hPR : P ≠ R := fun e' => hoff 0 h00 ((h.apply_zero h00).trans e')
  have hQR : Q ≠ R := fun e' => hoff 1 (right_mem_Icc.2 zero_le_one) ((h.apply_one h00).trans e')
  obtain ⟨rfl, k, hk⟩ := (Φ t).injective (e.trans (hR t ht).symm)
  have hper : ∀ t' x, Φ t' i (x + k * (2 * Real.pi)) = Φ t' i x := fun t' x =>
    ((Φ t').periodic i).int_mul k x
  set f : ℝ → ℝ := fun t' => ρ t' + k * (2 * Real.pi)
  have hf : ContinuousOn f (Icc 0 1) := hρ.add continuousOn_const
  have hne : ∀ t' ∈ Icc (0 : ℝ) 1, f t' ≠ α t' ∧ f t' ≠ β t' := fun t' ht' =>
    ⟨fun e' => hPR (by rw [← h.start_eq t' ht', ← e', hper, hR t' ht']),
      fun e' => hQR (by rw [← h.stop_eq t' ht', ← e', hper, hR t' ht'])⟩
  have ha := lt_iff_lt_zero_of_ne hf h.continuousOn_start (fun t' ht' => (hne t' ht').1) ht
  have hb := lt_iff_lt_zero_of_ne hf h.continuousOn_stop (fun t' ht' => (hne t' ht').2) ht
  obtain ⟨hn₁, hn₂⟩ := hne t ht
  obtain ⟨hm₁, hm₂⟩ := hne 0 h00
  have hmem : f t ∈ uIcc (α t) (β t) := by
    rw [show f t = α t + s * (β t - α t) by simp only [f]; linarith]
    exact mem_uIcc_of_mem hs
  have hmem₀ : f 0 ∈ uIcc (α 0) (β 0) := by
    rcases mem_uIcc.1 hmem with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine mem_uIcc.2 (.inl ⟨not_lt.1 fun hlt => ?_, (hb.1 (h₂.lt_of_ne hn₂)).le⟩)
      exact (ha.2 hlt).not_ge h₁
    · refine mem_uIcc.2 (.inr ⟨not_lt.1 fun hlt => ?_, (ha.1 (h₂.lt_of_ne hn₁)).le⟩)
      exact (hb.2 hlt).not_ge h₁
  obtain ⟨s₀, hs₀, e₀⟩ := exists_of_mem_uIcc hmem₀
  exact hoff s₀ hs₀ (by rw [trackPoint, e₀, hper, hR 0 h00])

/-- **Two tracks off the ends of one another never meet.** -/
theorem apply_ne
    (h' : IsTrack Φ j α' β' P' Q')
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1,
      trackPoint Φ j α' β' 0 s ≠ P ∧ trackPoint Φ j α' β' 0 s ≠ Q)
    (hoff' : ∀ s ∈ Icc (0 : ℝ) 1,
      trackPoint Φ i α β 0 s ≠ P' ∧ trackPoint Φ i α β 0 s ≠ Q')
    {t s u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    trackPoint Φ i α β t s ≠ trackPoint Φ j α' β' t u := by
  intro e
  obtain ⟨rfl, k, hk⟩ := (Φ t).injective e
  have hper : ∀ x, Φ t i (x + k * (2 * Real.pi)) = Φ t i x :=
    fun x => ((Φ t).periodic i).int_mul k x
  have hx := mem_uIcc_of_mem (a := α t) (b := β t) hs
  have hy := mem_uIcc_of_mem (a := α' t) (b := β' t) hu
  -- an end of one track is on the other
  have h₁ : α' t + k * (2 * Real.pi) ∈ uIcc (α t) (β t) → False := fun hm => by
    obtain ⟨s', hs', e'⟩ := exists_of_mem_uIcc hm
    exact h.apply_ne_point h'.continuousOn_start h'.start_eq (fun v hv => (hoff' v hv).1) ht hs'
      (by rw [trackPoint, e', hper, h'.start_eq t ht])
  have h₂ : β' t + k * (2 * Real.pi) ∈ uIcc (α t) (β t) → False := fun hm => by
    obtain ⟨s', hs', e'⟩ := exists_of_mem_uIcc hm
    exact h.apply_ne_point h'.continuousOn_stop h'.stop_eq (fun v hv => (hoff' v hv).2) ht hs'
      (by rw [trackPoint, e', hper, h'.stop_eq t ht])
  have h₃ : α t - k * (2 * Real.pi) ∈ uIcc (α' t) (β' t) → False := fun hm => by
    obtain ⟨s', hs', e'⟩ := exists_of_mem_uIcc hm
    exact h'.apply_ne_point h.continuousOn_start h.start_eq (fun v hv => (hoff v hv).1) ht hs'
      (by rw [trackPoint, e', ← hper, sub_add_cancel, h.start_eq t ht])
  simp only [mem_uIcc] at hx hy h₁ h₂ h₃
  generalize α t + s * (β t - α t) = x at hk hx
  generalize α' t + u * (β' t - α' t) = y at hk hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rcases le_total (α t) (α' t + k * (2 * Real.pi)) with q | q <;>
    rcases le_total (β t) (α' t + k * (2 * Real.pi)) with q' | q' <;>
    rcases le_total (α t) (β' t + k * (2 * Real.pi)) with r | r <;>
    first
      | (refine h₁ (.inl ⟨?_, ?_⟩) <;> linarith)
      | (refine h₁ (.inr ⟨?_, ?_⟩) <;> linarith)
      | (refine h₂ (.inl ⟨?_, ?_⟩) <;> linarith)
      | (refine h₂ (.inr ⟨?_, ?_⟩) <;> linarith)
      | (refine h₃ (.inl ⟨?_, ?_⟩) <;> linarith)
      | (refine h₃ (.inr ⟨?_, ?_⟩) <;> linarith)

end IsTrack

end FloerLinks.OnePigment.MoveWrithe

end

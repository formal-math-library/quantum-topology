/-
The circles and intervals of which a closed disoriented one-manifold is made.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Coordinates

/-!
# The pieces of a closed disoriented one-manifold

A parametrisation of a closed disoriented one-manifold shows it as a quotient of finitely many
circles and closed intervals.
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve.Parametrisation

variable {X : DisorientedCurve} {S : DisorientedSmoothing} (P : X.Parametrisation S)

/-- Sources and sinks of the type are marks of the manifold. -/
theorem mark_mem (m : S.Mark) : P.mark m ∈ X.mark := by
  obtain s | t := m
  · rw [← P.interval_zero (s, true)]
    exact (P.pointsToSide_start (s, true)).1
  · have h := P.interval_one (S.interval.symm (t, true))
    rw [S.interval.apply_symm_apply] at h
    rw [← h]
    exact (P.pointsToSide_finish _).1

/-- There is no mark on the circles. -/
theorem circle_notMem (c : S.Circle) (w : Circle) : P.circle c w ∉ X.mark := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  exact (P.isPositive_circle c t).1

/-- There is no mark inside the intervals. -/
theorem interval_notMem (i : S.Source × Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    P.interval i t ∉ X.mark :=
  (P.isPositive_interval i t ht).1

/-- The point of the manifold that is a given mark, point of a circle or inner point of an
interval. -/
def point : S.Mark ⊕ (S.Circle × Circle) ⊕ (S.Source × Bool) × Ioo (0 : ℝ) 1 ≃ X.carrier :=
  Equiv.ofBijective _ P.bijective

/-- Different sources and sinks of the type are different marks. -/
theorem injective_mark : Injective P.mark := fun _ _ h => inl_injective (P.point.injective h)

/-- The map onto the manifold from the circles and the closed intervals of which it is made. -/
def cover : (Σ _ : S.Circle, Circle) ⊕ (Σ _ : S.Source × Bool, Icc (0 : ℝ) 1) → X.carrier :=
  Sum.elim (fun z => P.circle z.1 z.2) fun z => P.interval z.1 z.2

/-- The circles and the closed intervals are mapped continuously. -/
theorem continuous_cover : Continuous P.cover := by
  refine Continuous.sumElim (continuous_sigma fun c => (P.contMDiff_circle c).continuous)
    (continuous_sigma fun i => ?_)
  exact continuousOn_iff_continuous_domRestrict.1 (P.contMDiffOn_interval i).continuousOn

/-- The circles and the closed intervals cover the manifold. -/
theorem surjective_cover : Surjective P.cover := by
  intro x
  obtain ⟨(s | t) | ⟨c, w⟩ | ⟨i, t⟩, rfl⟩ := P.bijective.2 x
  · exact ⟨inr ⟨(s, true), 0, by simp⟩, P.interval_zero _⟩
  · refine ⟨inr ⟨S.interval.symm (t, true), 1, by simp⟩, (P.interval_one _).trans ?_⟩
    rw [S.interval.apply_symm_apply]
    rfl
  · exact ⟨inl ⟨c, w⟩, rfl⟩
  · exact ⟨inr ⟨i, t, Ioo_subset_Icc_self t.2⟩, rfl⟩

/-- The manifold is a quotient of the circles and the closed intervals. -/
theorem isQuotientMap_cover : IsQuotientMap P.cover :=
  .of_surjective_continuous P.surjective_cover P.continuous_cover

/-- The pieces: circles without marks, and intervals from mark to mark. -/
def piece : S.Circle ⊕ S.Source × Bool → Set X.carrier :=
  Sum.elim (fun c => range (P.circle c)) fun i => P.interval i '' Icc 0 1

/-- The pieces are closed. -/
theorem isClosed_piece (k : S.Circle ⊕ S.Source × Bool) : IsClosed (P.piece k) := by
  obtain c | i := k
  · exact (isCompact_range (P.contMDiff_circle c).continuous).isClosed
  · exact (isCompact_Icc.image_of_continuousOn (P.contMDiffOn_interval i).continuousOn).isClosed

/-- The pieces cover the manifold. -/
theorem exists_mem_piece (x : X.carrier) : ∃ k, x ∈ P.piece k := by
  obtain ⟨⟨c, w⟩ | ⟨i, t⟩, rfl⟩ := P.surjective_cover x
  · exact ⟨inl c, w, rfl⟩
  · exact ⟨inr i, t, t.2, rfl⟩

/-- The only marks on an interval are its ends. -/
theorem interval_mem_mark {i : S.Source × Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.interval i t ∈ X.mark ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! h'
    exact P.interval_notMem i ⟨ht.1.lt_of_ne' h'.1, ht.2.lt_of_ne h'.2⟩ h
  · rintro (rfl | rfl)
    · exact P.interval_zero i ▸ P.mark_mem _
    · exact P.interval_one i ▸ P.mark_mem _

/-- An interval leads from one mark to another. -/
theorem injOn_interval (i : S.Source × Bool) : InjOn (P.interval i) (Icc 0 1) := by
  have hne : P.interval i 0 ≠ P.interval i 1 := by
    rw [P.interval_zero, P.interval_one]
    exact fun h => by cases P.point.injective (a₁ := inl (inl _)) (a₂ := inl (inr _)) h
  intro t ht u hu h
  by_cases hm : P.interval i t ∈ X.mark
  · have hm' := h ▸ hm
    rw [P.interval_mem_mark ht] at hm
    rw [P.interval_mem_mark hu] at hm'
    rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
    exacts [rfl, (hne h).elim, (hne h.symm).elim, rfl]
  · have hm' := h ▸ hm
    rw [P.interval_mem_mark ht, not_or] at hm
    rw [P.interval_mem_mark hu, not_or] at hm'
    have h1 : (inr (inr (i, ⟨t, ht.1.lt_of_ne' hm.1, ht.2.lt_of_ne hm.2⟩)) :
        S.Mark ⊕ (S.Circle × Circle) ⊕ (S.Source × Bool) × Ioo (0 : ℝ) 1) =
        inr (inr (i, ⟨u, hu.1.lt_of_ne' hm'.1, hu.2.lt_of_ne hm'.2⟩)) := P.point.injective h
    exact congrArg Subtype.val (congrArg Prod.snd (inr_injective (inr_injective h1)))

/-- Different pieces have only marks in common. -/
theorem eq_of_mem_piece {x : X.carrier} (hx : x ∉ X.mark) {k l : S.Circle ⊕ S.Source × Bool}
    (hk : x ∈ P.piece k) (hl : x ∈ P.piece l) : k = l := by
  have h (k) (hk : x ∈ P.piece k) : ∃ y, P.point (inr y) = x ∧ y.map Prod.fst Prod.fst = k := by
    obtain c | i := k
    · obtain ⟨w, rfl⟩ := hk
      exact ⟨inl (c, w), rfl, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hk
      rw [P.interval_mem_mark ht, not_or] at hx
      exact ⟨inr (i, ⟨t, ht.1.lt_of_ne' hx.1, ht.2.lt_of_ne hx.2⟩), rfl, rfl⟩
  obtain ⟨y, hy, rfl⟩ := h k hk
  obtain ⟨z, hz, rfl⟩ := h l hl
  rw [inr_injective (P.point.injective (hy.trans hz.symm))]

/-- A connected set without marks lies in one piece. -/
theorem exists_subset_piece {A : Set X.carrier} (hA : IsConnected A) (hm : ∀ x ∈ A, x ∉ X.mark) :
    ∃ k, A ⊆ P.piece k := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨k, hk⟩ := P.exists_mem_piece x
  refine ⟨k, ?_⟩
  have hV : IsClosed (⋃ l ∈ {l | l ≠ k}, P.piece l) :=
    (toFinite _).isClosed_biUnion fun l _ => P.isClosed_piece l
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hA.isPreconnected _ _ (P.isClosed_piece k)
    hV (fun y _ => ?_) ?_).resolve_right fun h => ?_
  · obtain ⟨l, hl⟩ := P.exists_mem_piece y
    by_cases h : l = k
    · exact Or.inl (h ▸ hl)
    · exact Or.inr (mem_biUnion h hl)
  · rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    rintro y hy ⟨h1, h2⟩
    obtain ⟨l, hl, h2⟩ := mem_iUnion₂.1 h2
    exact hl (P.eq_of_mem_piece (hm y hy) h2 h1)
  · obtain ⟨l, hl, h2⟩ := mem_iUnion₂.1 (h hx)
    exact hl (P.eq_of_mem_piece (hm x hx) h2 hk)

end ClarkMorrisonWalker.DisorientedCurve.Parametrisation

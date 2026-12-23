/-
Straightening the beginnings of the edges of a plane graph.
-/
import Canon.Lemmas.Checks.PlaneGraph.StraightStarts

/-!
# Straight starts for the edges of a plane graph

In a small disc about a vertex each half of an edge can be replaced by the radius to the point at
which the half leaves the disc for the last time.

## Main results

* `Checks.PlaneGraph.eventually_exists_straightStarts`, `Checks.PlaneGraph.exists_straightStarts`
-/

open Set Metric Filter Topology Jordan

namespace Checks.PlaneGraph

/-- An arc from a point outside a disc to its centre has a part that runs to the circle outside the
disc. -/
theorem exists_isArc_to_sphere {H : Set ℂ} {c m : ℂ} (hH : IsArc H c m) {r : ℝ} (hr : 0 < r)
    (hm : r < dist m c) :
    ∃ a, dist a c = r ∧ ∃ R ⊆ H, IsArc R a m ∧ R ∩ closedBall c r = {a} := by
  obtain ⟨a, ha, h⟩ := hH.symm.exists_first_mem (F := closedBall c r) isClosed_closedBall
    ⟨c, hH.left_mem, mem_closedBall_self hr.le⟩
  have ham : a ≠ m := by
    rintro rfl
    exact absurd (mem_closedBall.1 ha.2) hm.not_ge
  obtain ⟨R, hRH, hR, hRa⟩ := h.resolve_left ham
  refine ⟨a, le_antisymm ha.2 ?_, R, hRH, hR.symm, hRa⟩
  by_contra hlt
  obtain ⟨γ, hγ, hinj, rfl, -, rfl⟩ := hR
  have h1 : Tendsto γ (𝓝[<] 1) (𝓝 (γ 1)) := by
    have h2 := (hγ 1 (right_mem_Icc.2 zero_le_one)).tendsto
    exact h2.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      Ioo_subset_Icc_self))
  have h3 : ball c r ∈ 𝓝 (γ 1) := isOpen_ball.mem_nhds (not_le.1 hlt)
  obtain ⟨t, ht, ht'⟩ := ((h1.eventually h3).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have h4 : γ t ∈ γ '' Icc 0 1 ∩ closedBall c r :=
    ⟨mem_image_of_mem γ ⟨ht'.1.le, ht'.2.le⟩, ball_subset_closedBall ht⟩
  rw [hRa] at h4
  exact ht'.2.ne (hinj ⟨ht'.1.le, ht'.2.le⟩ (right_mem_Icc.2 zero_le_one) h4)

/-- **Straight starts.** The edges of a finite graph in the plane, cut into halves, can be redrawn
so that they begin with radii of discs of any small radius. The radii end where the halves leave
these discs for the last time. -/
theorem eventually_exists_straightStarts {D : Type*} [Finite D] {α : Equiv.Perm D} {P m : D → ℂ}
    {H : D → Set ℂ} (hH : ∀ d, IsArc (H d) (P d) (m d)) (hm : ∀ d, m (α d) = m d)
    (hd : ∀ d d', d ≠ d' → ∀ x ∈ H d, x ∈ H d' → x = P d ∧ x = P d' ∨ d' = α d ∧ x = m d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ A : StraightStarts α, A.base = P ∧ A.r = r ∧ ∀ d, A.bend d ∈ H d := by
  have hP : ∀ d d', P d' ≠ P d → P d' ∉ H d := by
    intro d d' hne h
    rcases hd d d' (fun h' => hne (by rw [h'])) _ h (hH d').left_mem with h1 | ⟨rfl, h1⟩
    · exact hne h1.1
    · rw [← hm] at h1
      exact (hH _).ne h1
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, (0 < r ∧ ∀ d, r < dist (m d) (P d)) ∧
      ∀ d d', P d' ≠ P d → 2 * r < dist (P d) (P d') ∧ r < infDist (P d') (H d) := by
    refine (Eventually.and self_mem_nhdsWithin (eventually_all.2 fun d => ?_)).and
      (eventually_all.2 fun d => eventually_all.2 fun d' => ?_)
    · filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 (hH d).ne.symm)] with r hr using hr.2
    · by_cases hne : P d' = P d
      · exact Eventually.of_forall fun r h => absurd hne h
      · have h1 : 0 < dist (P d) (P d') / 2 := half_pos (dist_pos.2 fun h => hne h.symm)
        have h2 : 0 < infDist (P d') (H d) :=
          ((hH d).isCompact.isClosed.notMem_iff_infDist_pos ⟨_, (hH d).left_mem⟩).1 (hP d d' hne)
        filter_upwards [Ioo_mem_nhdsGT h1, Ioo_mem_nhdsGT h2] with r hr hr' _
        exact ⟨by linarith [hr.2], hr'.2⟩
  filter_upwards [hpos] with r ⟨⟨hr, hrm⟩, hrP⟩
  choose a ha R hRH hR hRa using fun d => exists_isArc_to_sphere (hH d) hr (hrm d)
  refine ⟨⟨P, a, m, R, r, hr, ha, hR, hm, fun d d' h => (hrP d d' h.symm).1, ?_, ?_⟩, rfl, rfl,
    fun d => hRH d (hR d).left_mem⟩
  · intro d d' x hx hdist
    by_cases hne : P d' = P d
    · have h1 : x ∈ R d ∩ closedBall (P d) r := ⟨hx, by rwa [mem_closedBall, ← hne]⟩
      rwa [hRa] at h1
    · have h1 := infDist_le_dist_of_mem (x := P d') (hRH d hx)
      rw [dist_comm] at h1
      linarith [(hrP d d' hne).2]
  · intro d d' hne x hx hx'
    refine (hd d d' hne x (hRH d hx) (hRH d' hx')).resolve_left fun h => ?_
    have h1 : x ∈ R d ∩ closedBall (P d) r := ⟨hx, by rw [h.1]; exact mem_closedBall_self hr.le⟩
    rw [hRa, mem_singleton_iff] at h1
    have h2 := ha d
    rw [← h1, h.1, dist_self] at h2
    exact hr.ne h2

/-- The edges of a finite graph in the plane, cut into halves, can be redrawn so that they begin
with radii of small discs. -/
theorem exists_straightStarts {D : Type*} [Finite D] {α : Equiv.Perm D} {P m : D → ℂ}
    {H : D → Set ℂ} (hH : ∀ d, IsArc (H d) (P d) (m d)) (hm : ∀ d, m (α d) = m d)
    (hd : ∀ d d', d ≠ d' → ∀ x ∈ H d, x ∈ H d' → x = P d ∧ x = P d' ∨ d' = α d ∧ x = m d) :
    ∃ A : StraightStarts α, A.base = P := by
  obtain ⟨r, A, hA, -⟩ := (eventually_exists_straightStarts hH hm hd).exists
  exact ⟨A, hA⟩

end Checks.PlaneGraph

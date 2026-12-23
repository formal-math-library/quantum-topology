/-
Marks on the wall curve of a null knot.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Stages
import Canon.Bridge.Proofs.Skein.Marked.Sweep.NullKnot
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Wall
import Canon.Bridge.Proofs.Skein.Marked.Sweep.MoveArc

/-!
# Marks of a null knot

Where the wall curve of a null knot has just left an end of the arc, its foot is still on the edge
of that end and misses the heights of the other ends there.  The depth is monotone there and the
curve is regular, so two marks can be chosen next to the ends.

## Main results

* `Skein.MarkedBridge.exists_isMarks`: a null knot of an arc has marks.
-/

noncomputable section

open Set Filter Metric Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
  {α : Canon.Skein.StatedTangle S.punctured} {i : Fin α.numArcs} {δ : ℝ} {x : α.End → ℝ × ℝ}
  {a b : ℝ} {P : ℝ → ℝ × ℝ} {ρ : ℝ → ℝ} {g : ℝ → S.carrier × ℝ} {G : ℂ → S.carrier × ℝ}

/-- An end of an arc lies on its edge. -/
theorem endPoint_mem_endEdge (c : Bool) :
    ((α.endPoint (i, c)).proj.1 : S.carrier) ∈ endEdge α i c :=
  mem_connectedComponentIn ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
    (α.isTangleBand.end_boundary i c), (α.endPoint (i, c)).proj.1.2⟩

/-- Next to a time at which a wall curve passes through an end of the arc, its foot is on the edge
of that end and its height is free of those of the other ends there. -/
theorem IsStraightened.eventually_endEdge (hs : IsStraightened π α δ x) (hP : Continuous P)
    {u₀ : ℝ} {c : Bool} (h₀ : wallMap π 0 (P u₀) = arcCurve α i (endTime c)) :
    ∀ᶠ u in 𝓝 u₀, (wallMap π 0 (P u)).1 ∈ endEdge α i c ∧
      ∀ q : α.End, q ≠ (i, c) → ((α.endPoint q).proj.1 : S.carrier) ∈ endEdge α i c →
        (P u).2 ≠ (α.endPoint q).proj.2 := by
  have hQ : Continuous fun u => (wallMap π 0 (P u)).1 :=
    hs.strip.continuousOn.comp_continuous ((continuous_fst.comp hP).prodMk continuous_const)
      fun u => ⟨trivial, le_rfl, two_pos⟩
  have h₁ : (wallMap π 0 (P u₀)).1 = ((α.endPoint (i, c)).proj.1 : S.carrier) :=
    congrArg Prod.fst h₀
  have h₂ : (P u₀).2 = (α.endPoint (i, c)).proj.2 := congrArg Prod.snd h₀
  have hm : (wallMap π 0 (P u₀)).1 ∉ (S.marked : Set S.carrier) :=
    h₁ ▸ (α.endPoint (i, c)).proj.1.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hQ.continuousAt.eventually_mem (S.marked.finite_toSet.isClosed.isOpen_compl.mem_nhds hm))
  refine (eventually_mem_set.2 (ball_mem_nhds u₀ hε)).mono (fun u hu => ?_) |>.and ?_
  · refine ((convex_ball u₀ ε).isPreconnected.image _ hQ.continuousOn).subset_connectedComponentIn
      ⟨u₀, mem_ball_self hε, h₁⟩ ?_ ⟨u, hu, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hs.strip.mem_boundary_iff ((P v).1, 0) ⟨trivial, le_rfl, two_pos⟩).2 rfl, hball v hv⟩
  refine eventually_all.2 fun q => ?_
  by_cases h : q ≠ (i, c) ∧ ((α.endPoint q).proj.1 : S.carrier) ∈ endEdge α i c
  · have hne : (P u₀).2 ≠ (α.endPoint q).proj.2 := h₂ ▸
      α.isTangleBand.heights_ne (i, c) q h.1.symm (sameBoundaryEdge_of_mem_connectedComponentIn h.2)
    exact ((continuous_snd.comp hP).continuousAt.eventually_ne hne).mono fun u hu _ _ => hu
  · exact Eventually.of_forall fun u h1 h2 => absurd ⟨h1, h2⟩ h

/-- A function with slope `m` on one side of a point has slope `m` on that closed side. -/
theorem deriv_eq_of_affine_side {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {s : Set ℝ} (hs : IsOpen s)
    {m n : ℝ} (h : ∀ u ∈ s, ρ u = m * u + n) {u : ℝ} (hu : u ∈ closure s) : deriv ρ u = m := by
  refine closure_minimal (fun v hv => ?_)
    (isClosed_eq (hρ.continuous_deriv (by simp)) continuous_const) hu
  show deriv ρ v = m
  have he : ρ =ᶠ[𝓝 v] fun u => m * u + n := eventually_of_mem (hs.mem_nhds hv) h
  rw [he.deriv_eq]
  simp

/-- **A null knot of an arc has marks.** -/
theorem exists_isMarks (hs : IsStraightened π α δ x) (hk : IsNullKnot π α i δ x a b P ρ g G)
    (hend : ∀ s, (i, s) ∈ collarEnds π α) : ∃ sA sB, IsMarks π α i a b P ρ sA sB := by
  obtain ⟨k, hk'⟩ := hk.wall_of_ge
  have hP : Continuous P := hk.contDiff_wall.continuous
  have hA : wallMap π 0 (P a) = arcCurve α i (endTime true) := by
    rw [hk.wall_of_le a le_rfl]; exact (hs.arcCurve_end (hend true)).symm
  have hB : wallMap π 0 (P b) = arcCurve α i (endTime false) := by
    rw [hk' b le_rfl, hs.arcCurve_end (hend false),
      hs.wallMap_eq_iff ⟨le_rfl, two_pos⟩ ⟨le_rfl, two_pos⟩]
    exact ⟨rfl, -k, by ext <;> simp⟩
  have hPA : (P a).2 = (α.endPoint (i, true)).proj.2 := congrArg Prod.snd hA
  have hPB : (P b).2 = (α.endPoint (i, false)).proj.2 := congrArg Prod.snd hB
  -- heights next to the two ends stay apart when they are on one edge
  have hsep : ∀ u₀ : ℝ, ∀ᶠ u in 𝓝 u₀, endEdge α i true = endEdge α i false →
      |(P u).2 - (P u₀).2| < |(P a).2 - (P b).2| / 2 := by
    intro u₀
    by_cases he : endEdge α i true = endEdge α i false
    · have hab : (P a).2 ≠ (P b).2 := by
        rw [hPA, hPB]
        exact α.isTangleBand.heights_ne (i, true) (i, false) (by simp)
          (sameBoundaryEdge_of_mem_connectedComponentIn
            (show _ ∈ endEdge α i true from he ▸ endPoint_mem_endEdge false))
      have hpos : 0 < |(P a).2 - (P b).2| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hab))
      have hc : ContinuousAt (fun u => |(P u).2 - (P u₀).2|) u₀ := by fun_prop
      exact (hc.eventually_lt_const (by simpa using hpos)).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u hu => absurd hu he
  obtain ⟨εA, hεA, hA'⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((hs.eventually_endEdge hP hA).and (hsep a))
  obtain ⟨εB, hεB, hB'⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((hs.eventually_endEdge hP hB).and (hsep b))
  obtain ⟨eA, heA, hfirst⟩ := hk.first_bit
  obtain ⟨eB, heB, hlast⟩ := hk.last_bit
  obtain ⟨sA, haA, hA1⟩ := exists_between
    (show a < min (a + min εA eA) ((a + b) / 2) from lt_min
      (lt_add_of_pos_right a (lt_min hεA heA)) (by linarith [hk.a_lt_b]))
  obtain ⟨sB, hB1, hBb⟩ := exists_between
    (show max (b - min εB eB) ((a + b) / 2) < b from max_lt
      (sub_lt_self b (lt_min hεB heB)) (by linarith [hk.a_lt_b]))
  rw [lt_min_iff] at hA1
  rw [max_lt_iff] at hB1
  have hmA : min εA eA ≤ εA ∧ min εA eA ≤ eA := ⟨min_le_left _ _, min_le_right _ _⟩
  have hmB : min εB eB ≤ εB ∧ min εB eB ≤ eB := ⟨min_le_left _ _, min_le_right _ _⟩
  -- before the first mark the curve is as next to `a`, after the last as next to `b`
  have hnearA : ∀ u ≤ sA, ∃ v ∈ ball a εA, P u = P v := fun u hu => by
    rcases le_or_gt u a with h | h
    · exact ⟨a, mem_ball_self hεA, by rw [hk.wall_of_le u h, hk.wall_of_le a le_rfl]⟩
    · exact ⟨u, by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, rfl⟩
  have hnearB : ∀ u, sB ≤ u → ∃ v ∈ ball b εB, P u = P v := fun u hu => by
    rcases le_or_gt b u with h | h
    · exact ⟨b, mem_ball_self hεB, by rw [hk' u h, hk' b le_rfl]⟩
    · exact ⟨u, by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, rfl⟩
  refine ⟨sA, sB, haA, by linarith, hBb, (hfirst sA ⟨haA, by linarith⟩).1,
    (hlast sB ⟨by linarith, hBb⟩).1, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun he u hu v hv => ?_⟩
  · rcases le_or_gt u a with h | h
    · rw [deriv_eq_of_affine_side hk.contDiff_depth isOpen_Iio (m := -1) (n := 1)
        (fun v hv => by rw [hk.depth_of_le v hv.le]; ring) (by rwa [closure_Iio])]
      norm_num
    · exact (hfirst u ⟨h, by linarith⟩).2
  · rcases le_or_gt b u with h | h
    · rw [deriv_eq_of_affine_side hk.contDiff_depth isOpen_Ioi (m := 1) (n := -(1 - δ / 2))
        (fun v hv => by rw [hk.depth_of_ge v hv.le]; ring) (by rwa [closure_Ioi])]
      exact one_pos
    · exact (hlast u ⟨by linarith, h⟩).2
  · obtain ⟨w, hw, e⟩ := hnearA u hu
    exact e ▸ (hA' w hw).1.1
  · obtain ⟨w, hw, e⟩ := hnearB u hu
    exact e ▸ (hB' w hw).1.1
  · intro q hq hq'
    obtain ⟨w, hw, e⟩ := hnearA u hu
    exact e ▸ (hA' w hw).1.2 q (fun h => hq (h ▸ rfl)) hq'
  · intro q hq hq'
    obtain ⟨w, hw, e⟩ := hnearB u hu
    exact e ▸ (hB' w hw).1.2 q (fun h => hq (h ▸ rfl)) hq'
  · obtain ⟨w, hw, e⟩ := hnearA u hu
    obtain ⟨w', hw', e'⟩ := hnearB v hv
    have h1 := abs_lt.1 ((hA' w hw).2 he)
    have h2 := abs_lt.1 ((hB' w' hw').2 he)
    intro h
    rw [e, e'] at h
    have : |(P a).2 - (P b).2| < |(P a).2 - (P b).2| := abs_lt.2 ⟨by linarith, by linarith⟩
    exact lt_irrefl _ this

end Skein.MarkedBridge

end

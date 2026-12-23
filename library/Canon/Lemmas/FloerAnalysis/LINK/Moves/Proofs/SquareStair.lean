/-
Rectilinear paths in connected open sets of the plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

/-!
# Stairs

A stair runs from `b` to `a` through a set by alternately vertical and horizontal segments, the
first and the last vertical, with every new height and abscissa outside growing finite sets of
forbidden ones, save the abscissa of `a` at the last step.  In a connected open set there is a
stair between any two points whose abscissae differ, and when a shortest one is taken its first
segment is not met again.

## Main results

* `FloerAnalysis.Link.exists_isStair`: stairs exist.
* `FloerAnalysis.Link.exists_first_step`: the first step of a shortest stair.
-/

open Set Metric

noncomputable section

namespace FloerAnalysis.Link

/-- A stair of `n` corner pairs from `b` to `a` in `R`, new abscissae outside `Fx` and new heights
outside `Fy`. -/
def IsStair (R : Set ℂ) (a : ℂ) : Finset ℝ → Finset ℝ → ℕ → ℂ → Prop
  | _, _, 0, b => b.re = a.re ∧ segment ℝ b a ⊆ R
  | Fx, Fy, n + 1, b => ∃ y x : ℝ, y ∉ Fy ∧ (x = a.re ∧ n = 0 ∨ x ∉ insert b.re Fx) ∧
      segment ℝ b ⟨b.re, y⟩ ⊆ R ∧ segment ℝ (⟨b.re, y⟩ : ℂ) ⟨x, y⟩ ⊆ R ∧
      IsStair R a (insert b.re Fx) (insert y Fy) n ⟨x, y⟩

variable {R : Set ℂ} {a : ℂ}

/-- Fewer forbidden coordinates keep a stair. -/
theorem IsStair.mono {n : ℕ} {b : ℂ} {Fx Fy Fx' Fy' : Finset ℝ} (hx : Fx' ⊆ Fx) (hy : Fy' ⊆ Fy)
    (h : IsStair R a Fx Fy n b) : IsStair R a Fx' Fy' n b := by
  induction n generalizing b Fx Fy Fx' Fy' with
  | zero => exact h
  | succ n ih =>
    obtain ⟨y, x, h1, h2, h3, h4, h5⟩ := h
    exact ⟨y, x, fun h => h1 (hy h), h2.imp_right fun h2 h => h2 (Finset.insert_subset_insert _ hx h),
      h3, h4, ih (Finset.insert_subset_insert _ hx) (Finset.insert_subset_insert _ hy) h5⟩

/-- An open set of the plane has a point outside finitely many lines of the two directions. -/
theorem exists_generic {V : Set ℂ} (hV : IsOpen V) {p : ℂ} (hp : p ∈ V) (Fx Fy : Finset ℝ) :
    ∃ c ∈ V, c.re ∉ Fx ∧ c.im ∉ Fy := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV p hp
  obtain ⟨u, hu, hu'⟩ :=
    (Ioo_infinite (show p.re - ε / 2 < p.re + ε / 2 by linarith)).exists_notMem_finset Fx
  obtain ⟨v, hv, hv'⟩ :=
    (Ioo_infinite (show p.im - ε / 2 < p.im + ε / 2 by linarith)).exists_notMem_finset Fy
  refine ⟨⟨u, v⟩, hball ?_, hu', hv'⟩
  rw [mem_ball, Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Complex.sub_re, Complex.sub_im]
  have h1 : |u - p.re| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h2 : |v - p.im| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩
  linarith

/-- A corner of two points of the half disc lies in the disc. -/
theorem corner_mem_ball {p b c : ℂ} {ρ : ℝ} (hb : b ∈ ball p (ρ / 2)) (hc : c ∈ ball p (ρ / 2)) :
    (⟨b.re, c.im⟩ : ℂ) ∈ ball p ρ := by
  rw [mem_ball, Complex.dist_eq] at hb hc ⊢
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Complex.sub_re, Complex.sub_im]
  have h1 := Complex.abs_re_le_norm (b - p)
  have h2 := Complex.abs_im_le_norm (c - p)
  simp only [Complex.sub_re, Complex.sub_im] at h1 h2
  linarith

/-- One more step from anywhere near a point from which stairs start. -/
theorem isStair_step {p r b : ℂ} {ρ ε : ℝ} (hρ : ball p ρ ⊆ R) (hr : r ∈ ball p (ρ / 2))
    (hb : b ∈ ball p (ρ / 2)) (hε : 0 < ε)
    (hgood : ∀ Fx Fy : Finset ℝ, a.re ∈ Fx → ∀ c ∈ ball r ε, c.re ∉ Fx → ∃ n, IsStair R a Fx Fy n c)
    {Fx Fy : Finset ℝ} (ha : a.re ∈ Fx) : ∃ n, IsStair R a Fx Fy n b := by
  obtain ⟨c, ⟨hcr, hcp⟩, hcx, hcy⟩ := exists_generic (isOpen_ball.inter isOpen_ball)
    ⟨mem_ball_self hε, hr⟩ (insert b.re Fx) Fy
  obtain ⟨n, hn⟩ := hgood (insert b.re Fx) (insert c.im Fy) (Finset.mem_insert_of_mem ha) c hcr hcx
  have hρ2 : ball p (ρ / 2) ⊆ ball p ρ :=
    ball_subset_ball (by linarith [pos_of_mem_ball hb])
  exact ⟨n + 1, c.im, c.re, hcy, .inr hcx,
    ((convex_ball p ρ).segment_subset (hρ2 hb) (corner_mem_ball hb hcp)).trans hρ,
    ((convex_ball p ρ).segment_subset (corner_mem_ball hb hcp) (hρ2 hcp)).trans hρ, hn⟩

/-- **Stairs exist** in a connected open set between points of different abscissae. -/
theorem exists_isStair (hR : IsOpen R) (hc : IsPreconnected R) (ha : a ∈ R) {b : ℂ} (hb : b ∈ R)
    (Fx Fy : Finset ℝ) (haF : a.re ∈ Fx) (hbF : b.re ∉ Fx) : ∃ n, IsStair R a Fx Fy n b := by
  let Good : ℂ → Prop := fun p => ∃ ε > 0, ∀ Fx Fy : Finset ℝ, a.re ∈ Fx → ∀ c ∈ ball p ε,
    c.re ∉ Fx → ∃ n, IsStair R a Fx Fy n c
  suffices h : Good b by
    obtain ⟨ε, hε, h⟩ := h
    exact h Fx Fy haF b (mem_ball_self hε) hbF
  have hbase : Good a := by
    obtain ⟨ρ, hρ, hρR⟩ := Metric.isOpen_iff.1 hR a ha
    refine ⟨ρ / 2, half_pos hρ, fun Fx Fy haF c hc hcF => ?_⟩
    obtain ⟨d, hd, -, hdy⟩ := exists_generic isOpen_ball (mem_ball_self (half_pos hρ)) Fx Fy
    have hsub : ball a (ρ / 2) ⊆ ball a ρ := ball_subset_ball (by linarith)
    have hm := mem_ball_self (x := a) (half_pos hρ)
    exact ⟨1, d.im, a.re, hdy, .inl ⟨rfl, rfl⟩,
      ((convex_ball a ρ).segment_subset (hsub hc) (corner_mem_ball hc hd)).trans hρR,
      ((convex_ball a ρ).segment_subset (corner_mem_ball hc hd) (corner_mem_ball hm hd)).trans hρR,
      rfl, ((convex_ball a ρ).segment_subset (corner_mem_ball hm hd) (mem_ball_self hρ)).trans hρR⟩
  refine hc.induction₂' (fun p q => Good p → Good q) (fun p hp => ?_)
    (fun _ _ _ _ _ _ h h' hx => h' (h hx)) ha hb hbase
  obtain ⟨ρ, hρ, hρR⟩ := Metric.isOpen_iff.1 hR p hp
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p (half_pos hρ))] with q hq
  refine ⟨fun ⟨ε, hε, h⟩ => ⟨ρ / 2 - dist q p, sub_pos.2 hq, fun Fx Fy haF c hc _ => ?_⟩,
    fun ⟨ε, hε, h⟩ => ⟨ρ / 2, half_pos hρ, fun Fx Fy haF c hc _ => ?_⟩⟩
  · refine isStair_step hρR (mem_ball_self (half_pos hρ)) ?_ hε h haF
    rw [mem_ball] at hc ⊢
    linarith [dist_triangle c q p]
  · exact isStair_step hρR hq hc hε h haF

/-- A vertical segment lies on one abscissa. -/
theorem re_eq_of_mem_segment {b p : ℂ} {y : ℝ} (h : p ∈ segment ℝ b ⟨b.re, y⟩) : p.re = b.re := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := h
  simp [← add_mul, hst]

/-- A horizontal segment lies on one height. -/
theorem im_eq_of_mem_segment {p : ℂ} {x x' y : ℝ} (h : p ∈ segment ℝ (⟨x, y⟩ : ℂ) ⟨x', y⟩) :
    p.im = y := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := h
  simp [← add_mul, hst]

/-- A stair which starts off a vertical segment either misses it or gives a stair from its end
which is no longer. -/
theorem IsStair.cut {b c : ℂ} {y : ℝ} {Fx Fy Fx₀ Fy₀ : Finset ℝ} (hVR : segment ℝ b ⟨b.re, y⟩ ⊆ R)
    (hba : b.re ≠ a.re) (hx : insert b.re Fx₀ ⊆ Fx) (hy : Fy₀ ⊆ Fy) (hcb : c.re ≠ b.re) {n : ℕ}
    (h : IsStair R a Fx Fy n c) : IsStair (R \ segment ℝ b ⟨b.re, y⟩) a Fx Fy n c ∨
      ∃ m ≤ n, IsStair R a Fx₀ Fy₀ m b := by
  induction n generalizing c Fx Fy with
  | zero =>
    refine .inl ⟨h.1, fun p hp => ⟨h.2 hp, fun hpV => hba ?_⟩⟩
    rw [← re_eq_of_mem_segment hpV]
    obtain ⟨s, t, -, -, hst, rfl⟩ := hp
    simp [h.1, ← add_mul, hst]
  | succ n ih =>
    obtain ⟨v, x, h1, h2, h3, h4, h5⟩ := h
    have hxb : x ≠ b.re := fun e => by
      rcases h2 with ⟨h2, -⟩ | h2
      exacts [hba (e ▸ h2), h2 (Finset.mem_insert_of_mem (hx (e ▸ Finset.mem_insert_self _ _)))]
    have hvert : segment ℝ c ⟨c.re, v⟩ ⊆ R \ segment ℝ b ⟨b.re, y⟩ := fun p hp =>
      ⟨h3 hp, fun hpV => hcb ((re_eq_of_mem_segment hp).symm.trans (re_eq_of_mem_segment hpV))⟩
    by_cases hmeet : Disjoint (segment ℝ (⟨c.re, v⟩ : ℂ) ⟨x, v⟩) (segment ℝ b ⟨b.re, y⟩)
    · rcases ih (hx.trans (Finset.subset_insert _ _)) (hy.trans (Finset.subset_insert _ _)) hxb h5
        with h' | ⟨m, hm, h'⟩
      · exact .inl ⟨v, x, h1, h2, hvert, fun p hp => ⟨h4 hp, disjoint_left.1 hmeet hp⟩, h'⟩
      · exact .inr ⟨m, hm.trans n.le_succ, h'⟩
    · obtain ⟨p, hpH, hpV⟩ := not_disjoint_iff.1 hmeet
      have hpe : p = ⟨b.re, v⟩ :=
        Complex.ext (re_eq_of_mem_segment (b := b) (y := y) hpV) (im_eq_of_mem_segment hpH)
      subst hpe
      refine .inr ⟨n + 1, le_rfl, v, x, fun h => h1 (hy h), h2.imp_right
        (fun h2 hm => h2 (Finset.mem_insert_of_mem (hx hm))),
        ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hpV).trans hVR,
        ((convex_segment _ _).segment_subset hpH (right_mem_segment _ _ _)).trans h4, ?_⟩
      exact h5.mono (hx.trans (Finset.subset_insert _ _)) (Finset.insert_subset_insert _ hy)

/-- **The first step of a shortest stair**: the rest of it misses the first segment. -/
theorem exists_first_step {b : ℂ} {Fx Fy : Finset ℝ} {n : ℕ}
    (h : IsStair R a Fx Fy (n + 1) b) (hmin : ∀ m ≤ n, ¬IsStair R a Fx Fy m b)
    (hba : b.re ≠ a.re) :
    ∃ y x : ℝ, y ∉ Fy ∧ x ≠ b.re ∧ (x = a.re ∧ n = 0 ∨ x ∉ Fx) ∧ segment ℝ b ⟨b.re, y⟩ ⊆ R ∧
      segment ℝ (⟨b.re, y⟩ : ℂ) ⟨x, y⟩ ⊆ R ∧
      IsStair (R \ segment ℝ b ⟨b.re, y⟩) a (insert b.re Fx) (insert y Fy) n ⟨x, y⟩ := by
  obtain ⟨y, x, h1, h2, h3, h4, h5⟩ := h
  have hxb : x ≠ b.re := by
    rcases h2 with ⟨rfl, -⟩ | h
    exacts [hba.symm, fun e => h (e ▸ Finset.mem_insert_self _ _)]
  refine ⟨y, x, h1, hxb, h2.imp_right fun h e => h (Finset.mem_insert_of_mem e), h3, h4, ?_⟩
  exact (h5.cut (Fx₀ := Fx) (Fy₀ := Fy) h3 hba le_rfl (Finset.subset_insert _ _) hxb).resolve_right
    fun ⟨m, hm, h'⟩ => hmin m hm h'

end FloerAnalysis.Link

end

/-
The winding numbers of flows along the edges of a plane graph.
-/
import Canon.Lemmas.Checks.PlaneGraph.ArcSides
import Canon.Lemmas.Checks.PlaneGraph.Sides

/-!
# Along an edge of a plane graph

The left of an edge at one of its ends is its right at the other one, as far as the winding numbers
of flows can tell: an arc has two sides, and the flow through the edge distinguishes them.

## Main results

* `Checks.PlaneGraph.StraightStarts.side_flip`

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Filter Topology Jordan

namespace Checks.PlaneGraph

/-- Two pairs of values that a function takes along a filter are equal if each is all of them. -/
theorem pair_eq_of_frequently {X Y : Type*} {l : Filter X} {f : X → Y} {a b c d : Y}
    (h : ∀ᶠ q in l, f q = a ∨ f q = b) (ha : ∃ᶠ q in l, f q = a) (hb : ∃ᶠ q in l, f q = b)
    (h' : ∀ᶠ q in l, f q = c ∨ f q = d) (hc : ∃ᶠ q in l, f q = c) (hd : ∃ᶠ q in l, f q = d) :
    ({a, b} : Set Y) = {c, d} := by
  have key : ∀ {x y z : Y}, (∃ᶠ q in l, f q = x) → (∀ᶠ q in l, f q = y ∨ f q = z) →
      x ∈ ({y, z} : Set Y) := by
    intro x y z hx hyz
    obtain ⟨q, hq, hq'⟩ := (hx.and_eventually hyz).exists
    rwa [hq] at hq'
  refine Subset.antisymm ?_ ?_
  · rintro x (rfl | rfl)
    · exact key ha h'
    · exact key hb h'
  · rintro x (rfl | rfl)
    · exact key hc h
    · exact key hd h

namespace StraightStarts

variable {D : Type*} {α : Equiv.Perm D} (A : StraightStarts α)

/-- A point of a radius depends continuously on its parameter. -/
theorem continuous_ray (d : D) : Continuous (A.ray d) := by
  unfold ray
  fun_prop

/-- The radius of a half edge ends in its bend. -/
theorem ray_one (d : D) : A.ray d 1 = A.bend d := by simp [ray]

/-- The half edge without the beginning of its radius. -/
def tail (d : D) : Set ℂ := A.ray d '' Icc (1 / 4) 1 ∪ A.rest d

/-- Before its end a radius meets no half edge beyond the radius of that half edge. -/
theorem ray_notMem_rest (d d' : D) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) : A.ray d t ∉ A.rest d' := by
  refine A.notMem_rest (d := d) ?_
  rw [A.dist_ray_base d ht]
  nlinarith [A.r_pos]

/-- The tail of a half edge is an arc that ends where the edge is cut. -/
theorem isArc_tail (d : D) : IsArc (A.tail d) (A.ray d (1 / 4)) (A.mid d) := by
  have hinj : ∀ s t : ℝ, A.ray d s = A.ray d t → s = t := fun s t h => by
    have := congrArg (A.coord d) h
    rw [A.coord_ray, A.coord_ray] at this
    exact_mod_cast this
  refine IsArc.union (y := A.bend d) ⟨fun t => A.ray d (1 / 4 + 3 / 4 * t), ?_, ?_, ?_, ?_, ?_⟩
    (A.isArc d) ?_
  · exact ((A.continuous_ray d).comp (by fun_prop)).continuousOn
  · intro s _ t _ h
    linarith [hinj _ _ h]
  · ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨4 / 3 * (t - 1 / 4), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring_nf⟩
  · simp
  · norm_num [A.ray_one]
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, by norm_num, A.ray_one d⟩,
      (A.isArc d).left_mem⟩)
    rintro _ ⟨⟨t, ht, rfl⟩, h⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact A.ray_one d
    · exact absurd h (A.ray_notMem_rest d d (by linarith [ht.1]) h1)

/-- The tail of a half edge meets other half edges only where the edge is cut. -/
theorem eq_mid_of_mem_tail {d d' : D} (hd : d' ≠ d) {q : ℂ} (hq : q ∈ A.tail d)
    (hq' : q ∈ segment ℝ (A.base d') (A.bend d') ∪ A.rest d') : d' = α d ∧ q = A.mid d := by
  rcases hq with ⟨s, hs, rfl⟩ | hq
  · rcases hq' with h | h
    · obtain ⟨t, ht, h1⟩ := mem_segment_iff.1 h
      exact absurd (A.eq_of_ray_eq_ray (by linarith [hs.1]) hs.2 ht h1).1 hd
    · rcases hs.2.eq_or_lt with rfl | h1
      · refine A.eq_mid d d' hd.symm _ ?_ h
        rw [A.ray_one]
        exact (A.isArc d).left_mem
      · exact absurd h (A.ray_notMem_rest d d' (by linarith [hs.1]) h1)
  · rcases hq' with h | h
    · obtain ⟨t, ht, rfl⟩ := mem_segment_iff.1 h
      rcases ht.2.eq_or_lt with rfl | h1
      · refine A.eq_mid d d' hd.symm _ hq ?_
        rw [A.ray_one]
        exact (A.isArc d').left_mem
      · exact absurd hq (A.ray_notMem_rest d' d ht.1 h1)
    · exact A.eq_mid d d' hd.symm _ hq h

/-- The other half edge of an edge, as part of the graph. -/
theorem tail_subset (d : D) :
    A.tail d ⊆ segment ℝ (A.base d) (A.bend d) ∪ A.rest d := by
  rintro _ (⟨t, ht, rfl⟩ | h)
  · exact Or.inl (mem_segment_iff.2 ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩)
  · exact Or.inr h

variable [Fintype D] {A} {z : D → ℤ}

/-- Close to the middle of a radius that belongs to an arc of the graph, the winding number of a
flow has two values off the arc. -/
theorem sides_of_subset (hz : ∀ d, z (α d) = -z d)
    (hc : ∀ v, ∑ d, (if A.base d = v then z d else 0) = 0) {d : D} {J : Set ℂ}
    (hJ : A.tail d ⊆ J) (hJ' : J ⊆ A.graph) :
    (∀ᶠ q in 𝓝[Jᶜ] (A.spot d), A.winding z q = A.side z 1 d ∨ A.winding z q = A.side z (-1) d) ∧
      (∃ᶠ q in 𝓝[Jᶜ] (A.spot d), A.winding z q = A.side z 1 d) ∧
        ∃ᶠ q in 𝓝[Jᶜ] (A.spot d), A.winding z q = A.side z (-1) d := by
  have hfreq : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∃ᶠ q in 𝓝[Jᶜ] (A.spot d), A.winding z q = A.side z ε d := by
    intro ε hε
    have := A.neBot_side d (ε := ε) (by rcases hε with rfl | rfl <;> norm_num)
    refine (eventually_winding_eq_side hz hc d hε).frequently.filter_mono
      (nhdsWithin_le_of_mem ?_)
    filter_upwards [nhdsWithin_le_nhds (eventually_notMem_graph d), self_mem_nhdsWithin]
      with q hq him h
    exact hq (fun h0 => by simp [h0] at him) (hJ' h)
  refine ⟨?_, hfreq 1 (Or.inl rfl), hfreq (-1) (Or.inr rfl)⟩
  have h1 := eventually_nhdsWithin_iff.1 (eventually_winding_eq_side hz hc d (Or.inl rfl))
  have h2 := eventually_nhdsWithin_iff.1 (eventually_winding_eq_side hz hc d (Or.inr rfl))
  have h3 : ∀ᶠ q in 𝓝 (A.spot d), (A.coord d q).re ∈ Icc (1 / 4 : ℝ) 1 := by
    refine (Complex.continuous_re.comp (A.continuous_coord d)).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds ?_ ?_) <;> simp only [Function.comp_apply, A.coord_spot] <;> norm_num
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
    self_mem_nhdsWithin] with q hq1 hq2 hq3 hqJ
  rcases lt_trichotomy (A.coord d q).im 0 with h | h | h
  · exact Or.inr (hq2 (by simpa using h))
  · refine absurd (hJ (Or.inl ⟨_, hq3, ?_⟩)) hqJ
    have h4 : (((A.coord d q).re : ℝ) : ℂ) = A.coord d q := Complex.ext (by simp) (by simp [h])
    rw [ray, h4, coord, div_mul_cancel₀ _ (sub_ne_zero.2 (A.bend_ne_base d)), add_sub_cancel]
  · exact Or.inl (hq1 (by simpa using h))

/-- **Along an edge.** A flow has the same winding number on the left of an edge at one end and on
its right at the other end. -/
theorem side_flip (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) (hz : ∀ d, z (α d) = -z d)
    (hc : ∀ v, ∑ d, (if A.base d = v then z d else 0) = 0) (d : D) :
    A.side z 1 (α d) = A.side z (-1) d := by
  set J : Set ℂ := A.tail d ∪ A.tail (α d) with hJ
  have hJarc : IsArc J (A.ray d (1 / 4)) (A.ray (α d) (1 / 4)) := by
    have h1 := (A.isArc_tail (α d)).symm
    rw [A.mid_flip] at h1
    refine (A.isArc_tail d).union h1 (Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨(A.isArc_tail d).right_mem, h1.left_mem⟩))
    exact fun q hq => (A.eq_mid_of_mem_tail (hα' d) hq.1 (A.tail_subset _ hq.2)).2
  -- the rest of the graph
  let T : Set ℂ := A.ray d '' Icc 0 (1 / 4) ∪ A.ray (α d) '' Icc 0 (1 / 4) ∪
    ⋃ e : {e : D // e ≠ d ∧ e ≠ α d}, segment ℝ (A.base e) (A.bend e) ∪ A.rest e
  have hT : IsClosed T := by
    have h1 : ∀ e, IsClosed (A.ray e '' Icc 0 (1 / 4)) := fun e =>
      (isCompact_Icc.image (A.continuous_ray e)).isClosed
    refine ((h1 d).union (h1 _)).union (isClosed_iUnion_of_finite fun e => ?_)
    refine IsClosed.union ?_ (A.isArc e).isCompact.isClosed
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have key : ∀ e, ∀ q ∈ A.tail e, (q ∈ A.ray e '' Icc 0 (1 / 4) ∨
      q ∈ A.ray (α e) '' Icc 0 (1 / 4) ∨
        ∃ e', e' ≠ e ∧ e' ≠ α e ∧ q ∈ segment ℝ (A.base e') (A.bend e') ∪ A.rest e') →
      q = A.ray e (1 / 4) := by
    rintro e q hq (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨e', h1, h2, h3⟩)
    · rcases hq with ⟨s, hs, h⟩ | h
      · obtain ⟨-, h1⟩ := A.eq_of_ray_eq_ray (d := e) (d' := e) (s := s) (t := t)
          (by linarith [hs.1]) hs.2 ⟨ht.1, by linarith [ht.2]⟩ h.symm
        rw [show t = 1 / 4 by linarith [hs.1, ht.2]]
      · exact absurd h (A.ray_notMem_rest e e ht.1 (by linarith [ht.2]))
    · have h1 := (A.eq_mid_of_mem_tail (hα' e) hq
        (Or.inl (mem_segment_iff.2 ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩))).2
      refine absurd ?_ (A.ray_notMem_rest (α e) (α e) ht.1 (by linarith [ht.2]))
      rw [h1, ← A.mid_flip]
      exact (A.isArc (α e)).right_mem
    · exact absurd (A.eq_mid_of_mem_tail h1 hq h3).1 h2
  have hJT : J ∩ T ⊆ {A.ray d (1 / 4), A.ray (α d) (1 / 4)} := by
    rintro q ⟨hq | hq, (h | h) | h⟩
    · exact Or.inl (key d q hq (Or.inl h))
    · exact Or.inl (key d q hq (Or.inr (Or.inl h)))
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact Or.inl (key d q hq (Or.inr (Or.inr ⟨e, e.2.1, e.2.2, he⟩)))
    · exact Or.inr (key _ q hq (Or.inr (Or.inl (by rwa [hα]))))
    · exact Or.inr (key _ q hq (Or.inl h))
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact Or.inr (key _ q hq (Or.inr (Or.inr ⟨e, e.2.2, by rw [hα]; exact e.2.1, he⟩)))
  have hgraph : A.graph ⊆ J ∪ T := by
    intro q hq
    obtain ⟨e, he⟩ := mem_iUnion.1 hq
    have h1 : q ∈ A.ray e '' Icc 0 (1 / 4) ∨ q ∈ A.tail e := by
      rcases he with h | h
      · obtain ⟨t, ht, rfl⟩ := mem_segment_iff.1 h
        rcases le_total t (1 / 4) with h2 | h2
        · exact Or.inl ⟨t, ⟨ht.1, h2⟩, rfl⟩
        · exact Or.inr (Or.inl ⟨t, ⟨h2, ht.2⟩, rfl⟩)
      · exact Or.inr (Or.inr h)
    by_cases hd : e = d
    · subst hd
      exact h1.elim (fun h => Or.inr (Or.inl (Or.inl h))) fun h => Or.inl (Or.inl h)
    by_cases hd' : e = α d
    · subst hd'
      exact h1.elim (fun h => Or.inr (Or.inl (Or.inr h))) fun h => Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨e, hd, hd'⟩, he⟩))
  have hJ' : J ⊆ A.graph := by
    rintro q (h | h)
    · exact mem_iUnion.2 ⟨d, A.tail_subset d h⟩
    · exact mem_iUnion.2 ⟨α d, A.tail_subset _ h⟩
  obtain ⟨w₁, w₂, hw⟩ := exists_arc_sides hJarc hT hJT (f := A.winding z)
    fun S hS hd x hx y hy =>
      winding_eq_of_isPreconnected hz hc hS (hd.mono_right hgraph) hx hy
  have hspot : ∀ e, A.spot e ∈ A.tail e := fun e => Or.inl ⟨1 / 2, by norm_num, rfl⟩
  have hne : ∀ e e', A.spot e ≠ A.ray e' (1 / 4) := by
    intro e e' h
    have h1 := (A.eq_of_ray_eq_ray (s := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) h).2
    norm_num at h1
  have hpair : ∀ e, A.tail e ⊆ J → ({w₁, w₂} : Set ℂ) = {A.side z 1 e, A.side z (-1) e} := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hw _ (he (hspot e)) (hne _ _) (hne _ _)
    obtain ⟨h4, h5, h6⟩ := sides_of_subset hz hc he hJ'
    exact pair_eq_of_frequently h1 h2 h3 h4 h5 h6
  have h1 := (hpair d subset_union_left).symm.trans (hpair (α d) subset_union_right)
  have h2 : A.side z 1 d - A.side z (-1) d = z d * (2 * Real.pi * Complex.I) := by
    simp only [side]
    push_cast
    ring
  have h3 : A.side z 1 (α d) - A.side z (-1) (α d) = -(z d * (2 * Real.pi * Complex.I)) := by
    simp only [side, hz]
    push_cast
    ring
  rcases Set.pair_eq_pair_iff.1 h1 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [← h4, ← h5, h2] at h3
    have h6 := self_eq_neg.1 h3
    rw [← h4]
    exact sub_eq_zero.1 (h2.trans h6)
  · exact h5.symm

end StraightStarts

end Checks.PlaneGraph

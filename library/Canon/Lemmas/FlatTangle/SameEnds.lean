/-
Flat tangles that join the same ends.
-/
import Canon.Lemmas.FlatTangle.PlanePicture

/-!
# Flat tangles that join the same ends

Two flat tangles without circles that join the same marked points are carried onto each other by a
diffeomorphism of the plane that moves only points inside the strip.  Such a diffeomorphism is
shrunk to the identity, so the two flat tangles lie in one connected component of the space of flat
tangles.

## Main results

* `FlatTangleEmbedding.exists_diffeo`: the diffeomorphism.
-/

open Set Filter Topology ShadedPlanar FurtherNotions.PlanarIsotopy
open scoped ContDiff

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p q : FlatTangleEmbedding m n)

/-- The arcs of a flat tangle are strings with ends. -/
theorem hasStrings {δ : ℝ} (hδ : 0 ≤ δ) :
    HasStrings δ (1 - δ) (thread p.arcs) fun i => thread (p.arc i '' Icc 0 1) where
  isClosed i := isClosed_thread (isCompact_Icc.image (p.smooth_arc i).continuous).isClosed
  isPreconnected i := isPreconnected_thread
    (isPreconnected_Icc.image _ (p.smooth_arc i).continuous.continuousOn) (by
      rintro _ ⟨s, hs, rfl⟩
      exact p.arc_snd_mem_Icc i hs)
  eq_of_mem := by
    rintro i j z ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    exact (p.arc_inj i j s hs s' hs' (h.trans h'.symm)).1
  eq_iUnion := preimage_iUnion
  exists_end i := by
    have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h := p.arc_snd_mem_Icc i h₀
    refine ⟨⟨(p.arc i 0).1, (p.arc i 0).2⟩, (mem_thread h.1 h.2).2 ⟨0, h₀, rfl⟩, ?_⟩
    rcases snd_eq_of_mem_markedPoints (p.arc_zero_mem i) with h₁ | h₁
    · exact Or.inl (h₁.trans_le hδ)
    · exact Or.inr ((sub_le_self 1 hδ).trans_eq h₁.symm)

/-- The points of the arcs on the boundary lines are the marked points. -/
theorem mem_arcs_iff {x : ℝ × ℝ} (h : x.2 = 0 ∨ x.2 = 1) : x ∈ p.arcs ↔ x ∈ markedPoints m n := by
  refine ⟨fun hx => p.mem_markedPoints_of_mem_arcs hx h, fun hx => ?_⟩
  obtain ⟨i, h₁ | h₁⟩ := (p.ends x).1 hx
  · exact mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, h₁⟩
  · exact mem_iUnion.2 ⟨i, 1, right_mem_Icc.2 zero_le_one, h₁⟩

/-- The arcs of a flat tangle lie over a bounded interval. -/
theorem exists_abs_re_lt : ∃ r, ∀ z ∈ thread p.arcs, |z.re| < r := by
  have h : IsCompact p.arcs :=
    isCompact_iUnion fun i => isCompact_Icc.image (p.smooth_arc i).continuous
  obtain ⟨r, hr⟩ := h.exists_bound_of_continuousOn continuous_fst.continuousOn
  exact ⟨r + 1, fun z hz => (hr _ hz).trans_lt (lt_add_one r)⟩

/-- **Flat tangles that join the same marked points are carried onto each other** by a
diffeomorphism of the plane that moves only points inside the strip. -/
theorem exists_diffeo (h : ∀ P ∈ markedPoints m n, ∀ Q ∈ markedPoints m n,
      ((∃ i, P ∈ p.arc i '' Icc 0 1 ∧ Q ∈ p.arc i '' Icc 0 1) ↔
        ∃ i, P ∈ q.arc i '' Icc 0 1 ∧ Q ∈ q.arc i '' Icc 0 1)) :
    ∃ φ : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo φ ∧ φ '' thread p.arcs = thread q.arcs ∧
      ∃ r s t : ℝ, 0 < s ∧ t < 1 ∧ ∀ z, φ z ≠ z → |z.re| < r ∧ s < z.im ∧ z.im < t := by
  obtain ⟨δ, ⟨hp, hq⟩, hδ₀, hδ₁⟩ := ((p.eventually_vertical.and q.eventually_vertical).and
    (Ioo_mem_nhdsGT (one_half_pos (α := ℝ)))).exists
  obtain ⟨r₁, hr₁⟩ := p.exists_abs_re_lt
  obtain ⟨r₂, hr₂⟩ := q.exists_abs_re_lt
  obtain ⟨r, hr, h₁, h₂⟩ : ∃ r, 0 < r ∧ r₁ ≤ r ∧ r₂ ≤ r :=
    ⟨max 1 (max r₁ r₂), by simp, by simp, by simp⟩
  have hbelow (p : FlatTangleEmbedding m n) (hp : ∀ (i : Fin p.nA) (z : ℂ), z.im ≤ δ →
      (z ∈ thread (p.arc i '' Icc 0 1) ↔ (z.re, (0 : ℝ)) ∈ p.arc i '' Icc 0 1)) (z : ℂ)
      (hz : z.im ≤ δ) : z ∈ thread p.arcs ↔ z.re ∈ {x : ℝ | (x, (0 : ℝ)) ∈ markedPoints m n} :=
    mem_iUnion.trans ((exists_congr fun i => hp i z hz).trans
      (mem_iUnion.symm.trans (p.mem_arcs_iff (Or.inl rfl))))
  have habove (p : FlatTangleEmbedding m n) (hp : ∀ (i : Fin p.nA) (z : ℂ), 1 - δ ≤ z.im →
      (z ∈ thread (p.arc i '' Icc 0 1) ↔ (z.re, (1 : ℝ)) ∈ p.arc i '' Icc 0 1)) (z : ℂ)
      (hz : 1 - δ ≤ z.im) : z ∈ thread p.arcs ↔ z.re ∈ {x : ℝ | (x, (1 : ℝ)) ∈ markedPoints m n} :=
    mem_iUnion.trans ((exists_congr fun i => hp i z hz).trans
      (mem_iUnion.symm.trans (p.mem_arcs_iff (Or.inr rfl))))
  have hdraw (p : FlatTangleEmbedding m n) (hr : ∀ z ∈ thread p.arcs, |z.re| < r)
      (hb : ∀ z : ℂ, z.im ≤ δ →
        (z ∈ thread p.arcs ↔ z.re ∈ {x : ℝ | (x, (0 : ℝ)) ∈ markedPoints m n}))
      (ha : ∀ z : ℂ, 1 - δ ≤ z.im →
        (z ∈ thread p.arcs ↔ z.re ∈ {x : ℝ | (x, (1 : ℝ)) ∈ markedPoints m n})) :=
    exists_isDrawing_image (ι := Empty) (X := Empty.elim) (v := Empty.elim)
      ((p.hasStrings hδ₀.le).eq_iUnion ▸ isClosed_iUnion_of_finite
        (p.hasStrings hδ₀.le).isClosed) hr hb ha (fun i => i.elim) (fun i => i.elim)
      fun z hz => Or.inr (p.isCurveAt_thread hz)
  obtain ⟨w, φ, hφ, -, hS, -⟩ := hdraw p (fun z hz => (hr₁ z hz).trans_le h₁)
    (hbelow p fun i z => (hp i z).1) (habove p fun i z => (hp i z).2)
  obtain ⟨w', ψ, hψ, -, hS', -⟩ := hdraw q (fun z hz => (hr₂ z hz).trans_le h₂)
    (hbelow q fun i z => (hq i z).1) (habove q fun i z => (hq i z).2)
  have hfix {φ : ℂ ≃ₜ ℂ} (hφ : IsVerticalMotion δ (1 - δ) r φ) (z : ℂ)
      (hz : z.im ≤ δ ∨ 1 - δ ≤ z.im) : φ z = z := by
    by_contra h₃
    obtain ⟨-, h₄, h₅⟩ := hφ.mem_of_ne h₃
    exact hz.elim h₄.not_ge h₅.not_ge
  -- the marked point of an end
  have hfoot (a : ℂ) (ha : a.im ≤ δ ∨ 1 - δ ≤ a.im) : ∃ P : ℝ × ℝ, (P.2 = 0 ∨ P.2 = 1) ∧
      (∀ i, a ∈ φ '' thread (p.arc i '' Icc 0 1) ↔ P ∈ p.arc i '' Icc 0 1) ∧
        ∀ i, a ∈ ψ '' thread (q.arc i '' Icc 0 1) ↔ P ∈ q.arc i '' Icc 0 1 := by
    have h₃ {φ : ℂ ≃ₜ ℂ} (hφ : IsVerticalMotion δ (1 - δ) r φ) (K : Set ℂ) :
        a ∈ φ '' K ↔ a ∈ K := by
      rw [← φ.injective.mem_set_image (s := K), hfix hφ a ha]
    rcases ha with ha | ha
    · exact ⟨(a.re, 0), Or.inl rfl, fun i => (h₃ hφ _).trans ((hp i a).1 ha),
        fun i => (h₃ hψ _).trans ((hq i a).1 ha)⟩
    · exact ⟨(a.re, 1), Or.inr rfl, fun i => (h₃ hφ _).trans ((hp i a).2 ha),
        fun i => (h₃ hψ _).trans ((hq i a).2 ha)⟩
  have hcar : IsCarried (δ / 2) (1 - δ / 2) r univ (fun i : Empty => φ i.elim) (φ '' thread p.arcs)
      (fun i => ψ i.elim) (ψ '' thread q.arcs) := by
    refine isCarried_of_hasStrings (by linarith) hr hS hS' ((p.hasStrings hδ₀.le).image (hfix hφ))
      ((q.hasStrings hδ₀.le).image (hfix hψ)) (fun a b ha hb => ?_) (by linarith) (by linarith)
    obtain ⟨P, hP, hPp, hPq⟩ := hfoot a ha
    obtain ⟨Q, hQ, hQp, hQq⟩ := hfoot b hb
    simp only [hPp, hPq, hQp, hQq]
    by_cases hPQ : P ∈ markedPoints m n ∧ Q ∈ markedPoints m n
    · exact h P hPQ.1 Q hPQ.2
    · refine iff_of_false ?_ ?_
      · rintro ⟨i, h₃, h₄⟩
        exact hPQ ⟨(p.mem_arcs_iff hP).1 (mem_iUnion_of_mem i h₃),
          (p.mem_arcs_iff hQ).1 (mem_iUnion_of_mem i h₄)⟩
      · rintro ⟨i, h₃, h₄⟩
        exact hPQ ⟨(q.mem_arcs_iff hP).1 (mem_iUnion_of_mem i h₃),
          (q.mem_arcs_iff hQ).1 (mem_iUnion_of_mem i h₄)⟩
  have hmove {φ : ℂ ≃ₜ ℂ} (hφ : IsVerticalMotion δ (1 - δ) r φ) (S : Set ℂ) (v v' : Empty → ℂ) :
      IsCarried (δ / 2) (1 - δ / 2) r univ v S v' (φ '' S) :=
    IsCarried.mono ⟨φ, hφ.isOrientedDiffeo, fun z => hφ.mem_of_ne, rfl, fun i => i.elim⟩
      (by linarith) (by linarith) le_rfl subset_rfl
  obtain ⟨θ, hθ, hbox, hθS, -⟩ := ((hmove hφ _ Empty.elim _).trans hcar).trans
    (hmove hψ _ Empty.elim _).symm
  exact ⟨θ, hθ, hθS, r, δ / 2, 1 - δ / 2, by linarith, by linarith, hbox⟩

end FlatTangleEmbedding

/-
Tangles that realize a word are curves that are read as this word.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Parabola
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Plotted
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Submersive
import Canon.FurtherNotions.AnnularIsotopy.Realization

/-!
# Tangles that realize a word

The curve of an annular Temperley–Lieb tangle that realizes a word is read as this word from top to
bottom, in the sense of `ComparisonTheorems.AnnularIsotopy.IsPlotted`.
-/

open Set Filter AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The number of points on the left of a point, counted in the plane. -/
theorem rank_eq_of_encard {T : Set ℂ} {q : ℂ} {n : ℕ}
    (h : {z ∈ T | z.im = q.im ∧ z.re < q.re}.encard = n) : rank T q = n := by
  have h1 : row T q.im ∩ Iio q.re = Complex.re '' {z ∈ T | z.im = q.im ∧ z.re < q.re} := by
    ext x
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨⟨x, q.im⟩, ⟨hx, rfl, hlt⟩, rfl⟩
    · rintro ⟨z, ⟨hz, him, hlt⟩, rfl⟩
      exact ⟨by rw [mem_row, ← him]; exact hz, hlt⟩
  have h2 : InjOn Complex.re {z ∈ T | z.im = q.im ∧ z.re < q.re} := fun z hz z' hz' he =>
    Complex.ext he (hz.2.1.trans hz'.2.1.symm)
  rw [rank, h1, h2.ncard_image, ncard, h, ENat.toNat_natCast]

variable {a b : ShadedObj} (T : GeometricTangle a b)

/-- Near a marked point the tangle is the graph of a smooth function over the vertical axis. -/
theorem GeometricTangle.exists_graph {p : ℂ} (hp : p ∈ annulusMarks a.weight b.weight) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g p.im = p.re ∧
      ∀ᶠ z in 𝓝 p, z ∈ T.curve ↔ z ∈ annulus a.weight b.weight ∧ z.re = g z.im := by
  obtain ⟨M, -, hM, -, hsub⟩ := T.smooth
  obtain ⟨g, hg, hgp, h⟩ := exists_contDiff_graph (hsub p hp)
  refine ⟨g, hg, hgp, ?_⟩
  filter_upwards [h] with z hz
  rw [← hM, mem_inter_iff, hz, and_comm]

/-- A turning point is not marked. -/
theorem TurnsAs.notMem_annulusMarks {q : ℂ} {g : ℕ × Bool} (h : TurnsAs T.curve q g) :
    q ∉ annulusMarks a.weight b.weight := by
  intro hq
  obtain ⟨hqT, -, f, hf, hfT, hf0, -⟩ := h
  obtain ⟨g, hg, hgp, hgT⟩ := T.exists_graph hq
  have hqf : f q.re = q.im := (hfT.self_of_nhds.1 hqT).symm
  have h1 : Tendsto (fun x => (⟨x, f x⟩ : ℂ)) (𝓝 q.re) (𝓝 q) := by
    have h2 : Continuous fun x => (⟨x, f x⟩ : ℂ) :=
      continuous_mk_swap.comp (hf.continuous.prodMk continuous_id)
    have h3 := h2.tendsto q.re
    rwa [hqf] at h3
  have h2 : (fun x => g (f x)) =ᶠ[𝓝 q.re] fun x => x := by
    filter_upwards [h1.eventually hfT, h1.eventually hgT] with x h3 h4
    exact ((h4.1 (h3.2 rfl)).2).symm
  have h3 : deriv (fun x => g (f x)) q.re = 0 := by
    have h4 : HasDerivAt f 0 q.re := hf0 ▸ ((hf.differentiable (by simp)) q.re).hasDerivAt
    have h5 := ((hg.differentiable (by simp)) (f q.re)).hasDerivAt.comp q.re h4
    rw [mul_zero] at h5
    exact h5.deriv
  rw [h2.deriv_eq] at h3
  simp at h3

/-- The curve of a tangle meets the boundary of the annulus in the marked points. -/
theorem GeometricTangle.inter_frontier :
    T.curve ∩ frontier (annulus a.weight b.weight) = annulusMarks a.weight b.weight := by
  obtain ⟨M, -, hM, hf, -⟩ := T.smooth
  rw [← hM, ← hf, inter_assoc,
    inter_eq_right.2 (isClosed_annulus a.weight b.weight).frontier_subset]

/-- The curve of a tangle lies in the annulus. -/
theorem GeometricTangle.subset_annulus : T.curve ⊆ annulus a.weight b.weight := by
  obtain ⟨M, -, hM, -, -⟩ := T.smooth
  exact hM ▸ inter_subset_right

/-- The tangle shows a cup or cap of the word at the corresponding turning point. -/
theorem TurnsAs.showsAt {q : ℂ} {g : ℕ × Bool} (h : TurnsAs T.curve q g)
    (hq : q.im ∉ Icc (0 : ℝ) 1) : ShowsAt a.weight b.weight T.curve q (plainSlice g) := by
  refine ⟨rank_eq_of_encard h.2.1, Or.inl ?_⟩
  obtain ⟨f, hf, hfT, hf0, hf2⟩ := h.2.2
  obtain ⟨c, hc⟩ := exists_isParabolaAt h.1 hf hfT hf0 hf2
  exact ⟨g.2, c, rfl, fun hfr => h.notMem_annulusMarks T (T.inter_frontier ▸ ⟨h.1, hfr⟩), hq, hc⟩

variable {T}

/-- The curve of a tangle that realizes a word is read as this word from top to bottom. -/
theorem GeometricTangle.Realizes.exists_isPlotted {w : AnnularTLTangle a b} (h : T.Realizes w) :
    ∃ P, IsPlotted a.weight b.weight T.curve P w.word := by
  obtain ⟨u, v, huv, hu, hua, hv, hvb, hsub, hlr⟩ := h
  obtain ⟨h1, h2, -⟩ := List.pairwise_append.1 huv
  refine ⟨u ++ ⟨0, 1 / 2⟩ :: v, T.isCompact, T.subset_annulus, T.inter_frontier, ?_, ?_,
    fun p hp hpP => ?_⟩
  · refine List.pairwise_append.2 ⟨h1, List.pairwise_cons.2 ⟨fun q hq => ?_, h2⟩,
      fun q hq q' hq' => ?_⟩
    · exact (hv q hq).trans (by norm_num)
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · exact lt_trans (by norm_num) (hu q hq)
      · linarith [hu q hq, hv q' hq']
  · refine List.rel_append (R := ShowsAt a.weight b.weight T.curve) ?_ (List.Forall₂.cons ?_ ?_)
    · refine List.forall₂_map_right_iff.2 (((List.forall₂_and_left _ _).2 ⟨hu, hua⟩).imp ?_)
      exact fun q g hq => hq.2.showsAt T fun him => absurd him.2 (not_le.2 hq.1)
    · refine ⟨rank_eq_of_encard (hlr (1 / 2) (by norm_num)).1, Or.inr ⟨⟨none, rfl⟩, rfl⟩⟩
    · refine List.forall₂_map_right_iff.2 (((List.forall₂_and_left _ _).2 ⟨hv, hvb⟩).imp ?_)
      exact fun q g hq => hq.2.showsAt T fun him => absurd him.1 (not_le.2 hq.1)
  · by_cases hpm : p ∈ annulusMarks a.weight b.weight
    · exact T.exists_graph hpm
    · obtain ⟨g, hg, hgp, hgT⟩ := exists_contDiff_graph (hsub p ⟨hp, hpm⟩ fun hmem => hpP (by
        rcases List.mem_append.1 hmem with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      refine ⟨g, hg, hgp, ?_⟩
      have hpi : annulus a.weight b.weight ∈ 𝓝 p := by
        rw [← mem_interior_iff_mem_nhds]
        by_contra hcon
        exact hpm (T.inter_frontier ▸ ⟨hp, subset_closure (T.subset_annulus hp), hcon⟩)
      filter_upwards [hgT, hpi] with z hz hzA
      exact hz.trans ⟨fun h => ⟨hzA, h⟩, And.right⟩

end ComparisonTheorems.AnnularIsotopy

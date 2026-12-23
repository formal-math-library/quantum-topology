/-
Maps of a simplex that keep its faces.
-/
import Canon.Lemmas.Brouwer.Convex
import Canon.Lemmas.Triangulation.Realization

/-!
# Maps of a simplex that keep its faces

## Main results

* `AbstractSimplicialComplex.surjOn_closedFace`: a continuous map of a simplex that maps every face
  to itself is surjective.
-/

open Set

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- **A map that keeps the faces is onto.** A continuous map of a closed simplex to itself that maps
every face to itself is surjective. -/
theorem surjOn_closedFace {s : Finset ι} {f : (ι → ℝ) → ι → ℝ} (hf : ContinuousOn f (closedFace s))
    (hm : MapsTo f (closedFace s) (closedFace s))
    (h0 : ∀ x ∈ closedFace s, ∀ v, x v = 0 → f x v = 0) :
    SurjOn f (closedFace s) (closedFace s) := by
  classical
  intro y hy
  let t : Finset ι := s.filter fun v => y v ≠ 0
  have hts : closedFace t ⊆ closedFace s := closedFace_mono (Finset.filter_subset _ _)
  have hyt : y ∈ closedFace t := ⟨hy.1, fun v hv => by
    by_contra h
    exact hv (Finset.mem_filter.2 ⟨mem_of_mem_closedFace_of_ne_zero hy h, h⟩)⟩
  have hyp {v : ι} (hv : v ∈ t) : 0 < y v :=
    (hy.1.1 v).lt_of_ne' (Finset.mem_filter.1 hv).2
  let d (x : ι → ℝ) (v : ι) : ℝ := max 0 (y v - f x v)
  have hd (x : ι → ℝ) (v : ι) : 0 ≤ d x v := le_max_left _ _
  have hS (x : ι → ℝ) : 0 ≤ ∑ v, d x v := Finset.sum_nonneg fun v _ => hd x v
  have hS' (x : ι → ℝ) : 0 < 1 + ∑ v, d x v := by linarith [hS x]
  have hf' : ContinuousOn f (closedFace t) := hf.mono hts
  have hdc (v : ι) : ContinuousOn (fun x => d x v) (closedFace t) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk
      (continuousOn_const.sub ((continuous_apply v).comp_continuousOn hf')))
  obtain ⟨x, hx, hfix⟩ := KashaevVolumeConjecture.exists_fixedPoint_of_convex (convex_closedFace t)
    (isCompact_closedFace t) ⟨y, hyt⟩ (F := fun x v => (x v + d x v) / (1 + ∑ w, d x w))
    (continuousOn_pi.2 fun v => ((continuous_apply v).continuousOn.add (hdc v)).div
      (continuousOn_const.add (continuousOn_finsetSum _ fun w _ => hdc w)) fun x _ => (hS' x).ne')
    fun x hx => ⟨⟨fun v => div_nonneg (add_nonneg (hx.1.1 v) (hd x v)) (hS' x).le, by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hx.1.2, div_self (hS' x).ne']⟩, fun v hv => by
        simp [d, hx.2 v hv, h0 x (hts hx) v (hx.2 v hv), hyt.2 v hv]⟩
  have hfix' (v : ι) : d x v = x v * ∑ w, d x w := by
    have h := (div_eq_iff (hS' x).ne').1 (congrFun hfix v)
    linarith
  have hle : ∀ v, y v ≤ f x v := by
    rcases (hS x).eq_or_lt' with h | h
    · intro v
      have h1 : y v - f x v ≤ d x v := le_max_right _ _
      have h2 : d x v = 0 := by rw [hfix' v, h, mul_zero]
      linarith
    · exfalso
      have h1 {v : ι} (hv : v ∈ t) : f x v < y v := by
        have h2 : 0 < x v := (hx.1.1 v).lt_of_ne' fun h3 => (hyp hv).ne' <| by
          have := hfix' v
          simpa [h3, d, h0 x (hts hx) v h3, (hyp hv).le] using this
        have h3 : 0 < max 0 (y v - f x v) := (mul_pos h2 h).trans_eq (hfix' v).symm
        linarith [(lt_max_iff.1 h3).resolve_left (lt_irrefl _)]
      have h2 : ∑ v, f x v < ∑ v, y v := by
        refine Finset.sum_lt_sum (fun v _ => ?_) ?_
        · by_cases hv : v ∈ t
          · exact (h1 hv).le
          · rw [h0 x (hts hx) v (hx.2 v hv)]
            exact hy.1.1 v
        · by_contra! h3
          have h4 : ∑ v, y v = 0 := Finset.sum_eq_zero fun v hv => by
            by_contra h5
            exact (h1 (Finset.mem_filter.2 ⟨mem_of_mem_closedFace_of_ne_zero hy h5, h5⟩)).not_ge
              (h3 v hv)
          exact one_ne_zero (hy.1.2.symm.trans h4)
      rw [(hm (hts hx)).1.2, hy.1.2] at h2
      exact lt_irrefl _ h2
  refine ⟨x, hts hx, (funext fun v => ?_ : y = f x).symm⟩
  exact (Finset.sum_eq_sum_iff_of_le fun v _ => hle v).1 (hy.1.2.trans (hm (hts hx)).1.2.symm) v
    (Finset.mem_univ v)

end AbstractSimplicialComplex

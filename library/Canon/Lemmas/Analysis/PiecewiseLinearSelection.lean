/-
Continuous selections of finitely many affine functions are piecewise linear.
-/
import Canon.Analysis.PiecewiseLinearInterval
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous selections of affine functions

A continuous function on `[a, b]` that at every point takes the value of one of finitely many
affine functions is piecewise linear: between two consecutive crossing points of the lines it
follows one of them, the interval being connected.

## Main results

* `mem_piecewiseLinearFunctions_of_selection`: the criterion.
-/

/-- A continuous function on a closed interval that takes everywhere the value of one of finitely
many affine functions is piecewise linear. -/
theorem mem_piecewiseLinearFunctions_of_selection {a b : ℝ} {f : Set.Icc a b → ℝ}
    (hf : Continuous f) (L : Finset (ℝ × ℝ))
    (h : ∀ t : Set.Icc a b, ∃ l ∈ L, f t = l.1 * t + l.2) :
    f ∈ piecewiseLinearFunctions a b := by
  classical
  refine ⟨hf, ((L ×ˢ L).filter fun p => p.1.1 ≠ p.2.1).image
    (fun p => (p.2.2 - p.1.2) / (p.1.1 - p.2.1)), fun u v huv => ?_⟩
  by_cases hne : ∃ t₀ : Set.Icc a b, (t₀ : ℝ) ∈ Set.Ioo u v
  swap
  · exact ⟨0, 0, fun t ht => absurd ⟨t, ht⟩ hne⟩
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨l, hl, hlt₀⟩ := h t₀
  refine ⟨l.1, l.2, fun t ht => ?_⟩
  set s : Set (Set.Icc a b) := {x | (x : ℝ) ∈ Set.Ioo u v}
  have hs : IsPreconnected s := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have : (Subtype.val '' s : Set ℝ) = Set.Icc a b ∩ Set.Ioo u v := by
      ext x; simp [s]; tauto
    rw [this]
    exact (Set.ordConnected_Icc.inter Set.ordConnected_Ioo).isPreconnected
  set T : Set (Set.Icc a b) := {x | f x = l.1 * x + l.2}
  set T' : Set (Set.Icc a b) := ⋃ l' ∈ L.erase l, {x | f x = l'.1 * x + l'.2}
  have hT : IsClosed T :=
    isClosed_eq hf ((continuous_const.mul continuous_subtype_val).add continuous_const)
  have hT' : IsClosed T' := isClosed_biUnion_finset fun l' _ =>
    isClosed_eq hf ((continuous_const.mul continuous_subtype_val).add continuous_const)
  by_contra hft
  have hcover : s ⊆ T ∪ T' := fun x _ => by
    obtain ⟨l', hl', hx⟩ := h x
    by_cases hll : l' = l
    · exact Or.inl (show f x = _ by rw [hx, hll])
    · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.2 ⟨hll, hl'⟩) hx)
  obtain ⟨x, hxs, hxT, hxT'⟩ := isPreconnected_closed_iff.1 hs T T' hT hT' hcover
    ⟨t₀, ht₀, hlt₀⟩ ⟨t, ht, ((hcover ht).resolve_left hft)⟩
  simp only [T', Set.mem_iUnion, exists_prop, Finset.mem_erase] at hxT'
  obtain ⟨l', ⟨hll, hl'⟩, hx'⟩ := hxT'
  have e : l.1 * (x : ℝ) + l.2 = l'.1 * x + l'.2 := hxT.symm.trans hx'
  by_cases hm : l.1 = l'.1
  · exact hll (Prod.ext hm.symm (by rw [hm] at e; linarith))
  · refine Set.disjoint_left.1 huv hxs (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(l, l'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hl, hl'⟩, hm⟩, ?_⟩))
    field_simp [sub_ne_zero.2 hm]
    linarith

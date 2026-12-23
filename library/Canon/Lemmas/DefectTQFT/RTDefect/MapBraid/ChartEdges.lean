/-
The edges of the equator of a decorated sphere in charts.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallArc
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Chart
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.LocalChart

/-!
# The edges of the equator in charts

In a chart of a decorated sphere the equator is the real line, in its direction.

## Main results

* `DefectTQFT.RTDefect.IsEquatorChart.exists_apply_eq_ofReal`: the edges lie on the real line.
* `DefectTQFT.RTDefect.IsEquatorChart.exists_apply_edgePoint`: the edges at the punctures.
-/

open CategoryTheory Set
open ComplementaryLemmas.RTDefect
open DefectTQFT.StratifiedComplex hiding edgePoint
open scoped Topology OnePoint

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- The inner points of an edge of the equator lie on the real line. -/
theorem IsEquatorChart.exists_apply_eq_ofReal {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c) {u w : ℕ}
    (huw : IsEquatorEdge left right d u w) {x : d.sphere.Space}
    (hx : d.sphere.support x.1 = {u, w}) : ∃ r : ℝ, c x = ((r : ℂ) : OnePoint ℂ) := by
  have hr : {right} ∈ d.sphere.faces := by
    obtain ⟨_, hr⟩ := h.2.1 right (by simp)
    exact mem_faces.2 (by simp [hr])
  obtain ⟨p, hp⟩ := exists_support_eq hr
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun e : c x = ∞ => by
    obtain rfl := c.injective (e.trans (hc.2.1 p hp).symm)
    obtain ⟨i, rfl, rfl⟩ := isEquatorEdge_iff_exists.1 huw
    have := congrArg Finset.card (hx.symm.trans hp)
    rw [Finset.card_pair (h.equatorAt_ne i), Finset.card_singleton] at this
    omega
  refine ⟨z.re, hz.symm.trans (congrArg _ (Complex.ext rfl ?_))⟩
  by_contra h0
  exact (hc.1 x).1 ⟨z, hz.symm, h0⟩ u w huw hx.subset

/-- In a chart in which the equator is the real line, in its direction, the edge from a puncture to
the next vertex goes to the right at the upper punctures and to the left at the lower ones. -/
theorem IsEquatorChart.exists_apply_edgePoint {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    (hmono : ∀ u w x y (a b : ℂ), IsEquatorEdge left right d u w → d.sphere.support x.1 ⊆ {u, w} →
      d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w → c x = a → c y = b → a.re < b.re)
    (q : Puncture d.marks) (hne : (d.marks q.1)[q.2] ≠ d.tangent q.1 q.2)
    (hf : {(d.marks q.1)[q.2], d.tangent q.1 q.2} ∈ d.sphere.faces) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ ρ : ℝ, 0 ≤ ρ ∧ c (edgePoint hf t) =
      ((place q + ρ * Complex.exp ((if q.1 then 0 else Real.pi : ℝ) * Complex.I) : ℂ) :
        OnePoint ℂ) := by
  obtain ⟨-, e, -, -, he⟩ := exists_isLocalChart h q
  have he' : [(d.marks q.1)[q.2], d.tangent q.1 q.2] <:+: left :: d.marks q.1 ++ [right] :=
    (List.IsSuffix.isInfix ⟨[e], rfl⟩).trans he
  have hx := support_edgePoint hf hne ht
  have hx₀ := support_edgePoint_zero hf
  have hp : c (edgePoint hf 0) = ((place q : ℂ) : OnePoint ℂ) := hc.2.2.1 _ q hx₀
  have h0 : (edgePoint hf 0).1 (d.tangent q.1 q.2) = 0 :=
    edgePoint_right (h := hf) hne (left_mem_Icc.2 zero_le_one)
  have h1 : (edgePoint hf t).1 (d.tangent q.1 q.2) = t :=
    edgePoint_right (h := hf) hne (Ioo_subset_Icc_self ht)
  have h2 : (edgePoint hf t).1 (d.marks q.1)[q.2] < (edgePoint hf 0).1 (d.marks q.1)[q.2] := by
    rw [edgePoint_apply hf (Ioo_subset_Icc_self ht),
      edgePoint_apply hf (left_mem_Icc.2 zero_le_one), if_pos rfl, if_neg hne, if_pos rfl,
      if_neg hne]
    linarith [ht.1]
  obtain ⟨_ | _, i⟩ := q
  · have hedge := isEquatorEdge_iff.2 (.inr he')
    obtain ⟨r, hr⟩ := hc.exists_apply_eq_ofReal hedge (hx.trans (Finset.pair_comm _ _))
    have h3 := hmono _ _ _ _ _ _ hedge (hx.trans (Finset.pair_comm _ _)).subset
      (hx₀.subset.trans (by simp)) h2 hr hp
    refine ⟨place _ - r, (sub_pos.2 (by simpa using h3)).le, hr.trans ?_⟩
    simp
  · have hedge := isEquatorEdge_iff.2 (.inl he')
    obtain ⟨r, hr⟩ := hc.exists_apply_eq_ofReal hedge hx
    have h3 := hmono _ _ _ _ _ _ hedge (hx₀.subset.trans (by simp)) hx.subset
      (h0.trans_lt (ht.1.trans_eq h1.symm)) hp hr
    refine ⟨r - place _, (sub_pos.2 (by simpa using h3)).le, hr.trans ?_⟩
    simp

end DefectTQFT.RTDefect

end

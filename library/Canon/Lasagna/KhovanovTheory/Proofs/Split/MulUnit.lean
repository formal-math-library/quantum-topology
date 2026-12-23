/-
The empty link is a unit of the product.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.SplitMul
import Canon.Lasagna.KhovanovTheory.Proofs.Split.UnitBeside

/-!
# The empty link is a unit

In charts on the two sides of a plane the product with the class of the empty link is the value
of the cobordism in which nothing moves, and that is the product over the other link read in
these charts.

## Main results

* `Lasagna.GlTwo.SidePair.carried_toHom_of_isProductOver`: a product over the second link, read in
  a pair of charts.
* `Lasagna.GlTwo.SidePair.mul_emptyClass`, `Lasagna.GlTwo.splitMul_emptyClass`: an empty first
  factor is a unit.
-/

noncomputable section

open BarNatan CategoryTheory
open scoped ContDiff TensorProduct

namespace Lasagna.GlTwo

variable {L K : SpaceLink} {h : IsSeparated L K} {c : ℝ}

/-- **A product over the second link, read in a pair of charts**: beside an empty link it is the
cobordism in which nothing moves. -/
theorem SidePair.carried_toHom_of_isProductOver (P : SidePair L K h c) (hL : L.1 = 0)
    {C : Knot.LinkCobordism K.2 (L.join K h).2} (hC : IsProductOver C)
    {E : Knot.LinkCobordism P.right.record.link P.chart.record.link}
    (hE : ∀ x t, (x, t) ∈ E.carrier ↔ x ∈ P.right.record.link.carrier) :
    (P.right.carried P.chart C).toCollared.toHom = E.toCollared.toHom := by
  have hj : P.joined.carrier = P.right.track.carrier := by
    rw [P.isUnion.1, P.left.carrier_track_eq_empty hL, Set.empty_union]
  obtain ⟨A, f, e, hf⟩ := P.right.isTrack'
  obtain ⟨ε, hε, hs⟩ := f.start'
  obtain ⟨ε', hε', hff⟩ := f.finish'
  obtain ⟨ε'', hε'', htop⟩ := P.right.track.top'
  have hiso : (C.stack P.joined).IsotopicB (P.right.track.stack E) := by
    refine Knot.LinkCobordism.isotopicB_of_homotopic_levels (C.stack P.joined)
      (P.right.track.stack E)
      (H := fun r t => f.toFun (2 * t - 1 + Real.smoothTransition r)) (fun i => ?_)
      (ε := min ε ε' / 2) (by positivity) (fun r r' t ht => ?_) 0 1 (fun t x => ?_) (fun t x => ?_)
      fun t ht i => ⟨i, fun s => by
        rw [hs _ (by linarith [Real.smoothTransition.le_one (0 : ℝ), hε])]⟩
    · exact (Knot.Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i)).comp
        ((((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).sub contDiff_const).add
          (Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst))).prodMk
            contDiff_snd)
    · have := Real.smoothTransition.nonneg r
      have := Real.smoothTransition.le_one r
      have := Real.smoothTransition.nonneg r'
      have := Real.smoothTransition.le_one r'
      have := min_le_left ε ε'
      have := min_le_right ε ε'
      rcases ht with ht | ht
      · exact (hs _ (by linarith)).trans (hs _ (by linarith)).symm
      · exact (hff _ (by linarith)).trans (hff _ (by linarith)).symm
    · show t ≤ 1 / 2 ∧ (x, 2 * t) ∈ C.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ P.joined.carrier ↔ _
      rw [hC, hj, Real.smoothTransition.zero, add_zero, hf]
      rcases le_or_gt t (1 / 2) with ht | ht
      · rw [hs (2 * t - 1) (by linarith)]
        simp only [ht, true_and]
        exact or_iff_left_of_imp fun hx => hx.2
      · simp only [not_le.2 ht, ht.le, true_and, false_and, false_or]
    · show t ≤ 1 / 2 ∧ (x, 2 * t) ∈ P.right.track.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ E.carrier ↔
        _
      rw [hE, Real.smoothTransition.one, sub_add_cancel, ← hf]
      rcases lt_or_ge t (1 / 2) with ht | ht
      · simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
      · rw [(htop _ (by linarith : 2 * t > 1 - ε'')).1 x]
        simp only [ht, true_and]
        exact or_iff_right_of_imp fun hx => hx.2
  have hhom := ((Knot.LinkCobordism.toHom_toCollared_stack C P.joined).symm.trans
    (Knot.LinkCobordism.toHom_toCollared_eq hiso)).trans
      (Knot.LinkCobordism.toHom_toCollared_stack P.right.track E)
  rw [Chart.toHom_carried]
  refine (congrArg (P.right.track.reverse.toCollared.toHom ≫ ·) hhom).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    P.right.isTrack'.toHom_reverse_comp)).trans (Category.id_comp _)

variable (so : StateOrders) (k : Type) [Field k] [Module.Flat ℤ k]

/-- **An empty first factor is a unit**, in any pair of charts. -/
theorem SidePair.mul_emptyClass (P : SidePair L K h c) (hL : L.1 = 0) {n : ℤ} (hn : 0 + n = n)
    {C : Knot.LinkCobordism K.2 (L.join K h).2} (hC : IsProductOver C)
    (y : (khovanovSpace so k).space K n) :
    P.mul so k hn (emptyClass so k L hL) y = (khovanovSpace so k).map C n y := by
  obtain ⟨I, hI, -⟩ := DrawnRecord.exists_value_unionEmpty_eq_id so (P.left.n_eq_zero hL) P.isLeftOf
  refine (chartEquiv so k P.chart n).injective ?_
  rw [P.chartEquiv_mul so k hn, chartEquiv_emptyClass so k P.left hL,
    chartEquiv_map so k P.right P.chart]
  refine (DrawnRecord.khProduct_khUnit so k (P.left.n_eq_zero hL) P.union P.isLeftOf
    (E := I) hI n hn _).trans ?_
  exact congrArg (fun g : khTotal so P.right.record.diagram n →ₗ[ℤ]
      khTotal so P.chart.record.diagram n => g.baseChange k _)
    (congrFun (DrawnRecord.value_eq_of_toHom so (Y := P.chart.record)
      (P.carried_toHom_of_isProductOver hL hC hI).symm) n)

/-- **An empty first factor is a unit of the product.** -/
theorem splitMul_emptyClass (hL : L.1 = 0) (h : IsSeparated L K) {n : ℤ} (hn : 0 + n = n)
    (C : Knot.LinkCobordism K.2 (L.join K h).2) (hC : IsProductOver C)
    (y : (khovanovSpace so k).space K n) :
    splitMul so k h hn (emptyClass so k L hL) y = (khovanovSpace so k).map C n y := by
  obtain ⟨P⟩ := SidePair.exists_of_lt (h := h) h.choose_spec.1 h.choose_spec.2
  rw [splitMul_eq so k P]
  exact P.mul_emptyClass so k hL hn hC y

end Lasagna.GlTwo

end

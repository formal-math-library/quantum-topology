/-
The Euler measure and the point measures with the two families exchanged.
-/
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum

/-!
# Exchanging the two families

A crossing chart turned by a quarter is one for the families in the other order, with the same
quarters numbered one on.  So the measures of a function on the regions are the same for both
orders.

## Main results

* `FloerAnalysis.Link.eulerMeasure_exchange`, `FloerAnalysis.Link.pointMeasureAt_exchange`.
-/

noncomputable section

namespace FloerAnalysis.Link

open Set Metric Manifold3 HeegaardFloer

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {p : S}

/-- A crossing chart turned by a quarter. -/
def turn (c : OpenPartialHomeomorph (univ : Set S) ℂ) : OpenPartialHomeomorph (univ : Set S) ℂ :=
  c.transHomeomorph (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero)

/-- The turned chart is a crossing chart for the exchanged sets. -/
theorem isCrossingChart_turn {A B : Set S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ A B p c) : IsCrossingChart univ B A p (turn c) := by
  set e : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · show e.symm ⁻¹' c.target = ball 0 1
    rw [hc.1]
    ext z
    simp [e]
  · show ((c.symm (e.symm 0) : (univ : Set S)) : S) = p
    rw [show e.symm 0 = 0 by simp [e]]
    exact hc.2.1
  · have hz' : e.symm z ∈ ball (0 : ℂ) 1 := by simpa [e] using hz
    obtain ⟨hA, hB⟩ := hc.2.2 (e.symm z) hz'
    exact ⟨hB.trans (by simp [e]), hA.trans (by simp [e])⟩

/-- The quarters of the turned chart are those of the chart, numbered one on. -/
theorem quadrantPoint_turn (c : OpenPartialHomeomorph (univ : Set S) ℂ) (j : ZMod 4) :
    quadrantPoint (turn c) (j + 1) = quadrantPoint c j := by
  show (c.symm ((Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).symm _) : S) = _
  unfold quadrantPoint
  congr 2
  have hj : ((j + 1 : ZMod 4).val = j.val + 1) ∨ (j.val = 3 ∧ (j + 1 : ZMod 4).val = 0) := by
    revert j; decide
  rw [Homeomorph.symm_apply_eq]
  show _ = _ * Complex.I
  rcases hj with h | ⟨h, h'⟩
  · rw [h, pow_succ, mul_assoc]
  · rw [h, h', mul_assoc, ← pow_succ, Complex.I_pow_four, pow_zero]

/-- The two families have the same crossings in both orders. -/
theorem isCrossing_exchange : IsCrossing b a p ↔ IsCrossing a b p :=
  ⟨fun ⟨_, hc⟩ => ⟨_, isCrossingChart_turn hc⟩, fun ⟨_, hc⟩ => ⟨_, isCrossingChart_turn hc⟩⟩

/-- The regions do not depend on the order of the families. -/
theorem regions_exchange : regions b a = regions a b := by
  simp [regions, offCurves, union_comm]

/-- The number of corners does not depend on the order of the families. -/
theorem cornerCount_exchange [ChartedSpace ℂ S] {R : Set S} (hR : R ∈ regions a b) :
    cornerCount b a R = cornerCount a b R := by
  let w : {p : S // IsCrossing b a p} → OpenPartialHomeomorph (univ : Set S) ℂ := fun p =>
    turn (crossingChart (isCrossing_exchange.1 p.2))
  have hw : ∀ p : {p : S // IsCrossing b a p},
      IsCrossingChart univ (curveUnion b) (curveUnion a) p.1 (w p) := fun p =>
    isCrossingChart_turn (Classical.choose_spec (isCrossing_exchange.1 p.2 : IsCrossing a b p.1))
  rw [IND.cornerCount_eq_ncard (show R ∈ regions b a by rwa [regions_exchange]) w hw,
    FurtherNotions.cornerCount_eq_ncard_crossings]
  let E : {p : S // IsCrossing a b p} × ZMod 4 ≃ {p : S // IsCrossing b a p} × ZMod 4 :=
    Equiv.prodCongr (Equiv.subtypeEquivRight fun _ => isCrossing_exchange.symm)
      (Equiv.addRight 1)
  rw [← ncard_image_of_injective _ E.injective, E.image_eq_preimage_symm]
  congr 1
  ext ⟨q, j⟩
  obtain ⟨j, rfl⟩ : ∃ i : ZMod 4, j = i + 1 := ⟨j - 1, by simp⟩
  simp only [mem_preimage, mem_ofPred_eq, w, quadrantPoint_turn]
  simp [E]

/-- **The Euler measure** does not depend on the order of the families. -/
theorem eulerMeasure_exchange [ChartedSpace ℂ S] (f : S → ℤ) :
    eulerMeasure b a f = eulerMeasure a b f := by
  rw [eulerMeasure, eulerMeasure, regions_exchange]
  exact finsum_mem_congr rfl fun R hR => by rw [cornerCount_exchange hR]

/-- **The point measure** of a function on the regions does not depend on the order of the
families. -/
theorem pointMeasureAt_exchange {f : S → ℤ}
    (hf : ∀ x ∉ curveUnion a ∪ curveUnion b,
      ∀ y ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ x, f y = f x) (p : S) :
    pointMeasureAt b a f p = pointMeasureAt a b f p := by
  by_cases h : IsCrossing a b p
  · obtain ⟨c, hc⟩ := h
    rw [BP.pointMeasureAt_eq_of_chart hf hc,
      BP.pointMeasureAt_eq_of_chart (a := b) (b := a) (by rwa [union_comm])
        (isCrossingChart_turn hc)]
    congr 1
    exact (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => by
      simp [quadrantPoint_turn]).symm
  · rw [pointMeasureAt, pointMeasureAt, dif_neg h, dif_neg (mt isCrossing_exchange.1 h)]

end FloerAnalysis.Link

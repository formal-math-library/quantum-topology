import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.ProductWalls

/-!
# Products of framed bordisms with smoothed fibres are bordisms of the shorter datum

## Main results

* `CobordismSingularities.StructuredSingularityDatum.isTuple_product`: a product of a framed
  bordism with smoothed fibres is a bordism with singularities of the shorter datum.
-/

open CategoryTheory Bundle HigherBord Function

namespace CobordismSingularities

namespace StructuredSingularityDatum

variable {n k l m : ℕ} (X : StructuredSingularityDatum n (k + 1))
  {β : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l} (hS : X.IsSmoothing β S)
  {c : Fin n → SimplexCategory} (φ : c ⟶ morphismIndex n k)

include hS in
/-- The product of a framed bordism with smoothed fibres is a bordism of the shorter datum. -/
theorem isTuple_product
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1)
      (n - (k + 1) + 1) m (fun q => (c (lastDirection X.length_eq q)).len) l)
    (hp : (UnitPart.looped k (morphismIndex n k)).Mem φ → ∀ b, p.1.2 b = ∅) :
    X.below.toStructuredShape.IsTuple (productIntervals X.length_eq φ p.1.1)
      (X.productStrata β S p.1.2) (X.productWalls β S p.1.2) := by
  have hP := isProductPlacing_body k
  have hG : IsBundleStratum (j := 0) 0 p.1.1 p.1.2 :=
    (isBundleStratum_zero_iff (j := 0) p.1.1 p.1.2).2 p.2
  have hfin : ∀ b, ∃ r, ∀ z ∈ p.1.2 b, ∀ q, r ≤ q → z.1.1.1 q = 0 := fun b => by
    obtain ⟨r, σ, -, hσ⟩ := hG
    refine ⟨r, fun z hz q hq => ?_⟩
    obtain ⟨x, -, hx⟩ := (hσ b).2.2.exists_mem hz
    rw [hx]
    exact dif_neg (not_lt.2 hq)
  have hmem : ∀ b, ∀ z ∈ p.1.2 b,
      ((lastTimes n k (1 / 2) z.1.1.2.1, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex l) ∈
        boxFamily (productIntervals X.length_eq φ p.1.1) := fun b z hz => by
    refine lastTimes_mem_boxFamily X.length_eq (fun h => ?_) p.1.1 (hG.subset_box b hz)
    rw [hp h b] at hz
    exact hz
  have hstrata : X.productStrata β S p.1.2 = fun j b =>
      X.productStratum β S (fun v => extend (bodySlot k) v 0)
        (fun v => extend (id : ℕ → ℕ) v 0) (p.1.2 b) j := by
    rw [← bodySlotEmb_eq_extend, ← id_eq_extend]
    rfl
  have hwalls : X.productWalls β S p.1.2 = fun i j b =>
      X.productWall β S (fun v => extend (bodySlot k) v 0) (fun v => extend (id : ℕ → ℕ) v 0)
        ((fun z => z.1) '' p.1.2 b) i j := by
    rw [← bodySlotEmb_eq_extend, ← id_eq_extend]
    rfl
  rw [hstrata, hwalls]
  refine ⟨fun j => ?_, fun j b z hz q hq => hS.apply_eq_zero_of_productStratum hP hz hq,
    fun i j b => hS.isWallMap_productWall hP (hfin b), fun i j b => ?_, fun i i' j b => ?_,
    X.below.isDatumShape⟩
  · refine hS.isBundleStratum_productStratum hP hG j (fun q => ?_)
      (fun q hq => boxFamily_of_productIntervals X.length_eq φ p.1.1 hq) (fun d i s t h1 h2 => ?_)
      (fun i hi => productIntervals_free X.length_eq φ p.1.1 hi) hmem
    · simp
    · rw [productIntervals_lastDirection] at h1 h2
      exact ⟨i, h1, h2⟩
  · obtain ⟨ε, hc, h0, h⟩ := hS.exists_isCollared_productWall (G := p.1.2 b) hP i j
    exact ⟨ε, hc.continuousOn, fun q _ => h0 q, fun z hz => h z hz⟩
  · obtain ⟨ε, hc, h0, h⟩ := hS.exists_isNested_productWall (G := p.1.2 b) hP i i' j
    exact ⟨ε, hc.continuousOn, fun q _ => h0 q, h⟩

end StructuredSingularityDatum

end CobordismSingularities

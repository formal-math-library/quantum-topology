import Canon.Lemmas.CobordismSingularities.Structured.ProductTopCollar
import Canon.Lemmas.CobordismSingularities.Structured.ProductWalls
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingSlide

/-!
# Products of manifolds with free boundary with smoothed fibres are bordisms of the datum

## Main results

* `CobordismSingularities.StructuredSingularityDatum.isTuple_productBdry`: a product of a
  manifold with free boundary with smoothed fibres is a bordism of the datum.
-/

open CategoryTheory Bundle HigherBord Function

namespace CobordismSingularities

namespace StructuredSingularityDatum

variable {n k l m : ℕ} (X : StructuredSingularityDatum n (k + 1))
  {β : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l} (hS : X.IsSmoothing β S)
  {c : Fin n → SimplexCategory} (φ : c ⟶ morphismIndex n k)

include hS in
/-- The product of a manifold with free boundary with smoothed fibres, framed by the frames along
the boundary, is a bordism of the datum. -/
theorem isTuple_productBdry
    (p : (halfIntervalEnd (n - (k + 1))).datum.toShape.Tuple m
      (fun q => (c (lastDirection X.length_eq q)).len) l)
    (hp : (UnitPart.looped k (morphismIndex n k)).Mem φ → ∀ j b, p.1.2 j b = ∅) :
    X.toStructuredShape.IsTuple (productIntervals X.length_eq φ p.1.1)
      (X.productBdryStrata β S (p.1.2 0) (p.1.2 1))
      (X.productBdryWalls β S (p.1.2 0) (p.1.2 1)) := by
  have hG : ∀ j : Fin (k + 1), X.productBdryStrata β S (p.1.2 0) (p.1.2 1) j.castSucc =
      fun b => X.productStratum β S (wallSlotEmb k) (shiftInf 0) (p.1.2 0 b) j := fun j =>
    Fin.lastCases_castSucc (motive := fun j : Fin (k + 2) =>
      Fin m → Set (X.toStructuredShape.Graph j l)) j
  have hH : X.productBdryStrata β S (p.1.2 0) (p.1.2 1) (Fin.last (k + 1)) =
      fun b => X.productTop β (p.1.2 1 b) :=
    Fin.lastCases_last (motive := fun j : Fin (k + 2) =>
      Fin m → Set (X.toStructuredShape.Graph j l))
  have hW : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
      X.productBdryWalls β S (p.1.2 0) (p.1.2 1) i.castSucc j = fun b =>
        X.productWall β S (wallSlotEmb k) (shiftInf 0) ((fun z => z.1) '' p.1.2 0 b) i j :=
    fun i j => by simp [productBdryWalls]; rfl
  have hV : ∀ j : Fin (k + 1), X.productBdryWalls β S (p.1.2 0) (p.1.2 1) (Fin.last k) j =
      fun b => productTopWall S ((fun z => z.1) '' p.1.2 1 b) j :=
    fun j => by simp [productBdryWalls]; rfl
  have hP := isProductPlacing_wall k
  refine ⟨fun j => ?_, fun j b z hz q hq => ?_, fun i j b => ?_, fun i j b => ?_,
    fun i i' j b => ?_, X.isDatumShape⟩
  · induction j using Fin.lastCases with
    | last =>
      rw [hH, show k + 1 - ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) = 0 from Nat.sub_self _]
      exact X.isBundleStratum_productTop β φ p.1.1 (p.1.2 1) (p.2.1 1) fun h b => hp h 1 b
    | cast j =>
      rw [hG, wallSlotEmb_eq_extend, shiftInf_zero_eq_extend]
      refine hS.isBundleStratum_productStratum hP (J := p.1.1)
        (G := p.1.2 0) (isBundleStratum_iff.2 (p.2.1 0)) j (fun q => ?_) ?_
        (fun d i s t h1 h2 => ?_) (fun i hi => productIntervals_free X.length_eq φ p.1.1 hi) ?_
      · have hj : ((j.castSucc : Fin (k + 2)) : ℕ) = (j : ℕ) := Fin.val_castSucc j
        have := Fin.is_le j
        constructor
        · intro h
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · exact Or.inl ⟨0, one_pos, wallSlot_zero k⟩
          · exact Or.inr ⟨q - 1, by omega, by omega⟩
        · rintro (⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩)
          · obtain rfl : q' = 0 := Nat.lt_one_iff.1 hq'
            rw [wallSlot_zero]
            omega
          · omega
      · exact fun q hq => boxFamily_of_productIntervals X.length_eq φ p.1.1 hq
      · rw [productIntervals_lastDirection] at h1 h2
        exact ⟨i, h1, h2⟩
      · intro b z hz
        refine lastTimes_mem_boxFamily X.length_eq (fun h => ?_) p.1.1 (p.subset_box 0 b hz)
        rw [hp h 0 b] at hz
        exact hz
  · induction j using Fin.lastCases with
    | last =>
      rw [hH] at hz
      obtain ⟨zS, hzS, h1, -⟩ := hz
      obtain ⟨h0, h0'⟩ := boundary_zero p b zS hzS
      have hv : ∀ v : ℕ → ℝ, v 0 = 0 → wallSlotEmb k v q = 0 := fun v hv => by
        by_cases h : ∃ i, wallSlot k i = q
        · obtain ⟨i, rfl⟩ := h
          rw [wallSlotEmb_apply]
          cases i with
          | zero => exact hv
          | succ i => exact absurd (mem_stratumCoords_top_iff.2 ⟨i, rfl⟩) hq
        · exact extend_apply' v (0 : ℕ → ℝ) q h
      rw [h1]
      exact ⟨(add_zero _).trans (hv _ h0), (add_zero _).trans (hv _ h0')⟩
    | cast j =>
      rw [hG, wallSlotEmb_eq_extend, shiftInf_zero_eq_extend] at hz
      exact hS.apply_eq_zero_of_productStratum hP hz (by simpa using hq)
  · induction i using Fin.lastCases with
    | last =>
      show IsWallMap (k + 1) k (X.toStructuredShape.wallDomain (Fin.last k) j
        (X.productBdryStrata β S (p.1.2 0) (p.1.2 1) (Fin.last (k + 1)) b)) _
      rw [hV, hH]
      refine X.isWallMap_productTopWall hS (p.1.2 1 b) (boundary_zero p b) ?_ j
      obtain ⟨r, σ, -, hσ⟩ := p.2.1 1
      obtain ⟨-, -, F, -, -, hF⟩ := hσ b
      refine ⟨r, fun z hz i hi => ?_⟩
      rw [hF] at hz
      obtain ⟨q, rfl⟩ := hz
      exact ⟨dif_neg (not_lt.2 hi), dif_neg (not_lt.2 hi)⟩
    | cast i =>
      show IsWallMap (k + 1) i (X.toStructuredShape.wallDomain i.castSucc j
        (X.productBdryStrata β S (p.1.2 0) (p.1.2 1) i.succ.castSucc b)) _
      rw [hW, hG, wallSlotEmb_eq_extend, shiftInf_zero_eq_extend]
      refine hS.isWallMap_productWall hP ?_
      obtain ⟨r, σ, -, hσ⟩ := p.2.1 0
      refine ⟨r, fun z hz q hq => ?_⟩
      obtain ⟨x, -, hx⟩ := (hσ b).2.2.exists_mem hz
      rw [hx]
      exact dif_neg (not_lt.2 hq)
  · induction i using Fin.lastCases with
    | last =>
      show ∃ ε, _ ∧ _ ∧ X.toStructuredShape.IsCollared (Fin.last k) j ε
        (X.productBdryStrata β S (p.1.2 0) (p.1.2 1) (Fin.last (k + 1)) b)
        (X.productBdryStrata β S (p.1.2 0) (p.1.2 1) (Fin.castSucc j) b) _
      rw [hV, hH, hG]
      exact X.exists_isCollared_productTop φ p b j
    | cast i =>
      show ∃ ε, _ ∧ _ ∧ X.toStructuredShape.IsCollared i.castSucc j ε
        (X.productBdryStrata β S (p.1.2 0) (p.1.2 1) i.succ.castSucc b)
        (X.productBdryStrata β S (p.1.2 0) (p.1.2 1)
          (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)).castSucc b) _
      rw [hW, hG, hG, wallSlotEmb_eq_extend, shiftInf_zero_eq_extend]
      obtain ⟨ε, hc, hpos, hε⟩ :=
        hS.exists_isCollared_productWall (G := p.1.2 0 b) hP i j
      exact ⟨ε, hc.continuousOn, fun q _ => hpos q, fun z hz => hε z hz⟩
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨ε, hc, hpos, hrad⟩ := IsSmoothing.exists_radial X hS i' j
      show ∃ ε, _ ∧ _ ∧ X.toStructuredShape.IsNested (Fin.last k) i' j ε
        (X.productBdryStrata β S (p.1.2 0) (p.1.2 1) (Fin.last (k + 1)) b)
        (X.productBdryWalls β S (p.1.2 0) (p.1.2 1) (Fin.last k)
          (j.castLE (Nat.succ_le_succ i'.isLt.le)) b)
        (X.productBdryWalls β S (p.1.2 0) (p.1.2 1) (Fin.last k) i'.succ b)
        (X.productBdryWalls β S (p.1.2 0) (p.1.2 1) (Fin.castSucc i') j b)
      rw [hH, hV, hV, hW]
      exact X.exists_isNested_productTop hS φ p b i' j hc hpos hrad
    | cast i =>
      show ∃ ε, _ ∧ _ ∧ X.toStructuredShape.IsNested i.castSucc i' j ε
        (X.productBdryStrata β S (p.1.2 0) (p.1.2 1) i.succ.castSucc b)
        (X.productBdryWalls β S (p.1.2 0) (p.1.2 1) i.castSucc
          (j.castLE (Nat.succ_le_succ i'.isLt.le)) b)
        (X.productBdryWalls β S (p.1.2 0) (p.1.2 1) i.castSucc i'.succ b)
        (X.productBdryWalls β S (p.1.2 0) (p.1.2 1)
          (Fin.castSucc ((i' : Fin (i : ℕ)).castLE i.isLt.le)) j b)
      rw [hG, hW, hW, hW, wallSlotEmb_eq_extend, shiftInf_zero_eq_extend]
      obtain ⟨ε, hc, hpos, hε⟩ :=
        hS.exists_isNested_productWall (G := p.1.2 0 b) hP i i' j
      exact ⟨ε, hc.continuousOn, fun q _ => hpos q, hε⟩

end StructuredSingularityDatum

end CobordismSingularities

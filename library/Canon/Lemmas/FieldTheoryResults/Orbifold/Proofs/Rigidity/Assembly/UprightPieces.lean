/-
Coupons with rows run anew.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.GraphReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Upright

/-!
# Coupons of upright pieces

An upright square run anew along its rows is the same coupon, so it may be run so that the legs
sit at the ports.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.isSameCoupon_rowMap`: rows run anew give the same coupon.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB DGGPR

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- **Rows run anew from end to end give the same coupon**, also when they are counted from the
top. -/
theorem isSameCoupon_rowMap {X : Type*} (κ : ℝ × ℝ → X) {h : ℝ × ℝ → ℝ} (hh : IsRowMap h)
    (h0 : ∀ b ∈ Icc (0 : ℝ) 1, h (0, b) = 0) (h1 : ∀ b ∈ Icc (0 : ℝ) 1, h (1, b) = 1)
    (pos : Bool) :
    IsSameCoupon
      (fun p : unitSquare => κ ((p : ℝ × ℝ).1, if pos then (p : ℝ × ℝ).2 else 1 - (p : ℝ × ℝ).2))
      fun p : unitSquare =>
        κ (rowMap h ((p : ℝ × ℝ).1, if pos then (p : ℝ × ℝ).2 else 1 - (p : ℝ × ℝ).2)) := by
  set σ : ℝ → ℝ := fun b => if pos then b else 1 - b
  have hσ : ∀ b ∈ Icc (0 : ℝ) 1, σ b ∈ Icc (0 : ℝ) 1 := fun b hb => by
    simp only [σ]
    split
    · exact hb
    · exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  let r : unitSquare → unitSquare := fun p =>
    ⟨(h ((p : ℝ × ℝ).1, σ (p : ℝ × ℝ).2), (p : ℝ × ℝ).2),
      hh.mem ((p : ℝ × ℝ).1, σ (p : ℝ × ℝ).2) ⟨p.2.1, hσ _ p.2.2⟩, p.2.2⟩
  have hrc : Continuous r := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine hh.contDiff.continuous.comp (Continuous.prodMk (by fun_prop) ?_)
    simp only [σ]
    split <;> fun_prop
  have hrb : Bijective r := by
    refine ⟨fun p p' e => ?_, fun p => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
      change (p : ℝ × ℝ).2 = (p' : ℝ × ℝ).2 at e₂
      change h _ = h _ at e₁
      rw [← e₂] at e₁
      exact Subtype.ext (Prod.ext ((hh.strictMonoOn (hσ _ p.2.2)).injOn p.2.1 p'.2.1 e₁) e₂)
    · have hc : ContinuousOn (fun t => h (t, σ (p : ℝ × ℝ).2)) (Icc 0 1) :=
        (hh.contDiff.continuous.comp (by fun_prop)).continuousOn
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc
        (show (p : ℝ × ℝ).1 ∈ Icc (h (0, σ (p : ℝ × ℝ).2)) (h (1, σ (p : ℝ × ℝ).2)) by
          rw [h0 _ (hσ _ p.2.2), h1 _ (hσ _ p.2.2)]
          exact p.2.1)
      exact ⟨⟨(t, (p : ℝ × ℝ).2), ht, p.2.2⟩, Subtype.ext (Prod.ext e rfl)⟩
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)
  refine ⟨(show Continuous (Equiv.ofBijective r hrb) from hrc).homeoOfEquivCompactToT2,
    fun q => ?_, fun q => ⟨Iff.rfl, Iff.rfl⟩, fun q q' e hbd hle => ?_⟩
  · show κ (h _, _) = κ (h _, _)
    rfl
  · show h _ ≤ h _
    rw [← e]
    exact (hh.strictMonoOn (hσ _ q.2.2)).monotoneOn q.2.1 q'.2.1 hle

end FieldTheoryResults.Orbifold.Rigidity

end

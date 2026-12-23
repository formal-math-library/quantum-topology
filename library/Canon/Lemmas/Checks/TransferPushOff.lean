/-
The transfer linking number by the push-off of a curve to both sides of a surface.
-/
import Canon.Lemmas.Knot.CurlTranslate
import Canon.Lemmas.Knot.GordonLitherland.Transfer
import Canon.Lemmas.Knot.TwoSidedPushOff

/-!
# The two-sided push-off of a closed curve of a surface

The ends of the short normal segments of a surface in `ℝ³` over a closed curve `b` form two closed
curves when the unit normal along `b` returns to itself, and one closed curve that runs twice along
`b` when it returns with the other sign.  The transfer linking number of a curve `a` with `b` is the
linking number of `a` with these ends.

## Main results

* `Checks.TransferPushOff.periodic_or_antiperiodic`: these are the only two cases.
* `Checks.TransferPushOff.isTransferLinkingNumber_iff_of_periodic`: the case of two curves.
* `Checks.TransferPushOff.isTransferLinkingNumber_iff_of_antiperiodic`: the case of one curve.
-/

open Filter Knot Set
open scoped ContDiff Topology

namespace Checks.TransferPushOff

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} {a b ν : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- After one turn the unit normal along a closed curve is the same or the opposite. -/
theorem periodic_or_antiperiodic (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hpb : Function.Periodic b (2 * Real.pi))
    (hbF : ∀ t, b t ∈ F) (hν : IsTransferLinkingNumber.IsNormalAlong F b ν) :
    Function.Periodic ν (2 * Real.pi) ∨ Function.Antiperiodic ν (2 * Real.pi) := by
  have h : IsTransferLinkingNumber.IsNormalAlong F b fun t => ν (t + 2 * Real.pi) :=
    ⟨hν.1.comp (contDiff_id.add contDiff_const), fun t => hpb t ▸ hν.2 (t + 2 * Real.pi)⟩
  exact (hν.eq_or_eq_neg hint hedge hbF h).imp congrFun congrFun

/-- The transfer linking number may be read with any unit normal along the curve. -/
theorem isTransferLinkingNumber_iff (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hbF : ∀ t, b t ∈ F)
    (hν : IsTransferLinkingNumber.IsNormalAlong F b ν) {m : ℤ} :
    IsTransferLinkingNumber F a b m ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (fun t => b (2 * t) + ε • ν (2 * t)) +
        curveLinkingNumber a (fun t => b (2 * t) - ε • ν (2 * t)) = 2 * m := by
  refine ⟨?_, fun h => ⟨ν, hν, h⟩⟩
  rintro ⟨ν', hν', h⟩
  rcases hν.eq_or_eq_neg hint hedge hbF hν' with rfl | rfl
  · exact h
  · filter_upwards [h] with ε hε
    simpa only [Pi.neg_apply, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm] using hε

/-- **Two curves**: when the unit normal `ν` along `b` returns to itself, the transfer linking
number of `a` with `b` is the sum of the linking numbers of `a` with the push-offs of `b` to the two
sides. -/
theorem isTransferLinkingNumber_iff_of_periodic (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (ha : ContDiff ℝ ∞ a) (hpa : Function.Periodic a (2 * Real.pi)) (haF : ∀ t, a t ∈ F)
    (hb : ContDiff ℝ ∞ b) (hpb : Function.Periodic b (2 * Real.pi)) (hbF : ∀ t, b t ∈ F)
    (hν : IsTransferLinkingNumber.IsNormalAlong F b ν) (hper : Function.Periodic ν (2 * Real.pi))
    {m : ℤ} : IsTransferLinkingNumber F a b m ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (fun t => b t + ε • ν t) +
        curveLinkingNumber a (fun t => b t - ε • ν t) = m := by
  obtain ⟨δ, hδ, hoff⟩ := exists_pos_forall_add_smul_normal_notMem hF hint hedge
  have key {ν : ℝ → EuclideanSpace ℝ (Fin 3)} (hν : IsTransferLinkingNumber.IsNormalAlong F b ν)
      (hper : Function.Periodic ν (2 * Real.pi)) {ε : ℝ} (hε : ε ∈ Ioo 0 δ) :
      curveLinkingNumber a (fun t => b (2 * t) + ε • ν (2 * t)) =
        2 * curveLinkingNumber a (fun t => b t + ε • ν t) :=
    curveLinkingNumber_comp_two_mul (β := fun t => b t + ε • ν t) (ha.of_le (by simp))
      ((hb.add (hν.1.const_smul ε)).of_le (by simp)) hpa (fun t => by simp only [hpb t, hper t])
      fun s t h => hoff (b t) (hbF t) (ν t) (hν.2 t) ε hε (h ▸ haF s)
  rw [isTransferLinkingNumber_iff hint hedge hbF hν]
  refine eventually_congr ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have h₂ := key hν.neg (fun t => congrArg Neg.neg (hper t)) hε
  simp only [Pi.neg_apply, smul_neg, ← sub_eq_add_neg] at h₂
  rw [key hν hper hε, h₂]
  omega

/-- **One curve**: when the unit normal `ν` along `b` returns with the other sign, the transfer
linking number of `a` with `b` is the linking number of `a` with the one curve that the ends of the
short normal segments over `b` form, which runs twice along `b`. -/
theorem isTransferLinkingNumber_iff_of_antiperiodic (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hpa : Function.Periodic a (2 * Real.pi))
    (hpb : Function.Periodic b (2 * Real.pi)) (hbF : ∀ t, b t ∈ F)
    (hν : IsTransferLinkingNumber.IsNormalAlong F b ν)
    (hper : Function.Antiperiodic ν (2 * Real.pi)) {m : ℤ} :
    IsTransferLinkingNumber F a b m ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (fun t => b (2 * t) + ε • ν (2 * t)) = m := by
  rw [isTransferLinkingNumber_iff hint hedge hbF hν]
  refine eventually_congr (.of_forall fun ε => ?_)
  have hshift (t : ℝ) : b (2 * (t + Real.pi)) + ε • ν (2 * (t + Real.pi)) =
      b (2 * t) - ε • ν (2 * t) := by
    rw [mul_add, hpb, hper, smul_neg, sub_eq_add_neg]
  have hcurve : curveLinkingNumber a (fun t => b (2 * t) - ε • ν (2 * t)) =
      curveLinkingNumber a (fun t => b (2 * t) + ε • ν (2 * t)) := by
    have := linkingIntegral_comp_add (c₂ := fun t => b (2 * t) + ε • ν (2 * t)) hpa
      (fun t => ?_) 0 Real.pi
    · simp only [add_zero, hshift] at this
      rw [curveLinkingNumber, this, curveLinkingNumber]
    · beta_reduce
      rw [show t + 2 * Real.pi = t + Real.pi + Real.pi by ring, hshift, mul_add, hpb, hper,
        smul_neg, sub_neg_eq_add]
  rw [hcurve]
  omega

end Checks.TransferPushOff

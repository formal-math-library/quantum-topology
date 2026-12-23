/-
The linking homomorphism of the group of a knot in the 3-sphere, normalised at a meridian.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.PeripheralLoops

/-!
# The linking homomorphism

## Main results

* `GaugeAnalysis.exists_linkingHom`: the abelianisation of a knot group as a homomorphism onto the
  integers that sends the meridian of a tube to `1`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace GaugeAnalysis

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The linking number with a knot: a homomorphism from its group onto the integers that has
the commutator subgroup as its kernel and sends the meridian to `1`. -/
theorem exists_linkingHom (T : Knot.Tube K) :
    ∃ n : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ,
      Function.Surjective n ∧
        n.ker = commutator (FundamentalGroup K.complement (T.basePoint 0)) ∧
        n (T.meridianClass 0) = Multiplicative.ofAdd 1 := by
  let ψ := zpowersHom _ (Abelianization.of (T.meridianClass 0))
  have hψ : Function.Bijective ψ := by
    refine ⟨fun a b h => Multiplicative.toAdd.injective (T.of_meridianClass_zpow_injective ?_),
      fun y => ?_⟩
    · simpa [ψ] using h
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
        (T.zpowers_of_meridianClass.symm ▸ Subgroup.mem_top y)
      exact ⟨Multiplicative.ofAdd k, by simpa [ψ] using hk⟩
  refine ⟨(MulEquiv.ofBijective ψ hψ).symm.toMonoidHom.comp Abelianization.of,
    (MulEquiv.ofBijective ψ hψ).symm.surjective.comp QuotientGroup.mk_surjective, ?_,
    (MulEquiv.ofBijective ψ hψ).symm_apply_eq.2 (by simp [ψ])⟩
  rw [← MonoidHom.comap_ker,
    (MonoidHom.ker_eq_bot_iff _).2 (MulEquiv.ofBijective ψ hψ).symm.injective,
    MonoidHom.comap_bot, Abelianization.ker_of]

end GaugeAnalysis

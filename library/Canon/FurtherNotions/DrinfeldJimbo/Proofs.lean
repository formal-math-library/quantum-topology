/-
Proof of Beck's theorem.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Beck
import Canon.FurtherNotions.DrinfeldJimbo.Statements

/-!
# Proof of Beck's theorem

The isomorphism is `ComparisonTheorems.DrinfeldJimbo.exists_algEquiv_agree`.

## Main statements

* `ComparisonTheorems.DrinfeldJimbo.exists_algEquiv_affineSqrt_proved`: Beck's theorem.
-/

open QuantumGroup

namespace ComparisonTheorems.DrinfeldJimbo

/-- **Beck's theorem.**

Route: Beck defines the images of `x^±_{i,r}` and `h_{i,r}` by Lusztig's braid group action on the
quantum affine algebra.  Departure: no braid group action is used.  The images are taken from the
new realisation at `c^{1/2} = 1`, into which the halves of the quantum affine algebra embed
(`ComparisonTheorems.QuantumAffine.eq_of_map_eq`), and are changed by powers of `t`
(`ComparisonTheorems.QuantumAffine.exists_chargedSeed`).  Drinfeld's relations for them are
`ComparisonTheorems.QuantumAffine.ChargedSeed.exists_algHom`.  Departure: the map is bijective because it
has an inverse, and not by a comparison of bases.  The inverse takes `x_0^±` to iterated brackets
(`ComparisonTheorems.QuantumAffine.exists_isJimboHom`), which generate the new realisation together with
the common generators (`ComparisonTheorems.QuantumAffine.mem_of_generators`). -/
theorem exists_algEquiv_affineSqrt_proved {I : Type} [Fintype I] {C : CartanDatum I}
    (hC : C.IsSimple) {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    (∃ Φ : QuantumAffine C q ≃ₐ[ℂ] AffineSqrt hC q,
        AgreeOnCommonGenerators Φ.toAlgHom (AlgHom.id ℂ _)) ∧
      ∀ Φ Ψ : QuantumAffine C q ≃ₐ[ℂ] AffineSqrt hC q,
        AgreeOnCommonGenerators Φ.toAlgHom (AlgHom.id ℂ _) →
        AgreeOnCommonGenerators Ψ.toAlgHom (AlgHom.id ℂ _) →
        (∀ s, Φ.symm (AffineSqrt.x hC q s none) = Ψ.symm (AffineSqrt.x hC q s none)) → Φ = Ψ := by
  refine ⟨exists_algEquiv_agree hC hq, fun Φ Ψ hΦ hΨ h => ?_⟩
  have hsymm {Φ : QuantumAffine C q ≃ₐ[ℂ] AffineSqrt hC q}
      (hΦ : AgreeOnCommonGenerators Φ.toAlgHom (AlgHom.id ℂ _)) :
      AgreeOnCommonGenerators (AlgHom.id ℂ _) Φ.symm.toAlgHom :=
    ⟨fun s i => (Φ.symm_apply_eq.2 (hΦ.map_k s i).symm).symm,
      fun s i => (Φ.symm_apply_eq.2 (hΦ.map_x s i).symm).symm,
      fun s => (Φ.symm_apply_eq.2 (hΦ.map_cHalf s).symm).symm⟩
  exact AlgEquiv.symm_bijective.1 (AlgEquiv.coe_toAlgHom_injective
    (algHom_eq (hsymm hΦ) (hsymm hΨ) h))

end ComparisonTheorems.DrinfeldJimbo

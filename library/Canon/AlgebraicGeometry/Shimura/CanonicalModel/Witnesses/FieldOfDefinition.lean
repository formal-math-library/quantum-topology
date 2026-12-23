/-
The field of definition of a component of a Shimura variety depends on the level.
-/
import Canon.NT.Witnesses.AlgebraicGeometry.Shimura.CanonicalModel

/-!
# A congruence level for `GL₁` over `ℚ`

There is a model of the Shimura variety of `GL₁` over `ℚ` on which `σ` acts through `σ(i)/i = ±1`
and the idèle `ε`, which is `-1` at the place `2` and `1` elsewhere.

* `ComplementaryLemmas.FieldOfDefinition.congruenceLevel`: the level of the units that are `1` modulo `4`
  and modulo `3`.
-/

open LinearMap.GeneralLinearGroup ShimuraDatum ShimuraDatum.Sanity ShimuraDatum.Sanity.Gm
open IsDedekindDomain Complex TensorProduct
open NT.Witnesses.AlgebraicGeometry.Shimura.CanonicalModel
open scoped FiniteAdeleRing

noncomputable section

namespace ComplementaryLemmas.FieldOfDefinition

/-- The level of the units that are `1` modulo `4` and modulo `3`. -/
def congruenceLevel : levels (glGroup ℚ) :=
  ⟨congUnits.map (scal 𝔸ᶠ[ℤ, ℚ]), by
    have h : (congUnits.map (scal 𝔸ᶠ[ℤ, ℚ]) : Set (LinearMap.GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ]
        (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] ℚ))) = scalOf ⁻¹' congUnits := by
      ext g
      exact ⟨fun ⟨c, hc, e⟩ => by rw [← e, Set.mem_preimage, scalOf_scal]; exact hc,
        fun hg => ⟨_, hg, scal_scalOf g⟩⟩
    have ho : IsOpen (scalOf ⁻¹' (congUnits : Set 𝔸ᶠ[ℤ, ℚ]ˣ)) :=
      isOpen_congUnits.preimage continuous_scalOf
    refine ⟨fun g _ => mem_glGroup _ g, ?_, h ▸ ho.preimage continuous_subtype_val⟩
    refine isCompact_zhatGL.of_isClosed_subset ?_ fun g hg => ?_
    · exact h ▸ (Subgroup.isClosed_of_isOpen _ isOpen_congUnits).preimage continuous_scalOf
    · obtain ⟨c, hc, rfl⟩ := hg
      exact ⟨c, hc.1, rfl⟩⟩

/-- The two descriptions of the idèle `-1` at the place `2` agree. -/
theorem eps_eq : ε = epsTwoGL := rfl

end ComplementaryLemmas.FieldOfDefinition

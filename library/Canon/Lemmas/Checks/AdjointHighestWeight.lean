/-
The highest weight of the adjoint representation of a simple Lie algebra.
-/
import Canon.Lie.HighestWeightModule
import Canon.Lemmas.Lie.TrigonometricRMatrix.HighestRoot

/-!
# The highest weight of the adjoint representation

## Main result

* `Checks.HighestWeight.isHighestWeightModule_ad`: the adjoint representation of a simple Lie
  algebra is a highest weight representation, and its highest weight is the highest root.
-/

open LieAlgebra LieAlgebra.IsKilling LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Checks.HighestWeight

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] [IsSimple K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g]

/-- **The adjoint representation** of a simple Lie algebra has the highest root as its highest
weight. -/
theorem isHighestWeightModule_ad {b : (rootSystem H).Base} {θ : H.root}
    (hθ : ∀ β : H.root, b.height β ≤ b.height θ) :
    IsHighestWeightModule H b (ad K g).toLinearMap (θ.1.toLinear K H g) := by
  obtain ⟨v, hv, hv0⟩ := θ.1.exists_ne_zero
  refine ⟨fun x y => (ad K g).map_lie x y, v, hv0, fun α hα x hx => ?_, fun h =>
    lie_eq_smul_of_mem_rootSpace hv h, fun W hW hvW => ?_⟩
  · have hmem : ⁅x, v⁆ ∈ rootSpace H ((α.1 : H → K) + θ.1) :=
      lie_mem_genWeightSpace_of_mem_genWeightSpace hx hv
    suffices h : rootSpace H ((α.1 : H → K) + θ.1) = ⊥ from
      (LieSubmodule.mem_bot _).1 (h ▸ hmem)
    by_contra hne
    let χ : Weight K H g := ⟨_, hne⟩
    have hα0 : 0 < b.height α := b.isPos_iff.1 hα
    by_cases h0 : χ.IsZero
    · have hneg : (rootSystem H).reflectionPerm α α = θ := (rootSystem H).root.injective <| by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        ext h
        simpa [χ, neg_eq_iff_add_eq_zero] using congrFun h0 h
      have h1 := b.isPos_iff.1 (isPos_of_forall_height_le hθ)
      have h2 : b.height ((rootSystem H).reflectionPerm α α) = -b.height α :=
        b.height_reflectionPerm_self α
      rw [hneg] at h2
      omega
    · let β : H.root := ⟨χ, by simpa using h0⟩
      have hβ : (rootSystem H).root β = (rootSystem H).root α + (rootSystem H).root θ := by
        ext h; simp [β, χ]
      have := hθ β
      rw [b.height_add hβ] at this
      omega
  · let I : LieIdeal K g := { W with lie_mem := fun {x m} hm => hW x m hm }
    have hI : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun h =>
      hv0 ((LieSubmodule.mem_bot v).1 (h ▸ (show v ∈ I from hvW)))
    exact congrArg LieSubmodule.toSubmodule hI

end Checks.HighestWeight

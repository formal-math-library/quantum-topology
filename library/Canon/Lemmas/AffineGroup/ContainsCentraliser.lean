import Canon.Lemmas.ClassicalLanglands.NilpotentCone.FaithfulComodule

/-!
# Subgroups that contain the centraliser of their centre

The Lie algebra of the centraliser of a cocharacter contains all vectors that its centre carries
into it. This property passes to subgroups of subgroups.

* `HopfAlgebra.ContainsCentraliser`, `HopfAlgebra.ContainsCentraliser.comp`
-/

namespace HopfAlgebra

variable {k H M L : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing M] [HopfAlgebra k M]
  [CommRing L] [HopfAlgebra k L] {π : H →ₐc[k] M} {π' : M →ₐc[k] L}

/-- The Lie algebra of a subgroup contains all vectors that its centre carries into it. -/
def ContainsCentraliser (π : H →ₐc[k] M) : Prop :=
  ∀ ξ : PointDerivation k H, (∀ ζ ∈ LieAlgebra.center k (PointDerivation k M),
    ⁅PointDerivation.map π ζ, ξ⁆ ∈ (PointDerivation.map π).range) →
      ξ ∈ (PointDerivation.map π).range

theorem containsCentraliser_id : ContainsCentraliser (BialgHom.id k H) := fun ξ _ ↦
  ⟨ξ, PointDerivation.ext fun _ ↦ rfl⟩

/-- **A subgroup of a subgroup** contains the centraliser of its centre. -/
theorem ContainsCentraliser.comp (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (h : ContainsCentraliser π) (h' : ContainsCentraliser π') :
    ContainsCentraliser (π'.comp π) := fun ξ hξ ↦ by
  have hmap (ζ : PointDerivation k L) : PointDerivation.map (π'.comp π) ζ =
      PointDerivation.map π (PointDerivation.map π' ζ) := PointDerivation.ext fun _ ↦ rfl
  obtain ⟨η, rfl⟩ := h ξ fun ζ hζ ↦ by
    obtain ⟨ζ, rfl⟩ := h' ζ fun ζ' _ ↦ by
      rw [LieModule.mem_maxTrivSubmodule] at hζ
      exact hζ (PointDerivation.map π' ζ') ▸ zero_mem _
    obtain ⟨θ, hθ⟩ := hξ ζ fun ζ' ↦ map_injective_of_surjective hπ' (by
      rw [LieHom.map_lie, map_zero]
      exact hζ _)
    exact ⟨PointDerivation.map π' θ,
      (hmap θ).symm.trans (hθ.trans (congrArg (⁅·, ξ⁆) (hmap ζ)))⟩
  obtain ⟨θ, rfl⟩ := h' η fun ζ hζ ↦ by
    obtain ⟨θ, hθ⟩ := hξ ζ hζ
    exact ⟨θ, map_injective_of_surjective hπ ((hmap θ).symm.trans (hθ.trans
      ((congrArg (⁅·, PointDerivation.map π η⁆) (hmap ζ)).trans (LieHom.map_lie _ _ _).symm)))⟩
  exact ⟨θ, hmap θ⟩

end HopfAlgebra

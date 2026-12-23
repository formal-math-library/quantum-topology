import Canon.Lemmas.Checks.CharacterVariety.ClosedOrbits
import Canon.Lemmas.StatementNotions.GenusOne.ClosedOrbits

/-!
# The closed points of a character variety

For a connected reductive group every closed point of the character variety of a closed surface is
the class of a representation with a closed orbit, and this orbit is the only one.

## Main result

* `ChainFactorization.ClassicalCharacterVariety.exists_hasClosedOrbit_character_eq`
-/

open AffineGroup ShortProofs.GoodLocus

noncomputable section

namespace ChainFactorization.ClassicalCharacterVariety

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- A closed orbit of points of the coordinate ring is a closed orbit of representations. -/
theorem Representation.hasClosedOrbit_of_isClosedOrbit {ρ : Representation H g}
    (hρ : IsClosedOrbit isAlgebraCoaction_repComodule ρ.eval) : ρ.HasClosedOrbit := by
  refine ⟨{a | orbitMap isAlgebraCoaction_repComodule ρ.eval a = 0}, Set.ext fun σ => ⟨?_, ?_⟩⟩
  · rintro ⟨h, rfl⟩ a (ha : orbitMap isAlgebraCoaction_repComodule ρ.eval a = 0)
    rw [← inv_inv h, ← eval_comp_point, AlgHom.comp_apply, ← apply_orbitMap, ha, map_zero]
  · intro hσ
    obtain ⟨h, hh⟩ := hρ σ.eval hσ
    rw [eval_comp_point] at hh
    exact ⟨h⁻¹, (eval_injective hh).symm⟩

variable [IsDomain H] [Algebra.FiniteType ℂ H]

/-- **The closed points of a character variety are the closed orbits.**  For a connected reductive
group, given by a finitely generated domain `H` with a normalised integral, every closed point is
the class of a representation with a closed orbit, and of no other closed orbit. -/
theorem exists_hasClosedOrbit_character_eq {μ : H →ₗ[ℂ] ℂ}
    (hμ : RightComodule.IsNormalizedIntegral μ) (m : MaximalSpectrum (CoordinateRing H g)) :
    ∃ ρ : Representation H g, ρ.HasClosedOrbit ∧
      ∀ σ : Representation H g, σ.HasClosedOrbit → (σ.character = m ↔ ∃ h, ρ.conj h = σ) := by
  have hA : Algebra.FiniteType ℂ (RepRing H g) := finiteType_repRing
  obtain ⟨τ, rfl⟩ := exists_character_eq hμ m
  obtain ⟨x, hx, hτ⟩ := StatementNotions.GenusOne.exists_isClosedOrbit isAlgebraCoaction_repComodule
    (J := RingHom.ker (orbitMap isAlgebraCoaction_repComodule τ.eval))
    (fun h a ha => RingHom.mem_ker.2 <| ext_points (k := ℂ) fun h' => by
      rw [apply_orbitMap_point, RingHom.mem_ker.1 ha, map_zero, map_zero]) (RingHom.ker_ne_top _)
  obtain ⟨ρ, rfl⟩ := exists_eval_eq x
  have hρ := Representation.hasClosedOrbit_of_isClosedOrbit hx
  have h : τ.character = ρ.character := MaximalSpectrum.ext <|
    τ.character.isMaximal.eq_of_le ρ.character.isMaximal.ne_top fun f hf =>
      hτ f <| RingHom.mem_ker.2 <| ext_points (k := ℂ) fun h => by
        rw [apply_orbitMap, RightComodule.IsAlgebraCoaction.point_apply,
          RightComodule.reynolds_point_of_mem_invariants _ h.hom (mem_invariants_iff.2 f.2)]
        exact hf.trans (map_zero _).symm
  exact ⟨ρ, hρ, fun σ hσ => by rw [h, eq_comm, Checks.ClosedOrbits.character_eq_iff hμ hρ hσ]⟩

end ChainFactorization.ClassicalCharacterVariety

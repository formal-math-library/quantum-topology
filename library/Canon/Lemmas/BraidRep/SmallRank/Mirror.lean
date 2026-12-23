/-
Braid group representations in which the Artin generators act by the inverses of the matrices of
a given one.
-/
import Canon.Lemmas.Braid.MirrorHom
import Canon.Lemmas.QuantumSl2.BraidingUniversal

/-!
# Mirror images of braid group representations

The assignment `σ_i ↦ σ_i⁻¹` extends to an involutive automorphism of the braid group, the
mirror image. Composing a representation with it does not change its image, hence not the
closure of the image either. This is used for the objects of Temperley–Lieb type whose braiding
is `ζ (A + A⁻¹ U)` in place of `ζ (A⁻¹ + A U)`: the matrices of the path model are then replaced
by their complex conjugates, which are their inverses.

* `JonesRep.ClosureContainsSU.comp_mirror`: density is preserved.
* `JonesRep.closureContainsSU_of_generators_rev_inv_smul`: a linear equivalence that carries
  `ζ` times the action of `σ_i⁻¹` to the action of the flipped generator `σ_{n-i}` carries
  `ClosureContainsSU` from the first representation to the second.
* `JonesRep.sectorRep_σ_inv`: in a sector of the path model `σ_i⁻¹` acts by `A⁻¹ E_i + A`.
-/

namespace JonesRep

open Braid

variable {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- Composing a representation of the braid group with the mirror image `σ_i ↦ σ_i⁻¹` does not
change its image, so `ClosureContainsSU` is preserved. -/
theorem ClosureContainsSU.comp_mirror {ρ : Representation ℂ (BraidGroup n) V}
    (h : ClosureContainsSU ρ) : ClosureContainsSU (ρ.comp (BraidGroup.mirror n)) := by
  obtain ⟨m, b, hb, hcl⟩ := h
  refine ⟨m, b, fun g => hb _, fun u hu => ?_⟩
  have hrange : (Set.range fun g : BraidGroup n =>
      LinearMap.toMatrix b b ((ρ.comp (BraidGroup.mirror n)) g)) =
      Set.range fun g : BraidGroup n => LinearMap.toMatrix b b (ρ g) := by
    ext M
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨BraidGroup.mirror n g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨BraidGroup.mirror n g, by
        show LinearMap.toMatrix b b (ρ (BraidGroup.mirror n (BraidGroup.mirror n g))) = _
        rw [BraidGroup.mirror_mirror]⟩
  rw [hrange]
  exact hcl u hu

/-- A linear equivalence that carries `ζ` times the action of the inverse `σ_i⁻¹` of each Artin
generator to the action of the flipped generator `σ_{n-i}`, for a root of unity `ζ`, carries
`ClosureContainsSU` from the first representation of the braid group to the second. -/
theorem closureContainsSU_of_generators_rev_inv_smul {ρ : Representation ℂ (BraidGroup n) V}
    {ρ' : Representation ℂ (BraidGroup n) V'} (e : V ≃ₗ[ℂ] V') {ζ : ℂ} {k : ℕ} (hk : k ≠ 0)
    (hζ : ζ ^ k = 1)
    (h : ∀ (i : Fin (n - 1)) (v : V),
      e (ζ • ρ (BraidGroup.σ i)⁻¹ v) = ρ' (BraidGroup.σ i.rev) (e v))
    (hρ : ClosureContainsSU ρ) : ClosureContainsSU ρ' := by
  refine closureContainsSU_of_generators_rev_smul (ρ := ρ.comp (BraidGroup.mirror n)) e hk hζ
    (fun i v => ?_) hρ.comp_mirror
  have h1 : (ρ.comp (BraidGroup.mirror n)) (BraidGroup.σ i) = ρ (BraidGroup.σ i)⁻¹ := by
    show ρ (BraidGroup.mirror n (BraidGroup.σ i)) = _
    rw [BraidGroup.mirror_σ]
  rw [h1]
  exact h i v

variable {r ℓ : ℕ}

/-- The inverse of an Artin generator acts on a sector of the path model by the conjugate
transpose `A⁻¹ E_i + A` of the braid matrix. -/
theorem sectorRep_σ_inv (i : Fin (n - 1)) :
    sectorRep r n ℓ (BraidGroup.σ i)⁻¹ =
      Matrix.toLin' ((kauffmanA r)⁻¹ • (tl r n ℓ i).map Complex.ofReal + kauffmanA r • 1) := by
  rw [sectorRep_apply, map_inv, Matrix.UnitaryGroup.inv_val, sectorHom_σ, star_braidMatrix]

end JonesRep

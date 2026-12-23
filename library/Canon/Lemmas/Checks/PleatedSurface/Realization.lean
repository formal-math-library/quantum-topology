/-
Characters that realize an ideal triangulation, through the `PSL₂(ℂ)`-character variety.
-/
import Canon.Hyperbolic.RealizingHomomorphism
import Canon.Lemmas.Checks.BonahonWong.RealizingCharacter
import Canon.Lemmas.Checks.PleatedSurface.PleatingLocus
import Canon.Lemmas.Hyperbolic.ProjectiveLift

/-!
# Realization through the `PSL₂(ℂ)`-character variety

A character in `SL₂(ℂ)` realizes an ideal triangulation in the sense of
`Hyperbolic.RealizesIdealTriangulation` when one of the representations with this character
carries a pleated surface.  The source goes through the `PSL₂(ℂ)`-character variety: the image of
the character there has to be the point of some homomorphism that carries a pleated surface.  The
two conditions agree.  A space that carries a pleated surface has a universal covering, and then its
fundamental group is finitely generated, since it is glued from finitely many triangles; so the
points of the variety determine the characters up to sign twists.

## Main results

* `Checks.PleatedSurface.realizesIdealTriangulation_character_iff`: the two conditions agree.
-/

open Matrix CharacterVariety CharacterVariety.signTwistAction Hyperbolic

namespace Checks.PleatedSurface

universe u

variable {S : Type u} {X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The fundamental group of a space that carries a pleated surface is finitely generated. -/
theorem fg_of_isPleatedSurface {T : Surface.IdealTriangulation S F E} {p : C(X, S)} {x₀' : X}
    {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ} {f : X → UpperHalfSpace}
    (h : IsPleatedSurface T p x₀' ρ f) : Group.FG (FundamentalGroup S x₀) := by
  obtain ⟨hp, hs, _, -, -, rfl, -⟩ := h
  exact fg_fundamentalGroup T hp hs x₀'

/-- **Realization through the `PSL₂(ℂ)`-character variety.**  The character of a representation `ρ`
in `SL₂(ℂ)` realizes an ideal triangulation exactly when some homomorphism `r` to `PSL₂(ℂ)` realizes
it and represents the image of `ρ` in the `PSL₂(ℂ)`-character variety: no function of this variety
separates `ρ` from a representation `σ` above `r`. -/
theorem realizesIdealTriangulation_character_iff (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) :
    RealizesIdealTriangulation T (character ρ) ↔
      ∃ r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ,
        HomRealizesIdealTriangulation T r ∧
        ∃ σ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ,
          (∀ γ, (σ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ) ∧
          ∀ f ∈ psl2InvariantRing (FundamentalGroup S x₀), f σ = f ρ := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    exact ⟨(QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp σ,
      ⟨σ, fun _ => rfl, h⟩, σ, fun _ => rfl, fun f hf => apply_eq_of_character_eq hf.1 hσ⟩
  · rintro ⟨r, ⟨τ, hτ, X, _, p, x₀', f, hf⟩, σ, hσ, h⟩
    have := fg_of_isPleatedSurface hf
    obtain ⟨u, hu⟩ := BonahonWong.exists_character_twist_eq h
    refine ⟨twist u σ, hu, X, _, p, x₀', f, Pleated.isPleatedSurface_of_coe_eq T p x₀' τ
      (twist u σ) f (fun γ => ?_) hf⟩
    rw [hτ, ← hσ, Pleated.coe_eq_coe_iff]
    refine (Int.units_eq_one_or (u γ)).imp (fun h => Subtype.ext ?_) fun h => Subtype.ext ?_ <;>
      · show (((u γ : ℤˣ) : ℤ) : ℂ) • (σ γ).1 = _
        simp [h]

end Checks.PleatedSurface

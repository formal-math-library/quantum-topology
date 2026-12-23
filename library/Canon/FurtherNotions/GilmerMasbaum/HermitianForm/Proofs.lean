/-
The Hermitian form on the lattices of Gilmer and Masbaum is integral and invariant.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.GluingForm
import Canon.FurtherNotions.GilmerMasbaum.HermitianForm.Statements

/-!
# The Hermitian form on the lattice `S_p`

## Main results

* `FurtherNotions.GilmerMasbaum.sphereInv_mem_integralRing`: the number `𝒟` lies in `O_p`.
* `FurtherNotions.GilmerMasbaum.hermitianForm_integral_and_invariant_proved`: the theorem.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace FurtherTheorems.IntegralForm

namespace FurtherNotions.GilmerMasbaum

/-- The inverse `𝒟` of the invariant of the 3-sphere lies in `O_p`: it is a power of `1 - ζ` times a
unit. -/
theorem sphereInv_mem_integralRing {p : ℕ} (hp : p.Prime) (hodd : Odd p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) : sphereInv p A ∈ integralRing p A := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := fun h => absurd (h ▸ hodd) (by decide)
  have hAO := coe_mem_integralRing hp2 hA
  obtain ⟨u, hu⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 hA hAO I_mem_integralRing
  have hu1 : ((u : integralRing p A) : ℂ) * ((u⁻¹ : (integralRing p A)ˣ) : integralRing p A) = 1 :=
    congrArg Subtype.val u.mul_inv
  have h : sphereInv p A = (1 - (A : ℂ) ^ 2) ^ ((p - 3) / 2) *
      ((u⁻¹ : (integralRing p A)ˣ) : integralRing p A) :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← hu, hu1])
  exact h ▸ mul_mem (pow_mem (sub_mem (one_mem _) (pow_mem hAO 2)) _) (SetLike.coe_mem _)

/-- **The integral Hermitian form on the Gilmer–Masbaum lattice and its invariance.**

Route: that of the source.  The pairing of combinations of 3-manifolds by gluing descends to exactly
one nonsingular Hermitian form `⟨ , ⟩`, since all vectors are those of combinations orthogonal to the
turnbacks (`FurtherTheorems.IntegralForm.existsUnique_gluingForm`).  The values of `( , ) = 𝒟 ⟨ , ⟩` on
the lattice are integral combinations of the numbers `𝒟 ⟨M⟩` of connected closed 3-manifolds `M`,
which lie in `O_p`; the source cites Murakami and Masbaum–Roberts for this, here it is proved too.
The extended mapping classes preserve `⟨ , ⟩`, as they read the boundaries of two glued 3-manifolds
through one diffeomorphism.  The number `𝒟` is real, so `( , )` is Hermitian, and it is a power of
`1 - ζ` times a unit of `O_p`. -/
theorem hermitianForm_integral_and_invariant_proved (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) :
    sphereInv p A ∈ integralRing p A ∧ (∃! B₀, IsPairingForm p A P B₀) ∧
    ∀ B₀ B, IsPairingForm p A P B₀ → B = sphereInv p A • B₀ → B.flip.IsSymm ∧
      (∀ x ∈ connectedLattice p A P, ∀ y ∈ connectedLattice p A P, B x y ∈ integralRing p A) ∧
      ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf : S.surface.orientation.Preserves S.surface.orientation f), P.IsPreserved f →
        ∀ n : ℤ, (∃! T, IsMappingClassOperator p A P f hf n T) ∧
          ∀ T, IsMappingClassOperator p A P f hf n T →
            ∀ x ∈ connectedLattice p A P, ∀ y ∈ connectedLattice p A P, B (T x) (T y) = B x y := by
  have hP' : ∀ i, P.colour i + 2 ≤ p := fun i => (Nat.le_succ _).trans (hP i).2
  refine ⟨sphereInv_mem_integralRing hp hodd hA, existsUnique_gluingForm hp hodd hA hP', ?_⟩
  rintro B₀ _ hB₀ rfl
  refine ⟨⟨fun x y => ?_⟩,
    fun x hx y hy => hB₀.sphereInv_mul_mem_integralRing hp hodd hA hP' hx hy,
    fun f hf hfP n => ⟨(existsUnique_operator_image_lattices hp hodd hA hf hfP n).1,
      fun T hT x _ y _ => congrArg (sphereInv p A * ·)
        (hB₀.apply_mappingClassOperator hp hodd hA hP' hT x y)⟩⟩
  -- the number `𝒟` is real
  show starRingEnd ℂ (sphereInv p A * B₀ y x) = sphereInv p A * B₀ x y
  rw [map_mul, ← LinearMap.flip_apply, hB₀.1.eq, LinearMap.flip_apply, sphereInv, map_inv₀,
    conj_eta hp.ne_zero hA]

end FurtherNotions.GilmerMasbaum

/-
The extended mapping classes are isometries of the integral Hermitian form.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.GluingForm
import Canon.FurtherTheorems.IntegralForm.Statements

/-!
# The mapping class group preserves the integral Hermitian form

* `FurtherTheorems.IntegralForm.hermitianForm_invariant_proved`.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace

namespace FurtherTheorems.IntegralForm

/-- **The extended mapping class group preserves the integral Hermitian form.**

Route: the vector of a 3-manifold with a tangle is that of an integral combination of 3-manifolds
with the Jones–Wenzl idempotents of the colours behind the boundary, and these pair to zero with all
turnbacks.  So the pairing of such combinations by glued values descends to exactly one form `⟨ , ⟩`
on the state space (`existsUnique_gluingForm`).  The values of its multiple `( , )` on connected
3-manifolds come from connected closed 3-manifolds, whose invariants are integral by Murakami's
theorem in the form of Gilmer and Masbaum (`IsPairingForm.sphereInv_mul_mem_integralRing`).  The
operator of an extended mapping class reads the boundaries of two glued 3-manifolds through the same
diffeomorphism, which does not change the closed manifold and its weight
(`IsPairingForm.apply_mappingClassOperator`), and it carries the lattice onto itself
(`WRT.existsUnique_operator_image_lattices`). -/
theorem hermitianForm_invariant_proved (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S) (hP : ∀ i, P.colour i + 2 ≤ p) :
    (∃! B, IsHermitianForm p A P B) ∧ ∀ B, IsHermitianForm p A P B →
      (∀ x ∈ connectedLattice p A P, ∀ y ∈ connectedLattice p A P, B x y ∈ integralRing p A) ∧
      ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf : S.surface.orientation.Preserves S.surface.orientation f), P.IsPreserved f →
        ∀ n : ℤ, (∃! T, IsMappingClassOperator p A P f hf n T) ∧
          ∀ T, IsMappingClassOperator p A P f hf n T →
            T '' (connectedLattice p A P : Set (PointStateSpace p A P)) = connectedLattice p A P ∧
              ∀ x y, B (T x) (T y) = B x y := by
  obtain ⟨B₀, hB₀, huniq⟩ := existsUnique_gluingForm hp hodd hA hP
  refine ⟨⟨_, ⟨B₀, hB₀, rfl⟩, fun _ ⟨B, hB, h⟩ => h.trans (by rw [huniq B hB])⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  refine ⟨fun x hx y hy => hB.sphereInv_mul_mem_integralRing hp hodd hA hP hx hy,
    fun f hf hfP n => ?_⟩
  obtain ⟨h1, h2⟩ := existsUnique_operator_image_lattices hp hodd hA hf hfP n
  exact ⟨h1, fun T hT => ⟨(h2 T hT).2, fun x y =>
    congrArg (sphereInv p A * ·) (hB.apply_mappingClassOperator hp hodd hA hP hT x y)⟩⟩

end FurtherTheorems.IntegralForm

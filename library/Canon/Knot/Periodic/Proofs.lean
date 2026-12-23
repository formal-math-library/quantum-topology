/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Periodic.Proofs.Position
import Canon.Knot.Periodic.Statements
import Canon.Lemmas.LinkPoly.JonesRotation

/-!
# Proof of the congruence of Murasugi and Traczyk for periodic links
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial Diagram

-- As in the statements, `ℝ³` and `ℝ` are manifolds over themselves by `chartedSpaceSelf`.
attribute [local instance 2000] chartedSpaceSelf

namespace Knot

namespace Link

/-- **Murasugi–Traczyk congruence.**
Route: the link is moved by an isotopy to one invariant under the rotation about the vertical axis
(`Knot.Link.IsPeriodicSymmetry.exists_rotationInvariant`) and by a lifted shear to one with a
symmetric diagram; on the state sum of its code only the symmetric states count modulo `p`, and
their terms at `t ^ p = 1` are unchanged by `t ↦ t⁻¹`
(`LinkPoly.jones_sub_invert_mem_of_rotation`).  The source's way to the mirror image, orbit of
crossings by orbit, with the skein relation of difference Jones polynomials, is not used. -/
theorem jonesPolynomial_sub_invert_mem_proved {p n : ℕ} (hp : p.Prime)
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hh : L.IsPeriodicSymmetry p h) (hor : L.IsPreservedBy h) :
    (∃ L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L₀.toSphere) ∧
      ∀ L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L₀.toSphere →
        L₀.jonesPolynomial - invert L₀.jonesPolynomial ∈
          Ideal.span {(p : ℤ[T;T⁻¹]), T (2 * (p : ℤ)) - 1} := by
  obtain ⟨L₁, hinv, hiso⟩ := hh.exists_rotationInvariant hp hor
  refine ⟨⟨L₁, hiso⟩, fun L₀ h₀ => ?_⟩
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hinv.exists_symmetry
  have : Fact p.Prime := ⟨hp⟩
  exact LinkPoly.jones_sub_invert_mem_of_rotation
    (fun i t => (horiz_ne_zero_iff _).2 (hinv.2.1 i t)) (exp_two_pi_div_pow hp.ne_zero)
    (exp_two_pi_div_ne_one hp.one_lt) hsym (fun i => (hφ i).differentiable (by simp)) hpos hper
    ((PD.exists_isDiagramOf_link L₀).choose_spec.choose_spec.of_isotopic
      (isotopic_toSphere_iff.1 (h₀.symm.trans hiso)))

end Link

end Knot

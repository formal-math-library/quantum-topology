/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Periodic.Statements
import Canon.Lemmas.Checks.Knot.Proofs.PeriodicRotation
import Canon.Lemmas.Knot.RotationQuotientDiagram
import Canon.StandardForms.PeriodicCongruence.Proofs

/-!
# Proof of Murasugi's congruence for periodic links
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial Diagram

-- As in the statements, `ℝ³` and `ℝ` are manifolds over themselves by `chartedSpaceSelf`.
attribute [local instance 2000] chartedSpaceSelf

namespace Knot

namespace Link

/-- **Murasugi's congruence.** Route: a map of order `p` about an unknotted circle is a rotation in
suitable coordinates, where the source refers to the Smith conjecture: its orbit space is the
3-sphere by the Poincaré conjecture (`Knot.exists_rotation_coordinates`). So the link moves into the
position (`Knot.Link.IsPeriodicSymmetry.exists_rotationInvariant`). An equivariant isotopy (a lifted
shear) makes the projection regular and induces a shear of the quotient; the code of the diagram
then covers that of the quotient diagram, in orbits of `p` crossings
(`Knot.Link.IsRotationQuotient.exists_diagram_cover`). So modulo `p` only lifted states count, a
circle below lifts to one invariant circle or to `p` circles, and the sum over the lifted states
gives the congruence of the brackets (`Diagram.PD.CyclicCover.unitCircleBracket_sub_pow_mem`).
Departure: the source has this sum from equivariant Khovanov homology, by the state formula of a
difference Jones polynomial that is congruent to the Jones polynomial modulo `p`; neither is used
here. For odd linking number with the axis the number of invariant circles is odd, which gives `k =
2 (p - 1)`. The congruence of the unnormalised polynomials is the case of the exponent `1` of
`StandardForms.PeriodicCongruence.unnormalised_sub_pow_mem`. -/
theorem jonesPolynomial_sub_quotient_pow_mem_proved {p n : ℕ} (hp : p.Prime)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsRotationInvariant p) :
    (∀ (l : ℕ) (L₀ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
        (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (L₀.IsPeriodicSymmetry p h ↔ (⇑h)^[p] = id ∧ h '' L₀.carrier = L₀.carrier ∧
        (∀ x ∈ L₀.carrier, h x ≠ x) ∧
          ∃ A : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
            A.IsotopicB unknot.toSphere ∧ A.carrier = {x | h x = x}) ∧
      (L₀.IsPeriodicSymmetry p h → L₀.IsPreservedBy h →
        ∃ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
          L₁.IsRotationInvariant p ∧ L₀.IsotopicB L₁.toSphere)) ∧
    (∃ L₁, L.RotationIsotopic p L₁ ∧ ∃ D : PlaneDiagram n, D.IsProjectionOf L₁) ∧
    (∃ (m : ℕ) (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), L.IsRotationQuotient p L') ∧
    ∀ (m : ℕ) (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), L.IsRotationQuotient p L' →
      (∀ k : ℕ, (k = p - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (p - 1))) →
        eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit
            (L.jonesPolynomial - L'.jonesPolynomial ^ p) ∈
          Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ k - 1}) ∧
      (0 < n → ∀ k : ℕ, (k = p - 1 ∨ (Even L.axisLinkingNumber ∧ k = 2 * (p - 1))) →
        (-T 1 - T (-1)) * L.jonesPolynomial - ((-T 1 - T (-1)) * L'.jonesPolynomial) ^ p ∈
          Ideal.span {(p : ℤ[T;T⁻¹]), (-T 1 - T (-1)) ^ k - 1}) ∧
      ∀ D : PlaneDiagram n, D.IsProjectionOf L →
        D.IsRotationInvariant p ∧
        ∃ D' : PlaneDiagram m, D'.IsProjectionOf L' ∧
          (∃ (P : PD) (o : P.Orientation), P.Presents o D) ∧
          (∃ (P' : PD) (o' : P'.Orientation), P'.Presents o' D') ∧
          ∀ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
            P.Presents o D → P'.Presents o' D' →
              P.writhe o = (p : ℤ) * P'.writhe o' ∧
              ∀ k : ℕ, (k = p - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (p - 1))) →
                LinkPoly.unitCircleBracket P - LinkPoly.unitCircleBracket P' ^ p ∈
                  Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ k - 1} := by
  obtain ⟨w, L₁, D₁, hiso, hD₁, -, -⟩ := hL.exists_regular
  refine ⟨fun l L₀ h => ⟨Checks.isPeriodicSymmetry_iff_of_prime hp L₀ h,
      fun h₀ h₁ => h₀.exists_rotationInvariant hp h₁⟩, ⟨L₁, hiso, D₁, hD₁⟩,
    hL.exists_quotient hp, fun m L' hq => ⟨fun k hk => hq.jonesPolynomial_sub_pow_mem hp hk,
      fun hn k hk => StandardForms.PeriodicCongruence.unnormalised_sub_pow_mem hp (pow_one p).symm
        hq hn hk,
      fun D hD => ⟨hD.isRotationInvariant hL, ?_⟩⟩⟩
  obtain ⟨D', hD', hcov⟩ := hq.exists_diagram_cover hp hD
  refine ⟨D', hD', PD.exists_presents D, PD.exists_presents D', fun P o P' o' hP hP' => ?_⟩
  obtain ⟨K, ho, hm⟩ := hcov P o P' o' hP hP'
  exact ⟨K.writhe_eq hp o o' ho, fun k hk => K.unitCircleBracket_sub_pow_mem hp (hm k hk)⟩

end Link

end Knot

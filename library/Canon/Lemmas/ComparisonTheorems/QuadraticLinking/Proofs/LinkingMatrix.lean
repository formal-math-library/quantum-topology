/-
The quadratic correction function by the linking matrix of a surgery presentation.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Proofs.PresentationValue
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Proofs.WellDefined
import Canon.Lemmas.Plumbing.Proofs.SpinCStructures

/-!
# The quadratic correction function by a linking matrix

Let surgery on a framed link with the linking matrix `B` give the 3-manifold `M`, and let a complex
spin structure `σ` of `M` have the Chern vector `s`.  Formula (27) of Blanchet, Costantino, Geer and
Patureau-Mirand computes the quadratic correction function of `σ` by the products of classes of the
4-manifold of the surgery.  The intersection form of this 4-manifold is `B`, so the function has the
value `-(1/8) αᵀ B α - (1/4) sᵀ α` at a class with the values `α` on the meridians.

## Main results

* `CGP.isQuadraticLinkingValue_iff_linkingMatrix`: the value.
-/

open scoped Manifold ContDiff Matrix
open AlgebraicTopology Metric CGP.IsQuadraticLinkingValue

namespace CGP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {σ : SmoothEulerStructure (𝓡 3) M}
  {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {α : Fin n → ℂ} {s : Fin n → ℤ}

/-- **Formula (27) by linking numbers.**  Let surgery on a framed link with the linking matrix `B`
present `M`, let the charges `k j = 1 - s j + ∑ i, B j i` present `σ`, and let the class `w` have
the value `α j` on the meridian of the `j`-th component.  Then the quadratic correction function of
`σ` has at `w` the value `-(1/8) ∑ α j B j i α i - (1/4) ∑ s j α j`. -/
theorem isQuadraticLinkingValue_iff_linkingMatrix
    (hk : Manifold3.IsChargeStructure o T φ
      (fun j => 1 - s j + ∑ i, framedLinkingMatrix T j i) σ)
    (hα : ∀ (j : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (T j (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w = ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    IsQuadraticLinkingValue o σ w ψ ↔
      ψ = ((-(1 / 8) * ∑ j, ∑ i, α j * (framedLinkingMatrix T j i : ℂ) * α i -
        1 / 4 * ∑ j, (s j : ℂ) * α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have := Manifold.metrizableSpace (𝓡 3) M
  have := FurtherTheory.ChargeChern.pathConnectedSpace_of_isSurgeryMap hk.1
  obtain ⟨y, hy⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp) o w
  obtain ⟨u, hu, hd⟩ := exists_isPoincareDual_halfHomology hy
  have hs' (j) : Even (-s j - framedLinkingMatrix T j j) := by
    have hB : ∑ i, framedLinkingMatrix T j i =
        framedLinkingMatrix T j j + ∑ i, L.sphereLinkingNumber j i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _
        (fun i => L.sphereLinkingNumber j i) (Finset.mem_univ j), L.sphereLinkingNumber_self,
        zero_add]
      exact congrArg _ (Finset.sum_congr rfl fun i hi =>
        L.linkingMatrix_apply_of_ne _ (Finset.ne_of_mem_erase hi).symm)
    obtain ⟨m, hm⟩ := hk.2.1 j
    exact ⟨m - framedLinkingMatrix T j j, by linarith⟩
  have h : IsPresentation o σ.conj u T φ (fun j => α j / 2)
      fun j => -s j + 2 * (framedLinkingMatrix T *ᵥ 1) j := by
    refine ⟨?_, fun j => ?_, fun j μ hμ => ?_⟩
    · convert hk.conj using 2 with j
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      ring
    · rw [add_sub_right_comm]
      exact (hs' j).add (even_two_mul _)
    · rw [hu, hα j μ hμ]
      exact congrArg _ (by show α j * (1 / 2) = α j / 2; ring)
  have h1 : IsQuadraticLinkingValue o σ w _ :=
    ⟨y, hy, ComparisonTheorems.QuadraticLinking.isLinkingValue_of_isPresentation h hd⟩
  have e : discriminantFunction (framedLinkingMatrix T) (fun j => -s j) (fun j => α j / 2) =
      -(1 / 8) * ∑ j, ∑ i, α j * (framedLinkingMatrix T j i : ℂ) * α i -
        1 / 4 * ∑ j, (s j : ℂ) * α j := by
    simp only [discriminantFunction, Finset.mul_sum, mul_sub, Int.cast_neg]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [ComparisonTheorems.QuadraticLinking.coe_discriminantFunction_eq (L.linkingMatrix_isSymm _) hs'
    (fun _ => rfl) (exists_sum_two_mul_eq h.1.1 h.2.2) fun _ => rfl, e] at h1
  exact ⟨fun h2 => (existsUnique_isQuadraticLinkingValue o σ w).unique h2 h1, fun h2 => h2 ▸ h1⟩

end CGP

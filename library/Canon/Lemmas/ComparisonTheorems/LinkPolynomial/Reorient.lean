/-
Meridians of a link some of whose components have been turned around.
-/
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Kirby.TubeTrace

/-!
# Meridians after a change of orientation

The complement of a link does not change when some of its components are turned around.  A meridian
of a component that keeps its orientation remains a meridian, and a meridian of a component that is
turned around becomes the inverse of a meridian.

* `ComparisonTheorems.LinkPolynomial.reorientComplement`: the two complements are the same space.
* `ComparisonTheorems.LinkPolynomial.isMeridian_reorient`: the meridians.
-/

open scoped Manifold
open Metric

namespace ComparisonTheorems.LinkPolynomial

variable {μ : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ)
  (ε : Fin μ → Bool)

/-- The complement of a link some of whose components have been turned around is the complement of
the link. -/
def reorientComplement : (L.reorient ε).complement ≃ₜ L.complement :=
  Homeomorph.setCongr (show (L.reorient ε).carrierᶜ = L.carrierᶜ by rw [Knot.Link.carrier_reorient])

/-- The tube of a link some of whose components have been turned around, made from a tube of the
link by half-turns, preserves orientation. -/
theorem preservesOrientation_relabel {T : Knot.Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Knot.Tube.PreservesOrientation (L := L.reorient ε)
      (T.relabel (Function.Embedding.refl (Fin μ)) ε) (Manifold.sphereOrientation 3) := fun i => by
  change (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
    (Manifold.sphereOrientation 3) fun p => T i (Knot.Tube.flipCLE (ε i) p)
  cases ε i
  · exact hT i
  · exact Knot.Tube.rev_preserves (hT i)

variable {L ε}

/-- **Meridians after a change of orientation.** If a class in the complement is a meridian of the
component `i` of a link, then it is a meridian of this component of the link some of whose
components have been turned around if this one is not, and its inverse is one otherwise. -/
theorem isMeridian_reorient {i : Fin μ} {x : (L.reorient ε).complement}
    {g : FundamentalGroup (L.reorient ε).complement x}
    (h : L.IsMeridian i (FundamentalGroup.map
      (reorientComplement L ε : C((L.reorient ε).complement, L.complement)) x g)) :
    (L.reorient ε).IsMeridian i (bif ε i then g⁻¹ else g) := by
  obtain ⟨T, hT, γ, hγ⟩ := h
  let T' : Knot.Tube (L.reorient ε) := T.relabel (Function.Embedding.refl (Fin μ)) ε
  have hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3) :=
    preservesOrientation_relabel L ε hT
  have hval : ∀ p, T' i p = T i (Knot.Tube.flipCLE (ε i) p) := fun p => rfl
  have hb : reorientComplement L ε (T'.basePoint i) = T.basePoint i := by
    apply Subtype.ext
    change T' i (0, 1) = T i (0, 1)
    rw [hval]
    cases ε i <;> simp
  cases hε : ε i <;> rw [hε] at hval
  · refine Knot.Link.IsMeridian.of_tube_of_homeomorph _ T T' hT' hb (fun s => ?_) γ hγ
    apply Subtype.ext
    exact hval _
  · refine Knot.Link.IsMeridian.inv_of_tube_of_homeomorph _ T T' hT' hb (fun s => ?_) γ hγ
    apply Subtype.ext
    change T' i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
      T i (((0 : ℤ) : ℝ) * (2 * Real.pi * (unitInterval.symm s : ℝ)),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * (unitInterval.symm s : ℝ)) * Complex.I))
    rw [hval, Knot.Tube.flipCLE_true, Knot.Link.conj_exp_meridian]
    simp

end ComparisonTheorems.LinkPolynomial

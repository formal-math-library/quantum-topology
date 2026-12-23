/-
Proof that all framing numbers occur.
-/
import Canon.Knot.FramingExistence.Statements
import Canon.Lemmas.Knot.FramingRealisation

/-!
# All framing numbers occur: proof

A braided representative of the link carries the upright field, this field is carried back along
the isotopy, and full turns about the components correct the framing numbers.
-/

open scoped Manifold ContDiff InnerProductSpace

namespace Knot.Link

/-- For every link in Euclidean 3-space and every choice of integers, one for each component,
there are normal fields along the components whose framing numbers are those integers.

Route: `Knot.FramedLink.exists_toLink_eq_isSelfLinkingNumber`; the components of the framed link it
gives are framed knots over the components of the link. -/
theorem exists_framings_isSelfLinkingNumber_proved {k : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (n : Fin k → ℤ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) k, K.toLink = L ∧
      (∀ i t, ⟪K.framing i t, deriv (L i) t⟫_ℝ = 0) ∧
      ∀ i, ∃ Kᵢ : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
        Kᵢ.toLink = L.component i ∧ Kᵢ.framing 0 = K.framing i ∧
          Kᵢ.IsSelfLinkingNumber (n i) := by
  obtain ⟨K, hK, horth, hsl⟩ := FramedLink.exists_toLink_eq_isSelfLinkingNumber L n
  refine ⟨K, hK, horth, fun i => ⟨K.component i, ?_, rfl, hsl i⟩⟩
  rw [FramedLink.component_toLink, hK]

end Knot.Link

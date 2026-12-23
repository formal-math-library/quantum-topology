/-
Framings of a link with prescribed framing numbers.
-/
import Canon.Knot.SelfLinking

/-!
# All framing numbers occur

A framing of a component is a smooth periodic normal field along it; its framing number is the
self-linking number of the framed knot that the component and the field form.
-/

open scoped Manifold ContDiff InnerProductSpace

namespace Knot.Link

/-- For every link in Euclidean 3-space and every choice of integers, one for each component,
there are normal fields along the components whose framing numbers are those integers.

Catalogue: qt-thm-w-port-exists-framingnumber-eq-apply -/
theorem exists_framings_isSelfLinkingNumber {k : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (n : Fin k → ℤ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) k, K.toLink = L ∧
      (∀ i t, ⟪K.framing i t, deriv (L i) t⟫_ℝ = 0) ∧
      ∀ i, ∃ Kᵢ : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
        Kᵢ.toLink = L.component i ∧ Kᵢ.framing 0 = K.framing i ∧
          Kᵢ.IsSelfLinkingNumber (n i) := sorry

end Knot.Link

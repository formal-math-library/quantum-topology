/-
Invariance, strength and rationality of the normalised Kontsevich integral.
-/
import Canon.Kontsevich.Normalized
import Canon.Kontsevich.Framed
import Canon.Knot.FiniteType

/-!
# Theorems on the normalised Kontsevich integral

* Kontsevich's theorem: the Kontsevich integral of Morse knots is not invariant under isotopy,
  its normalisations by the hump are, and they separate exactly the knots that finite type
  invariants separate.
* Rationality: the Kontsevich integrals of the hump and of a Morse link and the normalisations of
  the latter by powers of the former have rational coefficients, and so has the final framed
  Kontsevich integral for every framing of the link.
-/

open scoped Manifold

namespace Kontsevich

/-- **Kontsevich's theorem.** For Morse knots in `ℝ³ = ℂ × ℝ`, let `Z` be the Kontsevich
integral, `H` the hump, `c(K)` the number of critical points of the height on `K`, so that
`c(K) / 2` is the number of its maxima, and let `Z(K) / Z(H) ^ (c(K) / 2)` and
`Z(K) / Z(H) ^ (c(K) / 2 - 1)` be the final and the normalised integral.

(1) `Z` is not an isotopy invariant: there are isotopic Morse knots with different integrals.

(2) The final and the normalised integral are isotopy invariants: each takes the same value on
isotopic Morse knots.

(3) Each of them is as strong as all invariants of finite type together: two Morse knots have the
same final integral, and likewise the same normalised integral, exactly when every complex-valued
Vassiliev invariant takes the same value on them.

Catalogue: qt-thm-kontsevich-s-theorem-isotopy-invariance-of-the-kontsevich-in
First proved or stated (we believe): Kontsevich (1993), Vassiliev's knot invariants. -/
theorem normalizedIntegral_invariant_and_eq_iff_vassiliev :
    (∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse ∧ K'.IsMorse ∧ K.IsotopicB K' ∧ integral K ≠ integral K') ∧
    (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse → K.IsotopicB K' →
        finalIntegral K = finalIntegral K' ∧ normalizedIntegral K = normalizedIntegral K') ∧
    ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse →
        (finalIntegral K = finalIntegral K' ↔
          ∀ (d : ℕ) (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ),
            Knot.Link.IsVassilievOfOrderLE d v → v K = v K') ∧
        (normalizedIntegral K = normalizedIntegral K' ↔
          ∀ (d : ℕ) (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ),
            Knot.Link.IsVassilievOfOrderLE d v → v K = v K') :=
  sorry

/-- **Rationality of the Kontsevich integral.** Let `H` be the hump and let `L` be a Morse link
in `ℝ³ = ℂ × ℝ` with any number `k` of components, the height having `c i` critical points on the
component `i`. The integrals of `H` and of `L` lie in the completed spaces of chord diagrams on one
and on `k` circles, modulo the four-term and one-term relations, and both have rational
coefficients: each homogeneous term is a rational linear combination of classes of chord diagrams.
The normalised integral of `L`, which is `Z(L)` with the connected sum by `Z(H) ^ -(c i / 2 - 1)`
taken along each circle `i`, belongs to the rational series of the completed space of `k` circles,
and so does the final integral of `L`, in which the exponent is `-(c i / 2)`. For every framing of
`L`, given by the self-linking numbers `w i` of its components, the final framed Kontsevich
integral of `L`, the universal invariant of framed links, has rational coefficients as well: each
of its terms is a rational linear combination of classes of chord diagrams modulo the four-term
relations alone.

Catalogue: qt-thm-rationality-of-the-kontsevich-integral
First proved or stated (we believe): Le, Murakami (1996), The universal Vassiliev-Kontsevich invariant for framed oriented links. -/
theorem normalizedIntegral_isRational {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.IsMorse) :
    ((integral hump).IsRational ∧ (integral L).IsRational) ∧ (finalIntegral L).IsRational ∧
      normalizedIntegral L ∈ {x : ChordDiagram.Completed ℂ k | x.IsRational} ∧
      ∀ w : Fin k → ℤ, (finalFramedIntegral L w).IsRational :=
  sorry

end Kontsevich

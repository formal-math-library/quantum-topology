/-
Schubert's classification of two-bridge links.
-/
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Knot.TwoBridgeLink

/-!
# Schubert's classification of two-bridge links

The classification of the links `b(p, q)`, `q` odd, as unoriented links (`q` modulo `p`) and as
oriented links (`q` modulo `2p`), up to orientation-preserving homeomorphisms of the 3-sphere.
-/

open scoped Manifold
open Metric

namespace Knot

variable {n n' : ℕ}

/-- Two-bridge links with `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `p` are the same unoriented
link of the 3-sphere.

Catalogue: qt-thm-w-schubert-s-classification-of-two-bridge-links-un
First proved or stated (we believe): Schubert (1956), Knoten mit zwei Brücken. -/
theorem orientationPreservingEquivalent_of_isTwoBridgeLink {p p' : ℕ} {q q' : ℤ}
    (hp : 0 < p) (hp' : 0 < p') (hq : Odd q) (hq' : Odd q')
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
    (hK : IsTwoBridgeLink p q K) (hK' : IsTwoBridgeLink p' q' K') (h : p = p')
    (hc : q' ≡ q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p]) :
    OrientationPreservingEquivalent K.carrier K'.carrier := sorry

/-- If two two-bridge links are the same unoriented link of the 3-sphere, mirror images not being
identified, then `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `p`.

Catalogue: qt-thm-w-schubert-s-classification-of-two-bridge-links-ne
First proved or stated (we believe): Schubert (1956), Knoten mit zwei Brücken. -/
theorem eq_and_modEq_of_isTwoBridgeLink {p p' : ℕ} {q q' : ℤ}
    (hp : 0 < p) (hp' : 0 < p') (hq : Odd q) (hq' : Odd q')
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
    (hK : IsTwoBridgeLink p q K) (hK' : IsTwoBridgeLink p' q' K')
    (h : OrientationPreservingEquivalent K.carrier K'.carrier) :
    p = p' ∧ (q' ≡ q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p]) := sorry

/-- If `q`, `q'` are odd and `q' ≡ q` or `q q' ≡ 1` modulo `2p`, Schubert's oriented links `b(p, q)` and `b(p, q')` have
the same number of components and are equivalent as oriented links, components permutable.

Catalogue: qt-thm-w-schubert-s-oriented-classification-of-two-bridge
First proved or stated (we believe): Schubert (1956), Knoten mit zwei Brücken. -/
theorem orientedLinkEquivalent_of_isSchubertTwoBridge {p : ℕ} {q q' : ℤ} (hp : 1 ≤ p)
    (hq : Odd q) (hq' : Odd q')
    (hc : q' ≡ q [ZMOD 2 * p] ∨ q * q' ≡ 1 [ZMOD 2 * p])
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
    (hK : IsSchubertTwoBridge p q K) (hK' : IsSchubertTwoBridge p q' K') :
    ∃ e : n = n', OrientedLinkEquivalent K (K'.sublink (finCongr e).toEmbedding) := sorry

/-- If for odd `q`, `q'` Schubert's oriented links `b(p, q)` and `b(p', q')` are equivalent as
oriented links, components permutable, then `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `2p`.

Catalogue: qt-thm-w-schubert-s-theorem-on-two-bridge-links-oriented
First proved or stated (we believe): Schubert (1956), Knoten mit zwei Brücken. -/
theorem eq_and_modEq_of_isSchubertTwoBridge {p p' : ℕ} {q q' : ℤ} (hp : 0 < p) (hp' : 0 < p')
    (hq : Odd q) (hq' : Odd q')
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hK : IsSchubertTwoBridge p q K) (hK' : IsSchubertTwoBridge p' q' K')
    (h : OrientedLinkEquivalent K K') :
    p = p' ∧ (q' ≡ q [ZMOD 2 * p] ∨ q * q' ≡ 1 [ZMOD 2 * p]) := sorry

end Knot

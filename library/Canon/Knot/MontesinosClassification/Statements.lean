/-
The classification and the bridge number of Montesinos links: statements.
-/
import Canon.Knot.LinkBridgeNumber
import Canon.Knot.MontesinosLink
import Canon.Knot.Ambient
import Canon.Knot.OrientationPreservingEquivalence
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Montesinos links of length at least three

The classes in `ℚ/ℤ` of the fractions are written by their representatives `Int.fract` in
`[0, 1)`.  Two cyclic sequences agree up to a symmetry of the dihedral group of order `2r` when
one list, or the reversed list, is a rotation of the other (`List.IsRotated`).
-/

open scoped Manifold

namespace Knot

/-- **Montesinos links with matching invariants are isotopic.**  Let `L = M(e; r₁, …, rₖ)` and
`L' = M(e'; r'₁, …, r'ₖ)` with `k ≥ 3`.  If `e + Σ rⱼ = e' + Σ r'ⱼ` and the classes modulo `1` of
the `r'ⱼ` are those of the `rⱼ` after a rotation or a reflection of the indices modulo `k` (which
includes that the two lists have one length), then the two unoriented links are ambient isotopic
in the 3-sphere.

Catalogue: qt-thm-w-montesinos-links-with-matching-invariants-are-is
First proved or stated (we believe): Standard. -/
theorem IsMontesinosLink.ambientIsotopic_of_invariants_eq {n n' : ℕ} {e e' : ℤ} {r r' : List ℚ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    (hL : IsMontesinosLink e r L) (hL' : IsMontesinosLink e' r' L') (hr : 3 ≤ r.length)
    (hsum : (e : ℚ) + r.sum = (e' : ℚ) + r'.sum)
    (hσ : (r.map Int.fract).IsRotated (r'.map Int.fract) ∨
      (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) :
    AmbientIsotopic L.carrier L'.carrier :=
  sorry

/-- **Bonahon–Siebenmann.**  If the Montesinos links `L = M(e; r₁, …, rₖ)` and
`L' = M(e'; r'₁, …, r'ₗ)`, `k, l ≥ 3`, are carried one onto the other by an orientation-preserving
homeomorphism of the 3-sphere, then `k = l`, `e + Σ rⱼ = e' + Σ r'ⱼ`, and the classes modulo `1`
of the `r'ⱼ` are those of the `rⱼ` after a dihedral symmetry of the cycle of indices.

Catalogue: qt-thm-w-bonahonsiebenmann-isotopic-montesinos-links-have
First proved or stated (we believe): Montesinos (1973), Variedades de Seifert que son recubridores cíclicos ramificados de dos hojas (three tangles); Bonahon (1979), Involutions et fibrés de Seifert dans les variétés de dimension 3 (general case). -/
theorem IsMontesinosLink.invariants_eq_of_equivalent {n n' : ℕ} {e e' : ℤ} {r r' : List ℚ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    (hL : IsMontesinosLink e r L) (hL' : IsMontesinosLink e' r' L') (hr : 3 ≤ r.length)
    (hr' : 3 ≤ r'.length) (h : OrientationPreservingEquivalent L.carrier L'.carrier) :
    r.length = r'.length ∧ (e : ℚ) + r.sum = (e' : ℚ) + r'.sum ∧
      ((r.map Int.fract).IsRotated (r'.map Int.fract) ∨
        (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) :=
  sorry

/-- **Boileau–Zieschang.**  A link of `ℝ³` that is, in the 3-sphere, a Montesinos link
`M(e; r₁, …, rₖ)` with `k ≥ 3` has bridge number exactly `k`.

Catalogue: qt-thm-w-boileauzieschang-bridge-number-of-montesinos-lin
First proved or stated (we believe): Boileau, Zieschang (1985), Nombre de ponts et générateurs méridiens des entrelacs de Montesinos. -/
theorem IsMontesinosLink.linkBridgeNumber_eq_length {n : ℕ} {e : ℤ} {r : List ℚ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsMontesinosLink e r L.toSphere) (hr : 3 ≤ r.length) :
    linkBridgeNumber L = r.length :=
  sorry

end Knot

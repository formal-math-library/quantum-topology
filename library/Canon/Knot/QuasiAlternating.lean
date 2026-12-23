/-
Quasi-alternating links, after Ozsváth and Szabó.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Resolve
import Canon.Knot.Determinant
import Canon.Knot.Standard

/-!
# Quasi-alternating links

The class of quasi-alternating links is the smallest class of links that contains the unknot and
is closed under the following rule: a link with a diagram that has a crossing at which both
smoothings give links of the class, whose determinants are not zero and add up to the determinant
of the link, is itself in the class.

## Main definitions

* `Knot.Link.IsQuasiAlternating L`: the link `L` of `ℝ³` is quasi-alternating.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- The link `L` of `ℝ³` is **quasi-alternating**: it belongs to the smallest class of links such
that

* every knot isotopic to the unknot belongs to the class;
* a link `L` belongs to the class if it has a diagram `P` with a crossing `c` such that the two
  diagrams obtained by the two smoothings of `c` are diagrams of links `L₀` and `L₁` of the
  class, and `L₀`, `L₁` and `L` have determinants `d₀ ≠ 0`, `d₁ ≠ 0` and `d₀ + d₁`.

The class does not see orientations: the smoothed diagrams are given any directions, and the
diagram `P` of `L` is directed as `L`, whatever this direction is.

See more: ozsvath-szabo-branched-double-covers p.8
See more: manolescu-ozsvath-khovanov-knot-floer p.3
Convention: a class of unoriented link types is given as a predicate on parametrized links of `ℝ³` that does not depend on isotopy, directions or numbering; the determinant is `|det (A + Aᵀ)|` of a Seifert matrix `A`, equal to `|Δ(-1)|`; `d₀ ≠ 0` and `d₁ ≠ 0` follow from membership of `L₀` and `L₁`. -/
inductive IsQuasiAlternating :
    {n : ℕ} → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n → Prop
  /-- Every knot isotopic to the unknot is quasi-alternating. -/
  | unknot {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsUnknot) :
      IsQuasiAlternating K
  /-- A link whose determinant is the sum of those of two quasi-alternating links obtained by
  smoothing a crossing of one of its diagrams is quasi-alternating. -/
  | smoothing {n n₀ n₁ : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
      {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
      {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
      {P : Diagram.PD} {o : P.Orientation} (c : P.Crossing)
      {o₀ : (P.resolve c false).Orientation} {o₁ : (P.resolve c true).Orientation}
      {d₀ d₁ : ℕ} (hP : P.IsDiagramOf o L) (h₀ : (P.resolve c false).IsDiagramOf o₀ L₀)
      (h₁ : (P.resolve c true).IsDiagramOf o₁ L₁) (hL₀ : IsQuasiAlternating L₀)
      (hL₁ : IsQuasiAlternating L₁) (hd₀ : IsDeterminant L₀ d₀) (hd₁ : IsDeterminant L₁ d₁)
      (hne₀ : d₀ ≠ 0) (hne₁ : d₁ ≠ 0) (hd : IsDeterminant L (d₀ + d₁)) :
      IsQuasiAlternating L

end Link

end Knot

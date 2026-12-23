import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SnakeFold
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointChains

/-!
# The pairing of a point with its reversal

The cap and the cup of a point form a pairing of the point and its reversal.

## Main definitions

* `HigherCat.Bridge.pointPairing`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open GammaFibred PointedMorita

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {a : ℕ} (ha : a ≤ 1) (x : GroundPoints S hn hgood hj₀ hj a)

/-- The pairing of the cap and the cup of a point. -/
noncomputable def pointPairing :
    SquareData.Pairing (squareData (cellsEquivalences S hn hgood hj₀ hj)) a :=
  have := isIso_strandFst S hn hgood hj₀ hj ha true
  have := isIso_strandSnd S hn hgood hj₀ hj ha true
  Mor.foldPairing (cellsEquivalences S hn hgood hj₀ hj)
    (z₁ := (pairFun S hn hgood hj₀ hj true a ha).obj x)
    (z₂ := (pairFun S hn hgood hj₀ hj false a ha).obj x)
    (o₁ := (emptyFun S hn hgood hj₀ hj a ha).obj x)
    (o₂ := (emptyFun S hn hgood hj₀ hj a ha).obj x)
    (inv ((strandFst S hn hgood hj₀ hj ha true).app x))
    (inv ((strandSnd S hn hgood hj₀ hj ha true).app x))
    ((capEdge S hn hgood hj₀ hj ha).app x) ((cupEdge S hn hgood hj₀ hj ha).app x)
    ((strandFst S hn hgood hj₀ hj ha false).app x)
    ((strandSnd S hn hgood hj₀ hj ha false).app x)

end HigherCat.Bridge

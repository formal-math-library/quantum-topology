/-
The discs of a model of a small free pair, as the count of coefficients uses them.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeClasses
import Canon.Lemmas.FloerAnalysis.LINK.DiscsOver
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# The discs of a model of a free pair

A path on the diagram with a small pair is a model of a path of the diagram for a map of the
tuples when the discs of small index lie over old discs of index one, with no multiplicity in the
lens and both ends at one of the two points, or have no old part; and when over every old disc
there is one, regular and the only one, from and to `θ`, and also from and to the other point if
the old disc avoids the centre.  Nothing is asked of the discs in the lens and in the two bigons.

## Main definitions

* `FloerAnalysis.Link.IsPairDisc`: a disc with given values in the regions.
* `FloerAnalysis.Link.HasPairDiscs`: the properties.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

variable {k : ℕ} {P : LinkPointed k} {c : BoundaryCoordinates P.D.Surface 1} {τ l : ℝ}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
  (hs : IsFreeScale τ l)

/-- A disc of `J'` from `(x, a)` to `(y, b)` in a class with the old function `g` changed to `v`
in the three regions. -/
def IsPairDisc (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
      (SymmetricProductSpace P.D.Surface (P.D.d + 1))) (x y : P.D.Generator) (a b : Bool)
    (g : P.D.Surface → ℤ) (v : Fin 3 → ℤ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))) : Prop :=
  ∃ φ : WhitneyClass (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
      (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, b)).1,
    IsDomain (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) φ (freeDomain c τ l g v) ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
        (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
        (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
        (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, b)).1 φ

/-- A disc of `J` of index one with the domain `g`. -/
def IsOldDisc (J : P.Path) (x y : P.D.Generator) (g : P.D.Surface → ℤ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)) : Prop :=
  ∃ ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1,
    IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ 1 ∧
      IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) ψ g ∧
      w ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 ψ

/-- The discs of the path `J'` are those of a free stabilisation of `J` through the map `π`. -/
structure HasPairDiscs (J : P.Path) (B : AnalyticData (freePairData hc hdis hs).addPair)
    (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
      (SymmetricProductSpace P.D.Surface (P.D.d + 1)))
    (π : SymmetricProductSpace P.D.Surface (P.D.d + 1) → SymmetricProductSpace P.D.Surface P.D.d)
    [Fact (1 ≤ (3 : ℝ≥0∞))] : Prop where
  /-- It is a path of the data. -/
  isPath : B.IsPath J'
  /-- A disc of small old index has no old part or lies over an old disc. -/
  classify : ∀ (x y : P.D.Generator) (a b : Bool)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1)
    (g : P.D.Surface → ℤ) (e μ : ℤ) (v : Fin 3 → ℤ),
    IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g →
    IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ → μ + 2 * e * k ≤ 1 →
    v 1 + v 2 = g (c.point 0) + e + v 0 + a.toNat - b.toNat →
    μ + 2 * e * k + 2 * v 0 + a.toNat - b.toNat ≤ 1 →
    ∀ u, IsPairDisc hc hdis hs J' x y a b (fun p => g p + e) v u → (∃ z z', u z ≠ u z') →
      (x = y ∧ μ + 2 * e * k = 0 ∧
        ∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g p + e = 0) ∨
      (μ + 2 * e * k = 1 ∧ a = b ∧ v 0 = 0 ∧
        ∃ w, IsOldDisc J x y (fun p => g p + e) w ∧ IsOver π u w)
  /-- Over an old disc there is a disc from and to `θ`, and to the other point if it avoids the
  centre. -/
  exists_lift : ∀ (x y : P.D.Generator) (a : Bool) (g : P.D.Surface → ℤ) w,
    IsOldDisc J x y g w → (a = true ∨ g (c.point 0) = 0) →
    ∃ v u, v 0 = 0 ∧ v 1 + v 2 = g (c.point 0) ∧ IsPairDisc hc hdis hs J' x y a a g v u ∧
      IsOver π u w
  /-- It is the only one. -/
  eq_of_over : ∀ (x y : P.D.Generator) (a : Bool) (g : P.D.Surface → ℤ) w,
    IsOldDisc J x y g w → (a = true ∨ g (c.point 0) = 0) →
    ∀ v v' u u', v 0 = 0 → v' 0 = 0 → IsPairDisc hc hdis hs J' x y a a g v u →
      IsPairDisc hc hdis hs J' x y a a g v' u' → IsOver π u w → IsOver π u' w → u = u'
  /-- It is regular. -/
  regular_of_over : ∀ (x y : P.D.Generator) (a : Bool) (g : P.D.Surface → ℤ) w,
    IsOldDisc J x y g w → (a = true ∨ g (c.point 0) = 0) →
    ∀ v u, v 0 = 0 → IsPairDisc hc hdis hs J' x y a a g v u → IsOver π u w →
      TR.IsRegularDisc 3 J' (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
        (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
        (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, a)).1 u

end FloerAnalysis.Link

end

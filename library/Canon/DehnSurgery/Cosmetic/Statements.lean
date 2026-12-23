/-
Purely cosmetic surgeries on knots in the 3-sphere: statements.
-/
import Canon.Knot.Framing
import Canon.Knot.SeifertGenus
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.KnotFloer.Tau
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.OrientedSurgery

/-!
# Purely cosmetic surgeries

Two surgeries on a knot `K` of the 3-sphere along different slopes form a purely cosmetic pair
when the resulting oriented manifolds are homeomorphic by an orientation-preserving map.  The
statements below are the theorems of Ni and Wu, of Hanselman and of Wang on such pairs, and the
conjecture that a non-trivial knot has none.

A slope is a pair of coprime integers `(p, q)`, read in the meridian and the Seifert longitude of
a tube of `K` that is zero-framed and preserves orientation; the pair `(-p, -q)` is the same
slope and `(1, 0)` is the meridian, written `∞`.  Thus two slopes `(p, q)` and `(p', q')` differ
exactly when `p * q' ≠ p' * q`.  A knot is non-trivial when it is not isotopic to the unknot.

* `DehnSurgery.slope_eq_neg_of_purelyCosmetic`: the two slopes are opposite and finite;
* `DehnSurgery.isTau_iff_eq_zero_of_purelyCosmetic`: the invariant `τ` of the knot vanishes;
* `DehnSurgery.slopes_eq_two_or_reciprocal_of_purelyCosmetic`: the slopes are `±2` or `±1/n`;
* `DehnSurgery.not_purelyCosmetic_of_seifertGenus_eq_one`: knots of genus one have no such pair;
* `DehnSurgery.purelyCosmeticSurgeryConjecture`: the conjecture.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

/-- **Ni and Wu: purely cosmetic slopes are opposite.**  Let `K` be a non-trivial knot in the
3-sphere and let the oriented manifolds `(M, oM)` and `(M', oM')` be obtained by surgery on `K`
with two different slopes `p / q` and `p' / q'`.  If an orientation-preserving homeomorphism
carries `M` onto `M'`, then both slopes are rational numbers and `p' / q' = -(p / q)`.

Catalogue: qt-thm-w-purely-cosmetic-surgery-slopes-on-a-non-trivial
First proved or stated (we believe): Ni, Wu (2010), Cosmetic surgeries on knots in S³. -/
theorem slope_eq_neg_of_purelyCosmetic
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (p q p' q' : ℤ) (hne : p * q' ≠ p' * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M')
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    (hhom : ∃ h : M ≃ₜ M', oM.HomeomorphPreserves oM' h) :
    q ≠ 0 ∧ q' ≠ 0 ∧ (p' : ℚ) / q' = -((p : ℚ) / q) :=
  sorry

/-- **Ni and Wu: a purely cosmetic pair forces `τ = 0`.**  Let `K` be a non-trivial knot in the
3-sphere and let the oriented manifolds `(M, oM)` and `(M', oM')` be obtained by surgery on `K`
with two different slopes.  If an orientation-preserving homeomorphism carries `M` onto `M'`,
then the invariant `τ` of `K` is `0`: it has that value, and no other.

Catalogue: qt-thm-w-niwu-purely-cosmetic-surgery-on-a-non-trivial-kn
First proved or stated (we believe): Ni, Wu (2010), Cosmetic surgeries on knots in S³. -/
theorem isTau_iff_eq_zero_of_purelyCosmetic
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (p q p' q' : ℤ) (hne : p * q' ≠ p' * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M')
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    (hhom : ∃ h : M ≃ₜ M', oM.HomeomorphPreserves oM' h) :
    ∀ n : ℤ, KnotFloer.IsTau K n ↔ n = 0 :=
  sorry

/-- **Hanselman's restriction on cosmetic slopes.**  Let `K` be a non-trivial knot in the 3-sphere
and let the oriented manifolds `(M, oM)` and `(M', oM')` be obtained by surgery on `K` with two
different slopes `p / q` and `p' / q'`.  If an orientation-preserving homeomorphism carries `M`
onto `M'`, then both slopes are rational numbers, and the set of the two is either `{2, -2}` or
`{1 / n, -1 / n}` for a non-zero integer `n`.

Catalogue: qt-thm-w-hanselman-s-restriction-on-cosmetic-surgery-slop
First proved or stated (we believe): Hanselman (2019), Heegaard Floer homology and cosmetic surgeries in S³. -/
theorem slopes_eq_two_or_reciprocal_of_purelyCosmetic
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (p q p' q' : ℤ) (hne : p * q' ≠ p' * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M')
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    (hhom : ∃ h : M ≃ₜ M', oM.HomeomorphPreserves oM' h) :
    q ≠ 0 ∧ q' ≠ 0 ∧
      (({(p : ℚ) / q, (p' : ℚ) / q'} : Set ℚ) = {2, -2} ∨
        ∃ n : ℤ, n ≠ 0 ∧
          ({(p : ℚ) / q, (p' : ℚ) / q'} : Set ℚ) = {1 / (n : ℚ), -(1 / (n : ℚ))}) :=
  sorry

/-- **Wang's theorem: genus one knots have no truly cosmetic surgeries.**  Let `K` be a knot of
Seifert genus one in the 3-sphere and let the oriented manifolds `(M, oM)` and `(M', oM')` be
obtained by surgery on `K` with two different slopes, `∞` allowed.  Then no homeomorphism of `M`
onto `M'` preserves orientation.

Catalogue: qt-thm-w-genus-one-knots-admit-no-truly-cosmetic-surgerie
First proved or stated (we believe): Wang (2005), Cosmetic surgeries on genus one knots; Ozsváth, Szabó (2005), Knot Floer homology and rational surgeries. -/
theorem not_purelyCosmetic_of_seifertGenus_eq_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.seifertGenus K = 1) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (p q p' q' : ℤ) (hne : p * q' ≠ p' * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M')
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    (h : M ≃ₜ M') :
    ¬ oM.HomeomorphPreserves oM' h :=
  sorry

/-- **The purely cosmetic surgery conjecture.**  Let `K` be a knot in the 3-sphere which is not
the unknot and let the oriented manifolds `(M, oM)` and `(M', oM')` be obtained by surgery on `K`
with two different slopes.  The conjecture, which is open, says that then no homeomorphism of
`M` onto `M'` preserves orientation.

Catalogue: qt-thm-w-the-purely-cosmetic-surgery-conjecture
Convention: this is Gordon's open conjecture itself; the declaration records its content and claims no proof.
First proved or stated (we believe): Gordon (1990), Dehn surgery on knots (ICM Kyoto). -/
theorem purelyCosmeticSurgeryConjecture
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (p q p' q' : ℤ) (hne : p * q' ≠ p' * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M')
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    (h : M ≃ₜ M') :
    ¬ oM.HomeomorphPreserves oM' h :=
  sorry

end DehnSurgery

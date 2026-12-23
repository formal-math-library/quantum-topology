/-
Property P and the representations in SU(2) of small surgeries on non-trivial knots: statements.
-/
import Canon.DehnSurgery.Knot
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Property P

For a knot `K` in the 3-sphere and coprime integers `p`, `q`, a manifold `M` is the surgery
`S³_{p/q}(K)` when `DehnSurgery.IsKnotFilling T p q M` for a tube `T` of `K`: the relation makes
the tube zero-framed and orientation preserving, so that the slope is `± (p μ + q λ)` for the
meridian `μ` with linking number `+1` and the Seifert longitude `λ`, and it holds only for
coprime `p` and `q`.  A knot is non-trivial when it is not isotopic to the unknot.

* `DehnSurgery.exists_su2_nonabelian_of_abs_le_two`: surgeries of slope at most `2` in absolute
  value have representations in `SU(2)` with non-abelian image;
* `DehnSurgery.exists_su2_nonabelian_of_unit`: the case of the slopes `1` and `-1`;
* `DehnSurgery.propertyP`: non-trivial knots have Property P.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

/-- **Kronheimer and Mrowka: small surgeries have non-abelian representations in `SU(2)`.**
Let `K` be a non-trivial knot in the 3-sphere and let `r = p / q` be a rational number, `p` and
`q` coprime and `q > 0`, with `|r| ≤ 2`.  Then the fundamental group of the surgery `S³_r(K)`, at
any base point, has a homomorphism to `SU(2)` whose image is not commutative.

Catalogue: qt-thm-w-non-abelian-su-2-representations-of-small-surger
First proved or stated (we believe): Kronheimer, Mrowka (2003), Dehn surgery, the fundamental group and SU(2). -/
theorem exists_su2_nonabelian_of_abs_le_two
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K)
    (p q : ℤ) (hq : 0 < q) (hr : |(p : ℚ) / q| ≤ 2)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : IsKnotFilling T p q M) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a :=
  sorry

/-- **Non-abelian representations of the surgeries of slope `±1`.**  Let `K` be a non-trivial
knot in the 3-sphere and `ε = ±1`, and let `M` be the surgery on `K` along the class `μ + ε λ`.
Then the fundamental group of `M`, at any base point, has a homomorphism to `SU(2)` whose image
is not commutative.

Catalogue: qt-thm-w-non-abelian-su-2-representations-of-1-surgeries
First proved or stated (we believe): Kronheimer, Mrowka (2003), Witten's conjecture and Property P. -/
theorem exists_su2_nonabelian_of_unit
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : IsKnotFilling T 1 ε M) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a :=
  sorry

/-- **Property P** (Kronheimer and Mrowka, with Culler, Gordon, Luecke and Shalen).  Let `K` be a
non-trivial knot in the 3-sphere and `p / q` any slope other than the meridian: coprime integers
with `q ≠ 0`, the slopes `+1` and `-1` among them.  Then the fundamental group of the surgery
`S³_{p/q}(K)` is non-trivial at every base point, and the surgery is not simply connected.

Catalogue: qt-thm-w-property-p-for-knots-kronheimermrowka
First proved or stated (we believe): Kronheimer, Mrowka (2003), Witten's conjecture and Property P. -/
theorem propertyP
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K)
    (p q : ℤ) (hq : q ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : IsKnotFilling T p q M) :
    (∀ x : M, Nontrivial (FundamentalGroup M x)) ∧ ¬ SimplyConnectedSpace M :=
  sorry

end DehnSurgery

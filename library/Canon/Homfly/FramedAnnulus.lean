/-
Closed braids and power sums in the framed HOMFLYPT skein of the annulus.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Homfly.FramedSkein.ClosedBraid
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Closed braids and power sums in the skein of the annulus

The skein `C` of the thickened annulus contains the closures of braids, all strands running
counterclockwise around the core.  Among their combinations are the power sums `P_k` of Aiston.

## Main definitions

* `Homfly.StandardSkein o v s`: the framed skein at `a = v⁻¹`, `z = s - s⁻¹`,
  `δ = (v⁻¹ - v) / (s - s⁻¹)`.
* `Homfly.FramedAnnulus.AnnulusAlgebra v s`: the algebra `C`.
* `Homfly.FramedAnnulus.closure o a z δ w`: the class of the closed braid of a word.
* `Homfly.FramedAnnulus.powerSum v s k`: the element `P_k`.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Braid Braid.ClosedBraid

variable {K : Type*} [Field K]

/-- The framed HOMFLYPT skein at the parameters `a = v⁻¹`, `z = s - s⁻¹` and
`δ = (v⁻¹ - v) / (s - s⁻¹)` of Morton and Samuelson. -/
abbrev StandardSkein {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M) (v s : Kˣ) : Type _ :=
  FramedSkein o (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))

namespace FramedAnnulus

/-- The skein algebra `C` of the annulus over `K`: the framed HOMFLYPT skein of the thickened
annulus, an open solid torus, at the parameters `a = v⁻¹`, `z = s - s⁻¹` and
`δ = (v⁻¹ - v) / (s - s⁻¹)` of Morton and Samuelson.  Two links multiply by stacking, and the empty
link is the unit.

See more: morton-samuelson-homflypt-skein-algebra p.9
See more: morton-samuelson-homflypt-skein-algebra p.18
Convention: any field, units v, s, meant for s - s⁻¹ a unit as in R, δ being 0 if s = s⁻¹; a small unknot is δ times the empty link (ev(P₁)·1), left open by the printed relations; first link above; annulus: circle × line, circle first; interval: the whole line; `*`: `FramedSkeinAlgebra.mul`; `1`: the empty link. -/
abbrev AnnulusAlgebra (v s : Kˣ) : AlgCat K :=
  AlgCat.of K (FramedSkein (Skein.thickenedOrientation Skein.annulusOrientation) (↑v⁻¹ : K)
    ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)))

variable {R : Type*} [CommRing R] (a z δ : R) {n : ℕ}

/-- The bands of the closed braid of a word, one for each cycle of its permutation: at the angle
`θ` a strand has the coordinate `- r` across the annulus and the height `h`, where `(r, h)` is its
place in the closed braid in space, and each band is widened across the annulus. -/
def braidBands (w : List (Fin (n - 1) × Bool)) :
    Fin (numCycles (strandPerm w)) → ℝ × ℝ → (Circle × ℝ) × ℝ :=
  fun c => ClosedBraidBand.band w (cycleMin (strandPerm w) c)

/-- The bands of a closed braid form a family of bands. -/
theorem isBandFamily_braidBands (w : List (Fin (n - 1) × Bool)) :
    Skein.IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (braidBands w) :=
  ClosedBraidBand.isBandFamily w (existsUnique_sameCycle_cycleMin _)

/-- The class in the skein of the thickened annulus of the closed braid of a word in the Artin
generators and their inverses, with the blackboard framing of the annulus: all strands run
counterclockwise around the core, and the letter `(i, true)` gives a positive crossing.

See more: morton-samuelson-homflypt-skein-algebra p.10
See more: birman-brendle-braids-survey p.12
Convention: closes braid words only, all the closed curves A_(i,j) need; it depends only on the braid, and no map on tangles or Hecke algebras is meant. The angle comes first and the coordinate across the annulus is the opposite of the radius in space, which keeps the orientation. -/
def closure (w : List (Fin (n - 1) × Bool)) :
    FramedSkein (Skein.thickenedOrientation Skein.annulusOrientation) a z δ :=
  FramedSkein.mk _ a z δ (braidBands w) (isBandFamily_braidBands w)

/-- The word of the braid on `k` strands whose closure is `A_(i,j)`, `i + j + 1 = k`: a product
of all the generators once, `i` of them with positive and the other `j` with negative sign. -/
def crossingWord (k i : ℕ) : List (Fin (k - 1) × Bool) :=
  List.ofFn fun l : Fin (k - 1) => (l, decide ((l : ℕ) < i))

/-- The power sum `P_k = (s - s⁻¹) / (s^k - s^(-k)) · ∑ A_(i,j)` in the skein of the annulus, the
sum over `i + j + 1 = k`, where `A_(i,j)` is the closed curve winding `k` times counterclockwise
around the annulus with `i` positive and then `j` negative crossings.

See more: morton-samuelson-homflypt-skein-algebra p.10
Convention: meant for s^(2 j) ≠ 1, 1 ≤ j ≤ k, the source's generic s; outside, δ = (v⁻¹ - v)/(s - s⁻¹) and the factor 1/[k] are read with 1/0 = 0; any field in place of the coefficient ring; P_0 = 0. -/
def powerSum (v s : Kˣ) (k : ℕ) : AnnulusAlgebra v s :=
  (QuantumGroup.qInt s (k : ℤ))⁻¹ •
    ∑ i ∈ Finset.range k,
      closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) (crossingWord k i)

end FramedAnnulus

end Homfly

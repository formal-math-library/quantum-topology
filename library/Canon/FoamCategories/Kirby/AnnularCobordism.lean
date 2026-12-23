/-
Alternating cables of framed links of space and the annuli between neighbouring parallels.
-/
import Canon.Knot.Cobordism
import Canon.Knot.Tube
import Canon.Lasagna.Cable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Alternating cables and their annular cobordisms

A tube of a link in space frames it and identifies a neighbourhood of every component with the
thickened annulus.  A finite collection of concentric circles in each annulus thus gives a cable,
here oriented alternately.  A planar picture in the strip `(0, 1) × ℝ` gives, turned around the
core, a cobordism between cables: a cup gives the annulus born between two neighbouring parallels,
a cap the annulus dying between them.  A handle on a parallel is twice a dot.

## Main definitions

* `FoamCat.KirbyColour.alternatingCable T m`: the parallels of a framed link, alternately directed.
* `FoamCat.KirbyColour.IsPairBirth T m i j S`: `S` is an annulus born between parallels.
* `FoamCat.KirbyColour.IsPairDeath T m i j S`: `S` is an annulus dying between parallels.
* `FoamCat.KirbyColour.IsHandledCylinder T m a S`: `S` is the cylinder over the cable with a
  handle on the parallel `a`.
-/

open scoped Manifold ContDiff
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The parallels of a cable with multiplicities `m`: a component and a number below its
multiplicity. -/
abbrev Parallel (m : Fin n → ℕ) : Type := Σ i : Fin n, Fin (m i)

/-- The direction of the `j`-th parallel relative to its component: with it for even `j`. -/
def parallelSign (j : ℕ) : ℝ := (-1) ^ j

/-- A direction is not zero. -/
theorem parallelSign_ne_zero (j : ℕ) : parallelSign j ≠ 0 := pow_ne_zero _ (by norm_num)

/-- A direction is its own inverse. -/
theorem parallelSign_mul_self (j : ℕ) : parallelSign j * parallelSign j = 1 := by
  rw [parallelSign, ← mul_pow]; norm_num

/-- The curve of a parallel. -/
def parallelCurve (T : Knot.Tube L) {m : Fin n → ℕ} (a : Parallel m) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  T a.1 (parallelSign a.2 * t, (copyRadius a.2 : ℂ))

/-- A parallel has period `2π`. -/
theorem periodic_parallelCurve (T : Knot.Tube L) {m : Fin n → ℕ} (a : Parallel m) :
    Function.Periodic (parallelCurve T a) (2 * Real.pi) := by
  intro t
  have h : Function.Periodic (fun u : ℝ => T a.1 (u, (copyRadius a.2 : ℂ))) (2 * Real.pi) :=
    fun u => T.periodic _ u _
  rcases neg_one_pow_eq_or ℝ (a.2 : ℕ) with hd | hd <;>
    simp only [parallelCurve, parallelSign, hd]
  · simpa using h t
  · simpa [sub_eq_add_neg, add_comm] using h.sub_eq (-t)

/-- **The cable with alternating orientations** of a link framed by the tube `T`: for each
component `i`, the `m i` parallels `t ↦ T i (±t, r_j)` at increasing real disc coordinates `r_j`
which do not depend on `m`, the parallel number `j` directed along the component if `j` is even
and against it if `j` is odd.

See more: hrw-kirby-color-khovanov p.67
Convention: the first parallel has the direction of the component, so that an odd number of parallels has one more along it; the links are in `ℝ³`. -/
def alternatingCable (T : Knot.Tube L) (m : Fin n → ℕ) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fintype.card (Parallel m)) where
  toFun a := parallelCurve T ((Fintype.equivFin (Parallel m)).symm a)
  contMDiff' a := Knot.Tube.contMDiff_comp_curve
    (c₁ := fun t => parallelSign ((Fintype.equivFin (Parallel m)).symm a).2 * t) (T.contMDiff _)
    (contDiff_const.mul contDiff_id) contDiff_const
  periodic' a := periodic_parallelCurve T _
  mfderiv_ne_zero' a t :=
    Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff _)
      ((hasDerivAt_id t).const_mul (parallelSign ((Fintype.equivFin (Parallel m)).symm a).2))
      (hasDerivAt_const t _)
      (Or.inl (by simpa using parallelSign_ne_zero _))
      (T.mfderiv_injective _ _)
  injective' a b s t h := by
    obtain ⟨h1, h2, z, hz⟩ := T.injective h
    have e : (Fintype.equivFin (Parallel m)).symm a = (Fintype.equivFin (Parallel m)).symm b := by
      refine Sigma.ext h1 ?_
      exact (Fin.heq_ext_iff (congrArg m h1)).2
        (Lasagna.Strand.copyRadius_injective (Complex.ofReal_injective h2))
    refine ⟨(Fintype.equivFin (Parallel m)).symm.injective e, ?_⟩
    rw [e] at hz
    rcases neg_one_pow_eq_or ℝ (((Fintype.equivFin (Parallel m)).symm b).2 : ℕ) with hd | hd <;>
      simp only [parallelSign, hd] at hz
    · exact ⟨z, by linarith⟩
    · exact ⟨-z, by push_cast; linarith⟩

/-- The multiplicities with two further parallels of the `i`-th component. -/
def addPair (m : Fin n → ℕ) (i : Fin n) : Fin n → ℕ := m + Pi.single i 2

/-- The number of the place taken by the `l`-th old parallel when a pair is put in at the places
`j`, `j + 1`. -/
def skipPair (j l : ℕ) : ℕ := if l < j then l else l + 2

/-- The paths `γ` and the curve `c` are the strip picture of a pair born at the places `j`,
`j + 1` of the `i`-th component: the old strands move in the strip `(0, 1) × ℝ` without meeting,
from their places at times `≤ 0` to their new ones at times `≥ 1`, and `c` is an arc that comes
down to a positive time and back from the one new place to the other, meeting no strand. -/
def IsBirthPicture (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (γ : Parallel m → ℝ → ℝ)
    (c : ℝ → ℝ × ℝ) : Prop :=
  (∀ a, ContDiff ℝ ∞ (γ a) ∧ ∀ τ, γ a τ ∈ Set.Ioo (0 : ℝ) 1) ∧
  (∀ a, ∀ τ ≤ (0 : ℝ), γ a τ = copyRadius a.2) ∧
  (∀ a, ∀ τ ≥ (1 : ℝ), γ a τ =
    copyRadius (if a.1 = i then skipPair j a.2 else a.2)) ∧
  (∀ a b : Parallel m, a.1 = b.1 → (a.2 : ℕ) < b.2 → ∀ τ, γ a τ < γ b τ) ∧
  ContDiff ℝ ∞ c ∧ Function.Injective c ∧ (∀ u, deriv c u ≠ 0) ∧
  (∀ u, (c u).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < (c u).2) ∧
  (∃ R : ℝ, 1 ≤ R ∧ (∀ u ≤ -R, c u = (copyRadius j, -u)) ∧
    ∀ u ≥ R, c u = (copyRadius (j + 1), u)) ∧
  ∀ a : Parallel m, a.1 = i → ∀ u, (c u).1 ≠ γ a (c u).2

/-- The old strands of a strip picture turned around the components: annuli in space times
time. -/
def strandPart (T : Knot.Tube L) {m : Fin n → ℕ} (γ : Parallel m → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {q | ∃ (a : Parallel m) (t : ℝ), q.1 = T a.1 (t, (γ a q.2 : ℂ))}

/-- The arc of a strip picture turned around the `i`-th component: the new annulus. -/
def arcPart (T : Knot.Tube L) (i : Fin n) (c : ℝ → ℝ × ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {q | ∃ u t : ℝ, q.2 = (c u).2 ∧ q.1 = T i (t, ((c u).1 : ℂ))}

/-- The cobordism `S` is **the annulus born between parallels**: it is obtained by turning around
the components the strip picture of a cup at the places `j`, `j + 1` of the `i`-th component,
beside vertical strands.  It stands for the image of a cup of the dotted Temperley–Lieb category
in the annular Bar-Natan category, carried into space by the framing.

See more: hrw-kirby-color-khovanov p.20
See more: hrw-kirby-color-khovanov p.67
Convention: the surface is given up to the choice of the strip picture; its orientation is forced by the cables at the ends, every component having boundary there. -/
def IsPairBirth (T : Knot.Tube L) (m : Fin n → ℕ) (i : Fin n) (j : ℕ)
    (S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))) : Prop :=
  j ≤ m i ∧ ∃ γ c, IsBirthPicture m i j γ c ∧ S.carrier = strandPart T γ ∪ arcPart T i c

/-- The cobordism `S` is **the annulus dying between parallels**: a birth read backwards in time,
standing for the image of a cap.

See more: hrw-kirby-color-khovanov p.20
See more: hrw-kirby-color-khovanov p.67
Convention: time is reversed by `τ ↦ 1 - τ`. -/
def IsPairDeath (T : Knot.Tube L) (m : Fin n → ℕ) (i : Fin n) (j : ℕ)
    (S : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)) : Prop :=
  j ≤ m i ∧ ∃ γ c, IsBirthPicture m i j γ c ∧
    S.carrier = {q | (q.1, 1 - q.2) ∈ strandPart T γ ∪ arcPart T i c}

/-- A torus of revolution around the last axis that contains a disc of the plane `y 2 = 1` around
the point `(2, 0, 1)`: `f ((y₀² + y₁² - 4)² - 1) + y₂² = 1` with `f u = 2 e^(-1/u)` for `u > 0` and
`f u = 0` otherwise. -/
def flatTorus : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | 2 * expNegInvGlue ((y 0 ^ 2 + y 1 ^ 2 - 4) ^ 2 - 1) + y 2 ^ 2 = 1}

/-- The point `(2, 0, 1)` in the flat disc of `flatTorus`. -/
def flatSpot : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 1]

/-- **The standard handle**: the disc with an unknotted handle in the slice `D³ × 0` that the
inversion at the flat spot makes of the flat torus without the disc of radius `1/10` around that
spot. -/
def standardHandle : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  (fun y => ((10 * ‖y - flatSpot‖ ^ 2)⁻¹ • (y - flatSpot), 0)) ''
    {y | y ∈ flatTorus ∧ 1 / 10 ≤ ‖y - flatSpot‖}

/-- The cobordism `S` is **the cylinder over the cable with a handle on the parallel `a`**: in a
ball between the times `0` and `1` that meets the cylinder over the cable in a disc of the annulus
over `a`, the disc is replaced by the standard handle, a surface of genus one with the same
boundary circle lying in a three-dimensional slice of the ball, and outside the ball nothing is
changed.  Half of it stands for the dot on that strand, when `2` is invertible.

See more: hrw-kirby-color-khovanov p.19
See more: hrw-kirby-color-khovanov p.67
Convention: the ball is the image of `D³ × [-1, 1]` under a diffeomorphism `φ` of `ℝ³ × ℝ`, the disc that of the equatorial disc of `D³ × 0`; the connected sum with a standard torus is read as the image under `φ` of one fixed unknotted model, the standard handle, with the same rim. -/
def IsHandledCylinder (T : Knot.Tube L) (m : Fin n → ℕ) (a : Parallel m)
    (S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m)) : Prop :=
  ∃ φ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
    let cyl : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1}
    let disc : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0}
    let flat : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {q | q.1 ∈ (alternatingCable T m).carrier}
    (∀ p ∈ cyl, 0 < (φ p).2 ∧ (φ p).2 < 1) ∧
    φ '' cyl ∩ flat = φ '' disc ∧
    (∀ p ∈ disc, (φ p).1 ∈ Set.range (parallelCurve T a)) ∧
    S.carrier \ φ '' cyl = flat \ φ '' cyl ∧
    S.carrier ∩ φ '' cyl = φ '' standardHandle

end FoamCat.KirbyColour

end

/-
The preliminary integral of a framed knot and its push-off.
-/
import Canon.Knot.FramedPushoff
import Canon.ChordDiagram.Endpoints
import Canon.ChordDiagram.Space
import Canon.ChordDiagram.CompletedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The preliminary framed Kontsevich integral `Z(K, K_ε)`

Euclidean space `ℝ³` is read as `ℂ × ℝ`: the first two coordinates make the complex number `z`,
the third is the height `t`. A framed knot `K` has a parallel copy `K_ε`, each point moved by the
distance `ε` along the framing. The integral of the pair is built like the Kontsevich integral
of a knot, but every chord runs from a point of `K` to a point of `K_ε`, and the constant is
`4πi` instead of `2πi`. Its values are series of chord diagrams on a circle in which a chord
that no other chord crosses is not zero; such chords record the framing.

## Main definitions

* `Kontsevich.preliminaryFramedIntegral K ε`: the series `Z(K, K_ε)`. Its ingredients carry its
  name:
  * `Kontsevich.preliminaryFramedIntegral.height`, `.planar`, `.sign`, `.slope`: the height and
    the complex coordinate of a point of a curve, the sign of the point, and `dz / dt` along the
    curve;
  * `Kontsevich.preliminaryFramedIntegral.copy`: the curve `K_ε`;
  * `Kontsevich.preliminaryFramedIntegral.IsPair`: a point of `K` and a point of `K_ε` at one
    height;
  * `Kontsevich.preliminaryFramedIntegral.pairForm`: the coefficient of `dt` in
    `(dz - dz') / (z - z')` along such a pair;
  * `Kontsevich.preliminaryFramedIntegral.IsRegularLevel`: a height between the lowest and the
    highest point of the two curves that is not a critical value on either;
  * `Kontsevich.preliminaryFramedIntegral.levels`: the decreasing sequences of `m` regular
    levels, over which the part of degree `m` is integrated;
  * `Kontsevich.preliminaryFramedIntegral.diagram`: the chord diagram of a pairing;
  * `Kontsevich.preliminaryFramedIntegral.coefficient`, `.term`: the coefficient of a chord
    diagram and the part of degree `m`.
-/

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory

/-- The height of the point of parameter `s` of a curve `γ` in `ℝ³ = ℂ × ℝ`: its third
coordinate. -/
def preliminaryFramedIntegral.height (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  γ s 2

/-- The complex coordinate `z = x + i y` of the point of parameter `s` of a curve `γ` in
`ℝ³ = ℂ × ℝ`. -/
def preliminaryFramedIntegral.planar (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℂ :=
  ⟨γ s 0, γ s 1⟩

/-- The sign of the point of parameter `s` of a curve `γ` in `ℝ³ = ℂ × ℝ`: `-1` where the height
decreases along the curve, and `1` elsewhere. -/
def preliminaryFramedIntegral.sign (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℂ :=
  if deriv (preliminaryFramedIntegral.height γ) s < 0 then -1 else 1

/-- The derivative `dz / dt` of the complex coordinate with respect to the height along the curve
`γ` at the point of parameter `s`. -/
def preliminaryFramedIntegral.slope (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℂ :=
  deriv (preliminaryFramedIntegral.planar γ) s / deriv (preliminaryFramedIntegral.height γ) s

/-- The copy `K_ε` of the framed knot `K`: the curve whose point of parameter `s` is the point of
`K` of that parameter moved by the distance `ε` along the framing. -/
def preliminaryFramedIntegral.copy (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  K.shiftPoint ε

/-- A pair at the height `τ` for the framed knot `K` and its copy `K_ε`: a point of `K` and a
point of `K_ε`, both at the height `τ`. The pair `q` lists the parameter in `[0, 2π)` of the
point of `K`, then that of the point of `K_ε`. -/
def preliminaryFramedIntegral.IsPair (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (ε τ : ℝ) (q : ℝ × ℝ) : Prop :=
  (0 ≤ q.1 ∧ q.1 < 2 * Real.pi) ∧ (0 ≤ q.2 ∧ q.2 < 2 * Real.pi) ∧
    preliminaryFramedIntegral.height (K.toFun 0) q.1 = τ ∧
    preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy K ε) q.2 = τ

/-- The coefficient of `dt` in the form `(dz - dz') / (z - z')` for the pair `q`: the point
`(z, t)` moves on `K` and the point `(z', t)` on the copy `K_ε`, both with the height `t`. -/
def preliminaryFramedIntegral.pairForm (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (ε : ℝ) (q : ℝ × ℝ) : ℂ :=
  (preliminaryFramedIntegral.slope (K.toFun 0) q.1 -
      preliminaryFramedIntegral.slope (preliminaryFramedIntegral.copy K ε) q.2) /
    (preliminaryFramedIntegral.planar (K.toFun 0) q.1 -
      preliminaryFramedIntegral.planar (preliminaryFramedIntegral.copy K ε) q.2)

/-- The height `τ` is a regular level of the framed knot `K` and its copy `K_ε`: some point of
the two curves lies strictly below it and some point strictly above it, so that `τ` lies strictly
between the least and the greatest height on the two curves, and no point of `K` or of `K_ε` at
the height `τ` is a critical point of the height. -/
def preliminaryFramedIntegral.IsRegularLevel (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (ε τ : ℝ) : Prop :=
  ((∃ s, preliminaryFramedIntegral.height (K.toFun 0) s < τ ∨
        preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy K ε) s < τ) ∧
      ∃ s, τ < preliminaryFramedIntegral.height (K.toFun 0) s ∨
        τ < preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy K ε) s) ∧
    ∀ s, (preliminaryFramedIntegral.height (K.toFun 0) s = τ →
        deriv (preliminaryFramedIntegral.height (K.toFun 0)) s ≠ 0) ∧
      (preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy K ε) s = τ →
        deriv (preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy K ε)) s ≠ 0)

/-- The levels of the part of degree `m` of `Z(K, K_ε)`: the sequences of heights
`t₁ > t₂ > … > t_m`, each of them a regular level of the framed knot `K` and its copy `K_ε`. -/
def preliminaryFramedIntegral.levels (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (ε : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {τ | StrictAnti τ ∧ ∀ j, preliminaryFramedIntegral.IsRegularLevel K ε (τ j)}

/-- The chord diagram `D_P` of a pairing `P` with `m` pairs, each given by the parameter of its
point `z_j` of `K` and the parameter of its point `z_j'` of `K_ε`: for each `j` a chord on the
circle that parametrises `K`, from the parameter of `z_j` to the parameter of `z_j'`, that is to
the point of `K` that the framing moves to `z_j'`. When the two parameters agree the two feet of
the chord are neighbours on the circle. -/
def preliminaryFramedIntegral.diagram {m : ℕ} (P : Fin m → ℝ × ℝ) : OnCircles 1 :=
  ofEndpoints fun j b => ((0 : Fin 1), bif b then (P j).2 else (P j).1)

/-- The coefficient of the chord diagram `D` in the part of degree `m` of `Z(K, K_ε)`: the factor
`(4πi)^(-m)` times the integral, over the regular levels `t₁ > t₂ > … > t_m`, of the sum over all
pairings `P` with diagram `D` of `(-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')`. A pairing chooses at
each height `t_j` a point `z_j` of `K` and a point `z_j'` of `K_ε`, and `↓` counts the chosen
points at which their curve runs downwards.

A sum over infinitely many pairings, or the integral of a function that is not integrable, is
read as zero. -/
def preliminaryFramedIntegral.coefficient (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (ε : ℝ) (m : ℕ) (D : OnCircles 1) : ℂ :=
  ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
    ∫ τ in preliminaryFramedIntegral.levels K ε m,
      ∑ᶠ P ∈ {P : Fin m → ℝ × ℝ |
          (∀ j, preliminaryFramedIntegral.IsPair K ε (τ j) (P j)) ∧
            preliminaryFramedIntegral.diagram P = D},
        ∏ j, (preliminaryFramedIntegral.sign (K.toFun 0) (P j).1 *
          preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε) (P j).2 *
          preliminaryFramedIntegral.pairForm K ε (P j))

/-- The part of degree `m` of `Z(K, K_ε)`, in the space of chord diagrams on a circle modulo the
four-term relations: the sum, over the chord diagrams `D` with `m` chords, of the class of `D`
times its coefficient. -/
def preliminaryFramedIntegral.term (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ)
    (m : ℕ) : Space ℂ 1 :=
  ∑ᶠ (D : OnCircles 1) (_ : D.order = m),
    preliminaryFramedIntegral.coefficient K ε m D • Space.of ℂ D

/-- The part of degree `m` of `Z(K, K_ε)` is homogeneous of degree `m`. -/
theorem preliminaryFramedIntegral.term_mem_degree
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ) (m : ℕ) :
    preliminaryFramedIntegral.term K ε m ∈ Space.degree ℂ 1 m := by
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  intro D
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  intro h
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, h, rfl⟩)

/-- The preliminary framed Kontsevich integral `Z(K, K_ε)` of a framed knot `K` in `ℝ³ = ℂ × ℝ`
and its copy `K_ε`, the curve whose points are those of `K` moved by the distance `ε` along the
framing. It lies in the graded completion, over the complex numbers, of
the space of chord diagrams on a circle modulo the four-term relations only, in which a diagram
with an isolated chord is not zero. It is the formal series whose term of degree `m` is

`(4πi)^(-m) ∫_{t_min < t_m < … < t₁ < t_max} ∑_P (-1)^↓ D_P ∏_j (dz_j - dz_j') / (z_j - z_j')`.

The heights `t_j` lie between the least and the greatest height on the two curves and are not
critical. The sum is over the pairings `P`: at each height `t_j` a point `z_j` of `K` and a point
`z_j'` of `K_ε`, both at that height; no chord joins two points of one curve. The number `↓`
counts the points `z_j`, `z_j'` at which their curve runs downwards. The diagram `D_P` lives on
the circle that parametrises `K`: the point `z_j'` is moved back to the point of `K` with the
same parameter, and a chord joins it to `z_j`; when this point is `z_j` itself the chord is an
isolated chord at that point. The term of degree zero is the diagram without chords.

See more: cdm-vassiliev-book p.260
Convention: defined for every framed knot and every real `ε`, the source's case being a small `ε > 0` with `K` and `K_ε` in Morse position; a sum over infinitely many pairings, or an integral that diverges, is read as zero; each chord diagram gets its own integral. -/
def preliminaryFramedIntegral (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ) :
    Space.Completed ℂ 1 :=
  fun m => ⟨preliminaryFramedIntegral.term K ε m,
    preliminaryFramedIntegral.term_mem_degree K ε m⟩

end Kontsevich

end

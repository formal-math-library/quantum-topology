/-
The conjecture of Andersen and Kashaev for the knots `4₁` and `5₂`.
-/
import Canon.Hyperbolic.Volume
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.Knot.FigureEight
import Canon.Knot.SmallTwistKnots
import Canon.Knot.Sphere
import Canon.FurtherTheorems.AndersenKashaev
import Canon.QuantumTeichmuller.KnotTriangulations
import Canon.TuraevViro.IdealTriangulation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The conjecture of Andersen and Kashaev for the first two hyperbolic knots

Andersen and Kashaev conjecture that one function `J(ℏ, x)` gives the partition functions of all
ideal triangulations of the complement of a hyperbolic knot and the limits of those of all
one-vertex H-triangulations, and decays at the rate of the hyperbolic volume.  They claim this for
the figure-eight knot and for the knot `5₂`, with explicit functions.

## Main statements

* `FurtherTheorems.AndersenKashaev.exists_hasPartitionValue_figureEight`: ideal triangulations of the
  complement of the figure-eight knot.
* `FurtherTheorems.AndersenKashaev.exists_eq_chiFiveTwo`: the conjecture for the knot `5₂`.
-/

open Filter MeasureTheory QuantumTeichmuller
open scoped ContDiff Manifold Real Topology

namespace FurtherTheorems.AndersenKashaev

/-- **Property (1) of the conjecture of Andersen and Kashaev for the figure-eight knot.**  Put
`ℏ = (b + b⁻¹) ^ (-2)` for the parameters `b` of the Teichmüller TQFT, which give all `ℏ > 0`.  The
function `χ(x)` of the figure-eight knot is a smooth function of `ℏ > 0` and real `x`.  Let `K` be
this knot in the oriented 3-sphere.  For every ideal triangulation `X` of its complement there are a
gauge invariant real linear function `l` and a real polynomial `p` of degree at most two of the
dihedral angles such that every fully balanced shape of `X`, that is every choice of positive angles
with sum `2π` round each edge, has the partition function `exp (i p/ℏ) ∫ χ(x) exp (-x l/√ℏ) dx`, at
every `ℏ > 0`.

Catalogue: qt-thm-w-part-andersen-kashaev-teichmuller-tqft-1
Convention: an ideal triangulation of the complement is one of a compact complement by truncated tetrahedra, signed by either orientation of the 3-sphere; quadratic means of degree at most two; `l` and `p` depend on `X` only, not on the shape and `ℏ`. -/
theorem exists_hasPartitionValue_figureEight
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    let ħ : ℂ → ℝ := fun b => ((b + b⁻¹).re ^ 2)⁻¹
    (∃ J : ℝ → ℝ → ℂ, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => J q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ x, J (ħ b) x = chiFigureEight b x) ∧
    ∀ (X : OrderedTriangulation) (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : TuraevViro.GluedTetrahedra ↥S) (φ : X.Tet ≃ T.Tet),
      K.IsCompactComplement S → T.IsIdeal → X.IsTriangulationOf o T φ →
        ∃ (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ),
          X.IsGaugeInvariant l ∧ p.totalDegree ≤ 2 ∧
          ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ α : X.Shape, α.IsFullyBalanced →
            Integrable (fun x : ℝ => chiFigureEight b x * Real.exp (-(x * l α.angle) / √(ħ b))) ∧
            α.HasPartitionValue b
              (Complex.exp (Complex.I *
                  (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / ħ b) *
                ∫ x : ℝ, chiFigureEight b x * Real.exp (-(x * l α.angle) / √(ħ b))) :=
  sorry

open Classical in
/-- **The conjecture of Andersen and Kashaev for the knot `5₂`, with `J(ℏ, x) = χ(x)`.**  Put
`ℏ = (b + b⁻¹) ^ (-2)` for the parameters `b` of the Teichmüller TQFT, which give all `ℏ > 0`.  Let
`K` be the knot `5₂` in the 3-sphere.  For one orientation of the sphere `J(ℏ, x) = χ(x)` is a smooth
function of `ℏ > 0` and real `x` with the following properties.

1. For every ideal triangulation `X` of the complement of `K` there are a gauge invariant real linear
   function `l` and a real polynomial `p` of degree at most two of the dihedral angles such that
   every fully balanced shape of `X`, that is every choice of positive angles with sum `2π` round
   each edge, has the partition function `exp (i p/ℏ) ∫ J(ℏ, x) exp (-x l/√ℏ) dx`, at every `ℏ > 0`.
2. For every one-vertex H-triangulation `Y` of the 3-sphere with `K` there is such a polynomial `p`
   for which `Φ_b((π - ω(K))/(2πi√ℏ)) Z exp (-i p/ℏ)` tends to `exp (-iπ/12) J(ℏ, 0)` as the weights
   `ω` of the shapes tend to `0` on the knot and to `2π` on the other edges, at every `ℏ > 0`.
3. `2πℏ log |J(ℏ, 0)|`, that is `2πℏ log |χ(0)|`, tends to minus the hyperbolic volume of the
   complement as `ℏ → 0⁺`.

Catalogue: qt-thm-w-part-andersen-kashaev-teichmuller-tqft-2
Convention: the knot table lists `5₂` with its mirror image, so one of the two orientations of the 3-sphere is the source's; an ideal triangulation of the complement is one of a compact complement by truncated tetrahedra; quadratic means of degree at most two; in (2) the phase stands under the limit, as the angles need not converge. -/
theorem exists_eq_chiFiveTwo
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFiveTwo K) :
    ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (J : ℝ → ℝ → ℂ),
      let ħ : ℂ → ℝ := fun b => ((b + b⁻¹).re ^ 2)⁻¹
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => J q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ x, J (ħ b) x = chiFiveTwo b x) ∧
      (∀ (X : OrderedTriangulation) (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (T : TuraevViro.GluedTetrahedra ↥S) (φ : X.Tet ≃ T.Tet),
        K.IsCompactComplement S → T.IsIdeal → X.IsTriangulationOf o T φ →
          ∃ (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ),
            X.IsGaugeInvariant l ∧ p.totalDegree ≤ 2 ∧
            ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ α : X.Shape, α.IsFullyBalanced →
              Integrable (fun x : ℝ => J (ħ b) x * Real.exp (-(x * l α.angle) / √(ħ b))) ∧
              α.HasPartitionValue b
                (Complex.exp (Complex.I *
                    (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / ħ b) *
                  ∫ x : ℝ, J (ħ b) x * Real.exp (-(x * l α.angle) / √(ħ b)))) ∧
      (∀ (Y : OrderedTriangulation) (e : Y.Edge), Y.IsOneVertexHTriangulation o K e →
        let L : Filter Y.Shape := comap OrderedTriangulation.Shape.weight
          (𝓝 (Function.update (fun _ : Y.Edge => 2 * π) e 0))
        ∃ p : MvPolynomial (Y.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
          ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 →
            ∃ Z : Y.Shape → ℂ, (∀ᶠ α in L, α.HasPartitionValue b (Z α)) ∧
              Tendsto (fun α => Complex.faddeevPhiC b
                    (((π - α.weight e : ℝ) : ℂ) / (2 * π * Complex.I * √(ħ b))) * Z α *
                  Complex.exp (-(Complex.I *
                    (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ)) / ħ b))
                L (𝓝 (Complex.exp (-(π * Complex.I) / 12) * J (ħ b) 0))) ∧
      Tendsto (fun h : ℝ => 2 * π * h * Real.log ‖J h 0‖) (𝓝[>] 0)
        (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal)) :=
  sorry

end FurtherTheorems.AndersenKashaev

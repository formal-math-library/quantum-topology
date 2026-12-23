/-
Regularity of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Regular triangles

A family of structures over the triangle and a chart family along a triangle give coefficients of
the equation on the strip without the origin.  A triangle is regular for the family when in some
chart family it is a section at which the derivative of this equation in the sections is onto.
For a family with parameters the equation at a parameter is that of the family there.

## Main definitions

* `FloerAnalysis.triangleLead`, `FloerAnalysis.triangleZero`: the coefficients.
* `FloerAnalysis.Punctured.IsRegularZero a b z`: a zero with derivative in the section onto.
* `FloerAnalysis.IsRegularTriangle p J Tα Tβ Tγ x y v u`: the triangle is regular.

## Main results

* `FloerAnalysis.puncturedStrip_zero`: the punctured strip of the triangle.
* `FloerAnalysis.isRegularTriangle_of_family`: a regular zero of a family gives a regular
  triangle at that parameter.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- One puncture is spaced. -/
theorem isSpaced_zero : IsSpaced ({0} : Finset ℝ) := fun _ ha _ hb hne =>
  absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hne

/-- The strip without the puncture `0` is the strip without the origin. -/
theorem puncturedStrip_zero : Punctured.puncturedStrip ({0} : Finset ℝ) = triangleStrip := by
  ext x
  simp only [Punctured.puncturedStrip, triangleStrip, Finset.mem_singleton, forall_eq,
    mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
  refine and_congr_right fun hx => not_congr ?_
  rw [cornerSize_eq_zero_iff (z := Complex.equivRealProdCLM.symm x)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hx.1)]
  simp only [Complex.ofReal_zero, zero_mul, EmbeddingLike.map_eq_zero_iff]

/-- The point of the disc at a point of the strip. -/
def trianglePoint (x : ℝ × ℝ) : ℂ :=
  stripMap (x.1 + x.2 * Complex.I)

/-- The points of the strip without the origin go to the triangle without its vertices. -/
theorem trianglePoint_mem {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    trianglePoint x ∈ puncturedTriangle := by
  have hre : ((x.1 : ℂ) + x.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hx.1.1
  refine ⟨StripDisc.stripMap_mem_closedBall hre, ?_⟩
  simp only [trianglePoint, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2), fun h => hx.2 ?_,
    stripMap_ne_I hre⟩
  have h0 := (stripMap_eq_neg_one_iff hre).1 h
  exact Prod.ext (by simpa using congrArg Complex.re h0) (by simpa using congrArg Complex.im h0)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {P : Type*}

/-- The coefficient of `∂ξ/∂t` in a chart family, for families over the triangle with
parameters. -/
def triangleLead (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : TR.LeadCoeff d P :=
  fun x z => GLUB.chartA Φ (fun _ => J z.1 (trianglePoint x)) (x, z.2)

/-- The term of order zero in a chart family, for families over the triangle with parameters. -/
def triangleZero (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : TR.ZeroCoeff d P :=
  fun x z => GLUB.chartB Φ (fun _ => J z.1 (trianglePoint x)) (x, z.2)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}

/-- A point at which the equation on the punctured strip holds and its derivative in the section
is onto. -/
def Punctured.IsRegularZero [NormedAddCommGroup P] [NormedSpace ℝ P] (a : TR.LeadCoeff d P)
    (b : TR.ZeroCoeff d P) (z : P × Punctured.PuncturedSections d hC p) : Prop :=
  Punctured.puncturedMap a b z = 0 ∧ Function.Surjective
    ((fderiv ℝ (Punctured.puncturedMap a b) z).comp
      (ContinuousLinearMap.inr ℝ P (Punctured.PuncturedSections d hC p)))

/-- The triangle `u` with vertices `x`, `y`, `v` is regular for the family `J`: in some chart
family it is a section at which the linearised equation is onto `L^p`. -/
def IsRegularTriangle (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (Tα Tβ Tγ : Set X) (x y v : X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R ∧
    ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) u ∧
        Punctured.IsRegularZero (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ)

variable {Q : Type*}

/-- At a fixed parameter the equation of a family is that of the constant family. -/
theorem puncturedMap_const (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (c : P) (c' : Q)
    (ξ : Punctured.PuncturedSections d hC p) :
    Punctured.puncturedMap (triangleLead Φ fun _ : Q => J c) (triangleZero Φ fun _ : Q => J c)
        (c', ξ) = Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J) (c, ξ) :=
  rfl

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Where both equations are differentiable the derivative in the sections of a family at the
parameter `c` is that of the constant family at `c`. -/
theorem fderiv_puncturedMap_const (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (c : P) (c' : Q)
    (ξ : Punctured.PuncturedSections d hC p)
    (h : DifferentiableAt ℝ
      (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J)) (c, ξ))
    (h' : DifferentiableAt ℝ (Punctured.puncturedMap (triangleLead Φ fun _ : Q => J c)
      (triangleZero Φ fun _ : Q => J c)) (c', ξ)) :
    (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ fun _ : Q => J c)
        (triangleZero Φ fun _ : Q => J c)) (c', ξ)).comp
        (ContinuousLinearMap.inr ℝ Q (Punctured.PuncturedSections d hC p)) =
      (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J)) (c, ξ)).comp
        (ContinuousLinearMap.inr ℝ P (Punctured.PuncturedSections d hC p)) :=
  (h'.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c' ξ)).unique
    ((h.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c ξ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl))

/-- A regular zero of a family in a chart makes the triangle of its section regular. -/
theorem isRegularTriangle_of_family {Tα Tβ Tγ : Set X} {x y v : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {c : P}
    {ξ : Punctured.PuncturedSections d isSpaced_zero p} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hreg : Punctured.IsRegularZero (triangleLead Φ J) (triangleZero Φ J) (c, ξ))
    (h : DifferentiableAt ℝ
      (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J)) (c, ξ))
    (h' : DifferentiableAt ℝ
      (Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J c)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J c))
      ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) :
    IsRegularTriangle p (J c) Tα Tβ Tγ x y v u := by
  refine ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hu, ?_, ?_⟩
  · rw [puncturedMap_const]
    exact hreg.1
  · rw [fderiv_puncturedMap_const Φ J c 0 ξ h h']
    exact hreg.2

end FloerAnalysis

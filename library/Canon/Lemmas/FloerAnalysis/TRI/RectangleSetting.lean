/-
Holomorphic rectangles of families over rectangles in chart families, and what transversality for
them uses from elsewhere.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandEquation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Rectangles of families in chart families

Rectangles of heights near `h` are sections of a chart family along the strip without the
punctures of heights `0` and `h`, by the translation in a band.  A rectangle is regular, the
height being free, when at one of its sections the derivative of this equation in the height and
the section is onto and its part in the section is Fredholm of the index of the class.
Transversality uses from elsewhere that every rectangle has a chart family, that chart families
give coefficients for smooth families of families, that the linearisation at a fixed height is
Fredholm of the index of the class, and that rectangles near one of a piece at which that
derivative is Fredholm have near sections.
Heights below a fifth are treated after a turn, so all of this is asked from a fifth on, and of
the families with coordinates moved at all four vertices, which the turn preserves.

## Main definitions

* `FloerAnalysis.IsSmoothRectangle`, `FloerAnalysis.IsBandSection`: rectangles and their sections.
* `FloerAnalysis.IsRegularRectangle`: regularity with a free height.
* `FloerAnalysis.IsSmoothRectangleFamilies`: smooth families of families over rectangles.
* `FloerAnalysis.HasRectangleCharts`, `FloerAnalysis.HasRectangleCoefficients`,
  `FloerAnalysis.HasRectangleFredholmIndex`, `FloerAnalysis.HasNearbyRectangleSections`: the four
  properties.
* `FloerAnalysis.RectangleDirections`: directions of perturbation of a space of families.

## Main results

* `FloerAnalysis.IsMovedRectangleFamily.isSmoothRectangleFamilies`: one family is a smooth family
  of families.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The heights `0` and `h` are spaced when `h` is at least a fifth. -/
theorem isSpaced_pair {h : ℝ} (hh : 1 / 5 ≤ h) : IsSpaced ({0, h} : Finset ℝ) := by
  intro a ha b hb hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · rw [zero_sub, abs_neg]
    exact hh.trans (le_abs_self _)
  · rw [sub_zero]
    exact hh.trans (le_abs_self _)
  · exact absurd rfl hne

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- `u` is the section `ξ` of the chart family at the height `h`, moved by `δ`: it is a rectangle
of height `h + δ` read through the translation in the band. -/
def IsBandSection (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ δ : ℝ)
    (ξ : ℝ × ℝ → Fin d → ℂ) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  (∃ r < ρ, ∀ p ∈ rectangleStrip h, ‖ξ p‖ ≤ r) ∧
    ∀ p ∈ rectangleStrip h, stripForm u (bandPoint h δ p) = Φ (p, ξ p)

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Without translation it is a section of the rectangle. -/
theorem isBandSection_zero {h : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ : ℝ}
    {ξ : ℝ × ℝ → Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, X)} :
    IsBandSection h Φ ρ 0 ξ u ↔ IsRectangleSection h Φ ρ ξ u := by
  simp [IsBandSection, IsRectangleSection]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A holomorphic rectangle of height `h` of the family `J` over rectangles, with its vertices. -/
def IsSmoothRectangle (Ta Tb Tc Td : Set X)
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    (x y z v : X) (h : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  0 < h ∧ BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u ∧
    IsHolomorphicRectangle Ta Tb Tc Td h (fun ζ => J (h, ζ)) (diskExtension u)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A point of a space of rectangles is a smooth rectangle. -/
theorem isSmoothRectangle_of_mem {Ta Tb Tc Td : Set X} {x y z v : X}
    {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {R : RectangleClass Ta Tb Tc Td x y z v} {q : ℝ × C(closedBall (0 : ℂ) 1, X)}
    (hq : q ∈ rectangleModuli J R) : IsSmoothRectangle Ta Tb Tc Td J x y z v q.1 q.2 :=
  let ⟨hh, hu, hf, _⟩ := hq
  ⟨hh, hu, hf⟩

end General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b c e : Fin d → Circle → S)

/-- The rectangle `q` is regular for the family `J` with free height: at one of its sections the
derivative of the equation in the height and the section is onto, and its part in the section is
Fredholm with the index of the class. -/
def IsRegularRectangle (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : RectangleFields S d)
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop :=
  ∃ (x y z v : SymmetricProductSpace S d) (h δ : ℝ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ)
    (hC : IsSpaced ({0, h} : Finset ℝ)) (ξ : Punctured.PuncturedSections d hC p),
    IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v q.1 q.2 ∧
    IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R ∧
    q.1 = h + δ ∧ 1 / 5 ≤ h ∧ |δ| < bandRadius h ∧ IsBandSection h Φ ρ δ (Punctured.rep ξ) q.2 ∧
    rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, δ), ξ) = 0 ∧
    Function.Surjective (fderiv ℝ (rectangleEquation h Φ
      fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, δ), ξ) :
        (EuclideanSpace ℝ (Fin 0) × ℝ) × Punctured.PuncturedSections d hC p →L[ℝ] _) ∧
    ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, δ), ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
        (Punctured.PuncturedSections d hC p))).IsFredholm ∧
    ∀ (hh : 0 < q.1)
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * q.1)) (torus fun k => range (a k))
        (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
        x y z v) q.2) (μ : ℤ),
      Polygon.IsRectangleClassIndex a b c e (rectangleClassAt (tanh_heights hh) q.2 hu) μ →
      ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, δ), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
          (Punctured.PuncturedSections d hC p))).toLinearMap.index = μ

variable (V : Set (SymmetricProductSpace S d))
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
  (P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
  (σ : Fin 4 → ℝ → ℝ)

/-- Families over rectangles with the paths `P` at the vertices and translations `σ`, smooth in a
parameter in `U`, with discs about the vertices that do not depend on it. -/
def IsSmoothRectangleFamilies {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (J : EuclideanSpace ℝ (Fin m) → RectangleFields S d) : Prop :=
  (∀ r ∈ U, IsMovedRectangleFamily V g P σ (J r)) ∧
    (∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin m) × ((ℝ × ℂ) × (Fin d → ℂ)) =>
        PathCoefficients.coefficients (fun _ => J q.1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (rectangleDomain ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) ∧
    ∀ l u : ℝ, 0 < l → ∃ ε > 0, ∀ r ∈ U, ∀ h ∈ Icc l u, ∀ (k : Fin 4) (w : ℂ),
      (h, w) ∈ rectangleDomain → ‖w - rectangleCorner h k‖ < ε →
        J r (h, w) = P k (movedAbscissa σ h k w)

variable {V g P σ} in
/-- One family is a smooth family of families with idle parameters. -/
theorem IsMovedRectangleFamily.isSmoothRectangleFamilies {J : RectangleFields S d}
    (hJ : IsMovedRectangleFamily V g P σ J) (m : ℕ) :
    IsSmoothRectangleFamilies V g P σ (univ : Set (EuclideanSpace ℝ (Fin m))) fun _ => J :=
  ⟨fun _ _ => hJ, fun x₀ => (contDiffOn_coefficients_family hJ.smooth x₀).comp
    contDiff_snd.contDiffOn fun _ hq => hq.2, fun l u hl =>
    (hJ.corners l u hl).imp fun _ hε => ⟨hε.1, fun _ _ => hε.2⟩⟩

/-- Every rectangle of height at least a fifth is a section of some chart family. -/
def HasRectangleCharts (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (J : RectangleFields S d), IsMovedRectangleFamily V g P σ J →
    ∀ (x y z v : SymmetricProductSpace S d) (h : ℝ) (hh : 1 / 5 ≤ h)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
    IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v h u →
    ∃ Φ Ψ V₀ W₀ ρ R, IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R ∧
      ∃ ξ : Punctured.PuncturedSections d (isSpaced_pair hh) p,
        IsRectangleSection h Φ ρ (Punctured.rep ξ) u

/-- In a chart family every smooth family of families gives coefficients of the equation of the
nearby heights. -/
def HasRectangleCoefficients : Prop :=
  ∀ (x y z v : SymmetricProductSpace S d) (h : ℝ), 1 / 5 ≤ h →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R →
      ∀ {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
        (J : EuclideanSpace ℝ (Fin m) → RectangleFields S d), IsOpen U →
        IsSmoothRectangleFamilies V g P σ U J →
        ∃ R', Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ)
          (U ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R' (rectangleLead h Φ J) (rectangleZero h Φ J)

/-- In every chart family the linearisation at a rectangle of fixed height is Fredholm, and its
index is that of the class. -/
def HasRectangleFredholmIndex (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (J : RectangleFields S d), IsMovedRectangleFamily V g P σ J →
    ∀ (x y z v : SymmetricProductSpace S d) (h : ℝ) (hC : IsSpaced ({0, h} : Finset ℝ))
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)), 1 / 5 ≤ h →
    IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v h u →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R →
      ∀ ξ : Punctured.PuncturedSections d hC p, IsRectangleSection h Φ ρ (Punctured.rep ξ) u →
        ((fderiv ℝ (Punctured.puncturedMap
            (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (h, w))
            (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (h, w))) (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (Punctured.PuncturedSections d hC p))).IsFredholm ∧
        ∀ (hh : 0 < h)
          (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus fun k => range (a k))
            (torus fun k => range (b k)) (torus fun k => range (c k))
            (torus fun k => range (e k)) x y z v) u) (μ : ℤ),
          Polygon.IsRectangleClassIndex a b c e (rectangleClassAt (tanh_heights hh) u hu) μ →
          ((fderiv ℝ (Punctured.puncturedMap
              (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (h, w))
              (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (h, w))) (0, ξ)).comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
              (Punctured.PuncturedSections d hC p))).toLinearMap.index = μ

/-- Near a rectangle of a piece that is a section at a translation `δ₀` in a chart family, with
Fredholm derivative of the equation in the section there, the rectangles of the piece of nearby
families are zeros of the equation at their own height and near this section. -/
def HasNearbyRectangleSections (p : ℝ≥0∞) [Fact (1 ≤ p)] {𝒥 : Type*} [TopologicalSpace 𝒥]
    (fam : 𝒥 → RectangleFields S d)
    (piece : 𝒥 → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))) : Prop :=
  ∀ (J : 𝒥) (x y z v : SymmetricProductSpace S d) (h δ₀ : ℝ) (hC : IsSpaced ({0, h} : Finset ℝ))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)), (h + δ₀, u) ∈ piece J →
    1 / 5 ≤ h → |δ₀| < bandRadius h →
    IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) (fam J) x y z v (h + δ₀) u →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R →
      ∀ ξ₀ : Punctured.PuncturedSections d hC p, IsBandSection h Φ ρ δ₀ (Punctured.rep ξ₀) u →
        ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam J)
          ((0, δ₀), ξ₀)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
            (Punctured.PuncturedSections d hC p))).IsFredholm →
        ∀ O ∈ 𝓝 (δ₀, ξ₀),
        ∀ᶠ q : 𝒥 × (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) in
            𝓝 (J, (h + δ₀, u)),
          q.2 ∈ piece q.1 →
          IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
            (torus fun k => range (c k)) (torus fun k => range (e k)) (fam q.1) x y z v
            q.2.1 q.2.2 →
          ∃ ξ : Punctured.PuncturedSections d hC p, (q.2.1 - h, ξ) ∈ O ∧
            IsBandSection h Φ ρ (q.2.1 - h) (Punctured.rep ξ) q.2.2 ∧
            rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam q.1)
              ((0, q.2.1 - h), ξ) = 0

/-- Directions of perturbation in a space `𝒥` of families over rectangles: a cut off function on
the rectangles supported in `O` and a field zero on `V`, with families in finitely many of them
through every member, of derivative `∑ rᵢ ψᵢ [Yᵢ, J]`.  At each height every such pair is one. -/
structure RectangleDirections {𝒥 : Type*} [TopologicalSpace 𝒥] (fam : 𝒥 → RectangleFields S d)
    (O : Set (ℝ × ℂ)) where
  /-- The type of directions. -/
  Direction : Type*
  /-- The cut off function of a direction. -/
  cutoff : Direction → ℝ × ℂ → ℝ
  /-- The field of a direction. -/
  field : Direction → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)
  /-- The family in given directions. -/
  family : 𝒥 → ∀ {m : ℕ}, (Fin m → Direction) → EuclideanSpace ℝ (Fin m) → 𝒥
  /-- It passes through the given member. -/
  family_zero : ∀ J {m : ℕ} (y : Fin m → Direction), family J y 0 = J
  /-- It is continuous there. -/
  continuousAt_family : ∀ J {m : ℕ} (y : Fin m → Direction), ContinuousAt (family J y) 0
  /-- Near the member it is a smooth family of families. -/
  smooth : ∀ J {m : ℕ} (y : Fin m → Direction), ∃ U, IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin m)) ∈ U ∧
    IsSmoothRectangleFamilies V g P σ U fun r => fam (family J y r)
  /-- Its derivative is the combination of the commutators. -/
  hasDerivAt : ∀ J {m : ℕ} (y : Fin m → Direction) (x₀ : SymmetricProductSpace S d)
    (q : (ℝ × ℂ) × (Fin d → ℂ)),
    q ∈ rectangleDomain ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
    ∀ r : EuclideanSpace ℝ (Fin m),
      HasDerivAt (fun t : ℝ =>
          PathCoefficients.coefficients (fun _ => fam (family J y (t • r)) q.1) x₀ (0, q.2))
        (∑ i, (r i * cutoff (y i) q.1) •
          ((PathCoefficients.coefficients (field (y i)) x₀ (0, q.2)).comp
              (PathCoefficients.coefficients (fun _ => fam J q.1) x₀ (0, q.2)) -
            (PathCoefficients.coefficients (fun _ => fam J q.1) x₀ (0, q.2)).comp
              (PathCoefficients.coefficients (field (y i)) x₀ (0, q.2)))) 0
  /-- Every pair at a height is one of a direction. -/
  exists_direction : ∀ (h : ℝ) (ψ : ℂ → ℝ)
    (Y : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
    ContDiff ℝ ∞ ψ → (∀ w, ψ w ∈ Icc (0 : ℝ) 1) → HasCompactSupport ψ →
    tsupport ψ ⊆ {w | w ∈ ball (0 : ℂ) 1 ∧ (h, w) ∈ O} →
    (∀ x₀, ContDiffOn ℝ ∞ (PathCoefficients.coefficients Y x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) →
    (∀ x ∈ V, Y 0 x = 0) →
    ∃ y, (∀ w ∈ ball (0 : ℂ) 1, cutoff y (h, w) = ψ w) ∧ field y = Y

end FloerAnalysis

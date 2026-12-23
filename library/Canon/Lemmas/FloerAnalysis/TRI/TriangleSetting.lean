/-
Holomorphic triangles of families over the triangle in chart families, and the families in given
directions of perturbation.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TRI.PerturbedFamily
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Triangles of families over the triangle in chart families

The families over the triangle with given paths at the vertices and corner size, their triangles
that are smooth off the vertices, and the four properties that transversality for triangles uses
from elsewhere: every triangle has a chart family, a chart family and a smooth family of families
give coefficients of the equation, the linearisation is Fredholm, and nearby triangles of a piece
are nearby sections.  A direction of perturbation is a cut off function on the disc off the ends
with a field of endomorphisms zero on `V`; finitely many directions give a family of families
through a given one with derivative `∑ cᵢ ψᵢ [Yᵢ, J]`.

## Main definitions and results

* `FloerAnalysis.IsSmoothTriangle`, `FloerAnalysis.IsRegularPieceTriangle`: the triangles.
* `FloerAnalysis.HasTriangleCharts`, `FloerAnalysis.HasTriangleCoefficients`,
  `FloerAnalysis.HasTriangleFredholm`, `FloerAnalysis.HasNearbySections`: the four properties.
* `FloerAnalysis.TriangleDirection`, `FloerAnalysis.triangleDirectionFamily`: the directions and
  the family, with `FloerAnalysis.triangleDirectionFamily_spec`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- A triangle between `x`, `y` and `v` of the family `J`, smooth off the vertices. -/
def IsSmoothTriangle (Tα Tβ Tγ : Set X)
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p) (x y v : X)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  IsWhitneyTriangle Tα Tβ Tγ x y v u ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle ∧
    ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z Complex.I =
      J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ))

end General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The families over the triangle with the paths `Jab`, `Jbc`, `Jac` at the vertices and corner
size `T`. -/
abbrev TriangleFamilySpace (a b c : Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ) :=
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
    IsTriangleFamily a b c B V g Jab Jbc Jac T J}

variable (a b c : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
  (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)

/-- The triangle `u` is one of the three tori and is regular for the family `J`. -/
def IsRegularPieceTriangle (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop :=
  ∃ x y v, IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u ∧
    IsRegularTriangle p J (torus a) (torus b) (torus c) x y v u

/-- Every triangle is a section of some chart family. -/
def HasTriangleCharts (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) (x y v : SymmetricProductSpace S d)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
    IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u →
    ∃ Φ Ψ V₀ W₀ ρ R, IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R ∧
      ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u

/-- In a chart family every smooth family of families gives coefficients of the equation. -/
def HasTriangleCoefficients : Prop :=
  ∀ (x y v : SymmetricProductSpace S d) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
    IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R →
    ∀ {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
      (F : EuclideanSpace ℝ (Fin m) → TriangleFamilySpace a b c B V g Jab Jbc Jac T), IsOpen U →
      (∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin m) × (ℂ × (Fin d → ℂ)) =>
          coefficients (fun _ => (F q.1).1 q.2.1) x₀ (0, q.2.2))
        (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) →
      ∃ R', Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ R'
        (triangleLead Φ fun c => (F c).1) (triangleZero Φ fun c => (F c).1)

/-- In every chart family the linearisation at a triangle is Fredholm. -/
def HasTriangleFredholm (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) (x y v : SymmetricProductSpace S d)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
    IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R →
      ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u →
        ((fderiv ℝ (Punctured.puncturedMap
            (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)) (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (Punctured.PuncturedSections d isSpaced_zero p))).IsFredholm

/-- Near a triangle of a piece the triangles of the piece of nearby families are, in its chart
family, zeros of the equation near its section. -/
def HasNearbySections (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (piece : TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop :=
  ∀ (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) (x y v : SymmetricProductSpace S d)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
    u ∈ piece J → IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R →
      ∀ ξ₀ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ₀) u → ∀ O ∈ 𝓝 ξ₀,
        ∀ᶠ q : TriangleFamilySpace a b c B V g Jab Jbc Jac T ×
            C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) in 𝓝 (J, u),
          q.2 ∈ piece q.1 → IsSmoothTriangle (torus a) (torus b) (torus c) q.1.1 x y v q.2 →
            ∃ ξ ∈ O, IsTriangleSection Φ ρ (Punctured.rep ξ) q.2 ∧
              Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => q.1.1)
                (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => q.1.1) (0, ξ) = 0

/-- A direction of perturbation of families over the triangle with corner size `T`: a cut off
function on the punctured triangle off the ends and a field zero on `V`. -/
structure TriangleDirection where
  /-- The cut off function. -/
  cutoff : ℂ → ℝ
  /-- The field. -/
  field : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)
  /-- The field is smooth in every chart. -/
  contDiffOn_field : ∀ x₀, ContDiffOn ℝ ∞ (coefficients field x₀)
    (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
  /-- The field is zero on `V`. -/
  field_eq_zero : ∀ x ∈ V, field 0 x = 0
  /-- The cut off function is smooth. -/
  contDiff_cutoff : ContDiff ℝ ∞ cutoff
  /-- The cut off function takes values in the unit interval. -/
  cutoff_mem : ∀ z, cutoff z ∈ Icc (0 : ℝ) 1
  /-- The cut off function has compact support. -/
  hasCompactSupport : HasCompactSupport cutoff
  /-- The support lies in the punctured triangle. -/
  tsupport_subset : tsupport cutoff ⊆ puncturedTriangle
  /-- The cut off function vanishes on the ends. -/
  cutoff_eq_zero : ∀ z ∈ puncturedTriangle,
    z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T → cutoff z = 0

variable [CompactSpace S] {a b c B V g Jab Jbc Jac T}

/-- Through every family there is a family in given directions. -/
theorem exists_triangleDirectionFamily (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T)
    {m : ℕ} (y : Fin m → TriangleDirection V T) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (F : EuclideanSpace ℝ (Fin m) → TriangleFamilySpace a b c B V g Jab Jbc Jac T),
      IsOpen U ∧ 0 ∈ U ∧ F 0 = J ∧ ContinuousAt F 0 ∧
      (∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin m) × (ℂ × (Fin d → ℂ)) =>
          coefficients (fun _ => (F q.1).1 q.2.1) x₀ (0, q.2.2))
        (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) ∧
      ∀ (x₀ : SymmetricProductSpace S d) (q : ℂ × (Fin d → ℂ)),
        q ∈ puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
        ∀ r : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun t : ℝ => coefficients (fun _ => (F (t • r)).1 q.1) x₀ (0, q.2))
            (∑ i, (r i * (y i).cutoff q.1) • ((coefficients (y i).field x₀ (0, q.2)).comp
                (coefficients (fun _ => J.1 q.1) x₀ (0, q.2)) -
              (coefficients (fun _ => J.1 q.1) x₀ (0, q.2)).comp
                (coefficients (y i).field x₀ (0, q.2)))) 0 := by
  classical
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨U, Jt, hU, hU0, h0, hc, hfam, hsm, hder⟩ :=
    exists_perturbedFamily (ι := Fin m) J.2 (fun i => (y i).contDiffOn_field)
      (fun i => (y i).field_eq_zero) (fun i => (y i).contDiff_cutoff)
      (fun i => (y i).cutoff_mem) (fun i => (y i).hasCompactSupport)
      (fun i => (y i).tsupport_subset) (fun i => (y i).cutoff_eq_zero)
  set e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  set U' : Set (EuclideanSpace ℝ (Fin m)) := e ⁻¹' U
  set F : EuclideanSpace ℝ (Fin m) → TriangleFamilySpace a b c B V g Jab Jbc Jac T := fun r =>
    if h : e r ∈ U then ⟨Jt (e r), hfam _ h⟩ else J
  have hU' : IsOpen U' := hU.preimage e.continuous
  have h0' : (0 : EuclideanSpace ℝ (Fin m)) ∈ U' := by simpa [U'] using hU0
  have hF : ∀ r ∈ U', (F r).1 = Jt (e r) := fun r hr => by
    simp only [F, dif_pos (show e r ∈ U from hr)]
  refine ⟨U', F, hU', h0', Subtype.ext ?_, ?_, fun x₀ => ?_, fun x₀ q hq r => ?_⟩
  · rw [hF 0 h0', map_zero, h0]
  · refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
    refine (((hc.continuousAt (hU.mem_nhds hU0)).comp_of_eq e.continuous.continuousAt
      (map_zero e)).congr ?_)
    filter_upwards [hU'.mem_nhds h0'] with r hr
    exact (hF r hr).symm
  · have hmap : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × (ℂ × (Fin d → ℂ)) =>
        (e q.1, q.2) := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
    refine ((hsm x₀).comp hmap.contDiffOn fun q hq => ⟨hq.1, hq.2⟩).congr fun q hq => ?_
    simp only [Function.comp_apply, hF q.1 hq.1]
  · refine (hder x₀ q hq (e r)).congr_of_eventuallyEq ?_
    have ht : ∀ᶠ t : ℝ in 𝓝 0, t • r ∈ U' :=
      (continuous_id.smul continuous_const).continuousAt.eventually_mem
        (hU'.mem_nhds (by simpa using h0'))
    filter_upwards [ht] with t ht
    rw [hF _ ht, map_smul]

/-- The open set of parameters of the family in given directions. -/
def triangleDirectionDomain (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) {m : ℕ}
    (y : Fin m → TriangleDirection V T) : Set (EuclideanSpace ℝ (Fin m)) :=
  (exists_triangleDirectionFamily J y).choose

/-- The family in given directions through a family. -/
def triangleDirectionFamily (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) {m : ℕ}
    (y : Fin m → TriangleDirection V T) :
    EuclideanSpace ℝ (Fin m) → TriangleFamilySpace a b c B V g Jab Jbc Jac T :=
  (exists_triangleDirectionFamily J y).choose_spec.choose

/-- The properties of the family in given directions. -/
theorem triangleDirectionFamily_spec (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T)
    {m : ℕ} (y : Fin m → TriangleDirection V T) :
    IsOpen (triangleDirectionDomain J y) ∧ 0 ∈ triangleDirectionDomain J y ∧
      triangleDirectionFamily J y 0 = J ∧ ContinuousAt (triangleDirectionFamily J y) 0 ∧
      (∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin m) × (ℂ × (Fin d → ℂ)) =>
          coefficients (fun _ => (triangleDirectionFamily J y q.1).1 q.2.1) x₀ (0, q.2.2))
        (triangleDirectionDomain J y ×ˢ
          (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) ∧
      ∀ (x₀ : SymmetricProductSpace S d) (q : ℂ × (Fin d → ℂ)),
        q ∈ puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
        ∀ r : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun t : ℝ =>
              coefficients (fun _ => (triangleDirectionFamily J y (t • r)).1 q.1) x₀ (0, q.2))
            (∑ i, (r i * (y i).cutoff q.1) • ((coefficients (y i).field x₀ (0, q.2)).comp
                (coefficients (fun _ => J.1 q.1) x₀ (0, q.2)) -
              (coefficients (fun _ => J.1 q.1) x₀ (0, q.2)).comp
                (coefficients (y i).field x₀ (0, q.2)))) 0 :=
  (exists_triangleDirectionFamily J y).choose_spec.choose_spec

end FloerAnalysis

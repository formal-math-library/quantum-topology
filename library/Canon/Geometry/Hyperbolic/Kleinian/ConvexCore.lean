import Mathlib.Analysis.Convex.Hull
import Canon.Geometry.Hyperbolic.Kleinian.Basic


noncomputable section

open Topology Matrix

namespace Hyperboloid

variable {n : ℕ}

def IsConvexSet (C : Set (Fin (n + 1) → ℝ)) : Prop :=
  C ⊆ upperSheet n ∧ Convex ℝ (kleinProjection '' C)

def retractionGauge (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - inner ℝ x y) ^ 2 / (1 - ‖y‖ ^ 2)

def nearestPointRetraction (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  open Classical in
  if x ∈ C then x else Classical.epsilon fun y => y ∈ C ∧ ((C ∩ Metric.ball 0 1).Nonempty →
    y ∈ Metric.ball 0 1 ∧ ∀ z ∈ C ∩ Metric.ball 0 1, retractionGauge x y ≤ retractionGauge x z)

variable (n) {M : Type*} [MetricSpace M]

def IsIsometricChart (f : M → Fin (n + 1) → ℝ) (U : Set M) : Prop :=
  Set.MapsTo f U (upperSheet n) ∧ ∀ a ∈ U, ∀ b ∈ U, hyperbolicDist (f a) (f b) = dist a b

variable (M) in
def manifoldBoundary : Set M :=
  {x | ∀ U ∈ 𝓝 x, ∀ f, IsIsometricChart n f U →
    kleinProjection (f x) ∉ interior ((kleinProjection ∘ f) '' U)}

def _root_.Path.IsGeodesicArc {x y : M} (γ : Path x y) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t : unitInterval, ∃ ε > 0, ∀ s u : unitInterval, dist s t < ε →
    dist u t < ε → dist (γ s) (γ u) = L * dist s u

variable (M)

def IsConvexManifold : Prop :=
  (∀ x : M, ∃ U ∈ 𝓝 x, ∃ f, IsIsometricChart n f U ∧ IsConvexSet (f '' U) ∧
    (interior ((kleinProjection ∘ f) '' U)).Nonempty) ∧
  (∀ x y : M, Joined x y → ∀ ε > 0, ∃ z, Joined x z ∧ dist x z ≤ dist x y / 2 + ε ∧
    dist z y ≤ dist x y / 2 + ε) ∧
  (∀ x : M, IsComplete (pathComponent x)) ∧
  ∀ (x y : M) (p : Path x y), ∃ q : Path x y, q.IsGeodesicArc ∧ p.Homotopic q

def IsLocallyConvexManifold : Prop :=
  ∀ x : M, ∃ U ∈ 𝓝 x, ∃ f, IsIsometricChart n f U ∧ IsConvexSet (f '' U) ∧
    (interior ((kleinProjection ∘ f) '' U)).Nonempty

def IsStrictlyConvexManifold : Prop :=
  IsConvexManifold n M ∧ ∀ (x y : M) (γ : Path x y), γ.IsGeodesicArc → (∃ t, γ t ≠ x) →
    ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∉ manifoldBoundary n M

def convexCore : Set M :=
  ⋂₀ {M' | (∃ k, IsConvexManifold k M') ∧ (∀ x : M, ∃ y ∈ M', Joined x y) ∧
    (∀ y y' : M', Joined (y : M) y' → Joined y y') ∧
    ∀ y : M', Function.Bijective (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y)}

variable {n}

abbrev ProjQuotient (Γ : Subgroup (isometryGroup n)) (S : Set (Fin (n + 1) → ℝ)) : Type :=
  Quot fun v w : S => ∃ γ ∈ Γ, ∃ c : ℝ, c ≠ 0 ∧
    ((γ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v.1 = c • w.1

def kleinianCone (Γ : Subgroup (isometryGroup n)) : Set (Fin (n + 1) → ℝ) :=
  {v | minkowskiForm v v < 0 ∨
    (v ≠ 0 ∧ minkowskiForm v v = 0 ∧ kleinProjection v ∈ domainOfDiscontinuity Γ)}

def dualPlaneCone (Γ : Subgroup (isometryGroup n)) : Set (Fin (n + 1) → ℝ) :=
  {v | 0 < minkowskiForm v v ∧ ∀ w, w ≠ 0 → minkowskiForm w w = 0 → minkowskiForm v w = 0 →
    kleinProjection w ∈ domainOfDiscontinuity Γ}

abbrev ProjectiveKleinianManifold (Γ : Subgroup (isometryGroup n)) : Type :=
  ProjQuotient Γ (kleinianCone Γ ∪ dualPlaneCone Γ)

end Hyperboloid

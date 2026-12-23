/-
Sequences of closed sets in a symplectisation that are thick curves near a point.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic

/-!
# Thick curves in a symplectisation

Near a point of a symplectisation the almost complex structure is read in coordinates of `ℂ × ℂ`.
A sequence of closed sets with intersection numbers is a sequence of thick curves there if the
numbers are the integrals of closed two-forms that are nearly positive.

## Main definitions

* `EmbeddedContact.IsBox X W Φ J₀`: coordinates on `W` in which the structure `X` is `J₀`.
* `EmbeddedContact.IsThickAt X Z c a x`: these sequences.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The differential of a map of `ℂ × ℂ` to the product of the line with a three-manifold. -/
def boxDeriv (Φ : ℂ × ℂ → ℝ × M) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ × Space :=
  (fderiv ℝ (fun q => (Φ q).1) p).prod
    (show ℂ × ℂ →L[ℝ] Space from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p)

variable [IsManifold (𝓡 3) ∞ M] (X : M → ℝ × Space →L[ℝ] ℝ × Space)

/-- The map `Φ` of the open set `W` gives coordinates in which the structure `X` is `J₀`. -/
structure IsBox (W : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × M) (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W
  injOn : InjOn Φ W
  injective_boxDeriv (p : ℂ × ℂ) (hp : p ∈ W) : Function.Injective (boxDeriv Φ p)
  contDiffOn : ContDiffOn ℝ ∞ J₀ W
  boxDeriv_apply (p : ℂ × ℂ) (hp : p ∈ W) (u : ℂ × ℂ) :
    boxDeriv Φ p (J₀ p u) = X (Φ p).2 (boxDeriv Φ p u)

/-- Near the point `x` the sets `Z n`, moved down by `a n`, lie in thick curves of width `ε n` for
structures that tend to `X`, the widths tend to zero, and the numbers `c n` of intersections with
discs are the integrals of the two-forms `τ n`. -/
def IsThickAt (Z : ℕ → Set (ℝ × M)) (c : ℕ → (ℂ → ℝ × M) → ℤ) (a : ℕ → ℝ) (x : ℝ × M) : Prop :=
  ∃ (K : ℝ) (ε : ℕ → ℝ) (Φ : ℂ × ℂ → ℝ × M) (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (J' : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Z' : ℕ → Set (ℂ × ℂ))
    (τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ),
    IsBox X (ball 0 1) Φ J₀ ∧ Φ 0 = x ∧ (∀ u, J₀ 0 u = Complex.I • u) ∧ (∀ n, 0 < ε n) ∧
    Tendsto ε atTop (𝓝 0) ∧ TendstoUniformlyOn J' J₀ atTop (ball 0 1) ∧
    ∀ᶠ n in atTop, IsNearlyStandard (J' n) K (ball 0 1) ∧
      (∀ p ∈ ball 0 1, raise (a n) (Φ p) ∈ Z n → p ∈ Z' n) ∧
      IsThickCurve (J' n) K (ε n) (ball 0 1) (Z' n) (τ n) ∧
      ∫ p in ball 0 1, ‖τ n p‖ ≤ K ∧
      ∀ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) (ball 0 1) →
        ∀ D' : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D' →
          EqOn D' (Φ ∘ D) (closedBall 0 1) → (∀ z, ‖z‖ = 1 → D z ∉ Z' n) →
            c n (fun z => raise (a n) (D' z)) =
              ∫ z in ball 0 1, τ n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z Complex.I]

end EmbeddedContact

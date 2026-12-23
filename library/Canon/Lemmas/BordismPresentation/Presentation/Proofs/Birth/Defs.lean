/-
Inserted births, cancelling pairs and paths of Morse functions on a bordism.
-/
import Canon.Lemmas.BordismPresentation.Generation.Morse.Existence
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Chart
import Canon.Surface.CrossOnce

/-!
# Births on a bordism

A birth inserted in a chart turns a function without critical points on a band of values into
one with two, a cancelling pair.  These are the vocabulary between generic paths and the value
of surgery at a birth.

## Main definitions

* `BordismPresentation.IsBirthOn I G G' s s' α c η ψ`: in the chart `ψ` the function `G'` is `G`
  with a birth inserted, and neither has other critical values in the band `[c - η, c + η]`.
* `BordismPresentation.IsCancellingPair I G G' p q c η k`: `G'` has a pair of critical points of
  indices `k`, `k + 1` in a band in which `G` has none, with discs whose boundaries cross once.
* `BordismPresentation.IsMorsePath W a b f g`: a path of Morse functions from `f` to `g`.
* `BordismPresentation.MorseJoined W a b f g`: a chain of such paths, in either direction.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Canon.BirthModel BordismB

noncomputable section

namespace BordismPresentation

section Manifold

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ Space H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In the chart `ψ`, `G'` is `G` with a birth of the signs `s`, `s'` inserted, both rescaled by
`α` and raised by `c`; the values on the chart lie in the band of half width `η` around `c`, and
outside the chart neither function has a critical value in the band. -/
structure IsBirthOn (G G' : M → ℝ) (s s' α c η : ℝ) (ψ : OpenPartialHomeomorph M Space) :
    Prop where
  /-- The first sign. -/
  sq : s ^ 2 = 1
  /-- The second sign. -/
  sq' : s' ^ 2 = 1
  /-- The scale is positive. -/
  scale_pos : 0 < α
  /-- The chart is smooth. -/
  isSmoothChart : IsSmoothChart I ψ
  /-- The chart contains the support of the change. -/
  closedBall_subset : closedBall 0 128 ⊆ ψ.target
  /-- In the chart the first function is the model without critical points. -/
  eq_flat : ∀ x ∈ ψ.source, G x = α * flat s s' (ψ x) + c
  /-- In the chart the second function is the model with a birth. -/
  eq_height : ∀ x ∈ ψ.source, G' x = α * height s s' 0 (ψ x) + c
  /-- Outside the chart the two functions agree. -/
  eq_outside : ∀ x ∉ ψ.source, G' x = G x
  /-- The values on the chart lie in the band. -/
  mem_band : ∀ x ∈ ψ.source, G x ∈ Ioo (c - η) (c + η) ∧ G' x ∈ Ioo (c - η) (c + η)
  /-- Outside the chart there is no critical value in the band. -/
  regular_outside : ∀ x ∉ ψ.source, G x ∈ Icc (c - η) (c + η) →
    ¬Manifold.IsCriticalPoint I G x

/-- `G` has no critical value in the band around `c`, `G'` two critical points `p` and `q` there,
below and above `c`, of indices `k` and `k + 1`; outside the band the functions agree; and for
`k = 1` a disc over which `G'` rises from `p` to the level `c` and one over which it falls from
`q` to it have boundaries which cross once in the level. -/
structure IsCancellingPair (G G' : M → ℝ) (p q : M) (c η : ℝ) (k : ℕ) : Prop where
  /-- Outside the band the functions agree. -/
  eventuallyEq : ∀ x, G x ∉ Ioo (c - η) (c + η) ∨ G' x ∉ Ioo (c - η) (c + η) → G' =ᶠ[𝓝 x] G
  /-- The first function has no critical value in the band. -/
  regular : ∀ x, G x ∈ Icc (c - η) (c + η) → ¬Manifold.IsCriticalPoint I G x
  /-- The second has the two points alone. -/
  critical_iff : ∀ x, G' x ∈ Icc (c - η) (c + η) →
    (Manifold.IsCriticalPoint I G' x ↔ x = p ∨ x = q)
  /-- The first point is below the middle level. -/
  low : G' p ∈ Ioo (c - η) c
  /-- The second point is above it. -/
  high : G' q ∈ Ioo c (c + η)
  /-- The index of the first point. -/
  index_low : Manifold.morseIndexB I G' p = k
  /-- The index of the second point. -/
  index_high : Manifold.morseIndexB I G' q = k + 1
  /-- For index one, discs from the two points to the middle level, crossing once there. -/
  discs : k = 1 → ∃ σ τ : EuclideanSpace ℝ (Fin 2) → M,
    ContMDiff (𝓡 2) I ∞ σ ∧ ContMDiff (𝓡 2) I ∞ τ ∧ σ 0 = p ∧ τ 0 = q ∧
    (∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (G' ∘ σ)) 0 v v) ∧
    (∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ (G' ∘ τ)) 0 v v < 0) ∧
    InjOn σ (closedBall 0 1) ∧ InjOn τ (closedBall 0 1) ∧
    (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, v ≠ 0 →
      G' p < G' (σ v) ∧ G' (σ v) < c) ∧
    (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, v ≠ 0 →
      c < G' (τ v) ∧ G' (τ v) < G' q) ∧
    (∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G' (σ v) = c ∧ G' (τ v) = c) ∧
    Surface.CrossOnce ((Subtype.val : {x // G' x = c} → M) ⁻¹' (σ '' sphere 0 1))
      (Subtype.val ⁻¹' (τ '' sphere 0 1))

end Manifold

section Paths

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A smooth family from `f` to `g`, adapted to fixed collars, of Morse functions on `W` with
values in `[a, b]`. -/
def IsMorsePath (W : BordismB M N) (a b : ℝ) (f g : W.carrier → ℝ) : Prop :=
  ∃ K : ℝ → W.carrier → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × W.carrier => K q.1 q.2) ∧
    K 0 = f ∧ K 1 = g ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ,
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        K t (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        K t (W.outCollar p) = b - p.1.1 0) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunctionOn W (K t) a b

/-- Two functions joined by a chain of paths of Morse functions, in either direction. -/
def MorseJoined (W : BordismB M N) (a b : ℝ) : (W.carrier → ℝ) → (W.carrier → ℝ) → Prop :=
  Relation.EqvGen (IsMorsePath W a b)

end Paths

end BordismPresentation

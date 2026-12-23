import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseBound
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Regular

/-!
# The end of the squeeze may be zoomed

With the window squeezed by the fifth power of an allowed scale and the timed rows by its square,
the squeeze about a Morse centre ends at intervals which may be zoomed.

## Main definitions

* `CobordismGeneral.Generation.morseSqueezedGrid`: the intervals at the end of the squeeze.

## Main results

* `CobordismGeneral.Generation.HasMorseCentre.isZoomWindow_morseSqueezedGrid`.
-/

open Set Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (gridOf)

noncomputable section

namespace CobordismGeneral.Generation

section Grid

variable {P : Type*} [TopologicalSpace P] {n : ℕ} {k : Fin (n + 1) → ℕ} (i₀ : Fin (n + 1))
  {δ L : C(P, ℝ)} (hδ : ∀ s, δ s ∈ Ioc (0 : ℝ) 1) (hL : ∀ s, L s ∈ Ioc (0 : ℝ) 1)

/-- The intervals at the end of the squeeze. -/
def morseSqueezedGrid (D : MovingGrid P k) (v : C(P, Fin (n + 1) → ℝ)) : MovingGrid P k :=
  (morseSqueezeGrid i₀ hδ hL D v).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1))

variable {i₀} {D : MovingGrid P k} {v : C(P, Fin (n + 1) → ℝ)}

/-- The ends of the squeezed intervals, by the factors at the end. -/
theorem morseSqueezedGrid_eq (r : Fin (n + 1)) (j : Fin (k r + 1)) (s : P) :
    (morseSqueezedGrid i₀ hδ hL D v).lo r j s =
        v s r + squeezeFactor i₀ δ L r (s, 1) * (D.lo r j s - v s r) ∧
      (morseSqueezedGrid i₀ hδ hL D v).hi r j s =
        v s r + squeezeFactor i₀ δ L r (s, 1) * (D.hi r j s - v s r) :=
  ⟨rfl, rfl⟩

end Grid

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : C(Canon.TopologicalSimplex a.len, Ambient (n + 1))}

/-- **The squeezed intervals may be zoomed.** -/
theorem HasMorseCentre.isZoomWindow_morseSqueezedGrid (h : HasMorseCentre σ c k)
    {ρ : Canon.TopologicalSimplex a.len → ℝ}
    (hρ : ∀ s, AllowsRowScale (kernelSign n k) (heightAt σ c) (timedAt σ c k) (coordDomain σ c)
      (zoomBound σ c k) s (ρ s))
    {β α : C(Canon.TopologicalSimplex a.len, ℝ)} (hβ : ∀ s, β s ∈ Ioc (0 : ℝ) 1)
    (hα : ∀ s, α s ∈ Ioc (0 : ℝ) 1) (hβρ : ∀ s, β s = ρ s ^ 5) (hαρ : ∀ s, α s = ρ s ^ 2) :
    IsZoomWindow σ c k ρ (zoomBound σ c k)
      (morseSqueezedGrid (foldDir n k) hβ hα (gridOf σ.family.intervals) (pointTimes c)) := by
  refine h.isZoomWindow_of_eq hρ (fun s r j hr ↦ ?_) (fun s i j ↦ ?_) fun s j ↦ ?_
  · obtain ⟨e₁, e₂⟩ :=
      morseSqueezedGrid_eq hβ hα (i₀ := foldDir n k) (D := gridOf σ.family.intervals)
        (v := pointTimes c) r j s
    rw [e₁, e₂, squeezeFactor_of_lt (show r < foldDir n k from hr)]
    constructor <;> simp [gridOf]
  · obtain ⟨e₁, e₂⟩ :=
      morseSqueezedGrid_eq hβ hα (i₀ := foldDir n k) (D := gridOf σ.family.intervals)
        (v := pointTimes c) i.1.castSucc j s
    dsimp only
    rw [e₁, e₂, (squeezeFactor_one s).2 _ (show foldDir n k ≤ i.1.castSucc from i.2)
      (Fin.castSucc_lt_last i.1), hαρ]
    exact ⟨rfl, rfl⟩
  · obtain ⟨e₁, e₂⟩ :=
      morseSqueezedGrid_eq hβ hα (i₀ := foldDir n k) (D := gridOf σ.family.intervals)
        (v := pointTimes c) (Fin.last n) j s
    dsimp only
    rw [e₁, e₂, (squeezeFactor_one s).1, hβρ]
    exact ⟨rfl, rfl⟩

end CobordismGeneral.Generation

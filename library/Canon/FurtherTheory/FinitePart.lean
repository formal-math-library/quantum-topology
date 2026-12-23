/-
Finite parts of the integrals of the topological recursion.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel

/-!
# Finite parts of integrals from a ramification point

The forms `ω^h_n` of the topological recursion have poles without residues at the ramification
points of `u`, so that their integrals from such a point `o` diverge.  In the coordinate
`√(u - u(o))` the integral from a point near `o` is a polynomial in the inverse of the coordinate of
that point, up to something that tends to `0`, and its constant term is the finite part.

## Main definitions

* `FurtherTheory.HasFinitePart`, `FurtherTheory.finitePart`: finite parts of integrals over `[0, 1]`
  that diverge at `0`.
* `FurtherTheory.finitePartSeries`: the exponential of the series of all integrals of the forms.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology

namespace FurtherTheory

/-- The number `c` is the finite part of the integral of `f` over `[0, 1]` in the coordinate `z`,
which tends to `0`: as `s` tends to `0`, the integral over `[s, 1]` less a polynomial in `1 / z s`
without constant term tends to `c`. -/
def HasFinitePart (z f : ℝ → ℂ) (c : ℂ) : Prop :=
  Tendsto z (𝓝[>] 0) (𝓝[≠] 0) ∧
    (∀ s ∈ Ioc (0 : ℝ) 1, IntervalIntegrable f MeasureTheory.volume s 1) ∧
    ∃ P : Polynomial ℂ, P.coeff 0 = 0 ∧
      Tendsto (fun s => (∫ t in s..1, f t) - P.eval (z s)⁻¹) (𝓝[>] 0) (𝓝 c)

open Classical in
/-- The finite part of the integral of `f` over `[0, 1]` in the coordinate `z`, or `0` if there is
none. -/
def finitePart (z f : ℝ → ℂ) : ℂ :=
  if h : ∃ c, HasFinitePart z f c then h.choose else 0

/-- The path `γ` from its point at the time `s` on. -/
def cut {Y : Type*} (s : ℝ) (γ : ℝ → Y) (t : ℝ) : Y :=
  γ (min 1 (max s t))

/-- A branch of `log ℓ` along a path is one along its part. -/
theorem isLogBranch_cut {X : Type*} {ℓ : X → ℂ} {γ : ℝ → X} {v : ℝ → ℂ} (h : IsLogBranch ℓ γ v)
    (s : ℝ) : IsLogBranch ℓ (cut s γ) (cut s v) := by
  have hm : MapsTo (fun t : ℝ => min 1 (max s t)) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨le_min zero_le_one (ht.1.trans (le_max_right _ _)), min_le_left _ _⟩
  exact ⟨h.1.comp (by fun_prop) hm, fun t ht => h.2 _ (hm ht)⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The integral of a form in `n` points, the first over the path `γ 0`, the second over `γ 1`, …,
each taken as its finite part in the coordinate `z`. -/
def iteratedFinitePart (z : ℝ → ℂ) : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ
  | 0, _, f => f Fin.elim0
  | n + 1, γ, f => finitePart z (formAlong
      (fun p => iteratedFinitePart z n (Fin.tail γ) fun q => f (Fin.cons p q)) (γ 0))

/-- The exponential of the series `∑ ħ^(2h-2+n) / n! ∫_c ⋯ ∫_c ω^h_n` over all `h` and `n` with
`2h - 2 + n > 0`, for the chain `c = ∑ i, w i • γ i`, each integral taken as its finite part in the
coordinate `z`.  At `ħ^χ` it is `n = χ + 2 - 2h`. -/
def finitePartSeries [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ}
    {A B : Fin g → ℝ → X} (S : EynardOrantin.SpectralCurve x ℓ A B) (z : ℝ → ℂ)
    {ι : Type*} [Fintype ι] (w : ι → ℂ) (γ : ι → ℝ → X) : PowerSeries ℂ :=
  (PowerSeries.exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
    ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
      ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
        iteratedFinitePart z (χ + 2 - 2 * h) (γ ∘ e) (S.form h (χ + 2 - 2 * h)))

end FurtherTheory

end

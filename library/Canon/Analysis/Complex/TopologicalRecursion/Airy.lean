import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Canon.Analysis.Complex.TopologicalRecursion.Kontsevich

noncomputable section

open Complex Manifold
open scoped ContDiff

namespace TopologicalRecursion

/-- The Airy curve `{(x, y) ∈ ℂ² | y² - x = 0}`, the `(1, 2)` minimal model.
See more: eynard-orantin-topological-recursion, Eq. (10-85)-(10-86).
Catalogue: qt-def-airy-curve. -/
def airyCurveLocus : Set (ℂ × ℂ) :=
  {q | q.2 ^ 2 - q.1 = 0}

/-- The rational parametrization `p ↦ (x(p), y(p)) = (p², p)` of the Airy curve.
See more: eynard-orantin-topological-recursion, Eq. (10-85)-(10-86).
Catalogue: qt-def-airy-curve. -/
def airyParametrization (p : ℂ) : ℂ × ℂ :=
  (p ^ 2, p)

/-- The Airy curve as a spectral curve of the recursion, on the chart `p ∈ ℂ`: `x = p²`, `y = p`,
the single branch point `a = 0` with square-root chart `p` (so `p̄ = -p`), genus `0`, Bergman
kernel `dp dq / (p - q)²` (against `dx(p) dx(q)`), and primitive `Φ = 2p³/3` of `y dx`.
At the branch point `y'(0) = dy/dp (0) = 1`, and the kernel is the double pole of
`SpectralCurve.bergman_diag` with finite part `0`: against `dp dq` it is `1/(p - q)²` wherever
`dx ≠ 0`, that is for `p, q ≠ 0`.
See more: eynard-orantin-topological-recursion, Eq. (10-85)-(10-86).
Catalogue: qt-def-airy-curve. -/
def airySpectralCurve : SpectralCurve ℂ Unit where
  x p := p ^ 2
  y p := p
  meromorphicAt_x p := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id]
    exact (analyticAt_id.pow 2).meromorphicAt
  meromorphicAt_y p := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id]
    exact analyticAt_id.meromorphicAt
  branchPoint _ := 0
  branchPoint_injective _ _ _ := rfl
  mem_range_branchPoint p := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, id_eq, Set.mem_range, exists_const]
    rw [(hasDerivAt_pow 2 p).deriv]
    constructor
    · rintro rfl
      exact ⟨analyticAt_id.pow 2, by simp⟩
    · rintro ⟨-, h⟩
      simpa [eq_comm] using h
  branchChart _ :=
    { chart := OpenPartialHomeomorph.refl ℂ
      mem_maximalAtlas := StructureGroupoid.id_mem_maximalAtlas _
      mem_source := Set.mem_univ _
      map_base := rfl
      neg_mem_target := fun _ _ => Set.mem_univ _
      eq_sq := fun q _ => by simp }
  analyticAt_y_branchPoint _ := by
    show AnalyticAt ℂ (fun p : ℂ => p) 0
    exact analyticAt_id
  deriv_y_branchPoint_ne_zero _ := by
    show deriv (fun p : ℂ => p) 0 ≠ 0
    simp
  bergman p q := ((p - q) ^ 2 * (2 * p) * (2 * q))⁻¹
  bergman_symm p q := by ring
  bergman_diag q := by
    have hx : ∀ p : ℂ, (fun p : ℂ => p ^ 2) ∘ (extChartAt 𝓘(ℂ) p).symm = fun p => p ^ 2 :=
      fun p => by rw [extChartAt_model_space_eq_id]; rfl
    have hs : ∀ p z : ℂ, (extChartAt 𝓘(ℂ) p).symm z = z :=
      fun p z => by rw [extChartAt_model_space_eq_id]; rfl
    have hd : ∀ z : ℂ, deriv (fun p : ℂ => p ^ 2) z = 2 * z := fun z => by simp
    refine ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun u hne h1 h2 => ?_⟩
    rw [hx, hd] at h1 h2
    rw [hx, hd, hd, hs, hs, add_zero]
    have h3 : u.1 - u.2 ≠ 0 := sub_ne_zero.2 hne
    have ha : u.1 ≠ 0 := fun h => h1 (by rw [h, mul_zero])
    have hb : u.2 ≠ 0 := fun h => h2 (by rw [h, mul_zero])
    field_simp
  bergman_offDiag p q hpq := by
    have hx : ∀ p : ℂ, (fun p : ℂ => p ^ 2) ∘ (extChartAt 𝓘(ℂ) p).symm = fun p => p ^ 2 :=
      fun p => by rw [extChartAt_model_space_eq_id]; rfl
    have hs : ∀ p z : ℂ, (extChartAt 𝓘(ℂ) p).symm z = z :=
      fun p z => by rw [extChartAt_model_space_eq_id]; rfl
    have hd : ∀ z : ℂ, deriv (fun p : ℂ => p ^ 2) z = 2 * z := fun z => by simp
    have he : ∀ p : ℂ, extChartAt 𝓘(ℂ) p p = p :=
      fun p => by rw [extChartAt_model_space_eq_id]; rfl
    have hne : ∀ᶠ u : ℂ × ℂ in nhds (p, q), u.1 - u.2 ≠ 0 :=
      (continuous_fst.sub continuous_snd).continuousAt.eventually_ne (sub_ne_zero.2 hpq)
    refine ⟨fun u => ((u.1 - u.2) ^ 2)⁻¹, ?_, ?_⟩
    · rw [he, he]
      exact ((analyticAt_fst.sub analyticAt_snd).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.2 hpq))
    · rw [he, he]
      filter_upwards [hne] with u h3 h1 h2
      rw [hx, hd] at h1 h2
      rw [hx, hx, hd, hd, hs, hs]
      have ha : u.1 ≠ 0 := fun h => h1 (by rw [h, mul_zero])
      have hb : u.2 ≠ 0 := fun h => h2 (by rw [h, mul_zero])
      field_simp
  genus := 0
  holomorphicForm i := i.elim0
  holomorphicForm_analytic i := i.elim0
  primitive p := 2 * p ^ 3 / 3
  hasDerivAt_primitive _ := Filter.Eventually.of_forall fun z => by
    show HasDerivAt (fun p : ℂ => 2 * p ^ 3 / 3) (z * (2 * z)) z
    refine (((hasDerivAt_pow 3 z).const_mul (2 : ℂ)).div_const 3).congr_deriv ?_
    rw [show (3 - 1 : ℕ) = 2 from rfl]
    push_cast
    ring

/-- On the Airy curve `x(p) = p²`.
See more: eynard-orantin-topological-recursion, Eq. (10-85)-(10-86).
Catalogue: qt-def-airy-curve. -/
@[simp] theorem airySpectralCurve_x (p : ℂ) : airySpectralCurve.x p = p ^ 2 := rfl

/-- On the Airy curve `y(p) = p`.
See more: eynard-orantin-topological-recursion, Eq. (10-85)-(10-86).
Catalogue: qt-def-airy-curve. -/
@[simp] theorem airySpectralCurve_y (p : ℂ) : airySpectralCurve.y p = p := rfl

end TopologicalRecursion

namespace RandomMatrix

variable {N : ℕ}

/-- The Kontsevich times `t_k = (1/N) ⟨Tr Λ⁻ᵏ⟩ = (1/N) Tr (Λ⁻¹)ᵏ` of the `N × N` matrix `Λ`.
See more: eynard-orantin-topological-recursion, Eq. (10-73)-(10-74).
Catalogue: qt-def-kontsevich-times. -/
def kontsevichTimes (Λ : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * (Λ⁻¹ ^ k).trace

/-- The Kontsevich curve written in the times `t`, as formal power series in `z`:
`x(z) = z² + t_1` and `y(z) = z - ½ Σ_{k≥0} t_{k+2} zᵏ`. The coordinate `x` is the one with a
branch point, as the recursion asks, so at `t = 0` this is the Airy curve `airyParametrization`.
The matrix model has the two coordinates exchanged: this is the expansion at `z = 0` of
`kontsevichParametrization` with `x` and `y` interchanged.
See more: eynard-orantin-topological-recursion, Eq. (10-73)-(10-74).
Catalogue: qt-def-kontsevich-times. -/
def kontsevichTimesCurve (t : ℕ → ℂ) : PowerSeries ℂ × PowerSeries ℂ :=
  (PowerSeries.X ^ 2 + PowerSeries.C (t 1),
    PowerSeries.X - PowerSeries.C (1 / 2 : ℂ) * PowerSeries.mk (fun k => t (k + 2)))

end RandomMatrix

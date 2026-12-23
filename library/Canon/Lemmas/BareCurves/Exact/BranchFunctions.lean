/-
Functions on the branches of a perturbation, and their means over sheets.
-/
import Canon.Lemmas.BareCurves.Exact.BranchLimits
import Canon.Lemmas.BareCurves.Exact.SheetMean
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.BareCurves.Sheets.Unordered

/-!
# Means over the sheets of several windows

Finitely many windows in the target, and for each branch of a perturbation a function over each of
them.

## Main definitions

* `BareCurves.Sheets.IsWindowSystem`: the windows.
* `BareCurves.Sheets.IsBranchFunction`: the functions.
* `BareCurves.Sheets.means`: their means over the sheets.
* `BareCurves.Sheets.variance`: the square of the distance of the functions from their means.

## Main result

* `BareCurves.Sheets.isMapContinuous_variance`
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {m : ℕ} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable (σ J L) in
/-- **Windows** `a e < 0`, with weights `κ e` for the poles and `ζ e` for the means. -/
structure IsWindowSystem (a κ ζ : Fin m → X → ℝ) : Prop where
  isWeight : ∀ e, IsWeight (a e) (κ e)
  isWindow : ∀ e t (u : BareMap L) P, (nearly (σ t) (J t) u P).NeBot →
    IsWindow (a e ∘ u.toFun)
  continuous : ∀ e, Continuous (ζ e)
  mem_Icc : ∀ e x, ζ e x ∈ Icc (0 : ℝ) 1
  le : ∀ e x, ζ e x ≠ 0 → a e x ≤ -4

/-- Functions `f t u k e` on the domains of all bare maps, for the branches `k` of `Λ`, that are
bounded by `B` and **continuous together with the branches**. -/
structure IsBranchFunction (Λ : Family σ J J₀ L) (D : Labels σ J L Λ.number F)
    (f : ℝ → ∀ u : BareMap L, Fin Λ.number → Fin m → u.carrier → ℝ) (B : ℝ) : Prop where
  continuous : ∀ t u k e, Continuous (f t u k e)
  abs_le : ∀ t u k e p, |f t u k e p| ≤ B
  convergesOff : ∀ {ι : Type 1} {l : Filter ι} {t : ℝ} {u : BareMap L} {P : Finset u.carrier}
    {b : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier} {k : ι → Fin Λ.number} {k₀ : Fin Λ.number},
    Tendsto b l (𝓝 t ×ˢ nearly (σ t) (J t) u P) → Λ.IsBranchLimit D l t P b k k₀ → ∀ e,
      ConvergesOff l P b (fun x => f (b x).1 (b x).2.1 (k x) e) (f t u k₀ e)

/-- **The means** over the sheets, with the parameters `i`. -/
def means (a κ ζ : Fin m → X → ℝ) (μ : ℝ → ∀ v : BareMap L, Measure v.carrier) (i : Fin m → ℕ × ℝ)
    (t : ℝ) (v : BareMap L) (f : Fin m → v.carrier → ℝ) (e : Fin m) : v.carrier → ℝ :=
  sheetMean (a e) (κ e) (ζ e) μ (i e).1 (i e).2 t v (f e)

/-- **The square of the distance** of two functions, with the weights `ζ`. -/
def sqDist (ζ : Fin m → X → ℝ) {v : BareMap L} (μ : Measure v.carrier)
    (f g : Fin m → v.carrier → ℝ) : ℝ :=
  ∑ e, ∫ p, ζ e (v.toFun p) * (f e p - g e p) ^ 2 ∂μ

variable {a κ ζ : Fin m → X → ℝ} (ha : IsWindowSystem σ J L a κ ζ)
  {μ : ℝ → ∀ v : BareMap L, Measure v.carrier} (hμ : HasLimits σ J μ)
  {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number F}
  {f : ℝ → ∀ u : BareMap L, Fin Λ.number → Fin m → u.carrier → ℝ} {B : ℝ}
  (hf : IsBranchFunction Λ D f B) {i : Fin m → ℕ × ℝ} (hi : ∀ e, 0 < (i e).2)

include ha hμ

/-- Means are continuous. -/
theorem IsWindowSystem.contMDiff_means (hi : ∀ e, 0 < (i e).2) (t : ℝ) {v : BareMap L}
    {g : Fin m → v.carrier → ℝ} (hg : ∀ e, Continuous (g e)) (e : Fin m) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (means a κ ζ μ i t v g e) :=
  contMDiff_sheetMean (ha.isWeight e) (ha.isWindow e) hμ _ (hi e) t (ha.continuous e) (hg e)

/-- Means are not larger than the functions. -/
theorem IsWindowSystem.abs_means_le {t : ℝ} {v : BareMap L} {g : Fin m → v.carrier → ℝ}
    (hg : ∀ e p, |g e p| ≤ B) (e : Fin m) (p : v.carrier) : |means a κ ζ μ i t v g e p| ≤ B :=
  have := hμ.1 t v
  abs_sheetMean_le (ha.continuous e) (fun x => (ha.mem_Icc e x).1)
    ((isStable_link (ha.isWeight e) (ha.isWindow e) hμ _).continuous t v) (hg e) p

variable {ι : Type 1} {l : Filter ι} {t : ℝ} {u : BareMap L} {P : Finset u.carrier}
  {b : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}
  (hb : Tendsto b l (𝓝 t ×ˢ nearly (σ t) (J t) u P))
include hb

/-- **Means converge** off `P` if the functions do. -/
theorem IsWindowSystem.convergesOff_means (hi : ∀ e, 0 < (i e).2)
    {g : ∀ k, Fin m → (b k).2.1.carrier → ℝ} {g₀ : Fin m → u.carrier → ℝ}
    (hg : ∀ k e, Continuous (g k e)) (hB : ∀ k e p, |g k e p| ≤ B) (hg₀ : ∀ e, Continuous (g₀ e))
    (hgg : ∀ e, ConvergesOff l P b (fun k => g k e) (g₀ e)) (e : Fin m) :
    ConvergesOff l P b (fun k => means a κ ζ μ i (b k).1 (b k).2.1 (g k) e)
      (means a κ ζ μ i t u g₀ e) := by
  have hs := isStable_link (ha.isWeight e) (ha.isWindow e) hμ ((i e).1 + 1)
  refine convergesOff_of_tendsto (ha.contMDiff_means hμ hi t hg₀ e).continuous
    fun l' hl O hO hP p hp p₀ hp₀ => tendsto_sheetMean (ha.isWeight e) (ha.isWindow e) hμ
      (hb.mono_left hl) (fun O' hO' hP' ε hε => ?_) (fun k => hg k e) (.of_forall fun k => hB k e)
      (hg₀ e) ((hgg e).mono hl) (hi e) (ha.continuous e)
      fun x => abs_le.2 ⟨by linarith [(ha.mem_Icc e x).1], (ha.mem_Icc e x).2⟩
  have h1 : ∀ᶠ q in 𝓝 p₀, ∀ z ∈ univ, |link (a e) (κ e) μ ((i e).1 + 1) t u q z -
      link (a e) (κ e) μ ((i e).1 + 1) t u p₀ z| ≤ ε / 2 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun z _ => by
      have h2 := hs.continuous t u
      have h3 : Continuous fun x : u.carrier × u.carrier => |link (a e) (κ e) μ ((i e).1 + 1) t u
          x.1 x.2 - link (a e) (κ e) μ ((i e).1 + 1) t u p₀ x.2| :=
        (h2.sub (h2.comp (continuous_const.prodMk continuous_snd))).abs
      exact (h3.tendsto (p₀, z)).eventually_le_const (by simpa using half_pos hε)
  filter_upwards [(hb.mono_left hl).eventually (hs.tendsto t u P (O ∩ O') (hO.inter hO')
    (subset_inter hP hP') (ε / 2) (half_pos hε)), hp₀.eventually h1] with k h4 h5 z hz
  have h6 := h4 (p k) (fun h => hp k h.1) z fun h => hz h.2
  linarith [abs_sub_le (link (a e) (κ e) μ ((i e).1 + 1) (b k).1 (b k).2.1 ((b k).2.2 (p k))
    ((b k).2.2 z)) (link (a e) (κ e) μ ((i e).1 + 1) t u (p k) z)
      (link (a e) (κ e) μ ((i e).1 + 1) t u p₀ z), h5 z (mem_univ z)]

/-- **Distances converge.** -/
theorem IsWindowSystem.tendsto_sqDist {g h : ∀ k, Fin m → (b k).2.1.carrier → ℝ}
    {g₀ h₀ : Fin m → u.carrier → ℝ} (hg : ∀ k e, Continuous (g k e))
    (hgB : ∀ k e p, |g k e p| ≤ B) (hg₀ : ∀ e, Continuous (g₀ e))
    (hgg : ∀ e, ConvergesOff l P b (fun k => g k e) (g₀ e)) (hh : ∀ k e, Continuous (h k e))
    (hhB : ∀ k e p, |h k e p| ≤ B) (hh₀ : ∀ e, Continuous (h₀ e))
    (hhh : ∀ e, ConvergesOff l P b (fun k => h k e) (h₀ e)) :
    Tendsto (fun k => sqDist ζ (μ (b k).1 (b k).2.1) (g k) (h k)) l
      (𝓝 (sqDist ζ (μ t u) g₀ h₀)) := by
  refine tendsto_finsetSum _ fun e _ => ?_
  have hζ (v : BareMap L) : Continuous fun p => ζ e (v.toFun p) :=
    (ha.continuous e).comp v.continuous_toFun
  refine hμ.tendsto_integral hb (B := (2 * B) ^ 2)
    (fun k => (hζ _).mul (((hg k e).sub (hh k e)).pow 2)) (.of_forall fun k x => ?_)
    ((hζ _).mul (((hg₀ e).sub (hh₀ e)).pow 2)) ?_
  · rw [abs_mul, abs_of_nonneg (ha.mem_Icc e _).1, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_of_le_one_left (sq_nonneg _) (ha.mem_Icc e _).2).trans (sq_le_sq.2 ?_)
    have h1 := abs_sub (g k e x) (h k e x)
    exact (h1.trans (by linarith [hgB k e x, hhB k e x])).trans (le_abs_self _)
  · exact (convergesOff_comp hb (ha.continuous e)).comp₂ ((hgg e).comp₂ (hhh e) (hg₀ e) (hh₀ e)
      (G := fun x => (x.1 - x.2) ^ 2) (by fun_prop)) (hζ u) (((hg₀ e).sub (hh₀ e)).pow 2)
        (G := fun x => x.1 * x.2) continuous_mul

omit hb

/-- The square of the distance of the functions `f` from their means. -/
def variance (a κ ζ : Fin m → X → ℝ) (μ : ℝ → ∀ v : BareMap L, Measure v.carrier) {N : ℕ}
    (f : ℝ → ∀ u : BareMap L, Fin N → Fin m → u.carrier → ℝ) (i : Fin m → ℕ × ℝ) (t : ℝ)
    (u : BareMap L) : ℝ :=
  ∑ k, sqDist ζ (μ t u) (means a κ ζ μ i t u (f t u k)) (f t u k)

include hf in
/-- **The distance from the means** is a continuous function of maps. -/
theorem isMapContinuous_variance (hD : Λ.IsLabelledBy D) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ e, 0 < (i e).2) : IsMapContinuous σ J L (variance a κ ζ μ f i) := by
  refine fun t u P => tendsto_iff_ultrafilter _ _ _ |>.2 fun l hl => ?_
  obtain ⟨π, hπ⟩ := hD.exists_perm (hσ t) (b := id) hl
  have h1 (k : Fin Λ.number) := hf.convergesOff (b := id) hl (hπ k)
  have h2 (k : Fin Λ.number) := ha.tendsto_sqDist hμ (b := id) hl
    (fun q e => (ha.contMDiff_means hμ hi _ (hf.continuous _ _ _) e).continuous)
    (fun q e p => ha.abs_means_le hμ (hf.abs_le _ _ _) e p)
    (fun e => (ha.contMDiff_means hμ hi _ (hf.continuous _ _ _) e).continuous)
    (ha.convergesOff_means hμ (b := id) hl hi (g := fun q => f q.1 q.2.1 (π k)) (g₀ := f t u k)
      (fun q e => hf.continuous _ _ _ e) (fun q e p => hf.abs_le _ _ _ e p) (hf.continuous _ _ _)
        (h1 k))
    (fun q e => hf.continuous _ _ _ e) (fun q e p => hf.abs_le _ _ _ e p) (hf.continuous _ _ _)
    (h1 k)
  refine (tendsto_finsetSum _ fun k _ => h2 k).congr fun q => ?_
  exact Equiv.sum_comp π fun k => sqDist ζ (μ q.1 q.2.1) (means a κ ζ μ i q.1 q.2.1 (f q.1 q.2.1 k))
    (f q.1 q.2.1 k)

end BareCurves.Sheets

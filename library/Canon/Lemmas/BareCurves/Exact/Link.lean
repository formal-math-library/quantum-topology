/-
Links between points on one sheet of a bare map.
-/
import Canon.Lemmas.BareCurves.Exact.Chains
import Canon.Lemmas.BareCurves.Exact.SameDomain
import Canon.Lemmas.BareCurves.Sheets.KernelMeans

/-!
# Links

Points of the domain of a bare map are linked if they are close to the same pole of a window.  Then
they lie on one sheet over the window.  Chains of links join the points of a sheet.

## Main definition

* `BareCurves.Sheets.link`: links.

## Main results

* `BareCurves.Sheets.isStable_link`, `BareCurves.Sheets.isFullyStable_link`: they depend
  continuously on the map.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- **Links**: points of the domain of `v` that are close to the same pole of the window of `a` are
linked, and so are, in the next step, points that are linked to the same point. -/
def link (a κ : X → ℝ) (μ : ℝ → ∀ v : BareMap L, Measure v.carrier) :
    ℕ → ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ
  | 0, _, v => kernel a κ (fun _ => cutoff) v
  | n + 1, t, v => fun p z => ∫ y, link a κ μ n t v p y * link a κ μ n t v z y ∂μ t v

variable {a κ : X → ℝ} (ha : IsWeight a κ) {μ : ℝ → ∀ v : BareMap L, Measure v.carrier}

include ha in
theorem link_nonneg (n : ℕ) (t : ℝ) (v : BareMap L) (p z : v.carrier) :
    0 ≤ link a κ μ n t v p z := by
  induction n generalizing p z with
  | zero =>
    simp only [link, kernel]
    split_ifs
    exacts [mul_nonneg (ha.mem_Icc _).1 (cutoff_nonneg _), le_rfl]
  | succ n ih => exact integral_nonneg fun y => mul_nonneg (ih _ _) (ih _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  (hwin : ∀ t (u : BareMap L) P, (nearly (σ t) (J t) u P).NeBot → IsWindow (a ∘ u.toFun))
  (hμ : HasLimits σ J μ)

include ha hwin hμ

theorem isStable_link (n : ℕ) : IsStable σ J (link a κ μ n) := by
  induction n with
  | zero =>
    exact isStable_kernel ha hwin (uniformContinuous_cutoff.comp uniformContinuous_snd) fun x y =>
      abs_le.2 ⟨by linarith [cutoff_nonneg y], cutoff_le_one y⟩
  | succ n ih => exact ih.integral hμ ih (G := fun x y => x * y) continuous_mul

theorem isFullyStable_link (n : ℕ) : IsFullyStable σ J (link a κ μ (n + 1)) := by
  induction n with
  | zero =>
    refine (isStable_link ha hwin hμ 0).isFullyStable_integral hμ
      fun t u P ι l b hb e he O₁ hO₁ hPO ε hε => ?_
    obtain ⟨O, hO, hP, δ, hδ, h⟩ := exists_forall_homeomorph_kernel ha hwin (t := t) hO₁ hPO hε
    have hU : IsOpen {x : u.carrier × X | |a x.2 - a (u.toFun x.1)| < δ} :=
      isOpen_lt ((ha.continuous_left.comp continuous_snd).sub
        (ha.continuous_left.comp (u.continuous_toFun.comp continuous_fst))).abs continuous_const
    filter_upwards [hb.eventually h, he.isHomeomorph, he.eventually_eq O hO hP,
      he.eventually_mem _ hU fun p => by simpa using hδ] with k h1 h2 h3 h4
    exact h1 (h2.homeomorph _) h3 fun p => (h4 p).le
  | succ n ih =>
    refine (isStable_link ha hwin hμ (n + 1)).isFullyStable_integral hμ
      fun t u P ι l b hb e he O hO hP ε hε => ?_
    filter_upwards [ih t u P hb e he ε hε, he.eventually_eq O hO hP] with k h1 h2 p y hy
    rw [← h2 y hy]
    exact h1 p y

end BareCurves.Sheets

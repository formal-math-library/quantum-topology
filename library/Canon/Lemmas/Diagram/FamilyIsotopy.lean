/-
A smooth family of links with regular projection has plane isotopic diagrams; continuation of the
double points of a generic system of closed plane curves in a smooth family.
-/
import Canon.Lemmas.Reidemeister.Stability
import Canon.Lemmas.Knot.IsotopyTrack
import Canon.Lemmas.Analysis.CircleInterpolation
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Canon.Lemmas.Diagram.CrossingExtension
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Reidemeister.InscribedLink
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Diagrams along a family of links with regular projection

Let `F u` be a smooth family of links in `ℝ³` such that for every time `u` of an interval
`[a, b]` the vertical projection of `F u` is a plane diagram `D u`.  Then the diagrams `D a` and
`D b` are plane isotopic, curve by curve (`Diagram.numberedIsotopic_of_family`): as long as no
projection fails to be regular, the picture of the link only moves by an isotopy of the plane.

## Continuation of the double points

Let `G u` be a jointly smooth family of systems of closed plane curves, all of period `2π`, and
suppose that the system of the time `u₀` is in general position (`Reidemeister.IsGeneric`).  For
the times `u` near `u₀` the double points of `G u` are continuations of those of `G u₀`: they are
the same in number, their parameters are close to the parameters at time `u₀`, and they depend
smoothly on `u` as long as the double points stay transversal.  Consequently there are changes of
parameter `Φ u i` of the circles, equal to the identity at the time `u₀`, such that the double
points of the reparametrised systems `G u i ∘ Φ u i` sit at the same parameters for all `u` near
`u₀`.

* `Diagram.eventually_isPerturbation`: a smooth family of periodic curves is, near each time, a
  perturbation of the system of that time which is small with its derivative.
* `Diagram.exists_contDiffAt_crossing`: a transversal double point continues smoothly in the
  family (implicit function theorem).
* `Diagram.exists_crossing_continuation`: the parameters of the double points near a time of
  general position, as functions of the time.
* `Diagram.exists_reparam_family`: changes of parameter of the circles that keep the double points
  at constant parameters.

## Plane isotopy of the diagrams

Near a time `u₀` the double points of the projections are continuations of those of `D u₀`
(`Diagram.exists_reparam_family`); after a change of parameter of the circles they sit at constant
parameters, so that the curves are carried along by diffeomorphisms of the plane
(`Diagram.exists_diffeomorph_family_of_crossingFamily_Icc`).  The upper branch at a crossing is
kept because the difference of the heights of the two branches never vanishes.  The interval is
connected, so the local statement gives the global one.

* `Diagram.eventually_exists_isotopy_of_family`: near a given time an isotopy of the plane
  carries the curves along, the double points staying at constant parameters.
* `Diagram.eventually_numberedIsotopic_of_family`: the diagrams of the times near a given time are
  plane isotopic to the diagram of that time.
* `Diagram.numberedIsotopic_of_family`: the diagrams at the two ends of the interval are plane
  isotopic, the `i`-th curve being carried onto the `i`-th curve.
-/

section Continuation

/-! ### Continuation of the double points -/

open Set Function Filter Topology
open scoped ContDiff

namespace Diagram

variable {ι : Type*}

/-- **A smooth family of closed curves is a small perturbation of each of its members.** Let
`G u` be a family of systems of finitely many curves of period `T`, twice continuously
differentiable in the time `u` and the parameter together.  For every `ε > 0` and every time `u₀`
the systems `G u` of the times `u` near `u₀` are perturbations of `G u₀` of size at most `ε` whose
difference from `G u₀` has Lipschitz constant at most `ε`. -/
theorem eventually_isPerturbation [Finite ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : ℝ → ι → ℝ → V} (hG : ∀ i, ContDiff ℝ 2 fun q : ℝ × ℝ => G q.1 i q.2) {T : ℝ}
    (hT : 0 < T) (hper : ∀ u i, Periodic (G u i) T) (u₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 u₀, Reidemeister.IsPerturbation T (G u₀) (G u) ε ε := by
  have hd : ∀ u i t, HasDerivAt (G u i) (IsotopyTrack.velT G u i t) t := fun u i t =>
    IsotopyTrack.hasDerivAt_velT hG u i t
  have hvper : ∀ u i, Periodic (IsotopyTrack.velT G u i) T := by
    intro u i t
    have h := Reidemeister.periodic_deriv (hper u i) t
    rwa [(hd u i _).deriv, (hd u i _).deriv] at h
  have h1 : ∀ i, ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc 0 T, ‖G u i t - G u₀ i t‖ < ε ∧
      ‖IsotopyTrack.velT G u i t - IsotopyTrack.velT G u₀ i t‖ < ε := by
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc0 : Continuous fun z : ℝ × ℝ => G z.1 i z.2 := (hG i).continuous
    have hc1 : Continuous fun z : ℝ × ℝ => ‖G z.1 i z.2 - G u₀ i z.2‖ :=
      (hc0.sub (hc0.comp (continuous_const.prodMk continuous_snd))).norm
    have hv0 : Continuous fun z : ℝ × ℝ => IsotopyTrack.velT G z.1 i z.2 :=
      (IsotopyTrack.contDiff_velT hG i).continuous
    have hc2 : Continuous fun z : ℝ × ℝ =>
        ‖IsotopyTrack.velT G z.1 i z.2 - IsotopyTrack.velT G u₀ i z.2‖ :=
      (hv0.sub (hv0.comp (continuous_const.prodMk continuous_snd))).norm
    exact (hc1.continuousAt.eventually_lt continuousAt_const (by simpa using hε)).and
      (hc2.continuousAt.eventually_lt continuousAt_const (by simpa using hε))
  filter_upwards [eventually_all.2 h1] with u hu
  have hall : ∀ i t, ‖G u i t - G u₀ i t‖ < ε ∧
      ‖IsotopyTrack.velT G u i t - IsotopyTrack.velT G u₀ i t‖ < ε := by
    intro i t
    obtain ⟨k, hk⟩ := Reidemeister.exists_int_sub_mem_Ico hT t
    have h := hu i (t - k * T) (Ico_subset_Icc_self hk)
    rwa [(hper u i).sub_int_mul_eq, (hper u₀ i).sub_int_mul_eq, (hvper u i).sub_int_mul_eq,
      (hvper u₀ i).sub_int_mul_eq] at h
  refine ⟨hper u, fun i t => (hall i t).1.le, fun i x y => ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => G u i t - G u₀ i t)
    (f' := fun t => IsotopyTrack.velT G u i t - IsotopyTrack.velT G u₀ i t)
    (fun t _ => ((hd u i t).sub (hd u₀ i t)).hasDerivWithinAt) (fun t _ => (hall i t).2.le)
    (mem_univ y) (mem_univ x)
  rwa [Real.norm_eq_abs] at h

/-- **Continuation of a transversal double point.** Let `G u` be a jointly smooth family of
systems of plane curves and let the parameter points `(i, x₁)` and `(j, y₁)` have the same image
at the time `u₁`, with linearly independent tangent vectors.  Then there is a map
`ψ : ℝ → ℝ × ℝ` with `ψ u₁ = (x₁, y₁)`, smooth at `u₁`, such that for all `u` near `u₁` the
parameter points `(i, (ψ u).1)` and `(j, (ψ u).2)` have the same image at the time `u`. -/
theorem exists_contDiffAt_crossing {G : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 i q.2) {i j : ι} {u₁ x₁ y₁ : ℝ}
    (h : G u₁ i x₁ = G u₁ j y₁)
    (hli : LinearIndependent ℝ ![deriv (G u₁ i) x₁, deriv (G u₁ j) y₁]) :
    ∃ ψ : ℝ → ℝ × ℝ, ψ u₁ = (x₁, y₁) ∧ ContDiffAt ℝ ∞ ψ u₁ ∧
      ∀ᶠ u in 𝓝 u₁, G u i (ψ u).1 = G u j (ψ u).2 := by
  set f : ℝ × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun q => G q.1 i q.2.1 - G q.1 j q.2.2
    with hf_def
  have hf : ContDiff ℝ ∞ f :=
    ((hG i).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
      ((hG j).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  have hGu : ∀ i, ContDiff ℝ ∞ (G u₁ i) := fun i =>
    (hG i).comp (contDiff_const.prodMk contDiff_id)
  have hdi : HasDerivAt (G u₁ i) (deriv (G u₁ i) x₁) x₁ :=
    ((hGu i).differentiable (by simp) x₁).hasDerivAt
  have hdj : HasDerivAt (G u₁ j) (deriv (G u₁ j) y₁) y₁ :=
    ((hGu j).differentiable (by simp) y₁).hasDerivAt
  set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (G u₁ i) x₁) ∘L ContinuousLinearMap.fst ℝ ℝ ℝ -
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (G u₁ j) y₁) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ
    with hA
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => f (u₁, w)) A (x₁, y₁) :=
    (hdi.hasFDerivAt.comp (x₁, y₁) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).sub
      (hdj.hasFDerivAt.comp (x₁, y₁) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => f (u₁, w))
      (fderiv ℝ f (u₁, (x₁, y₁)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (x₁, y₁) :=
    ((hf.differentiable (by simp)) (u₁, (x₁, y₁))).hasFDerivAt.comp (x₁, y₁)
      (hasFDerivAt_prodMk_right u₁ (x₁, y₁))
  have hAeq : fderiv ℝ f (u₁, (x₁, y₁)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = A :=
    h2.unique h1
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h3 : a • deriv (G u₁ i) x₁ + (-b) • deriv (G u₁ j) y₁ = 0 := by
      simpa [hA, sub_eq_add_neg] using hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hli a (-b) h3
    rw [neg_eq_zero] at hb
    rw [ha, hb]
    rfl
  have hsurj : Function.Surjective A := by
    have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (A : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1 hinj
  have hinv : (fderiv ℝ f (u₁, (x₁, y₁)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hAeq]
    exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hinj)
      (LinearMap.range_eq_top.2 hsurj), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have hcd : ContDiffAt ℝ ∞ f (u₁, (x₁, y₁)) := hf.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hcd.implicitFunction hn hinv, hcd.implicitFunction_apply_self hn hinv,
    hcd.contDiffAt_implicitFunction hn hinv, ?_⟩
  filter_upwards [hcd.eventually_apply_implicitFunction hn hinv] with u hu
  have h0 : f (u₁, (x₁, y₁)) = 0 := by simp [hf_def, h]
  rw [h0] at hu
  exact sub_eq_zero.1 hu

open Reidemeister in
/-- **Continuation of the double points of a generic system of closed curves.** Let `G u` be a
jointly smooth family of systems of finitely many closed plane curves of period `2π` whose system
of the time `u₀` is in general position, and let `T` be a set of times at which all double points
are transversal.  For every `ρ₀ > 0` there are `δ > 0` and functions `X i s` of the time such that
for all `u` with `|u - u₀| < δ`:

* for every double point `(i, s)`, `(j, t)` of `G u₀` the parameter points `(i, X i s u)` and
  `(j, X j t u)` have the same image under `G u`, and `X i s u` is within `ρ₀` of `s`;
* `X i s u₀ = s`, and `X i (s + 2πk) u = X i s u + 2πk`;
* every double point of `G u` is of this form;
* `X i s` is smooth at `u` if `u ∈ T`. -/
theorem exists_crossing_continuation [Finite ι] {G : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 i q.2)
    (hper : ∀ u i, Periodic (G u i) (2 * Real.pi)) {u₀ : ℝ}
    (hgen : IsGeneric (2 * Real.pi) (G u₀)) {T : Set ℝ}
    (htrans : ∀ u ∈ T, ∀ i j s t, G u i s = G u j t →
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (G u i) s, deriv (G u j) t]) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ δ > 0, ∃ X : ι → ℝ → ℝ → ℝ,
      (∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t → ∀ u, |u - u₀| < δ →
        G u i (X i s u) = G u j (X j t u) ∧ |X i s u - s| ≤ ρ₀) ∧
      (∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t → X i s u₀ = s) ∧
      (∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t → ∀ u, |u - u₀| < δ →
        ∀ k : ℤ, X i (s + k * (2 * Real.pi)) u = X i s u + k * (2 * Real.pi)) ∧
      (∀ u, |u - u₀| < δ → ∀ i j x y, IsCrossing (2 * Real.pi) (G u) i j x y →
        ∃ s t, IsCrossing (2 * Real.pi) (G u₀) i j s t ∧ x = X i s u ∧ y = X j t u) ∧
      (∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t → ∀ u ∈ T, |u - u₀| < δ →
        ContDiffAt ℝ ∞ (X i s) u) := by
  classical
  obtain ⟨ε₀, hε₀, r, hr, C, hC, hstab⟩ := hgen.exists_sameCrossings
  set ρ := min ρ₀ (r / 3) with hρ
  have hρpos : 0 < ρ := lt_min hρ₀ (by positivity)
  have hρr : 3 * ρ ≤ r := by
    have := min_le_right ρ₀ (r / 3)
    linarith
  have hρρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  set η := min ε₀ (ρ / C) with hη
  have hηpos : 0 < η := lt_min hε₀ (by positivity)
  have hCη : C * η ≤ ρ := by
    calc C * η ≤ C * (ρ / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = ρ := by field_simp
  have hG2 : ∀ i, ContDiff ℝ 2 fun q : ℝ × ℝ => G q.1 i q.2 := fun i =>
    (hG i).of_le (WithTop.coe_le_coe.2 le_top)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1
    (eventually_isPerturbation hG2 hpi hper u₀ hηpos)
  have hSC : ∀ u, |u - u₀| < δ → SameCrossings (2 * Real.pi) (G u₀) (G u) r (C * η) := by
    intro u hu
    have hP := hδP (by rwa [Real.dist_eq])
    exact hstab (G u) η (min_le_left _ _) ⟨hP.periodic, hP.norm_sub_le, fun i x y =>
      (hP.lipschitz i x y).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))⟩
  have hu₀ : |u₀ - u₀| < δ := by simpa using hδ
  -- every double point at time `u₀` has a double point at time `u` nearby
  have hex : ∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t → ∀ u, |u - u₀| < δ →
      ∃ x y, IsCrossing (2 * Real.pi) (G u) i j x y ∧ |x - s| ≤ ρ ∧ |y - t| ≤ ρ := by
    intro i j s t hc u hu
    obtain ⟨x, y, hxy, hx, hy⟩ := (hSC u hu).exists_near i j s t hc
    exact ⟨x, y, hxy, hx.trans hCη, hy.trans hCη⟩
  -- the continuation of the parameters of the double points
  let X : ι → ℝ → ℝ → ℝ := fun i s u =>
    if h : ∃ x, ∃ j t y, IsCrossing (2 * Real.pi) (G u₀) i j s t ∧
        IsCrossing (2 * Real.pi) (G u) i j x y ∧ |x - s| ≤ ρ ∧ |y - t| ≤ ρ
    then Classical.choose h else s
  -- it is the only double point nearby
  have hK1 : ∀ u, |u - u₀| < δ → ∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t → ∀ x y,
      G u i x = G u j y → |x - s| ≤ 2 * ρ → |y - t| ≤ 2 * ρ → x = X i s u := by
    intro u hu i j s t hc x y hxy hx hy
    have hexi : ∃ x, ∃ j t y, IsCrossing (2 * Real.pi) (G u₀) i j s t ∧
        IsCrossing (2 * Real.pi) (G u) i j x y ∧ |x - s| ≤ ρ ∧ |y - t| ≤ ρ := by
      obtain ⟨x', y', h1, h2, h3⟩ := hex i j s t hc u hu
      exact ⟨x', j, t, y', hc, h1, h2, h3⟩
    have hX : X i s u = Classical.choose hexi := dif_pos hexi
    obtain ⟨j₀, t₀, y₀, hc₀, hc₀', hx₀, hy₀⟩ := Classical.choose_spec hexi
    rw [← hX] at hc₀' hx₀
    have hpart : j = j₀ ∧ ∃ k : ℤ, t - t₀ = k * (2 * Real.pi) := by
      rcases hgen.no_triple j i j₀ t s t₀ hc.1.symm hc₀.1 with h | h | h
      · exact absurd h.symm hc.2
      · exact absurd h hc₀.2
      · exact h
    obtain ⟨rfl, k, hk⟩ := hpart
    have hc₁ : IsCrossing (2 * Real.pi) (G u) i j (X i s u) (y₀ + k * (2 * Real.pi)) := by
      have h1 := hc₀'.sub_int_mul (hper u) 0 (-k)
      have e1 : X i s u - ((0 : ℤ) : ℝ) * (2 * Real.pi) = X i s u := by simp
      have e2 : y₀ - ((-k : ℤ) : ℝ) * (2 * Real.pi) = y₀ + k * (2 * Real.pi) := by
        push_cast; ring
      rwa [e1, e2] at h1
    have hy₁ : |y₀ + k * (2 * Real.pi) - t| ≤ ρ := by
      have e : y₀ + k * (2 * Real.pi) - t = y₀ - t₀ := by linarith
      rw [e]
      exact hy₀
    have h1 : |X i s u - x| ≤ r := by
      have h2 := abs_sub_le (X i s u) s x
      rw [abs_sub_comm s x] at h2
      linarith
    have h2 : |y₀ + k * (2 * Real.pi) - y| ≤ r := by
      have h3 := abs_sub_le (y₀ + k * (2 * Real.pi)) t y
      rw [abs_sub_comm t y] at h3
      linarith
    exact ((hSC u hu).unique i j (X i s u) (y₀ + k * (2 * Real.pi)) x y hc₁ hxy h1 h2).1.symm
  have hK : ∀ u, |u - u₀| < δ → ∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t → ∀ x y,
      G u i x = G u j y → |x - s| ≤ 2 * ρ → |y - t| ≤ 2 * ρ → x = X i s u ∧ y = X j t u :=
    fun u hu i j s t hc x y hxy hx hy => ⟨hK1 u hu i j s t hc x y hxy hx hy,
      hK1 u hu j i t s hc.symm y x hxy.symm hy hx⟩
  -- the continuation is a double point
  have hXc : ∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t → ∀ u, |u - u₀| < δ →
      IsCrossing (2 * Real.pi) (G u) i j (X i s u) (X j t u) ∧ |X i s u - s| ≤ ρ ∧
        |X j t u - t| ≤ ρ := by
    intro i j s t hc u hu
    obtain ⟨x, y, hxy, hx, hy⟩ := hex i j s t hc u hu
    obtain ⟨rfl, rfl⟩ := hK u hu i j s t hc x y hxy.1 (by linarith) (by linarith)
    exact ⟨hxy, hx, hy⟩
  refine ⟨δ, hδ, X, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j s t hc u hu
    obtain ⟨h1, h2, -⟩ := hXc i j s t hc u hu
    exact ⟨h1.1, h2.trans hρρ₀⟩
  · intro i j s t hc
    exact (hK u₀ hu₀ i j s t hc s t hc.1 (by simpa using hρpos.le) (by simpa using hρpos.le)).1.symm
  · intro i j s t hc u hu k
    obtain ⟨h1, h2, h3⟩ := hXc i j s t hc u hu
    have hc' : IsCrossing (2 * Real.pi) (G u₀) i j (s + k * (2 * Real.pi)) t := by
      have h4 := hc.sub_int_mul (hper u₀) (-k) 0
      have e1 : s - ((-k : ℤ) : ℝ) * (2 * Real.pi) = s + k * (2 * Real.pi) := by
        push_cast; ring
      have e2 : t - ((0 : ℤ) : ℝ) * (2 * Real.pi) = t := by simp
      rwa [e1, e2] at h4
    have h5 : G u i (X i s u + k * (2 * Real.pi)) = G u j (X j t u) := by
      rw [((hper u i).int_mul k) (X i s u)]
      exact h1.1
    have h6 : |X i s u + k * (2 * Real.pi) - (s + k * (2 * Real.pi))| ≤ 2 * ρ := by
      have e : X i s u + k * (2 * Real.pi) - (s + k * (2 * Real.pi)) = X i s u - s := by ring
      rw [e]
      linarith
    exact (hK u hu i j _ t hc' _ _ h5 h6 (by linarith)).1.symm
  · intro u hu i j x y hxy
    obtain ⟨s, t, hc, hx, hy⟩ := (hSC u hu).exists_crossing i j x y hxy
    exact ⟨s, t, hc, hK u hu i j s t hc x y hxy.1 (by linarith) (by linarith)⟩
  · intro i j s t hc u₁ hu₁T hu₁
    obtain ⟨h1, h2, h3⟩ := hXc i j s t hc u₁ hu₁
    obtain ⟨ψ, hψ1, hψ, hψG⟩ := exists_contDiffAt_crossing hG h1.1
      (htrans u₁ hu₁T i j _ _ h1.1 h1.2)
    have hcont : ContinuousAt ψ u₁ := hψ.continuousAt
    have hnear : ∀ᶠ u in 𝓝 u₁, |(ψ u).1 - X i s u₁| < ρ ∧ |(ψ u).2 - X j t u₁| < ρ := by
      have hf1 : ContinuousAt (fun u => |(ψ u).1 - X i s u₁|) u₁ :=
        ((continuousAt_fst.comp hcont).sub continuousAt_const).abs
      have hf2 : ContinuousAt (fun u => |(ψ u).2 - X j t u₁|) u₁ :=
        ((continuousAt_snd.comp hcont).sub continuousAt_const).abs
      exact (hf1.eventually_lt continuousAt_const (by simpa [hψ1] using hρpos)).and
        (hf2.eventually_lt continuousAt_const (by simpa [hψ1] using hρpos))
    have hopen : ∀ᶠ u in 𝓝 u₁, |u - u₀| < δ :=
      (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const hu₁
    have heq : X i s =ᶠ[𝓝 u₁] fun u => (ψ u).1 := by
      filter_upwards [hψG, hnear, hopen] with u hu1 hu2 hu3
      have h4 : |(ψ u).1 - s| ≤ 2 * ρ := by
        have := abs_sub_le (ψ u).1 (X i s u₁) s
        linarith [hu2.1]
      have h5 : |(ψ u).2 - t| ≤ 2 * ρ := by
        have := abs_sub_le (ψ u).2 (X j t u₁) t
        linarith [hu2.2]
      exact ((hK u hu3 i j s t hc _ _ hu1 h4 h5).1).symm
    exact (contDiffAt_fst.comp u₁ hψ).congr_of_eventuallyEq heq

open Reidemeister in
/-- **Changes of parameter that keep the double points at constant parameters.** Let `G u` be a
jointly smooth family of systems of finitely many closed plane curves of period `2π` whose system
of the time `u₀` is in general position, and let `T` be a set of times at which all double points
are transversal.  Then there are `δ > 0` and maps `Φ u i` of the parameter line, with `Φ u₀ i` the
identity, such that for all `u` with `|u - u₀| < δ` every `Φ u i` is a change of parameter of the
circle, two parameter points have the same image under the reparametrised system
`G u i ∘ Φ u i` exactly if they have the same image under `G u₀`, and `(u, t) ↦ Φ u i t` is smooth
at `(u, t)` for every `t` if `u ∈ T`. -/
theorem exists_reparam_family [Finite ι] {G : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 i q.2)
    (hper : ∀ u i, Periodic (G u i) (2 * Real.pi)) {u₀ : ℝ}
    (hgen : IsGeneric (2 * Real.pi) (G u₀)) {T : Set ℝ}
    (htrans : ∀ u ∈ T, ∀ i j s t, G u i s = G u j t →
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (G u i) s, deriv (G u j) t]) :
    ∃ δ > 0, ∃ Φ : ℝ → ι → ℝ → ℝ, (∀ i t, Φ u₀ i t = t) ∧
      (∀ u, |u - u₀| < δ → ∀ i, IsCircleReparam (Φ u i)) ∧
      (∀ u, |u - u₀| < δ → ∀ i j s t,
        G u i (Φ u i s) = G u j (Φ u j t) ↔ G u₀ i s = G u₀ j t) ∧
      ∀ u ∈ T, |u - u₀| < δ → ∀ i t,
        ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 i q.2) (u, t) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- finitely many parameters of double points in one period of each curve
  obtain ⟨σ, hσ, hsep⟩ := hgen.exists_separation
  have hfin : ∀ i, {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧
      ∃ j t, IsCrossing (2 * Real.pi) (G u₀) i j s t}.Finite := by
    intro i
    refine Set.Finite.of_finite_image (f := fun s : ℝ => ⌊s / σ⌋) ?_ ?_
    · refine (Set.finite_Icc (0 : ℤ) ⌊2 * Real.pi / σ⌋).subset ?_
      rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
      exact ⟨Int.floor_nonneg.2 (div_nonneg hs.1 hσ.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right hs.2.le hσ.le)⟩
    · rintro s ⟨-, j, t, hc⟩ s' ⟨-, j', t', hc'⟩ hfl
      refine hsep i j j' s t s' t' hc hc' ?_
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
      rwa [← sub_div, abs_div, abs_of_pos hσ, div_lt_one hσ] at h1
  let S : ι → Finset ℝ := fun i => (hfin i).toFinset
  have hS : ∀ i s, s ∈ S i ↔ s ∈ Ico 0 (2 * Real.pi) ∧
      ∃ j t, IsCrossing (2 * Real.pi) (G u₀) i j s t := fun i s => (hfin i).mem_toFinset
  have hSinc : ∀ i, ∀ s ∈ S i, ∀ s' ∈ S i, s' ≠ s → ∀ k : ℤ, s - s' ≠ k * (2 * Real.pi) := by
    intro i s hs s' hs' hne k hk
    have h1 := ((hS i s).1 hs).1
    have h2 := ((hS i s').1 hs').1
    have hk0 : k = 0 := by
      by_contra hk0
      have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h4 : |s - s'| < 2 * Real.pi := by
        rw [abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [hk, abs_mul, abs_of_pos hpi] at h4
      nlinarith
    rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul] at hk
    exact hne (by linarith)
  -- small displacements of these parameters are induced by changes of parameter
  obtain ⟨ρ₀, hρ₀, hρS⟩ := Reidemeister.exists_pos_forall_of_finite
    (Q := fun i ρ => ∀ d : ℝ → ℝ, (∀ s ∈ S i, |d s| ≤ ρ) →
      ∀ t, 0 < deriv (CircleInterpolation.shift (S i) d) t) (fun i => by
      obtain ⟨ρ, hρ, h⟩ := CircleInterpolation.exists_forall_deriv_shift_pos (S i)
      exact ⟨ρ, hρ, fun ρ' _ hle d hd => h d fun s hs => (hd s hs).trans hle⟩)
  obtain ⟨δ, hδ, X, hXa, hXb, hXc, hXd, hXe⟩ :=
    exists_crossing_continuation hG hper hgen htrans hρ₀
  let Φ : ℝ → ι → ℝ → ℝ := fun u i => CircleInterpolation.shift (S i) fun s => X i s u - s
  -- the changes of parameter follow the double points
  have hΦX : ∀ u, |u - u₀| < δ → ∀ i j s t, IsCrossing (2 * Real.pi) (G u₀) i j s t →
      Φ u i s = X i s u := by
    intro u hu i j s t hc
    obtain ⟨k, hk⟩ := Reidemeister.exists_int_sub_mem_Ico hpi s
    have hc' : IsCrossing (2 * Real.pi) (G u₀) i j (s - k * (2 * Real.pi)) t := by
      have h4 := hc.sub_int_mul (hper u₀) k 0
      have e2 : t - ((0 : ℤ) : ℝ) * (2 * Real.pi) = t := by simp
      rwa [e2] at h4
    have hmem : s - k * (2 * Real.pi) ∈ S i := (hS i _).2 ⟨hk, j, t, hc'⟩
    have e : s = (s - k * (2 * Real.pi)) + k * (2 * Real.pi) := by ring
    have h1 : Φ u i (s - k * (2 * Real.pi)) = X i (s - k * (2 * Real.pi)) u := by
      have h2 := CircleInterpolation.shift_apply_mem (fun s => X i s u - s) (hSinc i) hmem
      simp only [Φ]
      rw [h2]
      ring
    calc Φ u i s = Φ u i ((s - k * (2 * Real.pi)) + k * (2 * Real.pi)) := by rw [← e]
      _ = Φ u i (s - k * (2 * Real.pi)) + k * (2 * Real.pi) :=
          CircleInterpolation.shift_add_int_mul _ _ _ _
      _ = X i (s - k * (2 * Real.pi)) u + k * (2 * Real.pi) := by rw [h1]
      _ = X i ((s - k * (2 * Real.pi)) + k * (2 * Real.pi)) u := (hXc i j _ t hc' u hu k).symm
      _ = X i s u := by rw [← e]
  have hrep : ∀ u, |u - u₀| < δ → ∀ i, IsCircleReparam (Φ u i) := by
    intro u hu i
    refine ⟨CircleInterpolation.contDiff_shift _ _, CircleInterpolation.shift_add_two_pi _ _, ?_⟩
    refine hρS i _ fun s hs => ?_
    obtain ⟨-, j, t, hc⟩ := (hS i s).1 hs
    exact (hXa i j s t hc u hu).2
  refine ⟨δ, hδ, Φ, ?_, hrep, ?_, ?_⟩
  · intro i t
    refine CircleInterpolation.shift_of_forall_eq_zero (fun s hs => ?_) t
    obtain ⟨-, j, t', hc⟩ := (hS i s).1 hs
    rw [hXb i j s t' hc, sub_self]
  · intro u hu i j s t
    constructor
    · intro h
      by_cases hsp : Reidemeister.SameParam (2 * Real.pi) i j (Φ u i s) (Φ u j t)
      · obtain ⟨rfl, k, hk⟩ := hsp
        have h1 : Φ u i s = Φ u i (t + k * (2 * Real.pi)) := by
          rw [(hrep u hu i).add_int_mul]
          linarith
        rw [(hrep u hu i).strictMono.injective h1]
        exact ((hper u₀ i).int_mul k) t
      · obtain ⟨s₁, t₁, hc, hs₁, ht₁⟩ := hXd u hu i j _ _ ⟨h, hsp⟩
        rw [← hΦX u hu i j s₁ t₁ hc] at hs₁
        rw [← hΦX u hu j i t₁ s₁ hc.symm] at ht₁
        rw [(hrep u hu i).strictMono.injective hs₁, (hrep u hu j).strictMono.injective ht₁]
        exact hc.1
    · intro h
      by_cases hsp : Reidemeister.SameParam (2 * Real.pi) i j s t
      · obtain ⟨rfl, k, hk⟩ := hsp
        have e : s = t + k * (2 * Real.pi) := by linarith
        rw [e, (hrep u hu i).add_int_mul]
        exact ((hper u i).int_mul k) _
      · have hc : IsCrossing (2 * Real.pi) (G u₀) i j s t := ⟨h, hsp⟩
        rw [hΦX u hu i j s t hc, hΦX u hu j i t s hc.symm]
        exact (hXa i j s t hc u hu).1
  · intro u huT hu i t
    show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2 +
      ∑ s ∈ S i, CircleInterpolation.lagrange (S i) s q.2 * (X i s q.1 - s)) (u, t)
    refine contDiffAt_snd.add (ContDiffAt.sum fun s hs => ?_)
    obtain ⟨-, j, t', hc⟩ := (hS i s).1 hs
    exact ((CircleInterpolation.contDiff_lagrange (S i) s).contDiffAt.comp (u, t)
      contDiffAt_snd).mul (((hXe i j s t' hc u huT hu).comp (u, t) contDiffAt_fst).sub
        contDiffAt_const)

end Diagram

end Continuation

section PlaneIsotopy

/-! ### Plane isotopy of the diagrams -/

open Set Function Filter Topology
open scoped ContDiff Manifold

namespace Diagram

variable {n : ℕ}

/-- **The curves of a family of links are locally carried along by the plane.** Let `F u` be a
jointly smooth family of links in `ℝ³` whose vertical projections at the times `u` of `[a, b]`
are the plane diagrams `D u`.  For the times `u` of `[a, b]` near a time `u₀` there are a path of
times from `u₀` to `u` and changes of parameter along it that keep the double points at constant
parameters, and an isotopy of the plane carries the curves of `D u₀` to the reparametrised ones
of `D u`, the overcrossings to the overcrossings. -/
theorem eventually_exists_isotopy_of_family
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {a b : ℝ}
    (D : ℝ → PlaneDiagram n) (hD : ∀ u ∈ Icc a b, (D u).IsProjectionOf (F u)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc a b) : ∀ᶠ u in 𝓝[Icc a b] u₀, ∃ (γ : ℝ → ℝ) (φ : ℝ → Fin n → ℝ → ℝ),
      Continuous γ ∧ γ 0 = u₀ ∧ γ 1 = u ∧ (∀ v, γ v ∈ Icc a b) ∧
      (∀ v i, IsCircleReparam (φ v i)) ∧ (∀ i t, φ 0 i t = t) ∧
      (∀ i t, Continuous fun v => φ v i t) ∧
      (∀ v i j s t, D (γ v) i (φ v i s) = D (γ v) j (φ v j t) ↔ D u₀ i s = D u₀ j t) ∧
      Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun x : Fin n × ℝ => D u₀ x.1 x.2) (fun x : Fin n × ℝ => D u x.1 (φ 1 x.1 x.2)) ∧
      ∀ i t, (D u₀).IsOver i t ↔ (D u).IsOver i (φ 1 i t) := by
  set G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u i t => vertProj (F u i t)
    with hG_def
  have hG : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 i q.2 := fun i =>
    contDiff_vertProj.comp (hF i)
  have hper : ∀ u i, Periodic (G u i) (2 * Real.pi) := fun u i t =>
    congrArg vertProj ((F u).periodic i t)
  have hGD : ∀ u ∈ Icc a b, ∀ i, G u i = D u i := fun u hu i =>
    funext fun t => ((hD u hu).1 i t).symm
  have hgen : Reidemeister.IsGeneric (2 * Real.pi) (G u₀) :=
    Reidemeister.isGeneric_of_isProjectionOf (hD u₀ hu₀)
  have htrans : ∀ u ∈ Icc a b, ∀ i j s t, G u i s = G u j t →
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (G u i) s, deriv (G u j) t] := by
    intro u hu i j s t h hne
    rw [hGD u hu i, hGD u hu j] at h ⊢
    exact (D u).transversal h hne
  obtain ⟨δ, hδ, Φ, hΦ0, hΦrep, hΦconst, hΦsmooth⟩ := exists_reparam_family hG hper hgen htrans
  have hmem : {u | |u - u₀| < δ} ∈ 𝓝 u₀ := by
    have h := Metric.ball_mem_nhds u₀ hδ
    have e : Metric.ball u₀ δ = {u | |u - u₀| < δ} := by
      ext u
      simp [Real.dist_eq]
    rwa [e] at h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hmem] with u hu huδ
  have huδ' : |u - u₀| < δ := huδ
  -- a smooth run through the times between `u₀` and `u`
  set c : ℝ → ℝ := fun v => u₀ + (u - u₀) * Real.smoothTransition v with hc_def
  have hc0 : c 0 = u₀ := by simp [hc_def, Real.smoothTransition.zero]
  have hc1 : c 1 = u := by simp [hc_def, Real.smoothTransition.one]
  have hcmem : ∀ v, c v ∈ Icc a b ∧ |c v - u₀| < δ := by
    intro v
    have h0 := Real.smoothTransition.nonneg v
    have h1 := Real.smoothTransition.le_one v
    refine ⟨?_, ?_⟩
    · have e : c v = (1 - Real.smoothTransition v) • u₀ + Real.smoothTransition v • u := by
        simp only [hc_def, smul_eq_mul]
        ring
      rw [e]
      exact (convex_Icc a b) hu₀ hu (sub_nonneg.2 h1) h0 (by ring)
    · have e : c v - u₀ = (u - u₀) * Real.smoothTransition v := by
        simp only [hc_def]
        ring
      rw [e, abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans_lt huδ'
  have hcsmooth : ContDiff ℝ ∞ c :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hrep : ∀ v i, IsCircleReparam (Φ (c v) i) := fun v i => hΦrep (c v) (hcmem v).2 i
  -- the family with the double points at constant parameters
  have hΦc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ (c q.1) i q.2 := by
    intro i
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (c q.1, q.2)) q :=
      ((hcsmooth.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact (hΦsmooth (c q.1) (hcmem q.1).1 (hcmem q.1).2 i q.2).comp q h1
  set H : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun v i t => G (c v) i (Φ (c v) i t)
    with hH_def
  have hH : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 i q.2 := fun i =>
    (hG i).comp ((hcsmooth.comp contDiff_fst).prodMk (hΦc i))
  have hHD : ∀ v i t, H v i t = D (c v) i (Φ (c v) i t) := fun v i t =>
    congrFun (hGD (c v) (hcmem v).1 i) _
  have hH0 : ∀ i t, H 0 i t = D u₀ i t := by
    intro i t
    rw [hHD, hc0, hΦ0]
  have hH1 : ∀ i t, H 1 i t = D u i (Φ u i t) := by
    intro i t
    rw [hHD, hc1]
  have hHderiv : ∀ v i t,
      deriv (H v i) t = deriv (Φ (c v) i) t • deriv (D (c v) i) (Φ (c v) i t) := by
    intro v i t
    have e : H v i = D (c v) i ∘ Φ (c v) i := funext fun t => hHD v i t
    rw [e]
    exact deriv.scomp t (((D (c v)).contDiff i).differentiable (by simp) _)
      ((hrep v i).1.differentiable (by simp) t)
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := exists_diffeomorph_family_of_crossingFamily_Icc (F := H)
    zero_le_one hH
    (fun v _ i t => by
      show G (c v) i (Φ (c v) i (t + 2 * Real.pi)) = G (c v) i (Φ (c v) i t)
      rw [(hrep v i).2.1]
      exact hper (c v) i _)
    (fun v _ i t => by
      rw [hHderiv]
      exact smul_ne_zero ((hrep v i).2.2 t).ne' ((D (c v)).deriv_ne_zero i _))
    (fun v _ i j s t => by
      rw [hH0, hH0, ← congrFun (hGD u₀ hu₀ i) s, ← congrFun (hGD u₀ hu₀ j) t]
      exact hΦconst (c v) (hcmem v).2 i j s t)
    (fun v _ i j s t h hne => by
      rw [hHderiv, hHderiv]
      have h' : D (c v) i (Φ (c v) i s) = D (c v) j (Φ (c v) j t) := by
        rw [← hHD, ← hHD]
        exact h
      have hne' : ¬ SameParam i j (Φ (c v) i s) (Φ (c v) j t) := fun hsp =>
        hne ((sameParam_reparam_iff (hrep v)).1 hsp)
      have hli := (D (c v)).transversal h' hne'
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro x y hxy
      have h2 := hli (x * deriv (Φ (c v) i) s) (y * deriv (Φ (c v) j) t) (by
        rw [mul_smul, mul_smul]
        exact hxy)
      exact ⟨(mul_eq_zero.1 h2.1).resolve_right ((hrep v i).2.2 s).ne',
        (mul_eq_zero.1 h2.2).resolve_right ((hrep v j).2.2 t).ne'⟩)
    (fun i j k s t r h h' => by
      rw [hH0, hH0] at h h'
      exact (D u₀).no_triple h h')
  -- the diffeomorphisms of the plane carry `D u₀` to the reparametrised `D u`
  have hiso : Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : Fin n × ℝ => D u₀ x.1 x.2) (fun x : Fin n × ℝ => D u x.1 (Φ u x.1 x.2)) := by
    refine ⟨inferInstance, inferInstance, ψ, Knot.Link.contMDiff_prod_self_iff_contDiff.2 hψ, hψ0,
      funext fun x => ?_⟩
    have h := hψ1 x.1 x.2
    rw [hH0, hH1] at h
    exact h
  refine ⟨c, fun v i => Φ (c v) i, hcsmooth.continuous, hc0, hc1, fun v => (hcmem v).1, hrep,
    fun i t => by simp only [hc0, hΦ0],
    fun i t => (hΦc i).continuous.comp (continuous_id.prodMk continuous_const), fun v i j s t => by
      rw [← hGD _ (hcmem v).1, ← hGD _ (hcmem v).1, ← hGD u₀ hu₀, ← hGD u₀ hu₀]
      exact hΦconst (c v) (hcmem v).2 i j s t, by simpa only [hc1] using hiso, fun i t => ?_⟩
  simp only [hc1]
  -- the overcrossings: the difference of the heights at a crossing keeps its sign
  have hcont : ∀ i t, Continuous fun v => F (c v) i (Φ (c v) i t) := by
    intro i t
    have h1 : Continuous fun v : ℝ => (c v, Φ (c v) i t) :=
      hcsmooth.continuous.prodMk ((hΦc i).continuous.comp (continuous_id.prodMk continuous_const))
    exact (hF i).continuous.comp h1
  have key : ∀ j t', D u₀ i t = D u₀ j t' → ¬ SameParam i j t t' →
      ((D u₀).IsOver i t ↔ (D u).IsOver i (Φ u i t)) := by
    intro j t' h hne
    have hG0 : G u₀ i t = G u₀ j t' := by
      rw [hGD u₀ hu₀ i, hGD u₀ hu₀ j]
      exact h
    set g : ℝ → ℝ := fun v => F (c v) i (Φ (c v) i t) 2 - F (c v) j (Φ (c v) j t') 2 with hg_def
    have hgc : Continuous g :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hcont i t)).sub
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hcont j t'))
    have hg0 : ∀ v, g v ≠ 0 := by
      intro v hv
      have h1 : G (c v) i (Φ (c v) i t) = G (c v) j (Φ (c v) j t') :=
        (hΦconst (c v) (hcmem v).2 i j t t').2 hG0
      have h2 := eq_of_vertProj_eq_of_height_eq h1 (sub_eq_zero.1 hv)
      exact hne ((sameParam_reparam_iff (hrep v)).1 ((F (c v)).injective h2))
    have hsign : 0 < g 0 ↔ 0 < g 1 := by
      constructor
      · intro h0
        by_contra h1
        have h1' : g 1 < 0 := lt_of_le_of_ne (not_lt.1 h1) (hg0 1)
        obtain ⟨v, -, hv⟩ := intermediate_value_Icc' zero_le_one hgc.continuousOn
          ⟨h1'.le, h0.le⟩
        exact hg0 v hv
      · intro h1
        by_contra h0
        have h0' : g 0 < 0 := lt_of_le_of_ne (not_lt.1 h0) (hg0 0)
        obtain ⟨v, -, hv⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn
          ⟨h0'.le, h1.le⟩
        exact hg0 v hv
    have e0 : g 0 = F u₀ i t 2 - F u₀ j t' 2 := by simp only [hg_def, hc0, hΦ0]
    have e1 : g 1 = F u i (Φ u i t) 2 - F u j (Φ u j t') 2 := by simp only [hg_def, hc1]
    have h' : D u i (Φ u i t) = D u j (Φ u j t') := by
      have h1 := (hΦconst u huδ' i j t t').2 hG0
      rwa [hGD u hu i, hGD u hu j] at h1
    have hne' : ¬ SameParam i j (Φ u i t) (Φ u j t') := fun hsp =>
      hne ((sameParam_reparam_iff (hΦrep u huδ')).1 hsp)
    rw [(hD u₀ hu₀).2 i j t t' h hne, (hD u hu).2 i j _ _ h' hne', ← sub_pos,
      ← sub_pos (a := F u i (Φ u i t) 2), ← e0, ← e1]
    exact hsign
  by_cases hcr : ∃ j t', D u₀ i t = D u₀ j t' ∧ ¬ SameParam i j t t'
  · obtain ⟨j, t', h, hne⟩ := hcr
    exact key j t' h hne
  · constructor
    · intro ho
      exact absurd ((D u₀).isOver_crossing ho) hcr
    · intro ho
      obtain ⟨j, y, h, hne⟩ := (D u).isOver_crossing ho
      obtain ⟨t', rfl⟩ := (hΦrep u huδ' j).surjective y
      exfalso
      apply hcr
      refine ⟨j, t', ?_, fun hsp => hne ((sameParam_reparam_iff (hΦrep u huδ')).2 hsp)⟩
      have h1 := (hΦconst u huδ' i j t t').1 (by
        rw [hGD u hu i, hGD u hu j]
        exact h)
      rwa [hGD u₀ hu₀ i, hGD u₀ hu₀ j] at h1

/-- **Diagrams of a family of links are locally plane isotopic.** Let `F u` be a jointly smooth
family of links in `ℝ³` whose vertical projections at the times `u` of `[a, b]` are the plane
diagrams `D u`.  Then for every time `u₀` of `[a, b]` the diagrams `D u` of the times `u` of
`[a, b]` near `u₀` are plane isotopic to `D u₀`. -/
theorem eventually_numberedIsotopic_of_family
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {a b : ℝ}
    (D : ℝ → PlaneDiagram n) (hD : ∀ u ∈ Icc a b, (D u).IsProjectionOf (F u)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc a b) : ∀ᶠ u in 𝓝[Icc a b] u₀, (D u).NumberedIsotopic (D u₀) :=
  (eventually_exists_isotopy_of_family F hF D hD hu₀).mono
    fun _ ⟨_, φ, _, _, _, _, hrep, _, _, _, hiso, hover⟩ => ⟨φ 1, hrep 1, hiso.symm, hover⟩

/-- **A family of links with regular projection has plane isotopic diagrams.** Let `F u` be a
jointly smooth family of links in `ℝ³` and suppose that for every time `u` of `[a, b]` the
vertical projection of `F u` is a plane diagram `D u`.  Then the diagrams `D a` and `D b` are
plane isotopic. -/
theorem numberedIsotopic_of_family
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {a b : ℝ} (hab : a ≤ b)
    (D : ℝ → PlaneDiagram n) (hD : ∀ u ∈ Icc a b, (D u).IsProjectionOf (F u)) :
    (D a).NumberedIsotopic (D b) :=
  isPreconnected_Icc.induction₂ (fun u v => (D u).NumberedIsotopic (D v))
    (fun _ hu₀ => (eventually_numberedIsotopic_of_family F hF D hD hu₀).mono fun _ h => h.symm)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)

end Diagram

end PlaneIsotopy

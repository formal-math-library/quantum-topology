import Canon.Geometry.Manifold.AlmostComplex
import Canon.Geometry.Manifold.SmoothConvergence
import Canon.Lemmas.Geometry.Manifold.SmoothConvergence.Endomorphism
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Lemmas.Manifold.ScaleLine
import Canon.Models.SmoothConvergenceModel
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Tests for smooth convergence

A constant family converges to its member, a jointly smooth family to the member of the limit
parameter, on compact parts only (`x / n → 0` on the whole line), and the model space gives back
locally uniform convergence of all derivatives.  Alternating constants do not converge, smooth
limits of maps are their pointwise limits, and `sin (n x) / n` tends to `0` uniformly but not
smoothly.  Spikes at one point that shrink to `0` converge pointwise and not smoothly, as maps and
as fields of endomorphisms.  A bump that runs into a point does not converge near it, and
fields of endomorphisms converge with their derivatives.

Maps into a manifold have at most one limit.  On an open set they converge exactly when, in every
chart of the smooth structure and on every compact part that the limit sends into it, all
derivatives converge uniformly; diffeomorphisms preserve this.  Turned circles converge, and so do
shifts of a line whose preferred charts differ by a dilation.  Automorphisms of the disc that push
it to a point of the circle converge off the opposite point and not on the closed disc.

Fields of endomorphisms have at most one limit, which is smooth, and converge exactly when their
matrices do in every chart of the smooth structure.  On every manifold the identities converge to
the identity, and an almost complex structure that is turned towards an anticommuting one converges
to the given one as the angle tends to `0`.
-/

namespace Manifold.SmoothConvergenceSanity

open Filter Set Metric Bundle
open scoped Manifold ContDiff Topology

section General

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A constant family converges to its member. -/
theorem tendstoSmoothlyOn_const {g : V → M} {S : Set V} (hg : ContMDiffOn 𝓘(ℝ, V) I ∞ g S)
    (p : Filter ι) : TendstoSmoothlyOn I (fun _ => g) g p S := by
  refine ⟨hg, fun z₀ hz₀ => ⟨S ∩ g ⁻¹' (extChartAt I (g z₀)).source,
    inter_mem self_mem_nhdsWithin ((hg.continuousOn z₀ hz₀).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds _)), inter_subset_left, fun z hz => hz.2,
    .of_forall fun _ z hz => ⟨hz.2, hg z hz.1⟩, fun k => ?_⟩⟩
  exact fun u hu => .of_forall fun _ z _ => refl_mem_uniformity hu

/-- A smooth limit is the pointwise limit. -/
theorem tendsto_apply [I.Boundaryless] {f : ι → V → M} {g : V → M} {p : Filter ι} {S : Set V}
    (h : TendstoSmoothlyOn I f g p S) {z : V} (hz : z ∈ S) :
    Tendsto (fun i => f i z) p (𝓝 (g z)) := by
  obtain ⟨K, hK, -, hg, hev, hu⟩ := h.2 z hz
  have hzK : z ∈ K := mem_of_mem_nhdsWithin hz hK
  have h0 := (hu 0).tendsto_at hzK
  have hc : Tendsto (fun i => extChartAt I (g z) (f i z)) p (𝓝 (extChartAt I (g z) (g z))) := by
    have := ((continuous_eval_const (fun i => i.elim0)).tendsto _).comp h0
    simpa [Function.comp_def] using this
  refine (((continuousAt_extChartAt_symm (g z)).tendsto.comp hc).congr' ?_).trans
    (le_of_eq (by simp))
  filter_upwards [hev] with i hi
  exact (extChartAt I (g z)).left_inv (hi z hzK).1

/-- The part of the set only matters. -/
theorem contMDiffOn_limit {f : ι → V → M} {g : V → M} {p : Filter ι} {S : Set V}
    (h : TendstoSmoothlyOn I f g p S) : ContMDiffOn 𝓘(ℝ, V) I ∞ g S := h.1

end General

/-- `z + 1 / (n + 1)` tends to the identity smoothly on the whole plane. -/
theorem tendstoSmoothlyOn_translate :
    TendstoSmoothlyOn 𝓘(ℝ, ℂ) (fun (n : ℕ) (z : ℂ) => z + ((1 : ℝ) / (n + 1) : ℝ))
      (fun z => z) atTop univ := by
  have h := tendstoSmoothlyOn_of_contDiffOn (F := fun x : ℝ × ℂ => x.2 + (x.1 : ℂ)) isOpen_univ
    ((contDiff_snd.add (Complex.ofRealCLM.contDiff.comp contDiff_fst)).contDiffOn)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) uniqueDiffOn_univ
    (fun z _ => mem_univ _)
  simpa using h

/-- `x / (n + 1)` tends to `0` smoothly on the whole line, where it is not uniformly small. -/
theorem tendstoSmoothlyOn_flatten :
    TendstoSmoothlyOn 𝓘(ℝ, ℝ) (fun (n : ℕ) (x : ℝ) => (1 : ℝ) / (n + 1) * x)
        (fun _ => 0) atTop univ ∧
      ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => (1 : ℝ) / (n + 1) * x) (fun _ => 0) atTop
        univ := by
  constructor
  · have h := tendstoSmoothlyOn_of_contDiffOn (F := fun x : ℝ × ℝ => x.1 * x.2) isOpen_univ
      (contDiff_fst.mul contDiff_snd).contDiffOn
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) uniqueDiffOn_univ
      (fun z _ => mem_univ _)
    simpa using h
  · rw [Metric.tendstoUniformlyOn_iff]
    intro h
    obtain ⟨n, hn⟩ := (h 1 one_pos).exists
    have := hn ((n : ℝ) + 1) trivial
    rw [one_div, inv_mul_cancel₀ (by positivity), Real.dist_eq] at this
    norm_num at this

/-- Alternating constants converge to nothing. -/
theorem not_tendstoSmoothlyOn_alternating (g : ℝ → ℝ) :
    ¬ TendstoSmoothlyOn 𝓘(ℝ, ℝ) (fun (n : ℕ) (_ : ℝ) => (-1 : ℝ) ^ n) g atTop univ := fun h => by
  have h1 := tendsto_apply h (mem_univ (0 : ℝ))
  have h2 : Tendsto (fun n : ℕ => (-1 : ℝ) ^ (2 * n)) atTop (𝓝 (g 0)) :=
    h1.comp (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n two_pos) tendsto_id)
  have h3 : Tendsto (fun n : ℕ => (-1 : ℝ) ^ (2 * n + 1)) atTop (𝓝 (g 0)) :=
    h1.comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id)
  simp only [pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul, tendsto_const_nhds_iff] at h2 h3
  linarith

/-- `sin ((n + 1) x) / (n + 1)` tends to `0` uniformly on the line but not smoothly: its first
derivative at `0` is `1`. -/
theorem not_tendstoSmoothlyOn_oscillation :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => Real.sin ((n + 1) * x) / (n + 1)) (fun _ => 0)
        atTop univ ∧
      ¬ TendstoSmoothlyOn 𝓘(ℝ, ℝ) (fun (n : ℕ) (x : ℝ) => Real.sin ((n + 1) * x) / (n + 1))
        (fun _ => 0) atTop univ := by
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (Iio_mem_nhds hε)] with n hn x _
    rw [Real.dist_eq, zero_sub, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    refine lt_of_le_of_lt ?_ hn
    gcongr
    exact Real.abs_sin_le_one _
  · intro h
    rw [tendstoSmoothlyOn_model_iff] at h
    obtain ⟨K, hK, -, -, hu⟩ := h.2 0 (mem_univ _)
    have h1 := (hu 1).tendsto_at (mem_of_mem_nhdsWithin (mem_univ _) hK)
    have h2 := ((continuous_eval_const (fun _ : Fin 1 => (1 : ℝ))).tendsto _).comp h1
    have hd : ∀ n : ℕ, deriv (fun x : ℝ => Real.sin ((n + 1) * x) / (n + 1)) 0 = 1 := fun n => by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin).div_const ((n : ℝ) + 1)
      refine this.deriv.trans ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [this]
    simp only [Function.comp_def, iteratedFDerivWithin_univ, ← iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_one, hd, deriv_const, tendsto_const_nhds_iff] at h2
    norm_num at h2

/-- The part of a map off the set plays no role. -/
theorem tendstoSmoothlyOn_congr {ι : Type*} {p : Filter ι} {f f' : ι → ℝ → ℝ} {g : ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i, EqOn (f i) (f' i) S) (h : TendstoSmoothlyOn 𝓘(ℝ, ℝ) f g p S) :
    TendstoSmoothlyOn 𝓘(ℝ, ℝ) f' g p S := by
  rw [tendstoSmoothlyOn_model_iff] at h ⊢
  refine ⟨h.1, fun z₀ hz₀ => ?_⟩
  obtain ⟨K, hK, hKS, hev, hu⟩ := h.2 z₀ hz₀
  refine ⟨K, hK, hKS, hev.mono fun i hi z hz => (hi z hz).congr (fun y hy => (hf i hy).symm)
    (hf i (hKS hz)).symm, fun k => (hu k).congr (.of_forall fun i z hz => ?_)⟩
  exact iteratedFDerivWithin_congr (hf i) (hKS hz) k

/-- On a vector space constant fields converge exactly when their endomorphisms do. -/
theorem tendstoSmoothlyEndomorphism_const_iff {ι : Type*} {p : Filter ι}
    (A : ι → ℂ →L[ℝ] ℂ) (B : ℂ →L[ℝ] ℂ) :
    TendstoSmoothlyEndomorphism 𝓘(ℝ, ℂ) (M := ℂ) (fun i _ => A i) (fun _ => B) p ↔
      Tendsto A p (𝓝 B) := by
  have e : ∀ (C : ℂ →L[ℝ] ℂ) (x y : ℂ),
      inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id id (fun _ : ℂ => C) x y = C := fun C x y => by
    rw [inTangentCoordinates_model_space]
  simp only [TendstoSmoothlyEndomorphism, e, extChartAt_model_space_eq_id,
    PartialEquiv.refl_target, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id]
  refine ⟨fun h => tendsto_apply (h 0) (mem_univ (0 : ℂ)), fun h x => ?_⟩
  exact tendstoSmoothlyOn_of_contDiffOn (F := fun q : (ℂ →L[ℝ] ℂ) × ℂ => q.1) isOpen_univ
    contDiff_fst.contDiffOn h uniqueDiffOn_univ (fun z _ => mem_univ _)

/-- Shrinking spikes at `0` do not converge smoothly: their members are not smooth. -/
theorem not_tendstoSmoothlyOn_spike :
    ¬ TendstoSmoothlyOn 𝓘(ℝ, ℝ)
      (fun (n : ℕ) (x : ℝ) => if x = 0 then (1 : ℝ) / (n + 1) else 0) (fun _ => 0) atTop univ :=
  fun h => by
  rw [tendstoSmoothlyOn_model_iff] at h
  obtain ⟨K, hK, -, hev, -⟩ := h.2 0 (mem_univ _)
  obtain ⟨n, hn⟩ := hev.exists
  have h1 := ((hn 0 (mem_of_mem_nhdsWithin (mem_univ _) hK)).continuousWithinAt.continuousAt
    univ_mem).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have e := tendsto_nhds_unique h1
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (if_neg hx).symm))
  simp at e
  exact absurd e (Nat.cast_add_one_ne_zero n)

/-- Fields of endomorphisms that differ from `0` at one point, there by less and less, do not
converge smoothly. -/
theorem not_tendstoSmoothlyEndomorphism_spike :
    ¬ TendstoSmoothlyEndomorphism 𝓘(ℝ, ℂ) (M := ℂ)
      (fun (n : ℕ) z => (if z = 0 then (1 : ℝ) / (n + 1) else 0) • ContinuousLinearMap.id ℝ ℂ)
      (fun _ => 0) atTop := fun h => by
  have h0 := h (0 : ℂ)
  simp only [inTangentCoordinates_model_space, extChartAt_model_space_eq_id,
    PartialEquiv.refl_target, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id] at h0
  rw [tendstoSmoothlyOn_model_iff] at h0
  obtain ⟨K, hK, -, hev, -⟩ := h0.2 0 (mem_univ _)
  obtain ⟨n, hn⟩ := hev.exists
  have hc := ((hn 0 (mem_of_mem_nhdsWithin (mem_univ _) hK)).continuousWithinAt.continuousAt
    univ_mem).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have h2 : Tendsto (fun z : ℂ => (if z = 0 then (1 : ℝ) / (n + 1) else 0) •
      ContinuousLinearMap.id ℝ ℂ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      ext; simp [show z ≠ 0 from hz])
  have e := congrArg (fun A : ℂ →L[ℝ] ℂ => (A 1).re) (tendsto_nhds_unique hc h2)
  simp at e
  exact e.elim (Nat.cast_add_one_ne_zero n) (Nat.cast_add_one_ne_zero n)

/-- Convergence is uniform near every point: a bump that runs into `0` tends to `0` with all
derivatives at every point, and does not converge smoothly. -/
theorem not_tendstoSmoothlyOn_runningBump :
    ¬ TendstoSmoothlyOn 𝓘(ℝ, ℝ)
      (fun (n : ℕ) (x : ℝ) =>
        (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) ((n + 1) * x))
      (fun _ => 0) atTop univ := fun h => by
  rw [tendstoSmoothlyOn_model_iff] at h
  obtain ⟨K, hK, -, -, hu⟩ := h.2 0 (mem_univ _)
  rw [nhdsWithin_univ] at hK
  obtain ⟨n, hn, hnK⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hu 0) (1 / 2) (by norm_num)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually hK)).exists
  have := hn _ hnK
  rw [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, LinearIsometryEquiv.dist_map] at this
  have h1 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := mul_one_div_cancel (by positivity)
  rw [h1, ContDiffBump.one_of_mem_closedBall _ (by simp)] at this
  norm_num [Real.dist_eq] at this

/-- Fields of endomorphisms converge with their derivatives: `sin ((n + 1) x) / (n + 1)` times
the identity tends to `0` at every point but not smoothly. -/
theorem not_tendstoSmoothlyEndomorphism_oscillation :
    ¬ TendstoSmoothlyEndomorphism 𝓘(ℝ, ℝ) (M := ℝ)
      (fun (n : ℕ) x => (Real.sin ((n + 1) * x) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ)
      (fun _ => (0 : ℝ →L[ℝ] ℝ)) atTop := fun h => by
  have h0 := h (0 : ℝ)
  have e : ∀ (C : ℝ → ℝ →L[ℝ] ℝ) (x y : ℝ),
      inTangentCoordinates 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id id C x y = C y := fun C x y => by
    rw [inTangentCoordinates_model_space]
  simp only [e, extChartAt_model_space_eq_id, PartialEquiv.refl_target, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id] at h0
  rw [tendstoSmoothlyOn_model_iff] at h0
  obtain ⟨K, hK, -, -, hu⟩ := h0.2 0 (mem_univ _)
  have h1 := (hu 1).tendsto_at (mem_of_mem_nhdsWithin (mem_univ _) hK)
  have h2 := ((continuous_eval_const (fun _ : Fin 1 => (1 : ℝ))).tendsto _).comp h1
  have hd : ∀ n : ℕ, deriv (fun x : ℝ =>
      (Real.sin ((n + 1) * x) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ) 0 =
        ContinuousLinearMap.id ℝ ℝ := fun n => by
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin.div_const
      ((n : ℝ) + 1)).smul_const (ContinuousLinearMap.id ℝ ℝ)).deriv.trans ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [this]
  simp only [Function.comp_def, iteratedFDerivWithin_univ, ← iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_one, hd, deriv_const, tendsto_const_nhds_iff] at h2
  exact one_ne_zero (congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) h2)

section Charts

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ι → V → M}
  {g g' : V → M} {p : Filter ι} {S : Set V}

/-- Limits are unique. -/
theorem eqOn_limit [T2Space M] [p.NeBot] (h : TendstoSmoothlyOn I f g p S)
    (h' : TendstoSmoothlyOn I f g' p S) : EqOn g g' S := fun _ hz =>
  tendsto_nhds_unique (h.tendsto_apply hz) (h'.tendsto_apply hz)

/-- On an open set this is uniform convergence of all derivatives on compact parts, read in every
chart. -/
theorem tendstoSmoothlyOn_iff_of_isOpen [IsManifold I ∞ M] [FiniteDimensional ℝ V]
    (hS : IsOpen S) : TendstoSmoothlyOn I f g p S ↔ ContMDiffOn 𝓘(ℝ, V) I ∞ g S ∧
      ∀ e ∈ IsManifold.maximalAtlas I ∞ M, ∀ K ⊆ S, IsCompact K → MapsTo g K e.source →
        (∀ᶠ i in p, ∀ z ∈ K, f i z ∈ e.source ∧ ContMDiffAt 𝓘(ℝ, V) I ∞ (f i) z) ∧
        ∀ k, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (e.extend I ∘ f i))
          (iteratedFDeriv ℝ k (e.extend I ∘ g)) p K := by
  have := FiniteDimensional.proper_real V
  rw [tendstoSmoothlyOn_iff_isCompact hS.uniqueDiffOn hS.isLocallyClosed]
  refine and_congr_right fun _ => forall₅_congr fun e _ K hKS _ => forall_congr' fun _ =>
    and_congr (eventually_congr (.of_forall fun i => forall₂_congr fun z hz =>
      and_congr_right fun _ => ?_)) (forall_congr' fun k => ?_)
  · exact ⟨fun h => h.contMDiffAt (hS.mem_nhds (hKS hz)), fun h => h.contMDiffWithinAt⟩
  · have hd : ∀ u : V → M, EqOn (iteratedFDerivWithin ℝ k (e.extend I ∘ u) S)
        (iteratedFDeriv ℝ k (e.extend I ∘ u)) K := fun u =>
      (iteratedFDerivWithin_of_isOpen k hS).mono hKS
    exact ⟨fun h => (h.congr (.of_forall fun i => hd _)).congr_right (hd _),
      fun h => (h.congr (.of_forall fun i => (hd _).symm)).congr_right (hd _).symm⟩

/-- A closed disc less finitely many points, like an open set, has unique derivatives and is
locally closed. -/
theorem uniqueDiffOn_closedBall_diff {F : Set ℂ} (hF : F.Finite) :
    UniqueDiffOn ℝ (closedBall (0 : ℂ) 1 \ F) ∧ IsLocallyClosed (closedBall (0 : ℂ) 1 \ F) :=
  ⟨(uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall])).inter
    hF.isClosed.isOpen_compl, Fᶜ, closedBall 0 1, hF.isClosed.isOpen_compl, isClosed_closedBall,
    inter_comm _ _⟩

/-- On a closed disc less finitely many points, where bubbles may form, this is uniform convergence
of all derivatives within the disc on compact parts, read in every chart. -/
theorem tendstoSmoothlyOn_iff_closedBall_diff [IsManifold I ∞ M] {f : ι → ℂ → M} {g : ℂ → M}
    {F : Set ℂ} (hF : F.Finite) : TendstoSmoothlyOn I f g p (closedBall 0 1 \ F) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ g (closedBall 0 1 \ F) ∧
      ∀ e ∈ IsManifold.maximalAtlas I ∞ M, ∀ K ⊆ closedBall 0 1 \ F, IsCompact K →
        MapsTo g K e.source →
        (∀ᶠ i in p, ∀ z ∈ K, f i z ∈ e.source ∧
          ContMDiffWithinAt 𝓘(ℝ, ℂ) I ∞ (f i) (closedBall 0 1 \ F) z) ∧
        ∀ k, TendstoUniformlyOn
          (fun i => iteratedFDerivWithin ℝ k (e.extend I ∘ f i) (closedBall 0 1 \ F))
          (iteratedFDerivWithin ℝ k (e.extend I ∘ g) (closedBall 0 1 \ F)) p K :=
  tendstoSmoothlyOn_iff_isCompact (uniqueDiffOn_closedBall_diff hF).1
    (uniqueDiffOn_closedBall_diff hF).2

/-- A diffeomorphism carries convergent maps to convergent maps. -/
theorem tendstoSmoothlyOn_diffeomorph_iff [IsManifold I ∞ M] [FiniteDimensional ℝ V]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] (hS : IsOpen S) (Φ : M ≃ₘ^∞⟮I, I'⟯ N) :
    TendstoSmoothlyOn I' (fun i => Φ ∘ f i) (Φ ∘ g) p S ↔ TendstoSmoothlyOn I f g p S := by
  have := FiniteDimensional.proper_real V
  refine ⟨fun h => ?_, fun h => h.comp_left hS.uniqueDiffOn hS.isLocallyClosed isOpen_univ
    Φ.contMDiff.contMDiffOn (mapsTo_univ _ _)⟩
  have := h.comp_left hS.uniqueDiffOn hS.isLocallyClosed isOpen_univ
    Φ.symm.contMDiff.contMDiffOn (mapsTo_univ _ _)
  simpa [Function.comp_def] using this

end Charts

/-- Turned circles converge when their angles do. -/
theorem tendstoSmoothlyOn_circle :
    TendstoSmoothlyOn (𝓡 1) (fun (n : ℕ) (t : ℝ) => Circle.exp (t + 1 / (n + 1))) Circle.exp atTop
      univ := by
  have h := tendstoSmoothlyOn_of_contDiffOn (F := fun x : ℝ × ℝ => x.2 + x.1) isOpen_univ
    (contDiff_snd.add contDiff_fst).contDiffOn
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) uniqueDiffOn_univ (fun z _ => mem_univ _)
  have h' := h.comp_left uniqueDiffOn_univ isOpen_univ.isLocallyClosed isOpen_univ
    contMDiff_circleExp.contMDiffOn (mapsTo_univ _ _)
  simpa [Function.comp_def] using h'

/-- On the line with two global charts that differ by a dilation, shifts converge. -/
theorem tendstoSmoothlyOn_scaleLine :
    TendstoSmoothlyOn 𝓘(ℝ) (fun (n : ℕ) (t : ℝ) => ScaleLine.mk (t - 1 / (n + 1))) ScaleLine.mk
      atTop univ := by
  have h := tendstoSmoothlyOn_of_contDiffOn (F := fun x : ℝ × ℝ => x.2 - x.1) isOpen_univ
    (contDiff_snd.sub contDiff_fst).contDiffOn
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) uniqueDiffOn_univ (fun z _ => mem_univ _)
  have hmk : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ ScaleLine.mk univ :=
    contMDiffOn_symm_of_mem_maximalAtlas (e := ScaleLine.idChart)
      (IsManifold.subset_maximalAtlas (mem_insert _ _))
  have h' := h.comp_left uniqueDiffOn_univ isOpen_univ.isLocallyClosed isOpen_univ hmk
    (mapsTo_univ _ _)
  simpa [Function.comp_def] using h'

/-- The automorphism of the disc that carries `1 - a` to `0` and fixes `1`. -/
noncomputable def push (a : ℝ) (z : ℂ) : ℂ := (z - (1 - a)) / (1 - (1 - a) * z)

/-- The automorphisms `push (1 / (n + 1))` of the disc converge to a constant off `1`, and on the
closed disc they do not converge. -/
theorem tendstoSmoothlyOn_push :
    TendstoSmoothlyOn 𝓘(ℝ, ℂ) (fun n : ℕ => push (1 / (n + 1))) (fun _ => -1) atTop
        (closedBall 0 1 \ {1}) ∧
      ∀ g, ¬ TendstoSmoothlyOn 𝓘(ℝ, ℂ) (fun n : ℕ => push (1 / (n + 1))) g atTop
        (closedBall 0 1) := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, (1 : ℂ) - z ≠ 0 := fun z hz h =>
    hz.2 (sub_eq_zero.1 h).symm
  have h1 : TendstoSmoothlyOn 𝓘(ℝ, ℂ) (fun n : ℕ => push (1 / (n + 1))) (fun _ => -1) atTop
      (closedBall 0 1 \ {1}) := by
    have ha : ContDiff ℝ ∞ fun x : ℝ × ℂ => (1 : ℂ) - (x.1 : ℂ) :=
      contDiff_const.sub (Complex.ofRealCLM.contDiff.comp contDiff_fst)
    have hden : ContDiff ℝ ∞ fun x : ℝ × ℂ => (1 : ℂ) - (1 - x.1) * x.2 :=
      contDiff_const.sub (ha.mul contDiff_snd)
    have h := tendstoSmoothlyOn_of_contDiffOn (F := fun x : ℝ × ℂ => push x.1 x.2)
      (U := {x | (1 : ℂ) - (1 - x.1) * x.2 ≠ 0}) (isOpen_ne_fun hden.continuous continuous_const)
      (((contDiff_snd.sub ha).contDiffOn.mul (hden.contDiffOn.inv fun x hx => hx)).congr
        fun x _ => div_eq_mul_inv _ _)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (uniqueDiffOn_closedBall_diff (finite_singleton 1)).1 fun z hz => by simpa using hne z hz
    refine tendstoSmoothlyOn_congr_eventually h (.of_forall fun n z _ => rfl) fun z hz => ?_
    rw [push, eq_div_iff (by simpa using hne z hz)]
    simp
  refine ⟨h1, fun g h => ?_⟩
  have hg : EqOn g (fun _ => -1) (closedBall 0 1 \ {1}) := fun z hz =>
    tendsto_nhds_unique (h.tendsto_apply hz.1) (h1.tendsto_apply hz)
  have hg1 : g 1 = 1 := by
    refine tendsto_nhds_unique (h.tendsto_apply (by simp)) (tendsto_const_nhds.congr fun n => ?_)
    have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    simp [push, this]
  have hmem : ∀ᶠ t : ℝ in 𝓝[<] 1, (t : ℂ) ∈ closedBall (0 : ℂ) 1 \ {1} := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    refine ⟨?_, fun h => ht.2.ne (Complex.ofReal_eq_one.1 h)⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2.le
  have hl : Tendsto (fun t : ℝ => g t) (𝓝[<] 1) (𝓝 (g 1)) :=
    (h.1.continuousOn 1 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds,
        hmem.mono fun t ht => ht.1⟩)
  have := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hmem.mono fun t ht => (hg ht).symm))
  rw [hg1] at this
  norm_num [Complex.ext_iff] at this

section Fields

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {p : Filter ι}
  {J : ι → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {J' K : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- A field of endomorphisms is the limit of the constant family exactly when it is a smooth
section. -/
theorem tendstoSmoothlyEndomorphism_self_iff :
    TendstoSmoothlyEndomorphism I (fun _ : ι => K) K p ↔ ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun x => TotalSpace.mk' (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        (E →L[ℝ] E) x (K x) :=
  ⟨fun h => contMDiff_endomorphism_iff.2 fun x => (h x).1,
    fun h x => TendstoSmoothlyOn.const (contMDiff_endomorphism_iff.1 h x)⟩

/-- On every manifold the identities converge to the identity. -/
theorem tendstoSmoothlyEndomorphism_id :
    TendstoSmoothlyEndomorphism I (M := M) (fun (_ : ι) _ => ContinuousLinearMap.id ℝ _)
      (fun _ => ContinuousLinearMap.id ℝ _) p := fun x => by
  have e : ∀ y ∈ (extChartAt I x).target, inTangentCoordinates I I id id
      (fun z : M => ContinuousLinearMap.id ℝ (TangentSpace I z)) x ((extChartAt I x).symm y) =
        ContinuousLinearMap.id ℝ E := fun y hy => by
    have hs : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      simpa using (extChartAt I x).map_target hy
    refine ContinuousLinearMap.ext fun v => (DFunLike.congr_fun
      (inTangentCoordinates_eq id id (fun _ => ContinuousLinearMap.id ℝ E) hs hs) v).trans ?_
    exact ((tangentBundleCore I M).coordChange_comp (achart H x) _ (achart H x) _
      ⟨⟨hs, mem_achart_source H _⟩, hs⟩ v).trans
        ((tangentBundleCore I M).coordChange_self (achart H x) _ hs v)
  exact (TendstoSmoothlyOn.const contMDiffOn_const).congr (fun _ => e) e

/-- Fields have at most one limit, and it is smooth. -/
theorem tendstoSmoothlyEndomorphism_limit [p.NeBot] (h : TendstoSmoothlyEndomorphism I J J' p) :
    (∀ K, TendstoSmoothlyEndomorphism I J K p → K = J') ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        fun x => TotalSpace.mk' (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
          (E →L[ℝ] E) x (J' x) :=
  ⟨fun _ h' => h'.unique h, contMDiff_endomorphism_iff.2 fun x => (h x).1⟩

end Fields

section AlmostComplex

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {p : Filter ι}

/-- The choice of a chart at every point does not matter: fields converge exactly when their
matrices do in every chart of the smooth structure. -/
theorem tendstoSmoothlyEndomorphism_iff_every_chart
    {J : ι → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} :
    TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' p ↔ ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
      TendstoSmoothlyOn 𝓘(ℝ, E →L[ℝ] E)
        (fun i y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) ∘L J i (e.symm y) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y)
        (fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) ∘L J' (e.symm y) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y) p e.target :=
  tendstoSmoothlyEndomorphism_iff_chart

/-- On any manifold an almost complex structure can be turned towards one that anticommutes with
it, and the turned structures converge to it with their angles. -/
theorem tendstoSmoothlyEndomorphism_turn
    {J K : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (hK : IsAlmostComplexStructure K)
    (hJK : ∀ x, J x ∘L K x = -(K x ∘L J x)) {a : ι → ℝ} (ha : Tendsto a p (𝓝 0)) :
    (∀ i, IsAlmostComplexStructure fun x => Real.cos (a i) • J x + Real.sin (a i) • K x) ∧
      TendstoSmoothlyEndomorphism 𝓘(ℝ, E)
        (fun i x => Real.cos (a i) • J x + Real.sin (a i) • K x) J p := by
  refine ⟨fun i => ⟨fun x => ?_, ?_⟩, ?_⟩
  · have h1 := hJ.comp_self x
    have h2 := hK.comp_self x
    have h3 := hJK x
    have h4 := Real.cos_sq_add_sin_sq (a i)
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h1, h2, h3]
    linear_combination (norm := module) (-h4) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)
  · exact hJ.contMDiff.const_smul_section.add_section hK.contMDiff.const_smul_section
  · have h := ((tendstoSmoothlyEndomorphism_self_iff.2 hJ.contMDiff).smul
      ((Real.continuous_cos.tendsto 0).comp ha)).add
      ((tendstoSmoothlyEndomorphism_self_iff.2 hK.contMDiff).smul
        ((Real.continuous_sin.tendsto 0).comp ha))
    simpa using h

/-- Almost complex structures of `ℂ × ℂ` that vary from point to point tend to the standard one. -/
theorem tendstoSmoothlyEndomorphism_shear :
    (∀ n : ℕ, IsAlmostComplexStructure (E := ℂ × ℂ) (M := ℂ × ℂ)
        fun y => Complex.shearOp ((1 / (n + 1) : ℝ) * y.2)) ∧
      TendstoSmoothlyEndomorphism 𝓘(ℝ, ℂ × ℂ) (M := ℂ × ℂ)
        (fun (n : ℕ) y => Complex.shearOp ((1 / (n + 1) : ℝ) * y.2))
        (fun _ => Complex.shearOp 0) atTop := by
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => Complex.shearOp ((q.1 : ℂ) * q.2.2) :=
    Complex.contDiff_shearOp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      (contDiff_snd.comp contDiff_snd))
  refine ⟨fun n => ⟨fun y => Complex.shearOp_comp_self _, fun y => ?_⟩, fun x => ?_⟩
  · exact (contMDiffAt_endSection_model_iff _ _).2
      (hF.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  · have h := tendstoSmoothlyOn_of_contDiffOn isOpen_univ hF.contDiffOn
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) uniqueDiffOn_univ fun z _ => mem_univ _
    simp only [inTangentCoordinates_model_space, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id]
    simpa using h

end AlmostComplex

end Manifold.SmoothConvergenceSanity

/-
Locality of differential operators and the uniqueness of formal transposes.
-/
import Canon.FieldTheory.BV.Fields
import Canon.Lemmas.FieldTheory.BV.DiffOp.Chart
import Canon.Lemmas.FieldTheory.BV.Power
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Differential operators are local

An operator all whose commutators of some length with multiplications vanish is local, so it is
determined by its integrals against test maps.

## Main results

* `BVTheory.IsDiffOpOfOrder.apply_eq_of_eventuallyEq`: differential operators are local.
* `BVTheory.IsDiffOpOfOrder.eq_of_integral_eq`: two differential operators with the same pairings
  on test maps agree on smooth maps.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Iterated commutators vanish on the zero map if the operator does. -/
theorem iteratedCommutator_zero {A : (M → V) → M → W} (hA : A 0 = 0) (fs : List (M → ℝ)) :
    iteratedCommutator fs A 0 = 0 := by
  induction fs with
  | nil => exact hA
  | cons f fs ih =>
    change commutator f (iteratedCommutator fs A) 0 = 0
    simp only [commutator, smul_zero, ih, sub_zero]

/-- Iterated commutators with a function that is one at `x` and annihilates `u` are `±A u` at
`x`. -/
theorem iteratedCommutator_replicate_apply {A : (M → V) → M → W} (hA : A 0 = 0) {f : M → ℝ}
    {u : M → V} {x : M} (hf : f x = 1) (hfu : f • u = 0) (m : ℕ) :
    iteratedCommutator (List.replicate m f) A u x = (-1 : ℝ) ^ m • A u x := by
  induction m with
  | zero => simp [iteratedCommutator]
  | succ m ih =>
    change commutator f (iteratedCommutator (List.replicate m f) A) u x = _
    simp [commutator, hfu, iteratedCommutator_zero hA, hf, ih, pow_succ]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {r : ℕ} {A B : (M → V) → M → W}

/-- A differential operator applied to a smooth map that vanishes near a point vanishes there. -/
theorem IsDiffOpOfOrder.apply_eq_zero_of_eventuallyEq (hA : IsDiffOpOfOrder (𝓡 n) r A) {u : M → V}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ u) {x : M} (h : u =ᶠ[𝓝 x] 0) : A u x = 0 := by
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 h
  obtain ⟨f, hf, -, hsub, h1⟩ :=
    exists_bump_eq_one (n := n) hOo (finite_singleton x) (singleton_subset_iff.2 hxO)
  have hfu : f • u = 0 := funext fun y => by
    by_cases hy : y ∈ O
    · simp [show u y = 0 from hO hy]
    · simp [image_eq_zero_of_notMem_tsupport fun h' => hy (hsub h')]
  have h2 := iteratedCommutator_replicate_apply hA.map_zero (h1 x rfl).eq_of_nhds hfu (r + 1)
  rw [hA.iteratedCommutator_eq_zero _ (List.length_replicate ..)
    (fun g hg => by rw [List.eq_of_mem_replicate hg]; exact hf) u hu] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- A differential operator is local. -/
theorem IsDiffOpOfOrder.apply_eq_of_eventuallyEq (hA : IsDiffOpOfOrder (𝓡 n) r A) {u v : M → V}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ u) (hv : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ v) {x : M}
    (h : u =ᶠ[𝓝 x] v) : A u x = A v x := by
  have h' := hA.apply_eq_zero_of_eventuallyEq (u := u - v) (hu.sub hv) (x := x)
    (h.mono fun y hy => by simp [hy])
  have hs : A u = A (u - v) + A v := by
    rw [← hA.map_add (u - v) v (hu.sub hv) hv, sub_add_cancel]
  simp [hs, h']

variable {N : ℕ}

section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

/-- The pairing of a test map with a continuous map is integrable. -/
theorem integrable_sum_mul {u F : X → Fin N → ℝ} (hu : Continuous u) (huc : HasCompactSupport u)
    (hF : Continuous F) : Integrable (fun y => ∑ a, u y a * F y a) μ :=
  (continuous_finsetSum _ fun a _ => ((continuous_apply a).comp hu).mul
    ((continuous_apply a).comp hF)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro huc fun y hy => by
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [image_eq_zero_of_notMem_tsupport hy]
      simp)

/-- A continuous map whose cut-off square has integral zero vanishes where the cut-off is one. -/
theorem eq_zero_of_integral_sq_eq_zero [μ.IsOpenPosMeasure] {χ : X → ℝ} {d : X → Fin N → ℝ}
    (hχ : Continuous χ) (hd : Continuous d) (hc : IsCompact (tsupport χ)) {x : X} (hx : χ x = 1)
    (h : ∫ y, ∑ a, ((χ y ^ 2) • d y) a * d y a ∂μ = 0) : d x = 0 := by
  have hcont : Continuous fun y => ∑ a, ((χ y ^ 2) • d y) a * d y a :=
    continuous_finsetSum _ fun a _ => ((continuous_apply a).comp ((hχ.pow 2).smul hd)).mul
      ((continuous_apply a).comp hd)
  have hnn : ∀ y a, 0 ≤ ((χ y ^ 2) • d y) a * d y a := fun y a => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  by_contra hne
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  refine (hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ)
    (HasCompactSupport.intro hc fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
    (fun y => Finset.sum_nonneg fun b _ => hnn y b) (x := x) ?_).ne' h
  refine (Finset.sum_pos' (fun b _ => hnn x b) ⟨a, Finset.mem_univ a, ?_⟩).ne'
  simpa [hx, mul_self_pos] using ha

end

/-- Smooth maps with equal pairings against test maps are equal where a cut-off is one. -/
theorem eq_of_forall_integral_eq [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {χ : M → ℝ} {a b : M → Fin N → ℝ}
    (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (has : Continuous a) (hbs : Continuous b)
    (hc : IsCompact (tsupport χ)) {x : M} (hx : χ x = 1)
    (hds : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (a - b))
    (h : ∀ u : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
      ∫ y, ∑ i, u y i * a y i ∂μ = ∫ y, ∑ i, u y i * b y i ∂μ) : a x = b x := by
  have huc : HasCompactSupport fun y => (χ y ^ 2) • (a - b) y :=
    HasCompactSupport.intro hc fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ fun y => (χ y ^ 2) • (a - b) y :=
    (hχ.pow 2).smul hds
  have h' := h _ hus huc
  rw [← sub_eq_zero, ← integral_sub (integrable_sum_mul hus.continuous huc has)
    (integrable_sum_mul hus.continuous huc hbs)] at h'
  refine sub_eq_zero.1 (show (a - b) x = 0 from eq_zero_of_integral_sq_eq_zero (μ := μ)
    hχ.continuous (has.sub hbs) hc hx ?_)
  rw [← h']
  congr 1
  funext y
  simp [mul_sub, Finset.sum_sub_distrib]

/-- Two differential operators with equal pairings on test maps agree on all smooth maps. -/
theorem IsDiffOpOfOrder.eq_of_integral_eq [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {r' : ℕ} {A B : (M → Fin N → ℝ) → M → Fin N → ℝ} (hA : IsDiffOpOfOrder (𝓡 n) r A)
    (hB : IsDiffOpOfOrder (𝓡 n) r' B)
    (h : ∀ u v : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v → HasCompactSupport v →
        ∫ x, ∑ a, u x a * A v x a ∂μ = ∫ x, ∑ a, u x a * B v x a ∂μ)
    {v : M → Fin N → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v) : A v = B v := by
  funext x
  obtain ⟨χ, hχ, hc, -, h1⟩ :=
    exists_bump_eq_one (n := n) isOpen_univ (finite_singleton x) (subset_univ _)
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ fun y => χ y • v y := hχ.smul hv
  have hwc : HasCompactSupport fun y => χ y • v y :=
    HasCompactSupport.intro hc fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have he : v =ᶠ[𝓝 x] fun y => χ y • v y := (h1 x rfl).mono fun y hy => by simp [hy]
  rw [hA.apply_eq_of_eventuallyEq hv hw he, hB.apply_eq_of_eventuallyEq hv hw he]
  obtain ⟨a, ha⟩ : ∃ a, A (fun y => χ y • v y) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, B (fun y => χ y • v y) = b := ⟨_, rfl⟩
  have has : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ a := ha ▸ hA.contMDiff_apply _ hw
  have hbs : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ b := hb ▸ hB.contMDiff_apply _ hw
  rw [ha, hb]
  exact eq_of_forall_integral_eq (μ := μ) hχ has.continuous hbs.continuous hc (h1 x rfl).eq_of_nhds
    (has.sub hbs)
    fun u hu huc => by
      have := h u _ hu huc hw hwc
      rwa [ha, hb] at this
      
end BVTheory

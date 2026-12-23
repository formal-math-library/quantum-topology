/-
A cut of a flow glued from local defining functions of a closed set.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cuts glued from local functions

If a closed set is, near each point, the set where some smooth function is not positive, and the
field increases each of these functions along its zero level, then a partition of unity glues
them to a cut of the field whose sublevel is the set.

## Main results

* `Bridge.exists_isFlowCut_eq`: the glued cut;
* `Bridge.closure_compl_sublevel`: the closure of the complement of its sublevel.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Bridge

open Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- The derivative along an orbit of a function differentiable at the point of it. -/
theorem hasDerivAt_orbit (hφ : IsFlowOf φ X) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    HasDerivAt (fun s => f (φ s x)) (differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)) 0 := by
  have h := (show MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (φ 0 x) by rwa [hφ.map_zero]).hasMFDerivAt.comp
    0 (hφ.isIntegralCurve x 0)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h1 : HasFDerivAt (fun s => f (φ s x))
      ((differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ 0 x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 x)))) 0 := h
  simpa [hφ.map_zero] using h1.hasDerivAt

/-- The closure of the complement of the sublevel of a cut is the superlevel. -/
theorem closure_compl_sublevel {h : M → ℝ} (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) :
    closure {x | h x ≤ 0}ᶜ = {x | 0 ≤ h x} := by
  refine subset_antisymm (closure_minimal (fun x (hx : ¬h x ≤ 0) => (not_le.1 hx).le)
    (isClosed_le continuous_const hh.contMDiff.continuous)) fun x hx => ?_
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun t => φ t x)
    (tendsto_nhdsWithin_of_tendsto_nhds ?_) ?_
  · exact (hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x (hφ.map_zero x)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact not_le.2 (hh.pos_of_lt hφ (s := 0) (by rwa [hφ.map_zero]) ht)

/-- A closed set which near each of its frontier points is where a function increased by the
field along its zero level is not positive is the sublevel of a cut of the field. -/
theorem exists_isFlowCut_eq [T2Space M] [CompactSpace M] (hφ : IsFlowOf φ X) {N : Set M}
    (hN : IsClosed N)
    (hloc : ∀ x ∈ frontier N, ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ u : M → ℝ,
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u W ∧ ∀ y ∈ W, (y ∈ N ↔ u y ≤ 0) ∧
        (u y = 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) u y (X y))) :
    ∃ h : M → ℝ, IsFlowCut X h ∧ N = {x | h x ≤ 0} := by
  have hall : ∀ x, ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ u : M → ℝ,
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u W ∧ ∀ y ∈ W, (y ∈ N ↔ u y ≤ 0) ∧
        (u y = 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) u y (X y)) := fun x => by
    by_cases hxf : x ∈ frontier N
    · exact hloc x hxf
    by_cases hxN : x ∈ N
    · refine ⟨interior N, isOpen_interior, by_contra fun h => hxf ⟨subset_closure hxN, h⟩,
        fun _ => -1, contMDiffOn_const, fun y hy => ⟨iff_of_true (interior_subset hy) (by norm_num),
          fun h => absurd h (by norm_num)⟩⟩
    · exact ⟨Nᶜ, hN.isOpen_compl, hxN, fun _ => 1, contMDiffOn_const,
        fun y hy => ⟨iff_of_false hy (by norm_num), fun h => absurd h one_ne_zero⟩⟩
  choose W hW hxW u hu huN using hall
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover W hW
    fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := I) (𝓡 n) isClosed_univ
    (fun i => W i) (fun i => hW i) fun x _ => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hI (mem_univ x))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  set h : M → ℝ := fun x => ∑ i : I, ρ i x * u i x
  have hterm : ∀ i : I, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ρ i x * u i x := fun i => by
    simpa only [smul_eq_mul] using ρ.contMDiff_smul (g := u i)
      fun x hx => (hu i).contMDiffAt ((hW i).mem_nhds (hρ i hx))
  have hhs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h := contMDiff_finsetSum fun i _ => hterm i
  have hsum : ∀ x, ∑ i : I, ρ i x = 1 := fun x => by
    simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hin : ∀ (i : I) x, ρ i x ≠ 0 → x ∈ W i := fun i x hx =>
    hρ i (subset_tsupport _ hx)
  have hsign : ∀ x, x ∈ N ↔ h x ≤ 0 := fun x => by
    refine ⟨fun hx => Finset.sum_nonpos fun i _ => ?_, fun hx => by_contra fun hxN => ?_⟩
    · by_cases h0 : ρ i x = 0
      · simp [h0]
      · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i x) ((huN i x (hin i x h0)).1.1 hx)
    · have hpos : ∀ i : I, ρ i x ≠ 0 → 0 < ρ i x * u i x := fun i h0 =>
        mul_pos ((ρ.nonneg i x).lt_of_ne' h0)
          (not_le.1 fun h => hxN ((huN i x (hin i x h0)).1.2 h))
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ i : I, ρ i x ≠ 0 by rw [hsum]; exact one_ne_zero)
      exact hx.not_gt (Finset.sum_pos' (fun j _ => by
        by_cases h0 : ρ j x = 0
        · simp [h0]
        · exact (hpos j h0).le) ⟨i, Finset.mem_univ i, hpos i hi⟩)
  refine ⟨h, ⟨hhs, fun x hx => ?_⟩, Set.ext hsign⟩
  have hxN : x ∈ N := (hsign x).2 hx.le
  have hzero : ∀ i : I, ρ i x * u i x = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) (f := fun j : I => ρ j x * u j x)
      fun j _ => by
        by_cases h0 : ρ j x = 0
        · simp [h0]
        · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg j x) ((huN j x (hin j x h0)).1.1 hxN)).1
      hx i (Finset.mem_univ i)
  have key : ∀ i : I, ∃ d, HasDerivAt (fun s => ρ i (φ s x) * u i (φ s x)) d 0 ∧ 0 ≤ d ∧
      (ρ i x ≠ 0 → 0 < d) := fun i => by
    by_cases hxi : x ∈ tsupport (ρ i)
    · have hd₁ := hasDerivAt_orbit hφ ((ρ i).contMDiff.mdifferentiableAt (by simp) (x := x))
      have hd₂ := hasDerivAt_orbit hφ
        (((hu i).contMDiffAt ((hW i).mem_nhds (hρ i hxi))).mdifferentiableAt (by simp))
      by_cases h0 : ρ i x = 0
      · have hm := (hρ i hxi)
        refine ⟨_, hd₁.mul hd₂, ?_, fun h => absurd h0 h⟩
        have hmin : IsLocalMin (fun s => ρ i (φ s x)) 0 :=
          Eventually.of_forall fun s => by simp only [hφ.map_zero, h0]; exact ρ.nonneg i _
        simp [hmin.hasDerivAt_eq_zero hd₁, hφ.map_zero, h0]
      · have hu0 : u i x = 0 := (mul_eq_zero.1 (hzero i)).resolve_left h0
        refine ⟨_, hd₁.mul hd₂, ?_, fun _ => ?_⟩ <;>
          simp only [hφ.map_zero, hu0, mul_zero, zero_add]
        · exact mul_nonneg (ρ.nonneg i x) ((huN i x (hρ i hxi)).2 hu0).le
        · exact mul_pos ((ρ.nonneg i x).lt_of_ne' h0) ((huN i x (hρ i hxi)).2 hu0)
    · refine ⟨0, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_, le_rfl, fun h =>
        absurd (subset_tsupport _ h) hxi⟩
      filter_upwards [((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
        (hφ.map_zero x)).eventually (notMem_tsupport_iff_eventuallyEq.1 hxi)] with s hs
      simp only [comp_apply, id_eq] at hs
      simp [hs]
  choose d hd hd0 hdpos using key
  have hder : HasDerivAt (fun s => h (φ s x)) (∑ i : I, d i) 0 := by
    simpa only [h] using HasDerivAt.fun_sum fun i _ => hd i
  rw [hφ.differential_eq_of_hasDerivAt hhs hder]
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i : I, ρ i x ≠ 0 by rw [hsum]; exact one_ne_zero)
  exact Finset.sum_pos' (fun j _ => hd0 j) ⟨i, Finset.mem_univ i, hdpos i hi⟩

end Bridge

end

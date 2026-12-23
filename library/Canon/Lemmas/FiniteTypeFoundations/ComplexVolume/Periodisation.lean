/-
Sums of the translates of a function with compact support in hyperbolic 3-space.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.InvariantForms
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sums of translates

The group of a complete structure is properly discontinuous, so near each point only finitely
many translates of a compactly supported function are nonzero: their sum is smooth and invariant.

## Main definitions and results

* `FiniteTypeFoundations.periodisation`: the sum of the translates.
* `FiniteTypeFoundations.exists_periodisation_eq_one`: a nonnegative function with compact support
  whose translates sum to one near the translates of a given compact set.
-/

noncomputable section

open Set Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped ContDiff

namespace FiniteTypeFoundations

/-- An isometry is smooth in coordinates. -/
theorem contDiffAt_coordinateMap (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) {x : ℂ × ℝ}
    (hx : 0 < x.2) : ContDiffAt ℝ ∞ (coordinateMap f) x := by
  obtain ⟨G, hG, hfG⟩ := exists_contDiffAt_isometry f
  refine (hG x hx).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hx] with y hy
  rw [coordinateMap, dif_pos hy]
  exact hfG _

/-- A point of the half-space in coordinates. -/
theorem exists_coords_eq {x : ℂ × ℝ} (hx : 0 < x.2) : ∃ p, coords p = x :=
  ⟨UpperHalfSpace.mk x.1 x.2 hx, rfl⟩

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The sum of the translates of a function of the coordinates. -/
def periodisation (φ : ℂ × ℝ → ℝ) (x : ℂ × ℝ) : ℝ :=
  ∑' γ : S.Γ, φ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) x)

variable {S}

/-- Only finitely many elements carry a compact set to one that meets another. -/
theorem finite_setOf_image_inter_nonempty {K L : Set UpperHalfSpace} (hK : IsCompact K)
    (hL : IsCompact L) :
    {γ : S.Γ | ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' L ∩ K).Nonempty}.Finite := by
  obtain ⟨r, hr⟩ := (hK.union hL).isBounded.subset_closedBall (UpperHalfSpace.mk 0 1 one_pos)
  refine ((S.properlyDiscontinuous (UpperHalfSpace.mk 0 1 one_pos) r).preimage
    Subtype.val_injective.injOn).subset fun γ hγ => ⟨γ.2, hγ.mono ?_⟩
  exact inter_subset_inter (image_mono (subset_union_right.trans hr)) (subset_union_left.trans hr)

/-- Near each point finitely many translates leave out a given compact set. -/
theorem exists_finset_eventually_notMem {K : Set UpperHalfSpace} (hK : IsCompact K)
    (p : UpperHalfSpace) : ∃ s : Finset S.Γ, ∀ᶠ q in 𝓝 p, ∀ γ : S.Γ, γ ∉ s →
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q ∉ K := by
  obtain ⟨s, hs⟩ := (finite_setOf_image_inter_nonempty (S := S) hK
    (isCompact_closedBall p 1)).exists_finset_coe
  refine ⟨s, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p one_pos] with q hq γ hγ hmem
  exact hγ (by rw [← Finset.mem_coe, hs]; exact ⟨_, ⟨q, hq, rfl⟩, hmem⟩)

/-- A point outside the translates of a compact set has a neighbourhood of such points. -/
theorem eventually_forall_notMem {K : Set UpperHalfSpace} (hK : IsCompact K) {p : UpperHalfSpace}
    (hp : ∀ γ ∈ S.Γ, γ p ∉ K) : ∀ᶠ q in 𝓝 p, ∀ γ ∈ S.Γ, γ q ∉ K := by
  obtain ⟨s, hs⟩ := exists_finset_eventually_notMem (S := S) hK p
  have h' : ∀ᶠ q in 𝓝 p, ∀ γ ∈ s, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q ∉ K :=
    (eventually_all_finset s).2 fun γ _ => γ.1.continuous.continuousAt.eventually
      (hK.isClosed.isOpen_compl.mem_nhds (hp γ γ.2))
  filter_upwards [hs, h'] with q h1 h2 γ hγ
  by_cases h : (⟨γ, hγ⟩ : S.Γ) ∈ s
  exacts [h2 _ h, h1 _ h]

/-- A property near a point read in the coordinates. -/
theorem eventually_nhds_coords {p : UpperHalfSpace} {P : ℂ × ℝ → Prop}
    (h : ∀ᶠ q in 𝓝 p, P (coords q)) : ∀ᶠ y in 𝓝 (coords p), P y := by
  rw [← isOpenEmbedding_coords.map_nhds_eq p]
  exact eventually_map.2 h

variable {φ : ℂ × ℝ → ℝ} {C : Set UpperHalfSpace}

/-- Near a point the sum of translates is a finite sum. -/
theorem exists_periodisation_eq_sum (hC : IsCompact C) (hφ : ∀ p, p ∉ C → φ (coords p) = 0)
    (p : UpperHalfSpace) : ∃ s : Finset S.Γ, ∀ᶠ y in 𝓝 (coords p),
      (∀ γ : S.Γ, γ ∉ s → φ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) = 0) ∧
        periodisation S φ y =
          ∑ γ ∈ s, φ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) := by
  obtain ⟨s, hs⟩ := exists_finset_eventually_notMem (S := S) hC p
  refine ⟨s, eventually_nhds_coords (hs.mono fun q hq => ?_)⟩
  have h0 : ∀ γ : S.Γ, γ ∉ s →
      φ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords q)) = 0 := fun γ hγ => by
    rw [coordinateMap_coords]
    exact hφ _ (hq γ hγ)
  exact ⟨h0, tsum_eq_sum h0⟩

/-- The sum of translates is invariant. -/
theorem periodisation_apply {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (p : UpperHalfSpace) : periodisation S φ (coords (γ p)) = periodisation S φ (coords p) := by
  rw [periodisation, periodisation, ← Equiv.tsum_eq (Equiv.mulRight (⟨γ, hγ⟩ : S.Γ))
    fun δ : S.Γ => φ (coordinateMap (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords p))]
  refine tsum_congr fun δ => congrArg φ ?_
  rw [coordinateMap_coords, coordinateMap_coords]
  rfl

/-- The sum of translates is smooth. -/
theorem contDiffAt_periodisation (hC : IsCompact C) (hφ : ∀ p, p ∉ C → φ (coords p) = 0)
    (hs : ContDiff ℝ ∞ φ) (p : UpperHalfSpace) :
    ContDiffAt ℝ ∞ (periodisation S φ) (coords p) := by
  obtain ⟨s, h⟩ := exists_periodisation_eq_sum (S := S) hC hφ p
  have h1 : ContDiffAt ℝ ∞ (fun y => ∑ γ ∈ s,
      φ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) (coords p) :=
    ContDiffAt.sum fun γ _ => hs.contDiffAt.comp _
      (contDiffAt_coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p.t_pos)
  exact h1.congr_of_eventuallyEq (h.mono fun y hy => hy.2)

/-- A smooth function that is the inverse from one half on. -/
def cutInverse (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 1) * s⁻¹

/-- The cut inverse is smooth. -/
theorem contDiff_cutInverse : ContDiff ℝ ∞ cutInverse := contDiff_iff_contDiffAt.2 fun s => by
  by_cases hs : s = 0
  · subst hs
    refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
    rw [cutInverse, Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hy]), zero_mul]
  · exact (Real.smoothTransition.contDiffAt.comp s (by fun_prop)).mul (contDiffAt_inv ℝ hs)

/-- The cut inverse is the inverse from one half on. -/
theorem cutInverse_mul_self {s : ℝ} (hs : 1 / 2 ≤ s) : cutInverse s * s = 1 := by
  rw [cutInverse, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    inv_mul_cancel₀ (by linarith)]

/-- The cut inverse of a nonnegative number is nonnegative. -/
theorem cutInverse_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cutInverse s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (inv_nonneg.2 hs)

/-- **A partition of one along the translates of a compact set.** -/
theorem exists_periodisation_eq_one {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ (ψ : ℂ × ℝ → ℝ) (C : Set UpperHalfSpace), ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      IsCompact C ∧ tsupport ψ ⊆ coords '' C ∧
      ∀ p, (∃ γ ∈ S.Γ, γ p ∈ K) → ∀ᶠ y in 𝓝 (coords p), periodisation S ψ y = 1 := by
  obtain ⟨φ, hφ, hφr, hφ1, C', hC', hC'U, hφ0⟩ := Manifold.exists_contDiff_eq_one_near
    (hK.image continuous_coords) (isOpen_lt continuous_const continuous_snd)
    (image_subset_iff.2 fun p _ => p.t_pos)
  set C := coords ⁻¹' C'
  have hCc : IsCompact C := isOpenEmbedding_coords.isInducing.isCompact_preimage' hC'
    (hC'U.trans range_coords.ge)
  have hCC : C' ⊆ coords '' C := fun x hx => by
    obtain ⟨q, rfl⟩ := exists_coords_eq (hC'U hx)
    exact ⟨q, hx, rfl⟩
  have hφC : ∀ p, p ∉ C → φ (coords p) = 0 := fun p hp => hφ0 _ hp
  have hP : ∀ y, 0 ≤ periodisation S φ y := fun y => tsum_nonneg fun γ => (hφr _).1
  set ψ := fun x => φ x * cutInverse (periodisation S φ x)
  have hsupp : tsupport ψ ⊆ C' := closure_minimal (fun x hx => by
    by_contra h
    exact hx (by simp [ψ, hφ0 x h])) hC'.isClosed
  refine ⟨ψ, C, contDiff_iff_contDiffAt.2 fun x => ?_,
    fun x => mul_nonneg (hφr _).1 (cutInverse_nonneg (hP x)), hCc, hsupp.trans hCC, ?_⟩
  · by_cases hx : x ∈ C'
    · obtain ⟨p, -, rfl⟩ := hCC hx
      exact hφ.contDiffAt.mul (contDiff_cutInverse.contDiffAt.comp _
        (contDiffAt_periodisation hCc hφC hφ p))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hC'.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [ψ, hφ0 y hy]
  rintro p ⟨δ, hδ, hp⟩
  obtain ⟨s, h⟩ := exists_periodisation_eq_sum (S := S) hCc hφC p
  have hge : 1 ≤ periodisation S φ (coords p) := by
    rw [h.self_of_nhds.2]
    have h1 : φ (coords (δ p)) = 1 := hφ1.self_of_nhdsSet _ ⟨_, hp, rfl⟩
    have hmem : (⟨δ, hδ⟩ : S.Γ) ∈ s := by
      by_contra hn
      have := h.self_of_nhds.1 ⟨δ, hδ⟩ hn
      rw [coordinateMap_coords] at this
      simp [h1] at this
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun γ _ => (hφr _).1) hmem)
    rw [coordinateMap_coords, h1]
  have hhalf : ∀ᶠ y in 𝓝 (coords p), (1 : ℝ) / 2 ≤ periodisation S φ y :=
    (contDiffAt_periodisation hCc hφC hφ p).continuousAt.eventually
      (Ici_mem_nhds (by linarith))
  filter_upwards [hhalf, (isOpen_lt continuous_const continuous_snd).mem_nhds
    (show (0 : ℝ) < (coords p).2 from p.t_pos)] with y hy hy0
  obtain ⟨q, rfl⟩ := exists_coords_eq hy0
  calc periodisation S ψ (coords q)
      = cutInverse (periodisation S φ (coords q)) * periodisation S φ (coords q) := by
        conv_rhs => arg 2; rw [periodisation]
        rw [← tsum_mul_left, periodisation]
        refine tsum_congr fun γ => ?_
        simp only [ψ, coordinateMap_coords, periodisation_apply γ.2, mul_comm]
    _ = 1 := cutInverse_mul_self hy

end FiniteTypeFoundations

end

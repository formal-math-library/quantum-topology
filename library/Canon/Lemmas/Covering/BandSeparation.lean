/-
Bands separate simply connected spaces.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bands separate simply connected spaces

Let `Φ` carry a connected open set `U` homeomorphically into a simply connected space and let `f`
be continuous on `U` with `U ∩ f⁻¹ [a, b]` compact.  The circle valued function that winds once
around across the image of this band has a real lift, which tells the two sides apart.

* `OpenPartialHomeomorph.exists_separation_of_band`: the two sides.
-/

open Set Real
open scoped Topology

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A band separates a simply connected space**, the part below it from the part above it. -/
theorem exists_separation_of_band [T2Space X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (Φ : OpenPartialHomeomorph Y X) (hc : IsConnected Φ.source)
    {f : Y → ℝ} (hf : ContinuousOn f Φ.source) {a b : ℝ} (hab : a < b)
    (hK : IsCompact (Φ.source ∩ f ⁻¹' Icc a b)) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      A ∪ B = (Φ '' (Φ.source ∩ f ⁻¹' Icc a b))ᶜ ∧
      Φ '' (Φ.source ∩ f ⁻¹' Iio a) ⊆ A ∧ Φ '' (Φ.source ∩ f ⁻¹' Ioi b) ⊆ B := by
  classical
  set K := Φ '' (Φ.source ∩ f ⁻¹' Icc a b)
  have hKc : IsClosed K :=
    (hK.image_of_continuousOn (Φ.continuousOn.mono inter_subset_left)).isClosed
  set u : Y → ℝ := fun y => max 0 (min 1 ((f y - a) / (b - a))) with hu
  have huc : ContinuousOn u Φ.source :=
    continuousOn_const.sup (continuousOn_const.inf ((hf.sub continuousOn_const).div_const _))
  have hlo : ∀ y, f y < a → u y = 0 := fun y hy => by
    have : (f y - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [hu]
    exact max_eq_left (min_le_of_right_le this)
  have hhi : ∀ y, b < f y → u y = 1 := fun y hy => by
    have : 1 ≤ (f y - a) / (b - a) := by
      rw [one_le_div (sub_pos.2 hab)]
      linarith
    rw [hu]
    simp only [min_eq_left this, max_eq_right zero_le_one]
  set ψ : X → Circle := fun x => if x ∈ Φ.target then Circle.exp (2 * π * u (Φ.symm x)) else 1
  have hψ1 : ∀ x ∉ K, ψ x = 1 := fun x hx => by
    by_cases h : x ∈ Φ.target
    · have hs : Φ.symm x ∈ Φ.source := Φ.map_target h
      simp only [ψ, if_pos h]
      rcases lt_or_ge (f (Φ.symm x)) a with h1 | h1
      · rw [hlo _ h1, mul_zero, Circle.exp_zero]
      · rcases lt_or_ge b (f (Φ.symm x)) with h2 | h2
        · rw [hhi _ h2, mul_one, Circle.exp_two_pi]
        · exact absurd ⟨Φ.symm x, ⟨hs, h1, h2⟩, Φ.right_inv h⟩ hx
    · simp only [ψ, if_neg h]
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hx
      have hmem : Φ.target ∈ 𝓝 (Φ y) := Φ.open_target.mem_nhds (Φ.map_source hy.1)
      refine ContinuousAt.congr ?_ (Filter.mem_of_superset hmem fun z hz => (if_pos hz).symm)
      exact Circle.exp.continuous.continuousAt.comp ((continuous_const.mul continuous_id).continuousAt
        |>.comp ((huc.comp Φ.continuousOn_symm Φ.mapsTo_symm).continuousAt hmem))
    · exact continuousAt_const.congr
        (Filter.mem_of_superset (hKc.isOpen_compl.mem_nhds hx) fun z hz => (hψ1 z hz).symm)
  obtain ⟨y₀, hy₀⟩ := hc.nonempty
  obtain ⟨θ, ⟨hθ₀, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨ψ, hψc⟩
    (Φ y₀) (2 * π * u y₀) (by simp [ψ, Φ.map_source hy₀, Φ.left_inv hy₀])
  have hθ' : ∀ x, Circle.exp (θ x) = ψ x := fun x => congrFun hθ x
  -- on the domain of `Φ` the lift is `2 π u`
  set δ : Y → ℝ := fun y => θ (Φ y) - 2 * π * u y with hδ
  have hδc : ContinuousOn δ Φ.source :=
    (θ.continuous.comp_continuousOn Φ.continuousOn).sub (continuousOn_const.mul huc)
  have hδZ : ∀ y ∈ Φ.source, ∃ m : ℤ, δ y = m * (2 * π) := fun y hy => by
    refine Circle.exp_eq_one.1 ?_
    rw [hδ, Circle.exp_sub, hθ']
    simp [ψ, Φ.map_source hy, Φ.left_inv hy]
  have hδ₀ : ∀ y ∈ Φ.source, δ y = 0 := by
    intro y hy
    by_contra hne
    obtain ⟨m, hm⟩ := hδZ y hy
    have h0 : δ y₀ = 0 := by simp only [hδ, hθ₀, sub_self]
    have hpi := Real.pi_pos
    have hconn := (hc.isPreconnected.image δ hδc).ordConnected.uIcc_subset
      (mem_image_of_mem δ hy₀) (mem_image_of_mem δ hy)
    rw [h0, hm] at hconn
    have hm0 : m ≠ 0 := fun h => hne (by simp [hm, h])
    obtain ⟨z, hz, hzπ⟩ : ∃ z ∈ uIcc (0 : ℝ) (m * (2 * π)), |z| = π := by
      rcases lt_or_gt_of_ne hm0 with h | h
      · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        exact ⟨-π, mem_uIcc.2 (.inr ⟨by nlinarith, by linarith⟩),
          by rw [abs_neg, abs_of_pos hpi]⟩
      · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        exact ⟨π, mem_uIcc.2 (.inl ⟨hpi.le, by nlinarith⟩), abs_of_pos hpi⟩
    obtain ⟨w, hw, hwz⟩ := hconn hz
    obtain ⟨k, hk⟩ := hδZ w hw
    rw [← hwz, hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hzπ
    have h2 : |(k : ℝ)| = 1 / 2 := by field_simp at hzπ ⊢; linarith
    rw [← Int.cast_abs] at h2
    have h3 : ((2 * |k| : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast [h2]; norm_num
    have := Int.cast_inj.1 h3
    omega
  have hne : ∀ x ∉ K, θ x ≠ π := fun x hx h => by
    have h1 := hθ' x
    rw [hψ1 x hx, h, Circle.exp_eq_one] at h1
    obtain ⟨k, hk⟩ := h1
    have h3 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
    have := Int.cast_inj.1 h3
    omega
  refine ⟨Kᶜ ∩ θ ⁻¹' Iio π, Kᶜ ∩ θ ⁻¹' Ioi π,
    hKc.isOpen_compl.inter (isOpen_Iio.preimage θ.continuous),
    hKc.isOpen_compl.inter (isOpen_Ioi.preimage θ.continuous),
    disjoint_left.2 fun x h1 h2 => lt_asymm (show θ x < π from h1.2) (show π < θ x from h2.2), ?_, ?_, ?_⟩
  · ext x
    refine ⟨fun h => h.elim And.left And.left, fun hx => ?_⟩
    exact (lt_or_gt_of_ne (hne x hx)).elim (fun h => .inl ⟨hx, h⟩) fun h => .inr ⟨hx, h⟩
  · rintro _ ⟨y, ⟨hys, hya : f y < a⟩, rfl⟩
    refine ⟨fun ⟨y', hy', he⟩ => ?_, ?_⟩
    · rw [Φ.injOn hy'.1 hys he] at hy'
      exact hya.not_ge hy'.2.1
    · show θ (Φ y) < π
      have := hδ₀ y hys
      simp only [hδ, hlo y hya] at this
      linarith [Real.pi_pos]
  · rintro _ ⟨y, ⟨hys, hyb : b < f y⟩, rfl⟩
    refine ⟨fun ⟨y', hy', he⟩ => ?_, ?_⟩
    · rw [Φ.injOn hy'.1 hys he] at hy'
      exact hyb.not_ge hy'.2.2
    · show π < θ (Φ y)
      have := hδ₀ y hys
      simp only [hδ, hhi y hyb] at this
      linarith [Real.pi_pos]

end OpenPartialHomeomorph

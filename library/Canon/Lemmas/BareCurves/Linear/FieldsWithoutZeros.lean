/-
Fields without zeros on a manifold, and forms that are one on them.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.GenericParameters
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields without zeros

Let `L p c = z p` be linear equations in a parameter `c` that depend on a point `p` of a manifold.
If their rank is greater than the dimension of the manifold, then for almost every `c` no point
solves them.  This makes fields without zeros.  A field without zeros is dual to a field of forms.

## Main results

* `BareCurves.dimH_setOf_exists_eq_le`: the parameters for which some point solves the equations.
* `BareCurves.dense_setOf_forall_ne`: the other parameters are dense.
* `BareCurves.dense_setOf_forall_add_smul_ne_zero`: the zeros of a field are removed by a field that
  is cut off.
* `BareCurves.exists_form_apply_eq_one`: forms that are one on a field.
-/

open Filter Module Set Topology
open scoped ContDiff ENNReal Manifold

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

section GeneralPosition

variable [FiniteDimensional ℝ E] [IsManifold I 1 N] [SecondCountableTopology N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The bad parameters** of linear equations on a manifold. -/
theorem dimH_setOf_exists_eq_le {O : Set N} (hO : IsOpen O) (hOi : O ⊆ I.interior N)
    {L : N → P →L[ℝ] W} {z : N → W} (hL : ∀ c, ContMDiffOn I 𝓘(ℝ, W) 1 (fun p => L p c) O)
    (hz : ContMDiffOn I 𝓘(ℝ, W) 1 z O)
    (hd : ∀ p ∈ O, finrank ℝ E < finrank ℝ (LinearMap.range (L p).toLinearMap)) :
    dimH {c : P | ∃ p ∈ O, L p c = z p} ≤ ((finrank ℝ P - 1 : ℕ) : ℝ≥0∞) := by
  -- near each point the equations have the rank of those at the point, or more
  have key : ∀ p₀ ∈ O, ∃ V ∈ 𝓝 p₀, dimH {c : P | ∃ p ∈ V, L p c = z p} ≤
      ((finrank ℝ P - 1 : ℕ) : ℝ≥0∞) := fun p₀ hp₀ => by
    set C := LinearMap.range (L p₀).toLinearMap with hC
    obtain ⟨π, hπ⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
    let π' : W →L[ℝ] C := LinearMap.toContinuousLinearMap π
    have hs : Function.Surjective (π'.comp (L p₀)) := fun c => by
      obtain ⟨a, ha⟩ := c.2
      exact ⟨a, (congrArg π ha).trans (LinearMap.congr_fun hπ c)⟩
    obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective (π'.comp (L p₀))
      (LinearMap.range_eq_top.2 hs)
    set φ := extChartAt I p₀ with hφ
    have hr : range I ∈ 𝓝 (φ p₀) := mem_interior_iff_mem_nhds.1 (hOi hp₀)
    have ht : φ.target ∈ 𝓝 (φ p₀) := by
      have h := extChartAt_target_mem_nhdsWithin (I := I) p₀
      rwa [nhdsWithin_eq_nhds.2 hr] at h
    have hsy : ContinuousAt φ.symm (φ p₀) := continuousAt_extChartAt_symm p₀
    let U₀ := interior (φ.target ∩ φ.symm ⁻¹' O)
    have hU₀ : φ p₀ ∈ U₀ := mem_interior_iff_mem_nhds.2 (inter_mem ht (hsy.preimage_mem_nhds
      (by simpa [hφ] using hO.mem_nhds hp₀)))
    have hsm : ContMDiffOn 𝓘(ℝ, E) I 1 φ.symm U₀ :=
      (contMDiffOn_extChartAt_symm p₀).mono fun x hx => (interior_subset hx).1
    have hmap : ∀ x ∈ U₀, φ.symm x ∈ O := fun x hx => (interior_subset hx).2
    have hΛ : ContDiffOn ℝ 1 (fun x => π'.comp (L (φ.symm x))) U₀ := contDiffOn_clm_apply.2 fun c =>
      π'.contDiff.comp_contDiffOn ((hL c).comp hsm hmap).contDiffOn
    have hb : ContDiffOn ℝ 1 (fun x => π' (z (φ.symm x))) U₀ :=
      π'.contDiff.comp_contDiffOn (hz.comp hsm hmap).contDiffOn
    let U := U₀ ∩ {x | IsUnit ((π'.comp (L (φ.symm x))).comp R)}
    have hU : IsOpen U := (((ContinuousLinearMap.compL ℝ C P C).flip R).continuous.comp_continuousOn
      hΛ.continuousOn).isOpen_inter_preimage isOpen_interior Units.isOpen
    have hpU : φ p₀ ∈ U := ⟨hU₀, by
      show IsUnit ((π'.comp (L (φ.symm (φ p₀)))).comp R)
      rw [hφ, extChartAt_to_inv, hR]
      exact isUnit_one⟩
    refine ⟨φ.source ∩ φ ⁻¹' U, inter_mem (extChartAt_source_mem_nhds p₀)
      ((continuousAt_extChartAt p₀).preimage_mem_nhds (hU.mem_nhds hpU)), ?_⟩
    refine (dimH_mono ?_).trans (FarFloer.Signs.dimH_setOf_exists_apply_eq_le hU
      (hΛ.mono inter_subset_left) (hb.mono inter_subset_left) (fun x hx => ?_) (hd p₀ hp₀))
    · rintro c ⟨p, ⟨hps, hpU⟩, hp⟩
      refine ⟨φ p, hpU, ?_⟩
      rw [φ.left_inv hps]
      exact congrArg π' hp
    · obtain ⟨a, ha⟩ := hx.2
      exact fun c => ⟨R (a.inv c), by
        have := DFunLike.congr_fun a.val_inv c
        rw [ha] at this
        exact this⟩
  choose! V hV hVd using key
  obtain ⟨t, htO, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := V) (s := O) fun p hp => mem_nhdsWithin_of_mem_nhds (hV p hp)
  refine (dimH_mono (t := ⋃ p₀ ∈ t, {c : P | ∃ p ∈ V p₀, L p c = z p}) ?_).trans ?_
  · rintro c ⟨p, hp, hpc⟩
    obtain ⟨p₀, hp₀, hpV⟩ := mem_iUnion₂.1 (hcov hp)
    exact mem_iUnion₂.2 ⟨p₀, hp₀, p, hpV, hpc⟩
  · rw [dimH_bUnion htc]
    exact iSup₂_le fun p₀ hp₀ => hVd p₀ (htO hp₀)

/-- **Almost all parameters are good**: they solve none of countably many systems of equations. -/
theorem dense_setOf_forall_ne {ι : Type*} [Countable ι] {O : Set N} (hO : IsOpen O)
    (hOi : O ⊆ I.interior N) {L : ι → N → P →L[ℝ] W} {z : ι → N → W}
    (hL : ∀ k c, ContMDiffOn I 𝓘(ℝ, W) 1 (fun p => L k p c) O)
    (hz : ∀ k, ContMDiffOn I 𝓘(ℝ, W) 1 (z k) O)
    (hd : ∀ k, ∀ p ∈ O, finrank ℝ E < finrank ℝ (LinearMap.range (L k p).toLinearMap)) :
    Dense {c : P | ∀ k, ∀ p ∈ O, L k p c ≠ z k p} := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨k₀⟩⟩
  · simp
  rcases O.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  have h0 : 0 < finrank ℝ P := (Nat.zero_le _).trans_lt
    ((hd k₀ p hp).trans_le (LinearMap.finrank_range_le _))
  have h1 : dimH (⋃ k, {c : P | ∃ p ∈ O, L k p c = z k p}) ≤ ((finrank ℝ P - 1 : ℕ) : ℝ≥0∞) := by
    rw [dimH_iUnion]
    exact iSup_le fun k => dimH_setOf_exists_eq_le hO hOi (hL k) (hz k) (hd k)
  have h := dense_compl_of_dimH_lt_finrank (h1.trans_lt
    (Nat.cast_lt.2 (Nat.sub_lt h0 one_pos)))
  convert! h using 1
  ext c
  simp

/-- **Zeros of a field are removed** by a field that is cut off. -/
theorem dense_setOf_forall_add_smul_ne_zero {L : N → P →L[ℝ] W} {z : N → W} {χ : N → ℝ}
    (hL : ∀ c, ContMDiff I 𝓘(ℝ, W) 1 fun p => L p c) (hz : ContMDiff I 𝓘(ℝ, W) 1 z)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ) (hχi : ∀ p, χ p ≠ 0 → p ∈ I.interior N)
    (hd : ∀ p, χ p ≠ 0 → finrank ℝ E < finrank ℝ (LinearMap.range (L p).toLinearMap)) :
    Dense {c : P | ∀ p, χ p ≠ 0 → z p + χ p • L p c ≠ 0} := by
  have hO : IsOpen {p | χ p ≠ 0} := isOpen_ne_fun hχ.continuous continuous_const
  refine (dense_setOf_forall_ne (ι := Unit) (L := fun _ => L) (z := fun _ p => -(χ p)⁻¹ • z p) hO
    hχi (fun _ c => (hL c).contMDiffOn) (fun _ p hp => ?_) fun _ => hd).mono ?_
  · have h : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun p => -(χ p)⁻¹) p :=
      (contDiffAt_inv ℝ hp).neg.contMDiffAt.comp p (hχ p)
    exact (h.smul (hz p)).contMDiffWithinAt
  · intro c hc p hp h
    refine hc () p hp ?_
    rw [neg_smul, eq_neg_iff_add_eq_zero, ← smul_right_injective W hp |>.eq_iff, smul_add,
      smul_zero, smul_smul, mul_inv_cancel₀ hp, one_smul, add_comm]
    exact h

end GeneralPosition

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Complex multiples of smooth fields are smooth. -/
theorem contMDiffOn_complex_smul {f : N → ℂ} {g : N → V} {s : Set N} {n : ℕ∞ω}
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) n f s) (hg : ContMDiffOn I 𝓘(ℝ, V) n g s) :
    ContMDiffOn I 𝓘(ℝ, V) n (fun p => f p • g p) s :=
  (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ N] [SigmaCompactSpace N] [T2Space N]
  [FiniteDimensional ℂ V]

/-- **Forms that are one on a field without zeros**, and vanish on a second field on a closed
set. -/
theorem exists_form_apply_eq_one {e e' : N → V} (he : ContMDiff I 𝓘(ℝ, V) ∞ e)
    (he' : ContMDiff I 𝓘(ℝ, V) ∞ e') (h0 : ∀ p, e p ≠ 0) {B : Set N} (hB : IsClosed B)
    (h : ∀ p ∈ B, LinearIndependent ℂ ![e p, e' p]) :
    ∃ μ : N → V →L[ℂ] ℂ, ContMDiff I 𝓘(ℝ, V →L[ℂ] ℂ) ∞ μ ∧ (∀ p, μ p (e p) = 1) ∧
      ∀ p ∈ B, μ p (e' p) = 0 := by
  let t : N → Set (V →L[ℂ] ℂ) := fun p => {μ | μ (e p) = 1 ∧ (p ∈ B → μ (e' p) = 0)}
  have ht : ∀ p, Convex ℝ (t p) := by
    rintro p μ ⟨h1, h2⟩ ν ⟨h3, h4⟩ s t hs ht hst
    refine ⟨?_, fun hp => ?_⟩
    · show s • μ (e p) + t • ν (e p) = 1
      rw [h1, h3, ← add_smul, hst, one_smul]
    · show s • μ (e' p) + t • ν (e' p) = 0
      rw [h2 hp, h4 hp, smul_zero, smul_zero, add_zero]
  have hc : ∀ (θ : V →L[ℂ] ℂ) {f : N → V}, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun p => θ (f p) := fun θ _ hf =>
    (θ.restrictScalars ℝ).contDiff.contMDiff.comp hf
  obtain ⟨μ, hμ⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := ⊤) ht fun p₀ => by
    by_cases hp : p₀ ∈ B
    · have h1 := h p₀ hp
      obtain ⟨θ, hθ⟩ := (Fintype.linearCombination ℂ ![e p₀, e' p₀]).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 h1.fintypeLinearCombination_injective)
      let θ' : Fin 2 → V →L[ℂ] ℂ := fun k =>
        LinearMap.toContinuousLinearMap ((LinearMap.proj k).comp θ)
      have h2 : ∀ j k, θ' j ((![e p₀, e' p₀] : Fin 2 → V) k) = (Pi.single k 1 : Fin 2 → ℂ) j :=
        fun j k => by
          have := congrFun (LinearMap.congr_fun hθ (Pi.single k 1)) j
          rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at this
          exact this
      let c : N → ℂ := fun p => θ' 1 (e' p) * θ' 0 (e p) - θ' 0 (e' p) * θ' 1 (e p)
      have hm : ∀ j k, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun p => θ' j (e' p) * θ' k (e p) := fun j k =>
        (contDiff_mul (𝕜 := ℝ)).contMDiff.comp ((hc (θ' j) he').prodMk_space (hc (θ' k) he))
      have hcs : ContMDiff I 𝓘(ℝ, ℂ) ∞ c := (hm 1 0).sub (hm 0 1)
      have hc0 : c p₀ ≠ 0 := by
        have e1 := h2 1 1
        have e2 := h2 0 0
        have e3 := h2 0 1
        simp at e1 e2 e3
        simp [c, e1, e2, e3]
      refine ⟨{p | c p ≠ 0}, (isOpen_ne_fun hcs.continuous continuous_const).mem_nhds hc0,
        fun p => (c p)⁻¹ • (θ' 1 (e' p) • θ' 0 - θ' 0 (e' p) • θ' 1),
        contMDiffOn_complex_smul (fun p hp => ?_) ((contMDiffOn_complex_smul
          (hc (θ' 1) he').contMDiffOn contMDiffOn_const).sub (contMDiffOn_complex_smul
          (hc (θ' 0) he').contMDiffOn contMDiffOn_const)), fun p hp => ⟨?_, fun _ => ?_⟩⟩
      · exact ((contDiffAt_inv ℝ hp).contMDiffAt.comp p (hcs p)).contMDiffWithinAt
      · exact inv_mul_cancel₀ hp
      · show (c p)⁻¹ * (θ' 1 (e' p) * θ' 0 (e' p) - θ' 0 (e' p) * θ' 1 (e' p)) = 0
        ring
    · obtain ⟨θ, hθ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (h0 p₀)
      refine ⟨{p | θ (e p) ≠ 0} ∩ Bᶜ, inter_mem ((isOpen_ne_fun (hc θ he).continuous
        continuous_const).mem_nhds hθ) (hB.isOpen_compl.mem_nhds hp), fun p => (θ (e p))⁻¹ • θ,
        contMDiffOn_complex_smul (fun p hp => ?_) contMDiffOn_const,
        fun p hp => ⟨inv_mul_cancel₀ hp.1, fun h => absurd h hp.2⟩⟩
      exact ((contDiffAt_inv ℝ hp.1).contMDiffAt.comp p (hc θ he p)).contMDiffWithinAt
  exact ⟨μ, μ.contMDiff, fun p => (hμ p).1, fun p => (hμ p).2⟩

end Forms

end BareCurves

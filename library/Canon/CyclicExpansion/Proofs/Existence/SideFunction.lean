import Canon.CyclicExpansion.Proofs.Existence.Regions
import Canon.CyclicExpansion.Proofs.Existence.SaddleProfile
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse

/-!
# A function whose regular zero set is a curve system

The parity of a colouring changes across every curve. So it is the sign of a smooth function on
the surface which vanishes on the curves alone and has no critical point there.

## Main results

* `Canon.contMDiffAt_of_comp_bijective_mfderiv`: smoothness read in a local parameter.
* `Canon.CurveSystem.exists_sideFunction`: the function.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- A function which is smooth in a parameter with bijective differential is smooth. -/
theorem contMDiffAt_of_comp_bijective_mfderiv {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {e : ℝ × ℝ → X}
    (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e) {q : ℝ × ℝ}
    (hd : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q)) {u : X → ℝ}
    (hu : ContDiffAt ℝ ∞ (u ∘ e) q) : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ u (e q) := by
  obtain ⟨Φ, hq, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    (I := 𝓘(ℝ, ℝ × ℝ)) BoundarylessManifold.isInteriorPoint (univ_mem (f := 𝓝 q))
    he.contMDiffOn hd
  rw [hΦ hq]
  have hsymm : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ.symm (Φ q) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hq))
  have h := ContMDiffAt.comp (Φ q) (g := u ∘ e) (f := Φ.symm)
    (by rw [show Φ.symm (Φ q) = q from Φ.left_inv hq]; exact hu.contMDiffAt) hsymm
  refine h.congr_of_eventuallyEq (eventually_of_mem (Φ.open_target.mem_nhds (Φ.map_source hq))
    fun y hy => ?_)
  exact congrArg u ((hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)).symm

namespace Saddle

/-- An odd step, equal to the variable near zero and to a sign from `1 / 2` on. -/
def oddStep (s : ℝ) : ℝ :=
  signStep (1 / 4) (1 / 2) s + s * (1 - sideStep (1 / 4) (1 / 2) s)

theorem contDiff_oddStep : ContDiff ℝ ∞ oddStep :=
  (contDiff_signStep _ _).add (contDiff_id.mul (contDiff_const.sub (contDiff_sideStep _ _)))

theorem oddStep_neg (s : ℝ) : oddStep (-s) = -oddStep s := by
  rw [oddStep, oddStep, signStep_neg, sideStep_neg]
  ring

theorem oddStep_pos {s : ℝ} (hs : 0 < s) : 0 < oddStep s := by
  have h4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hlt : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  rw [oddStep, signStep_of_nonneg h4 hlt hs.le, sideStep_of_nonneg h4 hlt hs.le]
  have h0 := ramp_nonneg (1 / 4) (1 / 2) s
  rcases le_or_gt 1 (ramp (1 / 4) (1 / 2) s) with h | h
  · rw [le_antisymm (ramp_le_one _ _ s) h]
    norm_num
  · nlinarith [mul_pos hs (sub_pos.2 h)]

theorem oddStep_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : oddStep s = 1 := by
  have h4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hlt : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  rw [oddStep, signStep_of_nonneg h4 hlt (by linarith), sideStep_of_nonneg h4 hlt (by linarith),
    ramp_eq_one hlt hs]
  ring

theorem oddStep_of_le {s : ℝ} (hs : |s| ≤ 1 / 4) : oddStep s = s := by
  have hlt : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  rw [oddStep, signStep, sideStep_eq_zero hlt hs, ramp_eq_zero hlt (abs_le.1 hs).2,
    ramp_eq_zero hlt (by linarith [(abs_le.1 hs).1])]
  ring

theorem hasDerivAt_oddStep_zero : HasDerivAt oddStep 1 0 :=
  (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
    (eventually_of_mem (Icc_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num) (by norm_num))
      fun _ hs => oddStep_of_le (abs_le.2 hs))

end Saddle

namespace CurveSystem

open Saddle

/-- The sign of the parity of a colour. -/
def paritySign (σ : ℤ) : ℝ := (-1 : ℝ) ^ σ

theorem paritySign_mul_self (σ : ℤ) : paritySign σ * paritySign σ = 1 := by
  rw [paritySign, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  exact Even.neg_one_zpow ⟨σ, rfl⟩

theorem paritySign_add_one (σ : ℤ) : paritySign (σ + 1) = -paritySign σ := by
  rw [paritySign, paritySign, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  ring

theorem paritySign_of_abs_sub {s t : ℤ} (h : |s - t| = 1) : paritySign t = -paritySign s := by
  rcases (abs_eq zero_le_one).1 h with h | h
  · rw [show s = t + 1 by omega, paritySign_add_one, neg_neg]
  · rw [show t = s + 1 by omega, paritySign_add_one]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : CurveSystem X} {σ : X → ℤ}

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Where only two values are seen and two neighbouring ones are seen often, these differ by
one. -/
theorem abs_sub_eq_one_of_step {F : Filter X} {f : X → ℤ} {a l r : ℤ}
    (ha₀ : ∃ᶠ y in F, f y = a) (ha₁ : ∃ᶠ y in F, f y = a + 1)
    (hev : ∀ᶠ y in F, f y = l ∨ f y = r) : |l - r| = 1 := by
  obtain ⟨y, hya, hy⟩ := (ha₀.and_eventually hev).exists
  obtain ⟨z, hza, hz⟩ := (ha₁.and_eventually hev).exists
  rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    (rw [abs_eq zero_le_one]; omega)

variable [T2Space X] [IsManifold (𝓡 2) ∞ X]

/-- A smooth function which vanishes on the curves alone, without critical point there, and has
the parity of the colour as its sign. -/
theorem exists_sideFunction (o : ManifoldOrientation (𝓡 2) X) (hσ : C.IsColouring σ) :
    ∃ u : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u ∧ (∀ y ∈ C.support, u y = 0) ∧
      (∀ y ∉ C.support, 0 < paritySign (σ y) * u y) ∧
      ∀ y ∈ C.support, mfderiv (𝓡 2) 𝓘(ℝ) u y ≠ 0 := by
  classical
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  -- the colours on the two sides
  have hconst : ∀ i (S : Set ℝ), IsConnected S → (0 : ℝ) ∉ S → ∀ q q' : ℝ × ℝ,
      q.2 ∈ S → q'.2 ∈ S → σ (e i q) = σ (e i q') := fun i S hS h0 q q' hq hq' => by
    have hoff : e i q ∉ C.support := fun h => h0 ((band_mem_support_iff he hd).1 h ▸ hq)
    refine hσ.eqOn_region (connectedComponentIn_mem_regions hoff)
      (mem_connectedComponentIn hoff) ?_
    refine ((he i).1.isConnected_image_prod hS).isPreconnected.subset_connectedComponentIn
      ⟨q, ⟨trivial, hq⟩, rfl⟩ ?_ ⟨q', ⟨trivial, hq'⟩, rfl⟩
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ hc
    exact h0 ((band_mem_support_iff he hd).1 hc ▸ hp)
  set ε : Fin C.numCurves → ℝ := fun i => paritySign (σ (e i (0, 1)))
  have hup : ∀ i (q : ℝ × ℝ), 0 < q.2 → paritySign (σ (e i q)) = ε i := fun i q hq => by
    rw [hconst i _ isConnected_Ioi self_notMem_Ioi q (0, 1) hq (show (0 : ℝ) < 1 by norm_num)]
  have hlow : ∀ i (q : ℝ × ℝ), q.2 < 0 → paritySign (σ (e i q)) = -ε i := fun i q hq => by
    rw [hconst i _ isConnected_Iio self_notMem_Iio q (0, -1) hq (show (-1 : ℝ) < 0 by norm_num)]
    refine paritySign_of_abs_sub ?_
    have hC : e i (0, 0) ∈ C.support := (band_mem_support_iff he hd).2 rfl
    obtain ⟨a, -, ha₀, ha₁⟩ := hσ.exists_step _ hC
    refine abs_sub_eq_one_of_step ha₀ ha₁ ?_
    filter_upwards [nhdsWithin_le_nhds
      ((he i).1.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨(0, 0), rfl⟩), self_mem_nhdsWithin]
      with y hy hyC
    obtain ⟨p, rfl⟩ := hy
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact .inr (hconst i _ isConnected_Iio self_notMem_Iio p (0, -1) h
        (show (-1 : ℝ) < 0 by norm_num))
    · exact absurd ((band_mem_support_iff he hd).2 h) hyC
    · exact .inl (hconst i _ isConnected_Ioi self_notMem_Ioi p (0, 1) h
        (show (0 : ℝ) < 1 by norm_num))
  -- the function
  let u : X → ℝ := fun y => if h : ∃ i q, e i q = y then
    ε h.choose * oddStep h.choose_spec.choose.2 else paritySign (σ y)
  have hu : ∀ i q, u (e i q) = ε i * oddStep q.2 := fun i q => by
    have h : ∃ j p, e j p = e i q := ⟨i, q, rfl⟩
    have hj : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, h.choose_spec.choose_spec⟩ ⟨q, rfl⟩
    have hs : h.choose_spec.choose.2 = q.2 := by
      have hp := h.choose_spec.choose_spec
      generalize h.choose_spec.choose = p at hp ⊢
      rw [hj] at hp
      exact ((he i).1.injective_mod _ _ hp).1
    simp only [u, dif_pos h]
    rw [hs, hj]
  have hsign : ∀ i (q : ℝ × ℝ), q.2 ≠ 0 → 0 < paritySign (σ (e i q)) * u (e i q) :=
    fun i q hq => by
      rw [hu]
      rcases lt_or_gt_of_ne hq with h | h
      · rw [hlow i q h, neg_mul, ← mul_assoc, paritySign_mul_self, one_mul, ← oddStep_neg]
        exact oddStep_pos (by linarith)
      · rw [hup i q h, ← mul_assoc, paritySign_mul_self, one_mul]
        exact oddStep_pos h
  have hfar : ∀ i (q : ℝ × ℝ), 1 / 2 ≤ |q.2| → u (e i q) = paritySign (σ (e i q)) :=
    fun i q hq => by
      rw [hu]
      rcases le_abs.1 hq with h | h
      · rw [hup i q (by linarith), oddStep_of_ge h, mul_one]
      · rw [hlow i q (by linarith), show q.2 = -(-q.2) by ring, oddStep_neg, oddStep_of_ge h]
        ring
  refine ⟨u, fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases h : ∃ i q, e i q = y
    · obtain ⟨i, q, rfl⟩ := h
      refine contMDiffAt_of_comp_bijective_mfderiv (he i).1.contMDiff
        ((he i).1.bijective_mfderiv q) ?_
      rw [show u ∘ e i = fun q => ε i * oddStep q.2 from funext (hu i)]
      exact (contDiff_const.mul (contDiff_oddStep.comp contDiff_snd)).contDiffAt
    · have hyC : y ∉ C.support := fun hc => by
        obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
        exact h ⟨i, (t, 0), ((he i).2 t).trans ht⟩
      -- away from the narrow bands the function is the parity
      let K : Set X := ⋃ i, e i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
      have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
        ((isCompact_Icc.prod isCompact_Icc).image (he i).1.contMDiff.continuous).isClosed
      have hyK : y ∉ K := fun hk => by
        obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hk
        exact h ⟨i, q, hq⟩
      refine (contMDiffAt_const (c := paritySign (σ y))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hyK, hσ.eventually_eq y hyC] with z hz hzσ
      by_cases hzb : ∃ i q, e i q = z
      · obtain ⟨i, q, rfl⟩ := hzb
        rw [← hzσ]
        refine hfar i q (not_lt.1 fun hlt => hz (mem_iUnion.2 ⟨i, (Int.fract q.1, q.2),
          ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hlt.le⟩, ?_⟩))
        have h1 := (he i).1.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋
        rw [Int.fract_add_floor] at h1
        exact h1.symm
      · simp only [u, dif_neg hzb, hzσ]
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
    rw [← ht, ← (he i).2, hu]
    change ε i * oddStep 0 = 0
    rw [oddStep_of_le (by norm_num), mul_zero]
  · by_cases h : ∃ i q, e i q = y
    · obtain ⟨i, q, rfl⟩ := h
      exact hsign i q fun h0 => hy ((band_mem_support_iff he hd).2 h0)
    · simp only [u, dif_neg h, paritySign_mul_self, zero_lt_one]
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
    rw [← ht, ← (he i).2]
    intro h0
    have hdu : MDifferentiableAt (𝓡 2) 𝓘(ℝ) u (e i (t, 0)) := by
      refine (contMDiffAt_of_comp_bijective_mfderiv (he i).1.contMDiff
        ((he i).1.bijective_mfderiv _) ?_).mdifferentiableAt (by simp)
      rw [show u ∘ e i = fun q => ε i * oddStep q.2 from funext (hu i)]
      exact (contDiff_const.mul (contDiff_oddStep.comp contDiff_snd)).contDiffAt
    have hcomp := (hdu.hasMFDerivAt).comp (t, (0 : ℝ))
      (((he i).1.contMDiff.mdifferentiable (by simp)) (t, 0)).hasMFDerivAt
    rw [h0, ContinuousLinearMap.zero_comp, show u ∘ e i = fun q => ε i * oddStep q.2 from
      funext (hu i)] at hcomp
    have h1 : HasDerivAt (fun s => ε i * oddStep s) 0 0 := by
      have h2 := (hasMFDerivAt_iff_hasFDerivAt.1 hcomp).comp (0 : ℝ)
        ((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))
      exact h2.hasDerivAt.congr_deriv rfl
    have h3 := h1.unique (hasDerivAt_oddStep_zero.const_mul (ε i))
    rw [mul_one] at h3
    have := paritySign_mul_self (σ (e i (0, 1)))
    rw [show paritySign (σ (e i (0, 1))) = 0 from h3.symm] at this
    norm_num at this

end CurveSystem

end Canon

end

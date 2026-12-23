/-
The arch with straight legs on which fingers of strands are brought.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Other.Proofs.Lemmas.Manifold.Slab.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Canon.Other.Proofs.Lemmas.Topology.ArchComplement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# An arch with straight legs

The arch with the heights `1 - Arch.height b` over `(0, b)` is moved by a fixed map of space to an
arch of heights below `5` which is vertical over `(0, 1)` and `(0, -1)` from a little below height
`1` on.  The map is a straightening that keeps heights, followed by a change of height.

## Main definitions

* `DGGPR.Finger.straighten`, `DGGPR.Finger.rise`: the straightening and the change of height.
* `DGGPR.Finger.shape`: their composition.
* `DGGPR.Finger.arch`: the moved arch.

## Main results

* `DGGPR.Finger.exists_axisDiffeomorph`: displacements along an axis with compact support.
* `DGGPR.Finger.arch_eq_leg`: the legs are vertical.
* `DGGPR.Finger.injective_arch`, `DGGPR.Finger.one_lt_arch_height_iff`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DGGPR.Finger

/-- Space, with the height last. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A displacement along an axis with compact support which nowhere reverses the axis is a
diffeomorphism with positive Jacobian. -/
theorem exists_axisDiffeomorph (j : Fin 3) {w : E3 → ℝ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (hpos : ∀ q, 0 < 1 + fderiv ℝ w q (EuclideanSpace.single j 1)) :
    ∃ Γ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3, (∀ q, Γ q = q + w q • EuclideanSpace.single j (1 : ℝ)) ∧
      (∀ q, 0 < (fderiv ℝ Γ q).det) ∧ ∀ q ∉ tsupport w, Γ q = q := by
  obtain ⟨B, hB⟩ := hw.continuous.bounded_above_of_compact_support hc
  set v : E3 := EuclideanSpace.single j 1
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, -⟩ :=
    Canon.exists_isotopy_along hw (B := B) (fun q => hB q) v hpos
  refine ⟨⟨⟨T 1, U 1, hUT 1, hTU 1⟩, (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, hT1, fun q => ?_, fun q hq => ?_⟩
  · have h : HasFDerivAt (fun q => q + w q • v)
        (ContinuousLinearMap.id ℝ E3 + (fderiv ℝ w q).smulRight v) q :=
      (hasFDerivAt_id q).add ((hw.differentiable (by simp) q).hasFDerivAt.smul_const v)
    show 0 < (fderiv ℝ (T 1) q).det
    rw [show T 1 = fun q => q + w q • v from funext hT1, h.fderiv, ContinuousLinearMap.det,
      show ((ContinuousLinearMap.id ℝ E3 + (fderiv ℝ w q).smulRight v : E3 →L[ℝ] E3) :
          E3 →ₗ[ℝ] E3) = LinearMap.transvection ((fderiv ℝ w q).toLinearMap) v from
        LinearMap.ext fun u => by simp [LinearMap.transvection.apply],
      LinearMap.transvection.det]
    exact hpos q
  · show T 1 q = q
    rw [hT1, image_eq_zero_of_notMem_tsupport hq, zero_smul, add_zero]

/-- The straightening exists: it keeps the first coordinate and the height, has compact support
between the heights `13 / 20` and `24 / 25`, near `a = 0` it keeps the first direction, and it
takes the branches `±√(2 t - 1)` of the arch to `±1` for `t ∈ [7 / 10, 23 / 25]`. -/
theorem exists_straighten :
    ∃ P : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3, (∀ q, 0 < (fderiv ℝ P q).det) ∧
      (∀ q, P q 0 = q 0 ∧ P q 2 = q 2) ∧
      (∀ q : E3, |q 0| < 1 →
        fderiv ℝ P q (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) ∧
      (∃ K : Set E3, IsCompact K ∧ (∀ q ∈ K, q 2 ∈ Icc (13 / 20 : ℝ) (24 / 25)) ∧
        ∀ q ∉ K, P q = q) ∧
      ∀ t ∈ Icc (7 / 10 : ℝ) (23 / 25), ∀ σ : ℝ, |σ| = 1 →
        P !₂[0, σ * √(2 * t - 1), t] = !₂[0, σ, t] := by
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ :=
    Canon.exists_plateau (a' := -2) (a := -1) (b := 1) (b' := 2) (by norm_num) (by norm_num)
  obtain ⟨ζ, hζs, hζ, hζ1, hζ0, -⟩ := Canon.exists_plateau (a' := 13 / 20) (a := 7 / 10)
    (b := 23 / 25) (b' := 24 / 25) (by norm_num) (by norm_num)
  obtain ⟨β, hβs, hβ, hβ1, hβ0, hβm⟩ :=
    Canon.exists_plateau (a' := -3) (a := -2) (b := 2) (b' := 3) (by norm_num) (by norm_num)
  -- the factor of the displacement over a height
  set c : ℝ → ℝ := fun t => ζ t * (√(2 * t - 1) - 1) with hc
  have hcs : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun t => by
    rcases lt_or_ge (1 / 2 : ℝ) t with ht | ht
    · exact hζs.contDiffAt.mul (((Real.contDiffAt_sqrt (by linarith)).comp t
        (show ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 by fun_prop).contDiffAt).sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show t < 13 / 20 by linarith)] with s hs
      simp [hc, hζ0 s (.inl (le_of_lt hs))]
  have hc01 : ∀ t, c t ∈ Ioc (-1 : ℝ) 0 := fun t => by
    by_cases ht : t ≤ 13 / 20 ∨ 24 / 25 ≤ t
    · simp [hc, hζ0 t ht]
    simp only [not_or, not_le] at ht
    have h1 : 0 < √(2 * t - 1) := Real.sqrt_pos.2 (by linarith)
    have h2 : √(2 * t - 1) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    obtain ⟨hz0, hz1⟩ := hζ t
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hz0 (by linarith)⟩
    show -1 < ζ t * (√(2 * t - 1) - 1)
    nlinarith
  set w : E3 → ℝ := fun q => χ (q 0) * c (q 2) * (β (q 1) * q 1) with hw
  have hws : ContDiff ℝ ∞ w := by fun_prop
  set K : Set E3 := {q | |q 0| ≤ 2 ∧ |q 1| ≤ 3 ∧ q 2 ∈ Icc (13 / 20 : ℝ) (24 / 25)}
  have hK : IsCompact K := by
    convert (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi (s := ![Icc (-2) 2, Icc (-3) 3, Icc (13 / 20 : ℝ) (24 / 25)])
        (Fin.forall_fin_succ.2
          ⟨isCompact_Icc, Fin.forall_fin_two.2 ⟨isCompact_Icc, isCompact_Icc⟩⟩))
    ext p
    simp [K, Fin.forall_fin_succ, abs_le]
  have hoff : ∀ q ∉ K, w q = 0 := fun q hq => by
    simp only [K, mem_ofPred_eq, not_and_or, not_le, lt_abs] at hq
    rcases hq with h | h | h
    · simp [hw, hχ0 (q 0) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · simp [hw, hβ0 (q 1) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · simp [hw, hc, hζ0 (q 2) (by
        rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith)]
  have hwc : HasCompactSupport w := HasCompactSupport.intro hK hoff
  have hwK : tsupport w ⊆ K := closure_minimal (fun q hq => by_contra fun h => hq (hoff q h))
    hK.isClosed
  have hline : ∀ (i : Fin 3) q, HasDerivAt (fun s : ℝ => w (q + s • EuclideanSpace.single i 1))
      (fderiv ℝ w q (EuclideanSpace.single i 1)) 0 := fun i q => by
    have h1 : HasDerivAt (fun s : ℝ => q + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add q
    exact (hws.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hw1 : ∀ q, fderiv ℝ w q (EuclideanSpace.single 1 1) =
      χ (q 0) * c (q 2) * (deriv β (q 1) * q 1 + β (q 1)) := fun q => by
    refine (hline 1 q).unique ?_
    have e : (fun s : ℝ => w (q + s • EuclideanSpace.single 1 1)) =
        fun s => χ (q 0) * c (q 2) * (β (q 1 + s) * (q 1 + s)) := by
      funext s
      simp [hw]
    rw [e]
    have h := (((hβs.differentiable (by simp) (q 1 + 0)).hasDerivAt.comp_const_add (q 1) 0).mul
      ((hasDerivAt_id' (0 : ℝ)).const_add (q 1))).const_mul (χ (q 0) * c (q 2))
    simpa using h
  obtain ⟨E, hE, hEd, hEfix⟩ := exists_axisDiffeomorph 1 hws hwc fun q => by
    rw [hw1]
    have h1 : deriv β (q 1) * q 1 + β (q 1) ≤ 1 := by
      have := hβm 0 ⟨by norm_num, by norm_num⟩ (q 1)
      linarith [(hβ (q 1)).2]
    obtain ⟨hc0, hc1⟩ := hc01 (q 2)
    obtain ⟨hx0, hx1⟩ := hχ (q 0)
    nlinarith [mul_nonneg hx0 (neg_nonneg.2 hc1)]
  have hE0 : ∀ q, E q 0 = q 0 ∧ E q 2 = q 2 := fun q => by simp [hE]
  have hsymm : ∀ q, E.symm q 0 = q 0 ∧ E.symm q 2 = q 2 := fun q => by
    have := hE0 (E.symm q)
    rw [E.apply_symm_apply] at this
    exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨E.symm, fun q => ?_, hsymm, fun q hq => ?_, ⟨K, hK, fun q hq => hq.2.2, fun q hq => ?_⟩,
    fun t ht σ hσ => ?_⟩
  · have h := fderiv_comp q (E.contDiff.differentiable (by simp) (E.symm q))
      (E.symm.contDiff.differentiable (by simp) q)
    rw [show (⇑E ∘ ⇑E.symm) = id from funext E.apply_symm_apply, fderiv_id] at h
    have h' : (fderiv ℝ E (E.symm q)).det * (fderiv ℝ E.symm q).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans
        ((congrArg (fun L : E3 →L[ℝ] E3 => L.det) h).symm.trans LinearMap.det_id)
    exact (pos_iff_pos_of_mul_pos (h'.symm ▸ one_pos)).1 (hEd _)
  · set p := E.symm q
    have hp : |p 0| < 1 := by rwa [(hsymm q).1]
    have hw0 : fderiv ℝ w p (EuclideanSpace.single 0 1) = 0 := by
      refine (hline 0 p).unique ((hasDerivAt_const (0 : ℝ) (w p)).congr_of_eventuallyEq ?_)
      have hnear : ∀ᶠ s : ℝ in 𝓝 0, |p 0 + s| < 1 :=
        ((continuous_const.add continuous_id).abs.continuousAt).eventually
          (Iio_mem_nhds (by simpa using hp))
      filter_upwards [hnear] with s hs
      simp [hw, hχ1 (p 0) ⟨(abs_lt.1 hp).1.le, (abs_lt.1 hp).2.le⟩,
        hχ1 (p 0 + s) ⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩]
    have hEp : fderiv ℝ E p (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      have h : HasFDerivAt E (ContinuousLinearMap.id ℝ E3 +
          (fderiv ℝ w p).smulRight (EuclideanSpace.single 1 (1 : ℝ))) p := by
        rw [show (E : E3 → E3) = fun q => q + w q • EuclideanSpace.single 1 (1 : ℝ) from funext hE]
        exact (hasFDerivAt_id p).add
          ((hws.differentiable (by simp) p).hasFDerivAt.smul_const _)
      simp [h.fderiv, hw0]
    have hcomp := fderiv_comp p (E.symm.contDiff.differentiable (by simp) (E p))
      (E.contDiff.differentiable (by simp) p)
    rw [show (⇑E.symm ∘ ⇑E) = id from funext E.symm_apply_apply, fderiv_id,
      show E p = q from E.apply_symm_apply q] at hcomp
    have := DFunLike.congr_fun hcomp (EuclideanSpace.single 0 1)
    simpa [hEp] using this.symm
  · conv_lhs => rw [← hEfix q fun h => hq (hwK h)]
    exact E.symm_apply_apply q
  · have he : E !₂[0, σ, t] = !₂[0, σ * √(2 * t - 1), t] := by
      rw [hE]
      have hσ2 : β σ = 1 := hβ1 σ (abs_le.1 (hσ.le.trans (by norm_num)))
      simp only [hw, Matrix.cons_val, hχ1 0 ⟨by norm_num, by norm_num⟩, hc, hζ1 t ht, hσ2]
      ext i; fin_cases i <;> simp; ring
    rw [← he, E.symm_apply_apply]

/-- The straightening. -/
def straighten : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
  exists_straighten.choose

/-- The change of height exists. -/
theorem exists_rise :
    ∃ G : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono G ∧ (∀ t, 0 < deriv G t) ∧
      (∀ t, t ≤ 3 / 10 → G t = t) ∧ (∀ t ∈ Icc (2 / 5 : ℝ) (39 / 50), G t = 4 / 3 * t) ∧
      (∀ t, 22 / 25 ≤ t → 5 ≤ G t) ∧ ∀ t, 30 ≤ t → G t = t := by
  obtain ⟨G₁, hm₁, hd₁, hl₁, hr₁, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 3 / 10) (b := 2 / 5) (α₀ := 1) (β₀ := 0) (α₁ := 4 / 3) (β₁ := 0) (by norm_num) one_pos
    (by norm_num) (by norm_num)
  obtain ⟨G₂, hm₂, hd₂, hl₂, hr₂, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 21 / 20) (b := 23 / 20) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := 4) (by norm_num) one_pos
    one_pos (by norm_num)
  obtain ⟨G₃, hm₃, hd₃, hl₃, hr₃, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 7) (b := 20) (α₀ := 1) (β₀ := 0) (α₁ := 3 / 4) (β₁ := -3) (by norm_num) one_pos
    (by norm_num) (by norm_num)
  have hG : ∀ t, (G₁.trans (G₂.trans G₃)) t = G₃ (G₂ (G₁ t)) := fun t => rfl
  refine ⟨G₁.trans (G₂.trans G₃), fun a b h => hm₃ (hm₂ (hm₁ h)), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h : ∀ (f : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (s : ℝ), HasDerivAt f (deriv f s) s := fun f s =>
      (f.contMDiff.contDiff.differentiable (by simp) s).hasDerivAt
    have hd : HasDerivAt (G₁.trans (G₂.trans G₃))
        (deriv G₃ (G₂ (G₁ t)) * (deriv G₂ (G₁ t) * deriv G₁ t)) t :=
      (h G₃ _).comp t ((h G₂ _).comp t (h G₁ t))
    rw [hd.deriv]
    exact mul_pos (hd₃ _) (mul_pos (hd₂ _) (hd₁ _))
  · rw [hG, hl₁ t ht, hl₂ _ (by linarith), hl₃ _ (by linarith)]
    ring
  · rw [hG, hr₁ t ht.1, hl₂ _ (by linarith [ht.2]), hl₃ _ (by linarith [ht.2])]
    ring
  · rw [hG, hr₁ t (by linarith), hr₂ _ (by linarith)]
    have h0 := hm₃.monotone (show 5 ≤ 1 * (4 / 3 * t + 0) + 4 by linarith)
    rw [hl₃ 5 (by norm_num)] at h0
    linarith
  · rw [hG, hr₁ t (by linarith), hr₂ _ (by linarith), hr₃ _ (by linarith)]
    ring

/-- The change of height. -/
def rise : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  exists_rise.choose

/-- The straightening followed by the change of height. -/
def shape (p : E3) : E3 :=
  !₂[straighten p 0, straighten p 1, rise (straighten p 2)]

/-- The arch with the heights `1 - Arch.height b`. -/
def roundArch (b : ℝ) : E3 :=
  !₂[0, b, 1 - Canon.Arch.height b]

/-- The arch with straight legs. -/
def arch (b : ℝ) : E3 :=
  shape (roundArch b)

theorem straighten_apply_zero (q : E3) : straighten q 0 = q 0 :=
  (exists_straighten.choose_spec.2.1 q).1

theorem straighten_apply_two (q : E3) : straighten q 2 = q 2 :=
  (exists_straighten.choose_spec.2.1 q).2

theorem fderiv_straighten_single {q : E3} (hq : |q 0| < 1) :
    fderiv ℝ straighten q (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
  exists_straighten.choose_spec.2.2.1 q hq

theorem exists_support_straighten :
    ∃ K : Set E3, IsCompact K ∧ (∀ q ∈ K, q 2 ∈ Icc (13 / 20 : ℝ) (24 / 25)) ∧
      ∀ q ∉ K, straighten q = q :=
  exists_straighten.choose_spec.2.2.2.1

theorem straighten_branch {t : ℝ} (ht : t ∈ Icc (7 / 10 : ℝ) (23 / 25)) {σ : ℝ} (hσ : |σ| = 1) :
    straighten !₂[0, σ * √(2 * t - 1), t] = !₂[0, σ, t] :=
  exists_straighten.choose_spec.2.2.2.2 t ht σ hσ

theorem strictMono_rise : StrictMono rise :=
  exists_rise.choose_spec.1

theorem deriv_rise_pos (t : ℝ) : 0 < deriv rise t :=
  exists_rise.choose_spec.2.1 t

theorem rise_of_le {t : ℝ} (ht : t ≤ 3 / 10) : rise t = t :=
  exists_rise.choose_spec.2.2.1 t ht

theorem rise_of_mem {t : ℝ} (ht : t ∈ Icc (2 / 5 : ℝ) (39 / 50)) : rise t = 4 / 3 * t :=
  exists_rise.choose_spec.2.2.2.1 t ht

theorem five_le_rise {t : ℝ} (ht : 22 / 25 ≤ t) : 5 ≤ rise t :=
  exists_rise.choose_spec.2.2.2.2.1 t ht

theorem rise_of_ge {t : ℝ} (ht : 30 ≤ t) : rise t = t :=
  exists_rise.choose_spec.2.2.2.2.2 t ht

theorem rise_three_quarters : rise (3 / 4) = 1 := by
  rw [rise_of_mem ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The height of the round arch. -/
theorem roundArch_height (b : ℝ) : roundArch b 2 = (1 + b ^ 2) / 2 := by
  simp [roundArch, Canon.Arch.height]
  ring

@[simp]
theorem arch_apply_zero (b : ℝ) : arch b 0 = 0 := by
  simp [arch, shape, straighten_apply_zero, roundArch]

theorem arch_apply_two (b : ℝ) : arch b 2 = rise ((1 + b ^ 2) / 2) := by
  simp [arch, shape, straighten_apply_two, roundArch_height]

theorem contDiff_arch : ContDiff ℝ ∞ arch := by
  have h : ∀ i, ContDiff ℝ ∞ fun b => straighten (roundArch b) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (straighten.contDiff.comp (by
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j <;> simp [roundArch, Canon.Arch.height] <;> fun_prop))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [arch, shape]
  exacts [h 0, h 1, rise.contMDiff.contDiff.comp (h 2)]

theorem injective_arch : Injective arch := fun b b' h => by
  have h0 := congrArg (fun p : E3 => p 0) h
  have h1 := congrArg (fun p : E3 => p 1) h
  have h2 := congrArg (fun p : E3 => p 2) h
  simp only [arch, shape, Matrix.cons_val] at h0 h1 h2
  have h2' := rise.injective h2
  have h : straighten (roundArch b) = straighten (roundArch b') := by
    ext i; fin_cases i
    exacts [h0, h1, h2']
  simpa [roundArch] using congrArg (fun p : E3 => p 1) (straighten.injective h)

/-- The part of the arch below height `5` has parameters smaller than `√(19 / 25)`. -/
theorem sq_lt_of_arch_height_lt {b : ℝ} (h : arch b 2 < 5) : b ^ 2 < 19 / 25 := by
  by_contra! hb
  rw [arch_apply_two] at h
  exact h.not_ge (five_le_rise (by linarith))

/-- The arch is above height `1` outside `b ^ 2 ≤ 1 / 2`. -/
theorem one_lt_arch_height_iff (b : ℝ) : 1 < arch b 2 ↔ 1 / 2 < b ^ 2 := by
  rw [arch_apply_two]
  conv_lhs => lhs; rw [← rise_three_quarters]
  rw [strictMono_rise.lt_iff_lt]
  constructor <;> intro h <;> linarith

/-- The arch is above height `2 / 3`. -/
theorem two_thirds_le_arch_height (b : ℝ) : 2 / 3 ≤ arch b 2 := by
  rw [arch_apply_two]
  calc (2 / 3 : ℝ) = rise (1 / 2) := by
        rw [rise_of_mem ⟨by norm_num, by norm_num⟩]; norm_num
    _ ≤ _ := strictMono_rise.monotone (by nlinarith [sq_nonneg b])

/-- The legs are vertical. -/
theorem arch_eq_leg {b σ : ℝ} (hσ : |σ| = 1) (hb : 0 ≤ σ * b) (h₀ : 2 / 5 ≤ b ^ 2)
    (h₁ : b ^ 2 ≤ 21 / 25) : arch b = !₂[0, σ, rise ((1 + b ^ 2) / 2)] := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hsq : σ * √(2 * ((1 + b ^ 2) / 2) - 1) = b := by
    rw [show 2 * ((1 + b ^ 2) / 2) - 1 = (σ * b) ^ 2 by
      rw [mul_pow, sq σ, hσ2]; ring, Real.sqrt_sq hb, ← mul_assoc, hσ2, one_mul]
  have ha : roundArch b = !₂[0, σ * √(2 * ((1 + b ^ 2) / 2) - 1), (1 + b ^ 2) / 2] := by
    rw [hsq]
    ext i; fin_cases i <;> simp [roundArch, Canon.Arch.height]; ring
  ext i
  fin_cases i <;>
    simp [arch, shape, ha, straighten_branch (t := (1 + b ^ 2) / 2)
      ⟨by linarith, by linarith⟩ hσ]

/-- The legs cover the heights from `1` to `5`. -/
theorem exists_arch_height_eq {σ : ℝ} (hσ : |σ| = 1) {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 5) :
    ∃ b, 0 < σ * b ∧ 1 / 2 ≤ b ^ 2 ∧ b ^ 2 ≤ 19 / 25 ∧ arch b = !₂[0, σ, u] := by
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc (3 / 4 : ℝ) (22 / 25), rise t = u :=
    intermediate_value_Icc (by norm_num) rise.continuous.continuousOn
      ⟨rise_three_quarters.trans_le hu.1, hu.2.trans (five_le_rise le_rfl)⟩
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hb2 : (σ * √(2 * t - 1)) ^ 2 = 2 * t - 1 := by
    rw [mul_pow, sq σ, hσ2, one_mul, Real.sq_sqrt (by linarith [ht.1])]
  have hpos : 0 < σ * (σ * √(2 * t - 1)) := by
    rw [← mul_assoc, hσ2, one_mul]
    exact Real.sqrt_pos.2 (by linarith [ht.1])
  refine ⟨_, hpos, by linarith [ht.1], by linarith [ht.2], ?_⟩
  rw [arch_eq_leg hσ hpos.le (by linarith [ht.1]) (by linarith [ht.2]), hb2,
    show (1 + (2 * t - 1)) / 2 = t by ring, e]

end DGGPR.Finger

end

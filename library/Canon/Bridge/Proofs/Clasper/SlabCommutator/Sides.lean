import Canon.Bridge.Proofs.Clasper.SlabCommutator.Stack
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Side

/-!
# The halves of the slab as sides

Stacking on a fixed tangle, from below or from above, is a gluing into a side of the slab in the
sense of `Canon.SlabSide.IsGlue`: the lower or the upper half.

## Main results

* `Canon.SlabTangle.exists_isGlue_stackOn_left`, `Canon.SlabTangle.exists_isGlue_stackOn_right`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ}

/-- The slab pressed towards the band of heights from `c` to `c + r`, at the time `u`. -/
private def press (c r u : ℝ) (p : V) : V :=
  !₂[p 0, p 1, (1 - Real.smoothTransition u * (1 - r)) * p 2 + Real.smoothTransition u * c]

private theorem exists_side {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hcr : c + r ≤ 1) :
    ∃ s : SlabSide n h, s.lo = c ∧ s.hi = c + r ∧
      (∀ f : ℝ → V, ∀ t, s.toFun 1 (f (s.time t)) = squeezeArc c r f t) ∧
      ∀ y ∈ s.region, y 2 ∈ Ioo c (c + r) := by
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hfac : ∀ u, 0 < 1 - Real.smoothTransition u * (1 - r) := fun u => by
    nlinarith [(hσ u).1, (hσ u).2]
  let s : SlabSide n h :=
    { toFun := press c r
      lo := c
      hi := c + r
      zero_le_lo := hc
      lo_lt_hi := by linarith
      hi_le_one := hcr
      smooth := by
        refine (contDiff_euclidean.2 fun k => ?_).contDiffOn
        have hp : ∀ l : Fin 3, ContDiff ℝ ∞ fun q : ℝ × V => q.2 l := fun l =>
          (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp contDiff_snd
        have hu : ContDiff ℝ ∞ fun q : ℝ × V => Real.smoothTransition q.1 :=
          Real.smoothTransition.contDiff.comp contDiff_fst
        fin_cases k <;> simp [press]
        exacts [hp 0, hp 1,
          ((contDiff_const.sub (hu.mul contDiff_const)).mul (hp 2)).add (hu.mul contDiff_const)]
      mapsTo := fun u p hp => by
        refine ⟨?_, fun hf => hp.2 ?_⟩
        · have h2 : p 2 ∈ Ioo (0 : ℝ) 1 := hp.1
          simp [press]
          constructor <;>
            nlinarith [mul_pos (hfac u) h2.1, mul_nonneg (hσ u).1 hc,
              mul_pos (hfac u) (sub_pos.2 h2.2), mul_nonneg (hσ u).1 (sub_nonneg.2 hcr)]
        · simpa [press, fixedLines] using hf
      injOn := fun u => Function.Injective.injOn fun p q e => by
        have h0 := congrArg (fun x : V => x 0) e
        have h1 := congrArg (fun x : V => x 1) e
        have h2 := congrArg (fun x : V => x 2) e
        simp [press, (hfac u).ne'] at h0 h1 h2
        refine PiLp.ext fun k => ?_
        fin_cases k <;> assumption
      differential := fun u p _ => by
        have hne := (hfac u).ne'
        rw [show press c r u = ⇑(heightMap (1 - Real.smoothTransition u * (1 - r))
          (Real.smoothTransition u * c) hne) from funext fun x => (heightMap_apply hne x).symm,
          ← mfderiv_eq_fderiv]
        exact ((heightMap _ _ hne).mfderivToContinuousLinearEquiv (by simp) p).injective
      zero := fun p _ => by
        ext k
        fin_cases k <;> simp [press] }
  refine ⟨s, rfl, rfl, fun f t => ?_, ?_⟩
  · show press c r 1 (f ((t - c) / (c + r - c))) = _
    simp [press, squeezeArc]
  · rintro _ ⟨p, hp, rfl⟩
    have h2 : p 2 ∈ Ioo (0 : ℝ) 1 := hp.1
    show press c r 1 p 2 ∈ _
    simp [press]
    constructor <;> nlinarith [h2.1, h2.2]

/-- Stacking below a fixed tangle is a gluing into the lower half. -/
theorem exists_isGlue_stackOn_left (n h : ℕ) :
    ∃ s : SlabSide n h, ∀ γ : SlabTangle n h, s.IsGlue fun δ => γ.stackOn δ := by
  obtain ⟨s, hlo, hhi, hap, hreg⟩ :=
    exists_side (n := n) (h := h) (c := 0) (r := 1 / 2) le_rfl one_half_pos (by norm_num)
  refine ⟨s, fun γ => ⟨fun δ i t ht => ?_, fun δ δ' i t ht hm => ?_⟩⟩
  · rw [hlo, hhi] at ht
    show (γ.stackOn δ).toFun i t = _
    rw [stackOn, stackAt_toFun, stackAtArc, if_pos (by linarith [ht.2]), hap]
  · rw [hlo, hhi] at hm
    have hval : ∀ ε : SlabTangle n h, (γ.stackOn ε).toFun i t =
        squeezeArc (1 / 2) (1 - 1 / 2) (γ.toFun i) t := fun ε => by
      rw [stackOn, stackAt_toFun, stackAtArc]
      split_ifs with hlt
      · rw [squeezeArc_of_notMem ε one_half_pos i hm, squeezeArc_of_notMem γ (by norm_num) i
          fun h' => absurd h'.1 (not_lt.2 hlt.le)]
      · rfl
    refine ⟨(hval δ).trans (hval δ').symm, fun hy => ?_⟩
    have h2 := hreg _ hy
    rw [show (fun δ => γ.stackOn δ) δ = γ.stackOn δ from rfl, hval δ] at h2
    by_cases hb : t ∈ Ioo (1 / 2 : ℝ) (1 / 2 + (1 - 1 / 2))
    · have h3 := γ.mem_slab i ((t - 1 / 2) / (1 - 1 / 2))
        ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
      have h4 := h2.2
      simp [squeezeArc] at h3 h4
      nlinarith [h3.1]
    · rw [squeezeArc_of_notMem γ (by norm_num) i hb] at h2
      exact hm (by simpa using h2)

/-- Stacking above a fixed tangle is a gluing into the upper half. -/
theorem exists_isGlue_stackOn_right (n h : ℕ) :
    ∃ s : SlabSide n h, ∀ γ : SlabTangle n h, s.IsGlue fun δ => δ.stackOn γ := by
  obtain ⟨s, hlo, hhi, hap, hreg⟩ := exists_side (n := n) (h := h) (c := 1 / 2) (r := 1 - 1 / 2)
    one_half_pos.le (by norm_num) (by norm_num)
  refine ⟨s, fun γ => ⟨fun δ i t ht => ?_, fun δ δ' i t ht hm => ?_⟩⟩
  · rw [hlo, hhi] at ht
    show (δ.stackOn γ).toFun i t = _
    rw [stackOn, stackAt_toFun, stackAtArc, if_neg (by linarith [ht.1]), hap]
  · rw [hlo, hhi] at hm
    have hval : ∀ ε : SlabTangle n h, (ε.stackOn γ).toFun i t =
        squeezeArc 0 (1 / 2) (γ.toFun i) t := fun ε => by
      rw [stackOn, stackAt_toFun, stackAtArc]
      split_ifs with hlt
      · rfl
      · rw [squeezeArc_of_notMem ε (by norm_num) i hm, squeezeArc_of_notMem γ one_half_pos i
          fun h' => hlt (by simpa using h'.2)]
    refine ⟨(hval δ).trans (hval δ').symm, fun hy => ?_⟩
    have h2 := hreg _ hy
    rw [show (fun δ => δ.stackOn γ) δ = δ.stackOn γ from rfl, hval δ] at h2
    by_cases hb : t ∈ Ioo (0 : ℝ) (0 + 1 / 2)
    · have h3 := γ.mem_slab i ((t - 0) / (1 / 2))
        ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
      have h4 := h2.1
      simp [squeezeArc] at h3 h4
      nlinarith [h3.2]
    · rw [squeezeArc_of_notMem γ one_half_pos i hb] at h2
      exact hm (by simpa using h2)

end Canon.SlabTangle

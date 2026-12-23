/-
A frame of a smooth family of projections over the strip, constant near the two ends.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Frames of families of projections

Projections that are close have isomorphic ranges, so over a convex set a smooth family of
projections is trivialised by multiplying it along the segments from a base point, cut into short
pieces.  Over the strip, for a family that is constant near the two ends, the segments are drawn
to a point that does not move near the ends, so that the frame is constant there.

## Main result

* `ProjectionTransport.exists_frame`.
-/

open Set Filter Module
open scoped ContDiff

noncomputable section

namespace ProjectionTransport

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A projection does not kill a vector fixed by a near one. -/
theorem eq_zero_of_norm_sub_lt {A B : V →L[𝕜] V} {u : V} (hA : A u = u) (hB : B u = 0)
    (h : ‖B - A‖ < 1) : u = 0 := by
  by_contra hu
  have h1 : ‖(B - A) u‖ = ‖u‖ := by simp [hA, hB]
  have h2 : ‖(B - A) u‖ < ‖u‖ := ((B - A).le_opNorm u).trans_lt
    (by simpa using mul_lt_mul_of_pos_right h (norm_pos_iff.2 hu))
  exact h2.ne h1

variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [FiniteDimensional 𝕜 V] {g : ℕ}

/-- **Frames of families of projections over the strip.** -/
theorem exists_frame {P : ℝ × ℝ → V →L[𝕜] V} {R : ℝ} {Pp Pm : V →L[𝕜] V}
    (hP : ContDiffOn ℝ ∞ P (Icc (0 : ℝ) 1 ×ˢ univ))
    (hidem : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), P x * P x = P x)
    (hrank : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), finrank 𝕜 (P x).range = g)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ x.2 → P x = Pp)
    (hm : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), x.2 ≤ -R → P x = Pm) :
    ∃ (F : ℝ × ℝ → (Fin g → 𝕜) →L[𝕜] V) (T : ℝ) (Fp Fm : (Fin g → 𝕜) →L[𝕜] V),
      ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (P x).comp (F x) = F x ∧
        Function.Injective (F x)) ∧
      (∀ x, T ≤ x.2 → F x = Fp) ∧ ∀ x, x.2 ≤ -T → F x = Fm := by
  set S := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  -- the retraction
  set r : ℝ := max R 1
  have hr : 1 ≤ r := le_max_right _ _
  have hRr : R ≤ r := le_max_left _ _
  let cut : ℝ → ℝ := fun t =>
    Real.smoothTransition (r + 1 - t) * Real.smoothTransition (r + 1 + t)
  let side : ℝ → ℝ := fun t => (r + 1) * (2 * Real.smoothTransition ((t + r) / (2 * r)) - 1)
  let rho : ℝ × ℝ → ℝ × ℝ := fun x =>
    (cut x.2 * (x.1 - 1 / 2) + 1 / 2, x.2 * cut x.2 + side x.2 * (1 - cut x.2))
  have hcut : ∀ t, cut t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hcut1 : ∀ t, -r ≤ t → t ≤ r → cut t = 1 := fun t h1 h2 => by
    simp only [cut]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hside : ∀ t, (r ≤ t → side t = r + 1) ∧ (t ≤ -r → side t = -(r + 1)) := fun t => by
    constructor <;> intro ht <;> simp only [side]
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
      ring
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      ring
  have htop : ∀ x : ℝ × ℝ, r + 1 ≤ x.2 → rho x = (1 / 2, r + 1) := fun x hx => by
    have h0 : cut x.2 = 0 := by
      simp [cut, Real.smoothTransition.zero_of_nonpos (show r + 1 - x.2 ≤ 0 by linarith)]
    simp [rho, h0, (hside x.2).1 (by linarith)]
  have hbot : ∀ x : ℝ × ℝ, x.2 ≤ -(r + 1) → rho x = (1 / 2, -(r + 1)) := fun x hx => by
    have h0 : cut x.2 = 0 := by
      simp [cut, Real.smoothTransition.zero_of_nonpos (show r + 1 + x.2 ≤ 0 by linarith)]
    simp [rho, h0, (hside x.2).2 (by linarith)]
  set K := Icc (0 : ℝ) 1 ×ˢ Icc (-(r + 1)) (r + 1)
  have hKS : K ⊆ S := prod_mono subset_rfl (subset_univ _)
  have hsame : ∀ x ∈ S, rho x ∈ K ∧ P (rho x) = P x := fun x hx => by
    obtain ⟨h0, h1⟩ := hcut x.2
    have hx0 := hx.1.1
    have hx1 := hx.1.2
    have hfst : cut x.2 * (x.1 - 1 / 2) + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith
    rcases lt_or_ge x.2 (-r) with hl | hl
    · have hs := (hside x.2).2 hl.le
      have hsnd : rho x ∈ K ∧ (rho x).2 ≤ -r := by
        rcases le_or_gt x.2 (-(r + 1)) with h | h
        · rw [hbot x h]
          refine ⟨⟨by constructor <;> norm_num, ?_⟩, ?_⟩
          · constructor <;> linarith
          · show -(r + 1) ≤ -r
            linarith
        · refine ⟨⟨hfst, ?_⟩, ?_⟩ <;> simp only [rho, hs]
          · constructor <;> nlinarith
          · nlinarith
      exact ⟨hsnd.1, (hm _ (hKS hsnd.1) (by linarith [hsnd.2])).trans
        (hm x hx (by linarith)).symm⟩
    rcases le_or_gt x.2 r with hu | hu
    · have he : rho x = x := by simp [rho, hcut1 x.2 hl hu]
      rw [he]
      exact ⟨⟨hx.1, by constructor <;> linarith⟩, rfl⟩
    · have hs := (hside x.2).1 hu.le
      have hsnd : rho x ∈ K ∧ r ≤ (rho x).2 := by
        rcases le_or_gt (r + 1) x.2 with h | h
        · rw [htop x h]
          refine ⟨⟨by constructor <;> norm_num, ?_⟩, ?_⟩
          · constructor <;> linarith
          · show r ≤ r + 1
            linarith
        · refine ⟨⟨hfst, ?_⟩, ?_⟩ <;> simp only [rho, hs]
          · constructor <;> nlinarith
          · nlinarith
      exact ⟨hsnd.1, (hp _ (hKS hsnd.1) (by linarith [hsnd.2])).trans
        (hp x hx (by linarith)).symm⟩
  have hrho : ContDiff ℝ ∞ rho := by
    have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => cut x.2 :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_snd))
    have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => side x.2 :=
      contDiff_const.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_snd.add contDiff_const).div_const _))).sub contDiff_const)
    exact ((hc.mul (contDiff_fst.sub contDiff_const)).add contDiff_const).prodMk
      ((contDiff_snd.mul hc).add (hs.mul (contDiff_const.sub hc)))
  -- short steps
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous (hP.continuousOn.mono hKS)) 1 one_pos
  obtain ⟨D, hD⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * D / δ)
  let c : ℝ × ℝ := (1 / 2, 0)
  let w : ℕ → ℝ × ℝ → ℝ × ℝ := fun i x => c + ((i : ℝ) / (n + 1)) • (rho x - c)
  have hw : ∀ i ≤ n + 1, ∀ x ∈ S, w i x ∈ K := fun i hi x hx =>
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-(r + 1)) (r + 1))).add_smul_sub_mem
      (show ((1 / 2 : ℝ), (0 : ℝ)) ∈ K from
        ⟨by constructor <;> norm_num, by constructor <;> linarith⟩) (hsame x hx).1
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hi)⟩
  have hw' : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    contDiff_const.add ((hrho.sub contDiff_const).const_smul _)
  have hstep : ∀ i ≤ n, ∀ x ∈ S, ‖P (w (i + 1) x) - P (w i x)‖ < 1 := fun i hi x hx => by
    have h1 := hw i (by omega) x hx
    have h2 := hw (i + 1) (by omega) x hx
    rw [← dist_eq_norm]
    refine hδP _ h2 _ h1 ?_
    have hdiff : w (i + 1) x - w i x = ((n : ℝ) + 1)⁻¹ • (rho x - c) := by
      simp only [w, add_sub_add_left_eq_sub, ← sub_smul]
      push_cast
      ring_nf
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hb : ‖rho x - c‖ ≤ 2 * D := (norm_sub_le _ _).trans (by
      have := hD _ (hsame x hx).1
      have := hD c ⟨by constructor <;> norm_num, by constructor <;> linarith⟩
      linarith)
    rw [div_lt_iff₀ hδ] at hn
    rw [inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  -- the frame
  have hc0 : c ∈ S := ⟨by constructor <;> norm_num, trivial⟩
  have hi0 : finrank 𝕜 (Fin g → 𝕜) = finrank 𝕜 (P c).range := by
    rw [hrank c hc0, Module.finrank_fin_fun]
  let e : (Fin g → 𝕜) ≃L[𝕜] (P c).range :=
    (LinearEquiv.ofFinrankEq _ _ hi0).toContinuousLinearEquiv
  let Q : ℕ → ℝ × ℝ → (Fin g → 𝕜) →L[𝕜] V := fun i x => Nat.rec
    ((P c).range.subtypeL.comp (e : (Fin g → 𝕜) →L[𝕜] (P c).range))
    (fun k q => (P (w (k + 1) x)).comp q) i
  have hw0 : ∀ x, w 0 x = c := fun x => by simp [w]
  have hQ0 : ∀ x, Q 0 x = (P c).range.subtypeL.comp
      (e : (Fin g → 𝕜) →L[𝕜] (P c).range) := fun _ => rfl
  have hQs : ∀ k x, Q (k + 1) x = (P (w (k + 1) x)).comp (Q k x) := fun _ _ => rfl
  have hfix : ∀ (y : ℝ × ℝ), y ∈ S → ∀ u ∈ (P y).range, P y u = u := fun y hy u ⟨z, hz⟩ => by
    rw [← hz]
    exact congrArg (fun A : V →L[𝕜] V => A z) (hidem y hy)
  have hQ : ∀ i ≤ n + 1, ∀ x ∈ S,
      (P (w i x)).comp (Q i x) = Q i x ∧ Function.Injective (Q i x) := fun i => by
    induction i with
    | zero =>
      intro _ x _
      rw [hw0, hQ0]
      exact ⟨ContinuousLinearMap.ext fun u => hfix c hc0 _ (e u).2,
        Subtype.val_injective.comp e.injective⟩
    | succ k ih =>
      intro hk x hx
      obtain ⟨h1, h2⟩ := ih (by omega) x hx
      rw [hQs]
      refine ⟨ContinuousLinearMap.ext fun u =>
        hfix _ (hKS (hw _ hk x hx)) _ ⟨_, rfl⟩, (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
      refine (injective_iff_map_eq_zero _).1 h2 u (eq_zero_of_norm_sub_lt
        (A := P (w k x)) (congrArg (fun A : (Fin g → 𝕜) →L[𝕜] V => A u) h1) hu
        (hstep k (by omega) x hx))
  have hQc : ∀ i ≤ n + 1, ContDiffOn ℝ ∞ (Q i) S := fun i => by
    induction i with
    | zero => exact fun _ => contDiffOn_const
    | succ k ih =>
      intro hk
      exact ((ContinuousLinearMap.compL 𝕜 (Fin g → 𝕜) V V).bilinearRestrictScalars
          ℝ).isBoundedBilinearMap.contDiff.comp_contDiffOn
        ((hP.comp (hw' (k + 1)).contDiffOn fun x hx => hKS (hw _ hk x hx)).prodMk (ih (by omega)))
  have hend : ∀ x ∈ S, w (n + 1) x = rho x := fun x _ => by
    simp only [w]
    rw [show ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1 by push_cast; field_simp, one_smul]
    abel
  have hconst : ∀ x y : ℝ × ℝ, rho x = rho y → Q (n + 1) x = Q (n + 1) y := fun x y h => by
    have hwxy : ∀ i, w i x = w i y := fun i => by simp [w, h]
    have hall : ∀ i, Q i x = Q i y := fun i => by
      induction i with
      | zero => rfl
      | succ k ih => rw [hQs, hQs, ih, hwxy]
    exact hall (n + 1)
  refine ⟨Q (n + 1), r + 1, Q (n + 1) (1 / 2, r + 1), Q (n + 1) (1 / 2, -(r + 1)),
    hQc _ le_rfl, fun x hx => ?_, fun x hx => hconst _ _ ?_, fun x hx => hconst _ _ ?_⟩
  · have h := hQ _ le_rfl x hx
    rw [hend x hx, (hsame x hx).2] at h
    exact h
  · rw [htop x hx, htop (1 / 2, r + 1) le_rfl]
  · rw [hbot x hx, hbot (1 / 2, -(r + 1)) le_rfl]

end ProjectionTransport

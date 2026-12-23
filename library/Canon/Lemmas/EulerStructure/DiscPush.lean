/-
Maps of a solid torus which are homotopic on a meridian disc are homotopic off a point.
-/
import Canon.Lemmas.EulerStructure.Locus.CylinderPush
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Mathlib.Topology.CompactOpen

/-!
# From a meridian disc to the solid torus

Two maps to `ℝ × ℂ` without zeros which agree outside an open solid torus and whose restrictions
to a meridian disc are homotopic relative to the circle through maps without zeros are homotopic,
off one point of the solid torus, relative to the outside.

## Main results

* `Knot.Tube.exists_homotopy_off_point_of_disc`: the homotopy.
-/

open scoped Manifold ContDiff Topology unitInterval Real
open Set Metric Filter

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {l : Link (𝓡 3) M 1}

/-- A bump along the tube at the meridian disc `t = 0` on whose support a periodic map stays
near its values on the disc. -/
private theorem exists_bump {F : ℝ × ℂ → ℝ × ℂ}
    (hF : ContinuousOn F (univ ×ˢ closedBall 0 1))
    (hper : ∀ t w, F (t + 2 * π, w) = F (t, w)) {m : ℝ} (hm : 0 < m) :
    ∃ β : ℝ → ℝ, Continuous β ∧ (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧ β 0 = 1 ∧
      (∀ t, β (t + 2 * π) = β t) ∧
      ∀ t, ∀ w ∈ closedBall (0 : ℂ) 1, β t ≠ 0 → ‖F (t, w) - F (0, w)‖ < m := by
  have hpi : 0 < 2 * π := by positivity
  set g : ℝ × ℂ → ℝ := fun p => ‖F p - F (0, p.2)‖
  set D := Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) 1
  have h0c : Continuous fun p : ℝ × ℂ => ((0 : ℝ), p.2) := continuous_const.prodMk continuous_snd
  have hsub : D ⊆ univ ×ˢ closedBall (0 : ℂ) 1 := fun p hp => ⟨mem_univ _, hp.2⟩
  have h1 : ContinuousOn (fun p : ℝ × ℂ => F (0, p.2)) D :=
    hF.comp (f := fun p : ℝ × ℂ => ((0 : ℝ), p.2)) h0c.continuousOn
      fun p hp => ⟨mem_univ _, hp.2⟩
  have hg : ContinuousOn g D := ((hF.mono hsub).sub h1).norm
  set B := D ∩ g ⁻¹' Ici m
  have hB : IsCompact B := (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed ((isClosed_Icc).prod isClosed_closedBall) isClosed_Ici)
    inter_subset_left
  have hsin : Continuous fun p : ℝ × ℂ => |Real.sin (p.1 / 2)| :=
    (Real.continuous_sin.comp (continuous_fst.div_const 2)).abs
  have hsin0 : ∀ p ∈ B, (0 : ℝ) < |Real.sin (p.1 / 2)| := fun p hp => abs_pos.2 fun h => by
    obtain ⟨⟨⟨h1, h2⟩, -⟩, hp'⟩ := hp
    have hmem : p.1 / 2 ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
    have : p.1 = 0 ∨ p.1 = 2 * π := by
      by_contra hne
      push Not at hne
      have h4 : p.1 / 2 ∈ Ioo (0 : ℝ) π := by
        refine ⟨lt_of_le_of_ne hmem.1 fun e => hne.1 (by linarith), ?_⟩
        exact lt_of_le_of_ne hmem.2 fun e => hne.2 (by linarith)
      exact (Real.sin_pos_of_mem_Ioo h4).ne' h
    rcases this with e | e
    · have e' : F p = F (0, p.2) := by rw [← e]
      simp only [g, mem_preimage, mem_Ici, e', sub_self, norm_zero] at hp'
      linarith
    · have e' : F p = F (0, p.2) := by
        rw [← hper 0, zero_add, ← e]
      simp only [g, mem_preimage, mem_Ici, e', sub_self, norm_zero] at hp'
      linarith
  obtain ⟨δ, hδ, hδB⟩ := hB.exists_forall_le' hsin.continuousOn hsin0
  refine ⟨fun t => max 0 (1 - |Real.sin (t / 2)| / δ), by fun_prop, fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩, by simp,
    fun t => ?_, fun t w hw ht => ?_⟩
  · dsimp only
    rw [show (t + 2 * π) / 2 = t / 2 + π by ring, Real.sin_add_pi, abs_neg]
  · set s := toIcoMod hpi 0 t
    have hs : s ∈ Ico (0 : ℝ) (2 * π) := by simpa [s] using toIcoMod_mem_Ico' hpi t
    have hst : t = s + toIcoDiv hpi 0 t * (2 * π) := by
      rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul hpi 0 t).symm
    have hFs : F (t, w) = F (s, w) := by
      conv_lhs => rw [hst]
      exact Function.Periodic.int_mul (f := fun r => F (r, w)) (fun r => hper r w) _ s
    by_contra hle
    rw [not_lt, hFs] at hle
    have hδs : δ ≤ |Real.sin (s / 2)| := hδB (s, w) ⟨⟨⟨hs.1, hs.2.le⟩, hw⟩, hle⟩
    refine ht (max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 ?_)))
    rw [hst, add_div, mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    exact hδs

/-- **Homotopic on a disc, homotopic off a point.**  Two maps without zeros which agree outside
the open solid torus and are homotopic relative to the circle on the meridian disc `t = 0` are
homotopic through maps without zeros off the point `(π, 0)`, relative to the outside. -/
theorem exists_homotopy_off_point_of_disc [T2Space M] (V : Tube l) {A : Set M}
    (hV : V.closedTube ⊆ A) {f f' : M → ℝ × ℂ} (hf : ContinuousOn f A) (hf' : ContinuousOn f' A)
    (hf0 : ∀ x ∈ A, f x ≠ 0) (hf0' : ∀ x ∈ A, f' x ≠ 0)
    (hout : ∀ x ∈ A, x ∉ V.openTube → f' x = f x) {K : ℝ × ℂ → ℝ × ℂ}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ closedBall 0 1))
    (hK0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, K q ≠ 0)
    (hKends : ∀ z ∈ closedBall (0 : ℂ) 1, K (0, z) = f (V 0 (0, z)) ∧ K (1, z) = f' (V 0 (0, z)))
    (hKrim : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → K (s, z) = f (V 0 (0, z))) :
    ∃ H : ℝ × M → ℝ × ℂ, ContinuousOn H (Icc 0 1 ×ˢ (A \ {V 0 (π, 0)})) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (A \ {V 0 (π, 0)}), H q ≠ 0) ∧
      (∀ x ∈ A \ {V 0 (π, 0)}, H (0, x) = f x ∧ H (1, x) = f' x) ∧
      ∀ s, ∀ x ∈ A, x ∉ V.openTube → H (s, x) = f x := by
  classical
  have hmem : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → V 0 p ∈ A := fun p hp =>
    hV (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩)
  set F : ℝ × ℂ → ℝ × ℂ := fun p => f (V 0 p)
  have hF : ContinuousOn F (univ ×ˢ closedBall 0 1) := hf.comp (V.continuous 0).continuousOn
    fun p hp => hmem p (mem_closedBall_zero_iff.1 hp.2)
  -- the positive minimum of the disc homotopy
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, m ≤ ‖K q‖ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_forall_le' hK.norm
      fun q hq => norm_pos_iff.2 (hK0 q hq)
  obtain ⟨β, hβc, hβI, hβ0, hβper, hβsmall⟩ :=
    exists_bump hF (fun t w => congrArg f (V.periodic 0 t w)) hm
  let cl : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hclc : Continuous cl :=
    ((continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne').smul continuous_id
  have hcl : ∀ z, cl z ∈ closedBall (0 : ℂ) 1 := fun z => by
    have h : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      ← div_eq_inv_mul, div_le_one h]
    exact le_max_right _ _
  have hclid : ∀ {z : ℂ}, ‖z‖ ≤ 1 → cl z = z := fun {z} hz => by simp [cl, max_eq_left hz]
  let Φ : I × (ℝ × ℂ) → ℝ × ℂ := fun q =>
    F (q.2.1, cl q.2.2) - F (0, cl q.2.2) + K ((q.1 : ℝ) * β q.2.1, cl q.2.2)
  have hsb : ∀ q : I × (ℝ × ℂ), ((q.1 : ℝ) * β q.2.1, cl q.2.2) ∈
      Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun q =>
    ⟨⟨mul_nonneg q.1.2.1 (hβI _).1, mul_le_one₀ q.1.2.2 (hβI _).1 (hβI _).2⟩, hcl _⟩
  have hΦc : Continuous Φ := ((hF.comp_continuous (by fun_prop) fun q => ⟨mem_univ _, hcl _⟩).sub
    (hF.comp_continuous (by fun_prop) fun q => ⟨mem_univ _, hcl _⟩)).add
      (hK.comp_continuous (by fun_prop) hsb)
  have hΦ0 : ∀ q, Φ q ≠ 0 := by
    intro q h
    by_cases hb : β q.2.1 = 0
    · simp only [Φ, hb, mul_zero, (hKends _ (hcl _)).1] at h
      exact hf0 _ (hmem (q.2.1, cl q.2.2) (mem_closedBall_zero_iff.1 (hcl _))) (by simpa [F] using h)
    · have h1 := hβsmall q.2.1 _ (hcl q.2.2) hb
      have h2 := hmK _ (hsb q)
      have h3 : F (q.2.1, cl q.2.2) - F (0, cl q.2.2) = -K ((q.1 : ℝ) * β q.2.1, cl q.2.2) :=
        eq_neg_of_add_eq_zero_left h
      rw [h3, norm_neg] at h1
      linarith
  let g : ℝ × ℂ → C(I, ℝ × ℂ) := fun p => ⟨fun s => Φ (s, p), by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    show Continuous fun q : (ℝ × ℂ) × I => Φ (q.2, q.1)
    fun_prop)
  obtain ⟨G, hGc, hGin, hGout⟩ := V.exists_replace 1 (f := fun x => ContinuousMap.const I (f x))
    (A := A) (ContinuousMap.continuous_const'.comp_continuousOn hf) (fun _ => g)
    (fun _ => hg.continuousOn)
    (fun _ t z => ContinuousMap.ext fun s => by simp [g, Φ, F, hβper, V.periodic])
    (fun i p hp _ => ContinuousMap.ext fun s => by
      obtain rfl := Fin.fin_one_eq_zero i
      have h1 := hKrim ((s : ℝ) * β p.1) (hsb (s, p)).1 (cl p.2) (by rw [hclid hp.le, hp])
      simp only [g, Φ, ContinuousMap.coe_mk, h1, ContinuousMap.const_apply, F, sub_add_cancel]
      rw [hclid hp.le])
  have hGval : ∀ s x, x ∈ A → G x s ≠ 0 ∧ (x ∉ V.openTube → G x s = f x) ∧ G x 0 = f x := by
    intro s x hx
    by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V 0 p = x
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hGin 0 p hp]
      refine ⟨hΦ0 (s, p), fun hn => ?_, ?_⟩
      · have hp1 : ‖p.2‖ = 1 := le_antisymm hp (not_lt.1 fun hlt =>
          hn (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩))
        have h1 := hKrim ((s : ℝ) * β p.1) (hsb (s, p)).1 (cl p.2) (by rw [hclid hp, hp1])
        simp only [g, Φ, ContinuousMap.coe_mk, h1, F, sub_add_cancel]
        rw [hclid hp]
      · show Φ (0, p) = f (V 0 p)
        simp only [Φ, Set.Icc.coe_zero, zero_mul, (hKends _ (hcl p.2)).1, F, sub_add_cancel]
        rw [hclid hp]
    · simp only [not_exists, not_and] at h
      rw [hGout x fun i p hp => by rw [Fin.fin_one_eq_zero i]; exact h p hp]
      exact ⟨hf0 x hx, fun _ => rfl, rfl⟩
  -- the first stage ends equal to `f'` on the disc
  set f₁ : M → ℝ × ℂ := fun x => G x 1
  have hf₁ : ContinuousOn f₁ A := (continuous_eval_const (F := C(I, ℝ × ℂ)) 1).comp_continuousOn hGc
  obtain ⟨H₂, hH₂, hH₂ends, hH₂val, hH₂out⟩ := V.exists_homotopy_off_point hV hf₁ hf'
    (fun x hx hn => by rw [hout x hx hn]; exact (((hGval 1 x hx).2.1) hn).symm)
    fun z hz => by
      show f' (V 0 (0, z)) = G (V 0 (0, z)) 1
      rw [hGin 0 (0, z) hz]
      simp [g, Φ, hβ0, hclid hz, (hKends z (mem_closedBall_zero_iff.2 hz)).2]
  let H : ℝ × M → ℝ × ℂ := fun q =>
    if q.1 ≤ 1 / 2 then G q.2 (projIcc 0 1 zero_le_one (2 * q.1))
    else H₂ q.2 (projIcc 0 1 zero_le_one (2 * q.1 - 1))
  refine ⟨H, ?_, fun q hq => ?_, fun x hx => ⟨?_, ?_⟩, fun s x hx hn => ?_⟩
  · refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have e : q.1 = 1 / 2 := frontier_le_subset_eq (f := fun q : ℝ × M => q.1)
        (g := fun _ => (1 / 2 : ℝ)) continuous_fst continuous_const hq.2
      rw [e, projIcc_of_right_le _ (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2)),
        projIcc_of_le_left _ (by norm_num : (2 : ℝ) * (1 / 2) - 1 ≤ 0)]
      exact ((hH₂ends _ hq.1.2).1).symm
    · refine (continuous_eval (F := C(I, ℝ × ℂ))).comp_continuousOn
        ((hGc.comp continuousOn_snd fun q hq => hq.1.2.1).prodMk
          ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)).continuousOn)
    · refine (continuous_eval (F := C(I, ℝ × ℂ))).comp_continuousOn
        ((hH₂.comp continuousOn_snd fun q hq => hq.1.2).prodMk
          ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)).continuousOn)
  · simp only [H]
    split_ifs
    · exact (hGval _ _ hq.2.1).1
    · obtain ⟨y, hy, h | h⟩ := hH₂val _ hq.2 (projIcc 0 1 zero_le_one (2 * q.1 - 1)) <;> rw [h]
      exacts [(hGval 1 y hy).1, hf0' y hy]
  · simp only [H, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, projIcc_left]
    exact (hGval 0 x hx.1).2.2
  · simp only [H, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
    rw [projIcc_of_right_le _ (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1)]
    exact (hH₂ends x hx).2
  · simp only [H]
    split_ifs
    · exact (hGval _ x hx).2.1 hn
    · exact (hH₂out x hx hn _).trans ((hGval 1 x hx).2.1 hn)

end Knot.Tube

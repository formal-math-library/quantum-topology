/-
The profile along horizontal rays, and the collar over the plane of the first axis.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.HandlebodyDomain
import Canon.Bridge.Proofs.Skein.GenusTwo.AxisGradient
import Canon.Bridge.Proofs.WRT.SO3Form.AxisGradient
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The profile along rays and the collar over the first axis

Along a curve on which every factor smaller than one half falls, the profile falls, strictly
where it is not the edge.  The collar of the handlebody keeps the plane of the first axis and,
in it, does not pass a hole.

## Main results

* `DefectTQFT.HandlebodyModel.hasDerivAt_profile_comp`, `profile_rate_nonpos`,
  `profile_rate_neg`: the rate of the profile.
* `DefectTQFT.HandlebodyModel.spaceCollar_axis_iff`, `lt_hole_iff_of_axis`: the axis.
-/

open scoped ContDiff Topology
open Set Filter
open Canon.HandlebodyProfile (factor bump profile edge rounded)
open Canon.StandardCollar (normalMap sink band width)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {n : ℕ}

/-- The derivative of the profile along a curve. -/
theorem hasDerivAt_profile_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    {d : Option (Fin n) → ℝ} (h : ∀ k, HasDerivAt (fun x => factor n k (γ x)) (d k) s) :
    HasDerivAt (fun x => profile n (γ x))
      (∑ k, deriv bump (1 - 2 * factor n k (γ s)) * (2 * d k)) s := by
  have h1 : ∀ k, HasDerivAt (fun x => bump (1 - 2 * factor n k (γ x)))
      (deriv bump (1 - 2 * factor n k (γ s)) * -(2 * d k)) s := fun k =>
    HasDerivAt.comp (h₂ := bump) s
      ((Canon.HandlebodyProfile.contDiff_bump.differentiable (by simp)) _).hasDerivAt
      (((h k).const_mul 2).const_sub 1)
  have h2 := (HasDerivAt.sum (u := Finset.univ) fun k _ => h1 k).const_sub edge
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp [profile, Finset.sum_apply]

theorem deriv_bump_nonneg (t : ℝ) : 0 ≤ deriv bump t :=
  Canon.HandlebodyProfile.monotone_bump.deriv_nonneg

theorem deriv_bump_of_nonpos {t : ℝ} (h : t ≤ 0) : deriv bump t = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
    rw [Canon.HandlebodyProfile.bump_of_nonpos h]
    exact Canon.HandlebodyProfile.bump_nonneg x)

/-- The profile falls where the small factors fall. -/
theorem profile_rate_nonpos {q : EuclideanSpace ℝ (Fin 3)} {d : Option (Fin n) → ℝ}
    (h : ∀ k, factor n k q < 1 / 2 → d k ≤ 0) :
    ∑ k, deriv bump (1 - 2 * factor n k q) * (2 * d k) ≤ 0 := by
  refine Finset.sum_nonpos fun k _ => ?_
  rcases lt_or_ge (factor n k q) (1 / 2) with hk | hk
  · exact mul_nonpos_of_nonneg_of_nonpos (deriv_bump_nonneg _) (by linarith [h k hk])
  · simp [deriv_bump_of_nonpos (show 1 - 2 * factor n k q ≤ 0 by linarith)]

/-- It falls strictly where it is below the edge and the small factors fall strictly. -/
theorem profile_rate_neg {q : EuclideanSpace ℝ (Fin 3)} {d : Option (Fin n) → ℝ}
    (h : ∀ k, factor n k q < 1 / 2 → d k < 0) (hq : profile n q < edge) :
    ∑ k, deriv bump (1 - 2 * factor n k q) * (2 * d k) < 0 := by
  obtain ⟨k, hk⟩ : ∃ k, factor n k q < 1 / 2 := by
    by_contra hne
    push Not at hne
    exact hq.ne (Canon.HandlebodyProfile.profile_eq_edge hne)
  refine Finset.sum_neg' (fun l _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
  · rcases lt_or_ge (factor n l q) (1 / 2) with hl | hl
    · exact mul_nonpos_of_nonneg_of_nonpos (deriv_bump_nonneg _) (by linarith [h l hl])
    · simp [deriv_bump_of_nonpos (show 1 - 2 * factor n l q ≤ 0 by linarith)]
  · exact mul_neg_of_pos_of_neg (Canon.HandlebodyProfile.deriv_bump_pos (by linarith))
      (by linarith [h k hk])

/-- **The collar keeps the plane of the first axis.** -/
theorem spaceCollar_axis_iff (a : Canon.HandlebodyProfile.Surface n) :
    Canon.DoubleModel.spaceCollar n (a, 0) 1 = 0 ↔ Canon.RegularFunction.incl a 1 = 0 := by
  obtain ⟨hy, he⟩ := Canon.StandardCollar.sink_spec n
    (p := Canon.DoubleModel.levelMap n (a, 0)) (Canon.DoubleModel.collarLevel_mem n 0)
  have ha : (sink n (Canon.DoubleModel.levelMap n (a, 0))).1 = a := congrArg Prod.fst he
  set L := Canon.reverseAxis (1 : Fin 3)
  have hL : ∀ q, rounded n (L q) = rounded n q := fun q => by
    have hp : profile n (L q) = profile n q := by
      refine congrArg (edge - ·) (Finset.sum_congr rfl fun k _ => ?_)
      cases k <;> simp [factor, L, Canon.reverseAxis_apply]
    simp [rounded, hp, L, Canon.reverseAxis_apply]
  rcases hb : sink n (Canon.DoubleModel.levelMap n (a, 0)) with ⟨b, w⟩
  rw [hb] at ha hy
  obtain rfl : b = a := ha
  have hn : Canon.DoubleModel.spaceCollar n (b, 0) =
      Canon.RegularFunction.incl b +
        w • Canon.StandardCollar.gradient n (Canon.RegularFunction.incl b) := by
    show normalMap n (sink n _) = _
    rw [hb]
    rfl
  constructor
  · intro h
    let b' : Canon.HandlebodyProfile.Surface n :=
      ⟨L (Canon.RegularFunction.incl b), (hL _).trans (Canon.RegularFunction.toFun_incl b)⟩
    have e : normalMap n (b', w) = normalMap n (b, w) := by
      rw [hn] at h
      show L (Canon.RegularFunction.incl b) +
          w • Canon.StandardCollar.gradient n (L (Canon.RegularFunction.incl b)) = _
      rw [Canon.StandardCollar.gradient_reverseAxis n hL, ← map_smul, ← map_add]
      ext i
      fin_cases i <;> simp [L, Canon.reverseAxis_apply, normalMap] at h ⊢
      linarith
    have h' := congrArg (fun y : Canon.HandlebodyProfile.Surface n × ℝ =>
      Canon.RegularFunction.incl y.1 1) ((Canon.StandardCollar.width_spec n).2.1
        (show (b', w) ∈ band n from ⟨mem_univ _, hy.2⟩) hy e)
    simp [show Canon.RegularFunction.incl b' = L (Canon.RegularFunction.incl b) from rfl, L,
      Canon.reverseAxis_apply] at h'
    linarith
  · intro h
    rw [hn]
    simp [h, Canon.StandardSurface.gradient_one_of_axis h]

/-- **Over the first axis the collar does not pass a hole.** -/
theorem lt_hole_iff_of_axis {a : Canon.HandlebodyProfile.Surface n}
    (h : Canon.RegularFunction.incl a 1 = 0) (i : Fin n) :
    Canon.RegularFunction.incl a 0 < 3 * ((i : ℝ) + 1) ↔
      Canon.DoubleModel.spaceCollar n (a, 0) 0 < 3 * ((i : ℝ) + 1) := by
  obtain ⟨hy, he⟩ := Canon.StandardCollar.sink_spec n
    (p := Canon.DoubleModel.levelMap n (a, 0)) (Canon.DoubleModel.collarLevel_mem n 0)
  have hp := Canon.DoubleModel.rounded_spaceCollar n (a, 0)
  have hl := (Canon.DoubleModel.collarLevel_mem n 0).1
  rcases hb : sink n (Canon.DoubleModel.levelMap n (a, 0)) with ⟨b, w⟩
  rw [hb] at hy he
  obtain rfl : b = a := congrArg Prod.fst he
  have hn : Canon.DoubleModel.spaceCollar n (b, 0) = normalMap n (b, w) :=
    congrArg (normalMap n) hb
  rw [hn]
  rw [hn] at hp
  have hw : 0 < w := (Canon.StandardCollar.rounded_normalMap_pos_iff n hy).1 (hp ▸ hl)
  let γ : ℝ → ℝ := fun t => normalMap n (b, t) 0
  have hγ : Continuous γ := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp
    ((Canon.StandardCollar.contMDiff_normalMap n).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hγ0 : γ 0 = Canon.RegularFunction.incl b 0 := by simp [γ, normalMap]
  have hne : ∀ t ∈ Icc 0 w, γ t ≠ 3 * ((i : ℝ) + 1) := by
    intro t ht e
    have htb : (b, t) ∈ band n := ⟨mem_univ _, by linarith [ht.1, hy.2.1, hy.2.2],
      lt_of_le_of_lt ht.2 hy.2.2⟩
    have h1 : normalMap n (b, t) 1 = 0 := by
      simp [normalMap, h, Canon.StandardSurface.gradient_one_of_axis h]
    have h2 : 0 ≤ rounded n (normalMap n (b, t)) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [Canon.StandardCollar.rounded_normalMap_zero]
      · exact ((Canon.StandardCollar.rounded_normalMap_pos_iff n htb).2 ht0).le
    have h3 := Canon.HandlebodyProfile.factor_nonneg
      (q := normalMap n (b, t)) (g := n) (by
        rw [rounded] at h2
        nlinarith [sq_nonneg (normalMap n (b, t) 2)]) (some i)
    simp only [factor, h1, show normalMap n (b, t) 0 = _ from e] at h3
    norm_num at h3
  change Canon.RegularFunction.incl b 0 < _ ↔ γ w < _
  rw [← hγ0]
  constructor <;> intro hlt <;> by_contra hge <;> rw [not_lt] at hge
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc hw.le hγ.continuousOn
      (show (3 * ((i : ℝ) + 1)) ∈ Icc (γ 0) (γ w) from ⟨hlt.le, hge⟩)
    exact hne t ht e
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hw.le hγ.continuousOn
      (show (3 * ((i : ℝ) + 1)) ∈ Icc (γ w) (γ 0) from ⟨hlt.le, hge⟩)
    exact hne t ht e

/-- A smooth step is at most one half up to the middle. -/
theorem smoothStep_le_half {a b t : ℝ} (hab : a < b) (ht : t ≤ (a + b) / 2) :
    RibbonGraphB.smoothStep a b t ≤ 1 / 2 := by
  have hx : (t - a) / (b - a) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine le_trans (Real.smoothTransition.monotone hx) (le_of_eq ?_)
  have hpos := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  ring

/-- A smooth step is at least one half from the middle on. -/
theorem half_le_smoothStep {a b t : ℝ} (hab : a < b) (ht : (a + b) / 2 ≤ t) :
    1 / 2 ≤ RibbonGraphB.smoothStep a b t := by
  have hx : 1 / 2 ≤ (t - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  refine le_trans (le_of_eq ?_) (Real.smoothTransition.monotone hx)
  have hpos := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  ring

end DefectTQFT.HandlebodyModel

end

/-
Germs of maps of the plane along the line `t = 0` that are tangent to the identity.
-/
import Canon.Lemmas.Analysis.LineGerm.Cutoff
import Canon.Lemmas.Analysis.LineGerm.Thin
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Analysis.PlanePartials
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Sign.Basic

/-!
# Maps tangent to the identity along the line, cut off in a collar

Let `G` be a smooth map of the plane `ℝ × ℝ` that fixes every point of the line `t = 0` and
whose derivative at every point of the line is the identity.  Then `G` agrees near the line with
a diffeomorphism of the plane that is the identity outside any given neighbourhood of the line:
the map `p ↦ p + cutoff ε p • (G p - p)`, for a width `ε` so small that `G - id` has small
derivative on the collar, and with `|ε'| ≤ 1`, is a perturbation of the identity by a map with
Lipschitz constant `1 / 2`.

## Main results

* `LineGerm.norm_le_of_prod`: the norm of a linear functional on the plane is at most the sum of
  its absolute values on the two coordinate vectors.
* `LineGerm.norm_fderiv_cutoff_le`: the derivative of the cut-off function is at most `16 / ε`
  when `|ε'| ≤ 1`.
* `LineGerm.exists_homeomorph_nearIdentity`: the statement above.
-/

open scoped ContDiff Topology NNReal
open Set

namespace LineGerm

/-- The norm of a continuous linear functional on the plane is at most the sum of the absolute
values of its values on the two coordinate vectors. -/
theorem norm_le_of_prod (L : ℝ × ℝ →L[ℝ] ℝ) : ‖L‖ ≤ |L (1, 0)| + |L (0, 1)| := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  have h3 : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
    have h := congrArg L hv
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  rw [h3, Real.norm_eq_abs]
  calc |v.1 * L (1, 0) + v.2 * L (0, 1)| ≤ |v.1 * L (1, 0)| + |v.2 * L (0, 1)| := abs_add_le _ _
    _ = |v.1| * |L (1, 0)| + |v.2| * |L (0, 1)| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * |L (1, 0)| + ‖v‖ * |L (0, 1)| := by gcongr
    _ = (|L (1, 0)| + |L (0, 1)|) * ‖v‖ := by ring

variable {ε : ℝ → ℝ}

/-- The two partial derivatives of the cut-off function are the values of its derivative on the
coordinate vectors. -/
theorem fderiv_cutoff_apply (hε : ContDiff ℝ ∞ ε) (hpos : ∀ s, 0 < ε s) (p : ℝ × ℝ) :
    fderiv ℝ (cutoff ε) p (1, 0) = cutoffFst ε p ∧
      fderiv ℝ (cutoff ε) p (0, 1) = cutoffSnd ε p := by
  have hd : DifferentiableAt ℝ (cutoff ε) p :=
    (contDiff_cutoff hε hpos).differentiable (by simp) p
  exact ⟨fderiv_apply_one_zero (τ := p.1) (s := p.2) hd (hasDerivAt_cutoff_fst hε hpos p.1 p.2),
    fderiv_apply_zero_one (τ := p.1) (s := p.2) hd (hasDerivAt_cutoff_snd hpos p.1 p.2)⟩

/-- The derivative of the cut-off function is at most `16 / ε` when `|ε'| ≤ 1`. -/
theorem norm_fderiv_cutoff_le (hε : ContDiff ℝ ∞ ε) (hpos : ∀ s, 0 < ε s)
    (hε1 : ∀ s, |deriv ε s| ≤ 1) (p : ℝ × ℝ) : ‖fderiv ℝ (cutoff ε) p‖ ≤ 16 / ε p.1 := by
  obtain ⟨h1, h2⟩ := fderiv_cutoff_apply hε hpos p
  refine (norm_le_of_prod _).trans ?_
  rw [h1, h2]
  have h3 := abs_cutoffFst_le hpos p
  have h4 := abs_cutoffSnd_le hpos p
  have h5 : 8 * |deriv ε p.1| / ε p.1 ≤ 8 / ε p.1 :=
    div_le_div_of_nonneg_right (by linarith [hε1 p.1]) (hpos p.1).le
  calc |cutoffFst ε p| + |cutoffSnd ε p| ≤ 8 / ε p.1 + 8 / ε p.1 := by linarith
    _ = 16 / ε p.1 := by ring

/-- The derivative of the cut-off function vanishes outside the collar. -/
theorem fderiv_cutoff_of_le_abs (hε : ContDiff ℝ ∞ ε) (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ}
    (h : ε p.1 ≤ |p.2|) : fderiv ℝ (cutoff ε) p = 0 := by
  obtain ⟨h1, h2⟩ := fderiv_cutoff_apply hε hpos p
  have h3 := norm_le_of_prod (fderiv ℝ (cutoff ε) p)
  rw [h1, h2, cutoffFst_of_le_abs hpos h, cutoffSnd_of_le_abs hpos h, abs_zero, add_zero] at h3
  exact norm_le_zero_iff.1 h3

/-- **Cutting off a germ tangent to the identity.**  A smooth map `G` of the plane that fixes the
line `t = 0` pointwise and has the identity as derivative along it agrees, on a collar
`|t| ≤ ε s / 2` of the line, with a homeomorphism of the plane that is smooth with smooth
inverse, is the identity outside a given neighbourhood `V` of the line, and preserves the two
half-planes. -/
theorem exists_homeomorph_nearIdentity {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hG0 : ∀ s : ℝ, G (s, 0) = (s, 0))
    (hG1 : ∀ s : ℝ, fderiv ℝ G (s, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ V) :
    ∃ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (ε : ℝ → ℝ), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      Continuous ε ∧ (∀ s, 0 < ε s) ∧ (∀ p : ℝ × ℝ, |p.2| ≤ ε p.1 / 2 → e p = G p) ∧
      (∀ p : ℝ × ℝ, p ∉ V → e p = p) ∧
      ∀ p : ℝ × ℝ, SignType.sign (e p).2 = SignType.sign p.2 := by
  set κ : ℝ := 1 / 34 with hκ
  set D : ℝ × ℝ → ℝ × ℝ := fun p => G p - p with hD
  have hDsm : ContDiff ℝ ∞ D := hG.sub contDiff_id
  have hDd : ∀ p, fderiv ℝ D p = fderiv ℝ G p - ContinuousLinearMap.id ℝ (ℝ × ℝ) := fun p => by
    have h := (((hG.differentiable (by simp)) p).hasFDerivAt.sub (hasFDerivAt_id p)).fderiv
    exact h
  -- the open set on which the derivative of `G - id` is small
  set O : Set (ℝ × ℝ) := {p | ‖fderiv ℝ D p‖ < κ} ∩ V with hOdef
  have hO : IsOpen O :=
    (isOpen_lt ((hDsm.continuous_fderiv (by simp)).norm) continuous_const).inter hV
  have hOline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ O := fun s => by
    refine ⟨?_, hline s⟩
    show ‖fderiv ℝ D (s, 0)‖ < κ
    rw [hDd, hG1, sub_self, norm_zero]
    norm_num [hκ]
  obtain ⟨ε, hε, hεpos, -, hεd, hεO⟩ := exists_contDiff_thin hO hOline
    (m := fun _ => 1) continuous_const (fun _ => one_pos)
  -- the perturbation
  set k : ℝ × ℝ → ℝ × ℝ := fun p => cutoff ε p • D p with hk
  have hχsm := contDiff_cutoff hε hεpos
  have hksm : ContDiff ℝ ∞ k := hχsm.smul hDsm
  have hD0 : ∀ s : ℝ, D (s, 0) = 0 := fun s => by simp [hD, hG0]
  -- `G - id` is small on the collar
  have hDle : ∀ p : ℝ × ℝ, |p.2| ≤ ε p.1 → ‖D p‖ ≤ κ * |p.2| := by
    intro p hp
    have hconv : Convex ℝ (({p.1} : Set ℝ) ×ˢ uIcc 0 p.2) :=
      (convex_singleton p.1).prod (convex_uIcc 0 p.2)
    have hmem : ∀ q ∈ ({p.1} : Set ℝ) ×ˢ uIcc 0 p.2, ‖fderiv ℝ D q‖ ≤ κ := by
      rintro ⟨q1, q2⟩ ⟨hq1, hq2⟩
      simp only [mem_singleton_iff] at hq1
      subst hq1
      have hq : |q2| ≤ ε p.1 := by
        rcases mem_uIcc.1 hq2 with h | h
        · rw [abs_of_nonneg h.1]
          exact (h.2.trans (le_abs_self _)).trans hp
        · rw [abs_of_nonpos h.2]
          have := neg_abs_le p.2
          linarith
      exact (hεO p.1 q2 hq).1.le
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => (hDsm.differentiable (by simp)) q) hmem
      (show (p.1, (0 : ℝ)) ∈ ({p.1} : Set ℝ) ×ˢ uIcc 0 p.2 from ⟨rfl, left_mem_uIcc⟩)
      (show p ∈ ({p.1} : Set ℝ) ×ˢ uIcc 0 p.2 from ⟨rfl, right_mem_uIcc⟩)
    rw [hD0, sub_zero] at h
    have hn : ‖p - (p.1, (0 : ℝ))‖ = |p.2| := by
      rw [Prod.norm_def]
      simp
    rwa [hn] at h
  -- the derivative of the perturbation is at most `1 / 2`
  have hkd : ∀ p, ‖fderiv ℝ k p‖ ≤ 1 / 2 := by
    intro p
    have hf : fderiv ℝ k p = cutoff ε p • fderiv ℝ D p +
        (fderiv ℝ (cutoff ε) p).smulRight (D p) :=
      fderiv_fun_smul ((hχsm.differentiable (by simp)) p) ((hDsm.differentiable (by simp)) p)
    rcases le_or_gt (ε p.1) |p.2| with h | h
    · rw [hf, cutoff_of_le_abs hεpos h, fderiv_cutoff_of_le_abs hε hεpos h]
      simp
    · have h1 : ‖fderiv ℝ D p‖ ≤ κ := (hεO p.1 p.2 h.le).1.le
      have h2 : ‖D p‖ ≤ κ * |p.2| := hDle p h.le
      have h3 := norm_fderiv_cutoff_le hε hεpos hεd p
      have hε0 := hεpos p.1
      have h4 : ‖(fderiv ℝ (cutoff ε) p).smulRight (D p)‖ ≤ 16 * κ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        calc ‖fderiv ℝ (cutoff ε) p‖ * ‖D p‖ ≤ 16 / ε p.1 * (κ * ε p.1) := by
              refine mul_le_mul h3 (h2.trans ?_) (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left h.le (by norm_num [hκ])
          _ = 16 * κ := by field_simp
      have h5 : ‖cutoff ε p • fderiv ℝ D p‖ ≤ κ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg ε p)]
        calc cutoff ε p * ‖fderiv ℝ D p‖ ≤ 1 * κ :=
              mul_le_mul (cutoff_le_one ε p) h1 (norm_nonneg _) zero_le_one
          _ = κ := one_mul κ
      rw [hf]
      calc ‖cutoff ε p • fderiv ℝ D p + (fderiv ℝ (cutoff ε) p).smulRight (D p)‖
          ≤ ‖cutoff ε p • fderiv ℝ D p‖ + ‖(fderiv ℝ (cutoff ε) p).smulRight (D p)‖ :=
            norm_add_le _ _
        _ ≤ κ + 16 * κ := add_le_add h5 h4
        _ = 1 / 2 := by norm_num [hκ]
  have hL : LipschitzWith (1 / 2 : ℝ≥0) k :=
    lipschitzWith_of_nnnorm_fderiv_le (hksm.differentiable (by simp)) fun p => by
      rw [← NNReal.coe_le_coe]
      simpa using hkd p
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hk0 : ∀ s : ℝ, k (s, 0) = 0 := fun s => by simp [hk, hD0]
  have hknorm : ∀ p : ℝ × ℝ, ‖k p‖ ≤ |p.2| / 2 := by
    intro p
    have h := hL.dist_le_mul p (p.1, 0)
    rw [hk0, dist_zero_right, dist_eq_norm] at h
    have hn : ‖p - (p.1, (0 : ℝ))‖ = |p.2| := by
      rw [Prod.norm_def]
      simp
    rw [hn] at h
    have h' : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [h'] at h
    linarith
  refine ⟨LipschitzPerturbation.homeomorph k hL hc, ε,
    LipschitzPerturbation.contDiff_homeomorph hL hc hksm,
    LipschitzPerturbation.contDiff_homeomorph_symm hL hc (by simp) hksm, hε.continuous, hεpos,
    fun p hp => ?_, fun p hp => ?_, fun p => ?_⟩
  · rw [LipschitzPerturbation.homeomorph_apply]
    simp only [hk, cutoff_of_abs_le hεpos hp, one_smul, hD]
    abel
  · rw [LipschitzPerturbation.homeomorph_apply]
    have h : ε p.1 ≤ |p.2| := by
      by_contra hcon
      exact hp (hεO p.1 p.2 (not_le.1 hcon).le).2
    simp [hk, cutoff_of_le_abs hεpos h]
  · rw [LipschitzPerturbation.homeomorph_apply]
    have h1 : |(k p).2| ≤ |p.2| / 2 := (norm_snd_le (k p)).trans (hknorm p)
    have h2 := abs_le.1 h1
    show SignType.sign (p.2 + (k p).2) = SignType.sign p.2
    rcases lt_trichotomy p.2 0 with h | h | h
    · rw [abs_of_neg h] at h2
      rw [sign_neg h, sign_neg (by linarith)]
    · rw [h, abs_zero] at h2
      have : (k p).2 = 0 := le_antisymm (by linarith [h2.2]) (by linarith [h2.1])
      rw [h, this, add_zero]
    · rw [abs_of_pos h] at h2
      rw [sign_pos h, sign_pos (by linarith)]

end LineGerm

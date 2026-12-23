import Canon.Lemmas.Braid.DiscMotion.Conf
import Canon.Lemmas.ConfigurationSpace.Transport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Motions of points of the plane are motions of points of the disc

For a radius `r` with `0 < r < 1` the plane is squeezed into the open unit disc by a homotopy
through injective maps that fix the closed disc of radius `r`. So configurations of points of
the plane retract onto those of the disc, and a path of configurations with ends in the smaller
disc is homotopic, relative to its ends, to its squeezed path.

## Main definitions

* `ConfigurationSpace.squeeze r s z`: the homotopy.
* `ConfigurationSpace.toDisc n`, `ConfigurationSpace.ofDisc n`: between configurations of the
  plane and of the disc, with the radius `ConfigurationSpace.coreRadius n`.

## Main results

* `ConfigurationSpace.toDisc_ofDisc`: configurations in the smaller disc are fixed.
* `ConfigurationSpace.homotopic_map_toDisc`: paths are homotopic to their squeezed paths.
-/

open Set
open scoped unitInterval

namespace ConfigurationSpace

/-- The squeezing factor at the radius `ρ`: `1` up to `r`, and such that `ρ` times it stays below
`1` and increases. -/
noncomputable def squeezeFactor (r ρ : ℝ) : ℝ :=
  1 - max 0 (ρ - r) ^ 2 / ((max 0 (ρ - r) + (1 - r)) * max ρ r)

/-- Up to the radius `r` the factor is `1`. -/
theorem squeezeFactor_of_le {r ρ : ℝ} (h : ρ ≤ r) : squeezeFactor r ρ = 1 := by
  rw [squeezeFactor, max_eq_left (by linarith)]
  simp

/-- The squeezed radius: `ρ` up to `r`, and `r + (1 - r) u / (u + 1 - r)` with `u = ρ - r`
beyond. -/
theorem mul_squeezeFactor {r ρ : ℝ} (hr : 0 < r) (hr1 : r < 1) (h : r ≤ ρ) :
    ρ * squeezeFactor r ρ = 1 - (1 - r) ^ 2 / (ρ - r + (1 - r)) := by
  have h1 : ρ ≠ 0 := by linarith
  have h2 : ρ - r + (1 - r) ≠ 0 := by linarith
  rw [squeezeFactor, max_eq_right (by linarith), max_eq_left h]
  field_simp
  ring

/-- The squeezed radius is strictly increasing. -/
theorem strictMonoOn_mul_squeezeFactor {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    StrictMonoOn (fun ρ => ρ * squeezeFactor r ρ) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rcases le_or_gt b r with hbr | hbr
  · simp only [squeezeFactor_of_le hbr, squeezeFactor_of_le (hab.le.trans hbr), mul_one]
    exact hab
  have hd : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
  simp only [mul_squeezeFactor hr hr1 hbr.le]
  rcases le_or_gt a r with har | har
  · rw [squeezeFactor_of_le har, mul_one]
    have : (1 - r) ^ 2 / (b - r + (1 - r)) < 1 - r := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - r) (by linarith : (0 : ℝ) < b - r)]
    linarith
  · rw [mul_squeezeFactor hr hr1 har.le]
    have := div_lt_div_of_pos_left hd (by linarith : (0 : ℝ) < a - r + (1 - r))
      (by linarith : a - r + (1 - r) < b - r + (1 - r))
    linarith

/-- The factor is positive. -/
theorem squeezeFactor_pos {r ρ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hρ : 0 ≤ ρ) :
    0 < squeezeFactor r ρ := by
  rcases le_or_gt ρ r with h | h
  · rw [squeezeFactor_of_le h]
    exact one_pos
  · have := strictMonoOn_mul_squeezeFactor hr hr1 (mem_Ici.2 le_rfl) (mem_Ici.2 hρ)
      (hr.trans h)
    simp only [zero_mul] at this
    exact (pos_iff_pos_of_mul_pos this).1 (hr.trans h)

/-- The squeezed radius is below `1`. -/
theorem mul_squeezeFactor_lt_one {r ρ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ρ * squeezeFactor r ρ < 1 := by
  rcases le_or_gt ρ r with h | h
  · rw [squeezeFactor_of_le h, mul_one]
    linarith
  · rw [mul_squeezeFactor hr hr1 h.le]
    have : 0 < (1 - r) ^ 2 / (ρ - r + (1 - r)) :=
      div_pos (pow_pos (by linarith) 2) (by linarith)
    linarith

/-- The squeeze at the time `s`. -/
noncomputable def squeeze (r s : ℝ) (z : ℂ) : ℂ :=
  ((1 - s) + s * squeezeFactor r ‖z‖) • z

/-- The squeeze fixes the disc of radius `r`. -/
theorem squeeze_of_le {r : ℝ} (s : ℝ) {z : ℂ} (h : ‖z‖ ≤ r) : squeeze r s z = z := by
  rw [squeeze, squeezeFactor_of_le h, mul_one, sub_add_cancel, one_smul]

/-- The squeeze starts at the identity. -/
theorem squeeze_zero (r : ℝ) (z : ℂ) : squeeze r 0 z = z := by simp [squeeze]

/-- The squeeze ends in the open unit disc. -/
theorem norm_squeeze_one_lt {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (z : ℂ) :
    ‖squeeze r 1 z‖ < 1 := by
  rw [squeeze, sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (squeezeFactor_pos hr hr1 (norm_nonneg z)), mul_comm]
  exact mul_squeezeFactor_lt_one hr hr1

/-- The squeeze is injective at every time. -/
theorem squeeze_injective {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective (squeeze r s) := by
  have hpos : ∀ z : ℂ, 0 < (1 - s) + s * squeezeFactor r ‖z‖ := fun z => by
    rcases eq_or_lt_of_le hs.1 with rfl | h
    · simp
    · exact add_pos_of_nonneg_of_pos (by linarith [hs.2])
        (mul_pos h (squeezeFactor_pos hr hr1 (norm_nonneg z)))
  intro z w h
  simp only [squeeze] at h
  have hn := congrArg (fun u : ℂ => ‖u‖) h
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z), abs_of_pos (hpos w)] at hn
  have heq : ‖z‖ = ‖w‖ := by
    rcases lt_trichotomy ‖z‖ ‖w‖ with hlt | heq | hlt
    · have := strictMonoOn_mul_squeezeFactor hr hr1 (norm_nonneg z) (norm_nonneg w) hlt
      simp only at this
      rcases eq_or_lt_of_le hs.1 with hs0 | hs0
      · subst hs0; simp only [sub_zero, zero_mul, add_zero, one_mul] at hn; linarith
      · nlinarith [mul_pos hs0 (sub_pos.2 this),
          mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hlt).le]
    · exact heq
    · have := strictMonoOn_mul_squeezeFactor hr hr1 (norm_nonneg w) (norm_nonneg z) hlt
      simp only at this
      rcases eq_or_lt_of_le hs.1 with hs0 | hs0
      · subst hs0; simp only [sub_zero, zero_mul, add_zero, one_mul] at hn; linarith
      · nlinarith [mul_pos hs0 (sub_pos.2 this),
          mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hlt).le]
  rw [heq] at h
  exact smul_right_injective ℂ (hpos w).ne' h

/-- The squeeze is continuous in the time and the point. -/
theorem continuous_squeeze {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Continuous fun p : ℝ × ℂ => squeeze r p.1 p.2 := by
  have hc : Continuous fun p : ℝ × ℂ => squeezeFactor r ‖p.2‖ := by
    unfold squeezeFactor
    refine continuous_const.sub (Continuous.div (by fun_prop) (by fun_prop) fun p => ne_of_gt ?_)
    exact mul_pos (add_pos_of_nonneg_of_pos (le_max_left _ _) (by linarith))
      (hr.trans_le (le_max_right _ _))
  unfold squeeze
  fun_prop

/-- A radius below `1` beyond all standard punctures. -/
noncomputable def coreRadius (n : ℕ) : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)

/-- The radius is positive. -/
theorem coreRadius_pos (n : ℕ) : 0 < coreRadius n := by unfold coreRadius; positivity

/-- The radius is below `1`. -/
theorem coreRadius_lt_one (n : ℕ) : coreRadius n < 1 := by
  rw [coreRadius, div_lt_one (by positivity)]
  linarith

variable {n : ℕ}

/-- A configuration of the disc as one of the plane. -/
def ofDisc (n : ℕ) : C(Braid.DiscConf n, Tuples n) :=
  ⟨fun Q => ⟨Q.1, Q.2.1⟩, continuous_induced_rng.2 continuous_subtype_val⟩

/-- The squeezed configuration. -/
noncomputable def toDisc (n : ℕ) : C(Tuples n, Braid.DiscConf n) :=
  ⟨fun q => ⟨fun k => squeeze (coreRadius n) 1 (q.1 k),
      fun _ _ h => q.2 (squeeze_injective (coreRadius_pos n) (coreRadius_lt_one n)
        ⟨zero_le_one, le_rfl⟩ h),
      fun _ => norm_squeeze_one_lt (coreRadius_pos n) (coreRadius_lt_one n) _⟩,
    continuous_induced_rng.2 (continuous_pi fun k =>
      (continuous_squeeze (coreRadius_pos n) (coreRadius_lt_one n)).comp
        (continuous_const.prodMk ((continuous_apply k).comp continuous_subtype_val)))⟩

/-- Configurations in the smaller disc are fixed by squeezing. -/
theorem toDisc_ofDisc (Q : Braid.DiscConf n) (h : ∀ k, ‖Q.1 k‖ ≤ coreRadius n) :
    toDisc n (ofDisc n Q) = Q :=
  Subtype.ext (funext fun k => squeeze_of_le 1 (h k))

/-- The squeeze as a homotopy of the configurations of the plane. -/
noncomputable def squeezeHomotopy (n : ℕ) :
    (ContinuousMap.id (Tuples n)).Homotopy ((ofDisc n).comp (toDisc n)) where
  toFun p := ⟨fun k => squeeze (coreRadius n) p.1 (p.2.1 k), fun _ _ h =>
    p.2.2 (squeeze_injective (coreRadius_pos n) (coreRadius_lt_one n) p.1.2 h)⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k =>
    (continuous_squeeze (coreRadius_pos n) (coreRadius_lt_one n)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))))
  map_zero_left q := Subtype.ext (funext fun k => by simp [squeeze_zero])
  map_one_left q := Subtype.ext (funext fun k => rfl)

/-- A path of configurations with ends in the smaller disc is homotopic to its squeezed path. -/
theorem homotopic_map_toDisc {x y : Tuples n} (γ : Path x y)
    (hx : ∀ k, ‖x.1 k‖ ≤ coreRadius n) (hy : ∀ k, ‖y.1 k‖ ≤ coreRadius n) :
    γ.Homotopic (((γ.map (toDisc n).continuous).map (ofDisc n).continuous).cast
      (Subtype.ext (funext fun k => (squeeze_of_le 1 (hx k)).symm))
      (Subtype.ext (funext fun k => (squeeze_of_le 1 (hy k)).symm))) := by
  refine ⟨{
    toFun := fun p => squeezeHomotopy n (p.1, γ p.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => (squeezeHomotopy n).apply_zero _
    map_one_left := fun t => (squeezeHomotopy n).apply_one _
    prop' := fun s t ht => ?_ }⟩
  refine Subtype.ext (funext fun k => ?_)
  rcases ht with rfl | rfl
  · show squeeze _ _ ((γ 0).1 k) = (γ 0).1 k
    rw [γ.source, squeeze_of_le _ (hx k)]
  · show squeeze _ _ ((γ 1).1 k) = (γ 1).1 k
    rw [γ.target, squeeze_of_le _ (hy k)]

/-- The standard punctures lie in the smaller disc. -/
theorem norm_stdConf_le (α : Equiv.Perm (Fin n)) (k : Fin n) :
    ‖(Braid.stdConf n α).1 k‖ ≤ coreRadius n := by
  rw [Braid.stdConf_apply, Complex.norm_real, Real.norm_eq_abs, Braid.standardCoord, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), coreRadius,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ((α k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (α k).isLt
  have h2 : |2 * ((α k : ℕ) : ℝ) + 1 - n| ≤ n - 1 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (α k : ℕ)]
  nlinarith [abs_nonneg (2 * ((α k : ℕ) : ℝ) + 1 - n)]

end ConfigurationSpace

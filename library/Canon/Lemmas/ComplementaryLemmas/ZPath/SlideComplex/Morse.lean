/-
The Morse complexes of the fibres over the ends of a handle slide.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex.Signs

/-!
# The Morse complexes over `1` and `-1`

Over `σ = 1` and `σ = -1` we count the trajectories between the critical points of the fibre: one
leads from `p` to the minimum `(1, σ)`, none to the other minimum, and one leads from `q` to each
minimum, with opposite signs.

## Main results

* `ComplementaryLemmas.ZPath.SlideComplex.morseData`: the choices behind the Morse complex.
* `ComplementaryLemmas.ZPath.SlideComplex.isRestrictionAt`: they are the restrictions of `signData`.
* `ComplementaryLemmas.ZPath.SlideComplex.incidence_p`, `ComplementaryLemmas.ZPath.SlideComplex.incidence_q`: the
  numbers of trajectories.
-/

open Set Filter Bundle Manifold
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.SlideComplex

open HandleSlide (Tot or2 detForm_id)

/-- A level just below each critical point. -/
def level : Fin 4 → ℝ := ![val (mid 1), val ![1, 1 / 2], -2, -2]

/-- No critical value lies between a critical point and the level below it. -/
theorem level_lt (i : Fin 4) :
    level i < val (crit i) ∧ ∀ j, val (crit j) < val (crit i) → val (crit j) < level i := by
  have h4 : midHeight ^ 4 < 1 := pow_lt_one₀ midHeight_pos.le midHeight_lt (by norm_num)
  have h4' : 0 < midHeight ^ 4 := pow_pos midHeight_pos 4
  have h0 : level 0 = -1 / 2 + midHeight ^ 4 / 8 := val_mid (one_pow 2)
  have h1 : level 1 = -71 / 64 := (val_one _).trans (by norm_num)
  have v0 : val (crit 0) = 0 := val_zero
  have v1 : val (crit 1) = -1 := (val_one _).trans (by norm_num)
  have v2 : val (crit 2) = -5 / 4 := (val_one _).trans (by norm_num)
  have v3 : val (crit 3) = -5 / 4 := (val_one _).trans (by norm_num)
  have key {c : ℝ} {i : Fin 4} : (∀ j, val (crit j) < c → val (crit j) < level i) ↔
      (0 < c → 0 < level i) ∧ (-1 < c → -1 < level i) ∧ (-5 / 4 < c → -5 / 4 < level i) := by
    simp [Fin.forall_fin_succ, v0, v1, v2, v3]
  match i with
  | 0 =>
    rw [key, v0, h0]
    refine ⟨by linarith, ?_, ?_, ?_⟩ <;> intro <;> linarith
  | 1 =>
    rw [key, v1, h1]
    norm_num
  | 2 =>
    rw [key, v2, show level 2 = -2 from rfl]
    norm_num
  | 3 =>
    rw [key, v3, show level 3 = -2 from rfl]
    norm_num

section Crossings

variable {σ τ : ℝ} {x : Tot}

/-- The descending manifold of a point lies in its fibre. -/
theorem proj_of_mem_descendingManifold {c : Fin 2 → ℝ}
    (h : x ∈ descendingManifold ξ {(⟨σ, c⟩ : Tot)}) : x.proj = σ := by
  obtain ⟨-, -, -, c', hc', -⟩ := mem_descendingManifold.1 h
  exact congrArg TotalSpace.proj hc'

/-- Exactly one trajectory leads from `p` down, to the minimum on its side. -/
theorem mem_crossings_p (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    x ∈ descendingManifold ξ {(⟨σ, crit 0⟩ : Tot)} ∩ ascendingManifold ξ {(⟨σ, ![1, τ]⟩ : Tot)} ∩
      f ⁻¹' {level 0} ↔ x = ⟨σ, mid σ⟩ ∧ τ = σ := by
  obtain ⟨hx, hq, hm⟩ := mid_mem hσ
  have hl : level 0 = val (mid σ) := (val_mid (one_pow 2)).trans (val_mid hσ).symm
  have key : ∀ w : Fin 2 → ℝ, w 0 < 1 → w 0 ^ 2 * w 1 ^ 2 < 1 → downP σ w = 0 →
      (0 < τ * upQ σ w ↔ τ = σ) := fun w h1 h2 h3 ↦ by
    have h4 : (1 - w 0) * upQ σ w = σ * (1 - w 0 ^ 2 * w 1 ^ 2) := by
      rw [downP] at h3
      rw [upQ]
      linear_combination w 0 * h3
    have h5 : 0 < τ * upQ σ w ↔ 0 < τ * σ := by
      rw [← mul_pos_iff_of_pos_left (sub_pos.2 h1), mul_left_comm, h4, ← mul_assoc,
        mul_pos_iff_of_pos_right (sub_pos.2 h2)]
    rw [h5]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> rcases sq_eq_one_iff.1 hτ with rfl | rfl <;>
      norm_num
  constructor
  · rintro ⟨⟨hD, hA⟩, hf⟩
    obtain ⟨b, w⟩ := x
    obtain rfl : b = σ := proj_of_mem_descendingManifold hD
    obtain ⟨h1, h2, h3⟩ := of_mem_descendingManifold_p (singleton_subset_iff.2 rfl) hD
    obtain ⟨h4, h5⟩ := of_mem_ascendingManifold_min hτ (singleton_subset_iff.2 rfl) hA
    rw [eq_mid hσ ⟨h4, h2⟩ h3 h1 (Eq.trans hf hl)]
    exact ⟨rfl, (key w h2 h3 h1).1 h5⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨mem_descendingManifold_p rfl hx hq hm, mem_ascendingManifold_min hτ rfl
      (Ioo_subset_Ioc_self hx) hq ((key _ hx.2 hq hm).2 rfl)⟩, hl.symm⟩

/-- One trajectory leads from `q` to each minimum. -/
theorem mem_crossings_q (hτ : τ ^ 2 = 1) :
    x ∈ descendingManifold ξ {(⟨σ, crit 1⟩ : Tot)} ∩ ascendingManifold ξ {(⟨σ, ![1, τ]⟩ : Tot)} ∩
      f ⁻¹' {level 1} ↔ x = ⟨σ, ![1, τ / 2]⟩ := by
  constructor
  · rintro ⟨⟨hD, hA⟩, hf⟩
    obtain ⟨b, w⟩ := x
    obtain rfl : b = σ := proj_of_mem_descendingManifold hD
    obtain ⟨h1, h2⟩ := of_mem_descendingManifold_q (singleton_subset_iff.2 rfl) hD
    obtain ⟨-, h5⟩ := of_mem_ascendingManifold_min hτ (singleton_subset_iff.2 rfl) hA
    have hw : w = ![1, w 1] := eq_of_coords h1 rfl
    replace hf : val w = val ![1, 1 / 2] := hf
    rw [hw, val_one, val_one] at hf
    simp only [upQ, h1] at h5
    have h6 : (w 1 ^ 2 - 1 / 4) * (w 1 ^ 2 - 7 / 4) = 0 := by linear_combination 4 * hf
    have h7 : w 1 ^ 2 = 1 / 4 := by
      rcases mul_eq_zero.1 h6 with h | h <;> linarith
    have h8 : w 1 = τ / 2 := by
      have h9 : (w 1 - τ / 2) * (w 1 + τ / 2) = 0 := by linear_combination h7 - hτ / 4
      rcases mul_eq_zero.1 h9 with h | h
      · linarith
      · nlinarith
    rw [hw, h8]
  · rintro rfl
    have h1 : (τ / 2) ^ 2 < 1 := by rw [div_pow, hτ]; norm_num
    refine ⟨⟨mem_descendingManifold_q rfl rfl h1, mem_ascendingManifold_min hτ rfl
      ⟨one_pos, le_rfl⟩ (by simpa using h1) ?_⟩, ?_⟩
    · simp [upQ]
      nlinarith
    · change val ![1, τ / 2] = val ![1, 1 / 2]
      rw [val_one, val_one]
      linear_combination (-1 / 8) * hτ + (τ ^ 2 + 1) / 64 * hτ

end Crossings

section Trajectories

variable {b σ τ : ℝ} {w : Fin 2 → ℝ}

/-- The ascending manifold of a minimum is open, at least from one side. -/
theorem span_tangentConeAt_up_min (hτ : τ ^ 2 = 1) (hx : w 0 ∈ Ioc (0 : ℝ) 1)
    (hq : w 0 ^ 2 * w 1 ^ 2 < 1) (hw : 0 < τ * upQ b w) : Submodule.span ℝ (tangentConeAt ℝ
      {w | (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ {⟨b, ![1, τ]⟩}} w) = ⊤ := by
  have hU : {y : Fin 2 → ℝ | 0 < y 0 ∧ y 0 ^ 2 * y 1 ^ 2 < 1 ∧ 0 < τ * upQ b y} ∈ 𝓝 w :=
    ((by fun_prop : Continuous fun y : Fin 2 → ℝ ↦ y 0).continuousAt.eventually
      (lt_mem_nhds hx.1)).and (((by fun_prop : Continuous fun y : Fin 2 → ℝ ↦
        y 0 ^ 2 * y 1 ^ 2).continuousAt.eventually (gt_mem_nhds hq)).and
          (((continuous_upQ b).const_mul τ).continuousAt.eventually (lt_mem_nhds hw)))
  have hle : {y : Fin 2 → ℝ | y 0 ≤ 1} ∩ {y | 0 < y 0 ∧ y 0 ^ 2 * y 1 ^ 2 < 1 ∧ 0 < τ * upQ b y} ⊆
      {w | (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ {⟨b, ![1, τ]⟩}} := fun y hy ↦
    mem_ascendingManifold_min hτ rfl ⟨hy.2.1, hy.1⟩ hy.2.2.1 hy.2.2.2
  refine top_unique ?_
  rw [← Convex.span_tangentConeAt (s := {y : Fin 2 → ℝ | y 0 ≤ 1}) (x := w)
    (convex_halfSpace_le (LinearMap.proj (R := ℝ) (0 : Fin 2)).isLinear 1) ?_ (subset_closure hx.2),
    ← tangentConeAt_inter_nhds hU]
  · exact Submodule.span_mono (tangentConeAt_mono hle)
  · exact ⟨0, mem_interior_iff_mem_nhds.2 <|
      ((by fun_prop : Continuous fun y : Fin 2 → ℝ ↦ y 0).continuousAt.eventually
        (gt_mem_nhds (show (0 : Fin 2 → ℝ) 0 < 1 from one_pos))).mono fun y hy ↦ le_of_lt hy⟩

/-- Normal frames on a trajectory from a saddle to a minimum, and its sign. -/
theorem exists_trajectoryCoorientation {c : Fin 2 → ℝ} {ℓ : Vec →L[ℝ] ℝ}
    {M : (Fin 2 → ℝ) →L[ℝ] Fin 0 → ℝ} {n : Fin 2 → ℝ}
    (hb : (⟨b, w⟩ : Tot) ∈ descendingManifold ξ {⟨b, c⟩} ∩ ascendingManifold ξ {⟨b, ![1, τ]⟩})
    (hD : Submodule.span ℝ (tangentConeAt ℝ {w | (⟨b, w⟩ : Tot) ∈ descendingManifold ξ {⟨b, c⟩}}
      w) = (row ℓ ∘L inr).ker) (hτ : τ ^ 2 = 1) (hx : w 0 ∈ Ioc (0 : ℝ) 1)
    (hq : w 0 ^ 2 * w 1 ^ 2 < 1) (hw : 0 < τ * upQ b w) (hn : 0 < ℓ (0, n))
    (hv : ℓ (0, vel b w) = 0) (hv' : vel b w ≠ 0) :
    ∃ a : TrajectoryCoorientation ξ b (⟨b, w⟩ : Tot) {⟨b, c⟩} {⟨b, ![1, τ]⟩}
      (detForm (row ℓ ∘L inr)) (detForm M),
      a.sign or2 = SignType.sign (vel b w 0 * n 1 - vel b w 1 * n 0) := by
  have e : -ξ (⟨b, w⟩ : Tot) = vel b w := neg_neg _
  refine ⟨trajectoryCoorientation (L := row ℓ ∘L inr) (M := M) (fun _ ↦ n) Fin.elim0 hb hD
    ((span_tangentConeAt_up_min hτ hx hq hw).trans ?_) ?_ ?_ (fun _ ↦ Subsingleton.elim _ _)
    (fun j ↦ j.elim0) (by simp) (e ▸ hv') (e ▸ funext fun _ ↦ hv) (Subsingleton.elim _ _), ?_⟩
  · exact (top_unique fun v _ ↦ Subsingleton.elim (M v) 0).symm
  · exact (detForm_row (ℓ ∘L inr) fun _ ↦ n).ge.trans_lt' hn
  · rw [detForm_apply, Matrix.det_isEmpty]
    exact one_pos
  · refine congrArg SignType.cast (?_ : SignType.sign (or2.someVector _) = _)
    rw [or2, sign_orient, detForm_id]
    change SignType.sign ((-ξ (⟨b, w⟩ : Tot)) 0 * n 1 - (-ξ (⟨b, w⟩ : Tot)) 1 * n 0) = _
    rw [e]

/-- The derivative of `downP` in the direction of the velocity. -/
theorem dP_vel (b : ℝ) (w : Fin 2 → ℝ) : dP (b, w) (0, vel b w) = -(rateP b w * downP b w) := by
  have : 1 + w 0 ^ 2 * w 1 ^ 2 ≠ 0 := by positivity
  simp [dP, db, dx, dy, vel_zero, vel_one, rateP, downP]
  field_simp
  ring

/-- The velocity where the trajectory from `q` to a minimum crosses the level. -/
theorem vel_half (hτ : τ ^ 2 = 1) : vel σ ![1, τ / 2] = ![0, 3 / 10 * τ] := by
  refine eq_of_coords (by simp [vel_zero]) ?_
  simp only [vel_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_eq_iff (by positivity)]
  linear_combination (-τ / 5) * hτ

variable {x : Tot} {M : (Fin 2 → ℝ) →L[ℝ] Fin 0 → ℝ}

/-- The trajectory from `p` to a minimum is positive. -/
theorem exists_coorientation_p (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (hx : x ∈ descendingManifold ξ {(⟨σ, crit 0⟩ : Tot)} ∩
      ascendingManifold ξ {(⟨σ, ![1, τ]⟩ : Tot)} ∩ f ⁻¹' {level 0}) :
    ∃ a : TrajectoryCoorientation ξ σ x {⟨σ, crit 0⟩} {⟨σ, ![1, τ]⟩}
      (detForm (eqD 0 (σ, x.2) ∘L inr)) (detForm M), a.sign or2 = 1 := by
  obtain ⟨rfl, rfl⟩ := (mem_crossings_p hσ hτ).1 hx
  obtain ⟨h1, h2, h3⟩ := mid_mem hσ
  have h4 := of_mem_ascendingManifold_min hτ (singleton_subset_iff.2 rfl) hx.1.2
  have h5 := dP_pos (z := (τ, mid τ)) h3 h1.2 h2
  have h6 : 0 < vel τ (mid τ) 0 := by
    rw [vel_zero]
    nlinarith [h1.1, h1.2]
  have hD : Submodule.span ℝ (tangentConeAt ℝ
      {w | (⟨τ, w⟩ : Tot) ∈ descendingManifold ξ {⟨τ, crit 0⟩}} (mid τ)) =
      (row (dP (τ, mid τ)) ∘L inr).ker := by
    refine span_tangentConeAt_eq_ker (G := fun w ↦ funD 0 (τ, w)) (e := fun _ ↦ ![0, 1])
      ((hasStrictFDerivAt_funD 0 (τ, mid τ)).comp (mid τ)
        ((hasStrictFDerivAt_const τ (mid τ)).prodMk (hasStrictFDerivAt_id (mid τ)))) ?_ ?_
    · exact ((detForm_row (dP (τ, mid τ) ∘L inr) fun _ ↦ ![0, 1]).trans_ne h5.ne')
    · filter_upwards [isOpen_region.mem_nhds ⟨h1, h2⟩] with w hw
      have h := mem_descendingManifold_p_iff (b := τ) (singleton_subset_iff.2 rfl) rfl hw
      exact ⟨fun h' ↦ funext fun _ ↦ (h.1 h').trans h3.symm,
        fun h' ↦ h.2 ((congrFun h' (0 : Fin 1)).trans h3)⟩
  obtain ⟨a, ha⟩ := exists_trajectoryCoorientation (M := M) hx.1 hD hτ (Ioo_subset_Ioc_self h1) h2
    h4.2 h5 ((dP_vel τ (mid τ)).trans (by rw [h3, mul_zero, neg_zero])) fun h ↦
      h6.ne' (congrFun h 0)
  refine ⟨a, ha.trans ?_⟩
  simp [h6]

/-- The trajectories from `q` to the minima have opposite signs. -/
theorem exists_coorientation_q (hτ : τ ^ 2 = 1)
    (hx : x ∈ descendingManifold ξ {(⟨σ, crit 1⟩ : Tot)} ∩
      ascendingManifold ξ {(⟨σ, ![1, τ]⟩ : Tot)} ∩ f ⁻¹' {level 1}) :
    ∃ a : TrajectoryCoorientation ξ σ x {⟨σ, crit 1⟩} {⟨σ, ![1, τ]⟩}
      (detForm (eqD 1 (σ, x.2) ∘L inr)) (detForm M), a.sign or2 = SignType.sign (-τ) := by
  obtain rfl := (mem_crossings_q hτ).1 hx
  have h1 : (τ / 2) ^ 2 < 1 := by rw [div_pow, hτ]; norm_num
  have h4 := of_mem_ascendingManifold_min hτ (singleton_subset_iff.2 rfl) hx.1.2
  have h5 : 0 < dx (0, ![1, 0]) := by simp [dx]
  have hD : Submodule.span ℝ (tangentConeAt ℝ
      {w | (⟨σ, w⟩ : Tot) ∈ descendingManifold ξ {⟨σ, crit 1⟩}} ![1, τ / 2]) =
      (row dx ∘L inr).ker := by
    refine span_tangentConeAt_eq_ker (G := fun w ↦ funD 1 (σ, w)) (e := fun _ ↦ ![1, 0])
      ((hasStrictFDerivAt_funD 1 (σ, ![1, τ / 2])).comp ![1, τ / 2]
        ((hasStrictFDerivAt_const σ ![1, τ / 2]).prodMk (hasStrictFDerivAt_id ![1, τ / 2]))) ?_ ?_
    · exact ((detForm_row (dx ∘L inr) fun _ ↦ ![1, 0]).trans_ne h5.ne')
    · filter_upwards [(by fun_prop : Continuous fun y : Fin 2 → ℝ ↦ y 1 ^ 2).continuousAt.eventually
        (gt_mem_nhds (show (![1, τ / 2] : Fin 2 → ℝ) 1 ^ 2 < 1 from h1))] with w hw
      exact ⟨fun h' ↦ funext fun _ ↦ congrArg (· - 1)
          (of_mem_descendingManifold_q (singleton_subset_iff.2 rfl) h').1,
        fun h' ↦ mem_descendingManifold_q rfl (sub_left_injective (congrFun h' (0 : Fin 1))) hw⟩
  have h6 : vel σ ![1, τ / 2] ≠ 0 := fun h ↦ by
    rw [vel_half hτ] at h
    have := congrFun h 1
    simp at this
    simp [this] at hτ
  obtain ⟨a, ha⟩ := exists_trajectoryCoorientation (M := M) hx.1 hD hτ ⟨one_pos, le_rfl⟩
    (by simpa using h1) h4.2 h5 (by simp [dx, vel_zero]) h6
  refine ⟨a, ha.trans ?_⟩
  rw [vel_half hτ, show ![0, 3 / 10 * τ] 0 * ![(1 : ℝ), 0] 1 - ![0, 3 / 10 * τ] 1 *
    ![(1 : ℝ), 0] 0 = 3 / 10 * -τ by simp, sign_mul, sign_pos (by norm_num), one_mul]

end Trajectories

section Data

variable {σ : ℝ}

/-- The signs of the trajectories from the saddles to the minima. -/
def signs : Fin 4 → Fin 4 → ℤ := ![![0, 0, 1, 1], ![0, 0, -1, 1], 0, 0]

/-- Normal frames on all trajectories between critical points of consecutive indices. -/
theorem exists_coorientation_fiber (hσ : σ ^ 2 = 1) {p q x : Tot} {i j : Fin 4}
    (hp : (⟨σ, crit i⟩ : Tot) = p) (hq : (⟨σ, crit j⟩ : Tot) = q) (h : codimA i = codimA j + 1)
    (hx : x ∈ descendingManifold ξ {p} ∩ ascendingManifold ξ {q} ∩ f ⁻¹' {level i}) :
    ∃ a : TrajectoryCoorientation ξ σ x {p} {q} (detForm (eqD i (σ, x.2) ∘L inr))
      (detForm (eqA j (σ, x.2) ∘L inr)), a.sign or2 = signs i j := by
  subst hp hq
  match i, j with
  | 0, 2 => exact exists_coorientation_p hσ (one_pow 2) hx
  | 0, 3 => exact exists_coorientation_p hσ (by norm_num) hx
  | 1, 2 =>
    obtain ⟨a, ha⟩ := exists_coorientation_q (M := eqA 2 (σ, x.2) ∘L inr) (one_pow 2) hx
    exact ⟨a, ha.trans (by simp [signs])⟩
  | 1, 3 =>
    obtain ⟨a, ha⟩ := exists_coorientation_q (M := eqA 3 (σ, x.2) ∘L inr) (by norm_num) hx
    exact ⟨a, ha.trans (by simp [signs])⟩
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => exact absurd h (by decide)
  | 2, _ | 3, _ => exact absurd h.symm (Nat.succ_ne_zero _)

/-- The critical points in the fibre over `σ`. -/
def critIn (σ : ℝ) : Finset Tot :=
  Finset.univ.map ⟨fun i ↦ ⟨σ, crit i⟩, fun _ _ h ↦ crit_injective (congrArg (fun z : Tot ↦ z.2) h)⟩

/-- The critical points in a fibre. -/
theorem mem_critIn {x : Tot} : x ∈ critIn σ ↔ ∃ i, (⟨σ, crit i⟩ : Tot) = x := by
  simp only [critIn, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

/-- A critical point in terms of its number. -/
theorem eq_of_mem_critIn {x : Tot} (hx : x ∈ critIn σ) : (⟨σ, crit (num x.2)⟩ : Tot) = x := by
  obtain ⟨i, rfl⟩ := mem_critIn.1 hx
  rw [num_crit]

/-- The index of a critical point in terms of its number. -/
theorem morseIndex_of_mem {x : Tot} (hx : x ∈ critIn σ) :
    morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep f σ) (trivializationCoord x) = codimA (num x.2) := by
  obtain ⟨i, rfl⟩ := mem_critIn.1 hx
  rw [num_crit]
  exact morseIndex_fiberRep σ i

/-- Critical points of consecutive indices in terms of their numbers. -/
theorem codimA_num {p q : Tot} (hp : p ∈ critIn σ) (hq : q ∈ critIn σ)
    (h : morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep f σ) (trivializationCoord p) =
      morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep f σ) (trivializationCoord q) + 1) :
    codimA (num p.2) = codimA (num q.2) + 1 := by
  rwa [morseIndex_of_mem hp, morseIndex_of_mem hq] at h

/-- The choices behind the Morse complex of the fibre over `σ = 1` and over `σ = -1`. -/
def morseData (hσ : σ ^ 2 = 1) : MorseComplexData f ξ σ where
  crit := critIn σ
  mem_crit x := by
    rw [mem_critIn, mem_fiberwiseCriticalSet_iff]
    exact ⟨by rintro ⟨i, rfl⟩; exact ⟨rfl, i, rfl⟩, fun ⟨h, i, hi⟩ ↦ ⟨i, HandleSlide.ext h.symm hi⟩⟩
  level x := level (num x.2)
  level_lt x hx := by
    obtain ⟨i, rfl⟩ := mem_critIn.1 hx
    rw [num_crit]
    refine ⟨(level_lt i).1, fun y hy ↦ ?_⟩
    obtain ⟨j, rfl⟩ := mem_critIn.1 hy
    exact (level_lt i).2 j
  orientation := or2
  codimD x := codimD (num x.2)
  codimA x := codimA (num x.2)
  codim_add _ _ := codim_add _
  coD x w := detForm (eqD (num x.2) (σ, w) ∘L inr)
  coA x w := detForm (eqA (num x.2) (σ, w) ∘L inr)
  isCoorientationD x hx := by
    have := isCoorientationAlong_eqD σ (num x.2)
    rwa [eq_of_mem_critIn hx] at this
  isCoorientationA x hx := by
    have := isCoorientationAlong_eqA σ (num x.2)
    rwa [eq_of_mem_critIn hx] at this
  normalised x hx := pos_append (congrArg (fun z : Tot ↦ z.2) (eq_of_mem_critIn hx)).symm
    (singleton_subset_iff.2 rfl) _
  coorientation p hp q hq h x hx := (exists_coorientation_fiber hσ (eq_of_mem_critIn hp)
    (eq_of_mem_critIn hq) (codimA_num hp hq h) hx).choose

/-- The choices behind the Morse complexes are the restrictions of those behind the signs. -/
theorem isRestrictionAt (hσ : σ ^ 2 = 1) : IsRestrictionAt (morseData hσ) signData σ := by
  refine ⟨abs_le.1 ((sq_le_one_iff_abs_le_one σ).1 hσ.le), rfl, rfl, fun x hx S hS hxS ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_critIn.1 hx
  obtain ⟨j, rfl⟩ := isCriticalLocus_iff.1 hS
  obtain rfl : i = j := crit_injective hxS
  have key {k l : Fin 4} (h : l = k) (w : Fin 2 → ℝ) : (∃ e : codimD l = codimD k, ∀ u,
      SignType.sign (detForm (eqD k (σ, w) ∘L inr) u) =
        SignType.sign (detForm (eqD l (σ, w)) fun j ↦ (0, u (Fin.cast e j)))) ∧
      ∃ e : codimA l = codimA k, ∀ u, SignType.sign (detForm (eqA k (σ, w) ∘L inr) u) =
        SignType.sign (detForm (eqA l (σ, w)) fun j ↦ (0, u (Fin.cast e j))) := by
    subst h
    exact ⟨⟨rfl, fun u ↦ rfl⟩, rfl, fun u ↦ rfl⟩
  exact key ((idx_locus i).trans (num_crit i).symm) (crit i)

/-- The sign of a trajectory. -/
theorem sign_coorientation (hσ : σ ^ 2 = 1) {p q x : Tot} (hp hq h hx) :
    ((morseData hσ).coorientation p hp q hq h x hx).sign or2 = signs (num p.2) (num q.2) :=
  (exists_coorientation_fiber hσ (eq_of_mem_critIn hp) (eq_of_mem_critIn hq) (codimA_num hp hq h)
    hx).choose_spec

/-- The number of trajectories between two critical points if there is at most one. -/
theorem incidence_eq (hσ : σ ^ 2 = 1) {i j : Fin 4} (h : codimA i = codimA j + 1) {x : Tot}
    {P : Prop} [Decidable P] (hx : ∀ y, y ∈ descendingManifold ξ {(⟨σ, crit i⟩ : Tot)} ∩
      ascendingManifold ξ {(⟨σ, crit j⟩ : Tot)} ∩ f ⁻¹' {level i} ↔ y = x ∧ P) :
    (morseData hσ).incidence ⟨σ, crit i⟩ ⟨σ, crit j⟩ = if P then signs i j else 0 := by
  have hl : (morseData hσ).level ⟨σ, crit i⟩ = level i := congrArg level (num_crit i)
  have hs : descendingManifold ξ {(⟨σ, crit i⟩ : Tot)} ∩ ascendingManifold ξ {(⟨σ, crit j⟩ : Tot)} ∩
      f ⁻¹' {(morseData hσ).level ⟨σ, crit i⟩} = {y | y = x ∧ P} := by
    rw [hl]
    exact Set.ext hx
  rw [MorseComplexData.incidence, hs]
  split_ifs with hP
  · have hx' : x ∈ descendingManifold ξ {(⟨σ, crit i⟩ : Tot)} ∩
        ascendingManifold ξ {(⟨σ, crit j⟩ : Tot)} ∩ f ⁻¹' {(morseData hσ).level ⟨σ, crit i⟩} :=
      hs.ge ⟨rfl, hP⟩
    have hi : (⟨σ, crit i⟩ : Tot) ∈ critIn σ := mem_critIn.2 ⟨i, rfl⟩
    have hj : (⟨σ, crit j⟩ : Tot) ∈ critIn σ := mem_critIn.2 ⟨j, rfl⟩
    have e : {y | y = x ∧ P} = {x} := by simp [hP]
    have h' := (morseIndex_fiberRep σ i).trans
      (h.trans (congrArg (· + 1) (morseIndex_fiberRep σ j).symm))
    rw [e, finsum_mem_singleton]
    refine (dif_pos ⟨hi, hj, h', hx'⟩).trans ((sign_coorientation hσ hi hj h' hx').trans ?_)
    rw [num_crit, num_crit]
  · simp [hP]

open scoped Classical in
/-- One trajectory leads from `p` to the minimum on its side. -/
theorem incidence_p (hσ : σ ^ 2 = 1) {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    (morseData hσ).incidence ⟨σ, crit 0⟩ ⟨σ, crit j⟩ = if crit j 1 = σ then 1 else 0 := by
  rcases hj with rfl | rfl
  · exact incidence_eq hσ (P := (1 : ℝ) = σ) rfl fun _ ↦ mem_crossings_p hσ (one_pow 2)
  · exact incidence_eq hσ (P := (-1 : ℝ) = σ) rfl fun _ ↦ mem_crossings_p hσ (by norm_num)

/-- One trajectory leads from `q` to each minimum. -/
theorem incidence_q (hσ : σ ^ 2 = 1) {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    (morseData hσ).incidence ⟨σ, crit 1⟩ ⟨σ, crit j⟩ = signs 1 j := by
  have h (y : Tot) : y ∈ descendingManifold ξ {(⟨σ, crit 1⟩ : Tot)} ∩
      ascendingManifold ξ {(⟨σ, crit j⟩ : Tot)} ∩ f ⁻¹' {level 1} ↔
        y = ⟨σ, ![1, crit j 1 / 2]⟩ ∧ True := by
    rw [and_true]
    rcases hj with rfl | rfl
    exacts [mem_crossings_q (one_pow 2), mem_crossings_q (by norm_num)]
  refine (incidence_eq hσ ?_ h).trans (if_pos trivial)
  rcases hj with rfl | rfl <;> rfl

end Data

end ComplementaryLemmas.ZPath.SlideComplex

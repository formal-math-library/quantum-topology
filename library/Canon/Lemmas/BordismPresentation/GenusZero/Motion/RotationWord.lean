/-
Disc motions along paths of configurations are words in the half twists of neighbouring holes.
-/
import Canon.Lemmas.Braid.DiscMotion.Generation
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.DiscMotion

/-!
# Motions of the holes and rotation words

The configurations of `k` points of the unit disc are put into the model disc by a radial map
which carries the standard configurations to the hole centres.  A disc motion along a rotation
path ends at the half twist of two neighbouring holes or at its inverse, and every path between
standard configurations is homotopic to a product of rotation paths.  So every motion of the holes
between permutations of their centres is isotopic, translating small discs, to a word in the half
twists of neighbours.

## Main definitions

* `BordismPresentation.GenusZero.radialStretch`, `configPoints`: configurations in the model.

## Main results

* `BordismPresentation.GenusZero.exists_isDiscMotion_rotPath`: motions along rotation paths.
* `BordismPresentation.GenusZero.exists_mem_closure_of_discMotion`: every motion is a word.
-/

open Set Metric Function unitInterval Homeomorph Surface Braid

noncomputable section

namespace BordismPresentation.GenusZero

/-! ### Configurations in the model -/

/-- The radial map which is the identity up to radius `a` and has slope `l` from there on. -/
def radialStretch (a l : ℝ) (z : ℂ) : ℂ :=
  (l + (1 - l) * a / max a ‖z‖) • z

/-- A stretch fixes the disc of radius `a`. -/
theorem radialStretch_of_le {a l : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≤ a) :
    radialStretch a l z = z := by
  rw [radialStretch, max_eq_left hz, mul_div_assoc, div_self ha.ne', mul_one, add_sub_cancel,
    one_smul]

/-- From radius `a` on the norm grows with slope `l`. -/
theorem norm_radialStretch {a l : ℝ} (ha : 0 < a) (hl : 0 < l) {z : ℂ} (hz : a ≤ ‖z‖) :
    ‖radialStretch a l z‖ = l * ‖z‖ + (1 - l) * a := by
  have hn : 0 < ‖z‖ := ha.trans_le hz
  rw [radialStretch, max_eq_right hz, norm_smul, Real.norm_of_nonneg, add_mul,
    div_mul_cancel₀ _ hn.ne']
  rw [← mul_nonneg_iff_left_nonneg_of_pos hn, add_mul, div_mul_cancel₀ _ hn.ne']
  nlinarith [mul_le_mul_of_nonneg_left hz hl.le]

/-- Stretches compose by multiplying the slopes. -/
theorem radialStretch_radialStretch {a l m : ℝ} (ha : 0 < a) (hl : 0 < l) (z : ℂ) :
    radialStretch a m (radialStretch a l z) = radialStretch a (m * l) z := by
  rcases le_total ‖z‖ a with hz | hz
  · rw [radialStretch_of_le ha hz, radialStretch_of_le ha hz, radialStretch_of_le ha hz]
  · have hn := norm_radialStretch ha hl hz
    have hw : a ≤ ‖radialStretch a l z‖ := by
      rw [hn]
      nlinarith [mul_le_mul_of_nonneg_left hz hl.le]
    rw [radialStretch, max_eq_right hw, hn, radialStretch, max_eq_right hz, smul_smul,
      radialStretch, max_eq_right hz]
    congr 1
    have h1 : ‖z‖ ≠ 0 := (ha.trans_le hz).ne'
    rw [show l + (1 - l) * a / ‖z‖ = (l * ‖z‖ + (1 - l) * a) / ‖z‖ by field_simp]
    have h2 : l * ‖z‖ + (1 - l) * a ≠ 0 := by linarith
    rw [add_mul, div_mul_div_cancel₀ h2]
    field_simp
    ring

/-- A stretch is continuous. -/
theorem continuous_radialStretch {a : ℝ} (ha : 0 < a) (l : ℝ) :
    Continuous (radialStretch a l) := by
  unfold radialStretch
  exact (continuous_const.add (continuous_const.div (continuous_const.max continuous_norm)
    fun _ => (ha.trans_le (le_max_left _ _)).ne')).smul continuous_id

/-- The points of the model of a configuration of the unit disc. -/
def configPoints (k : ℕ) (x : DiscConf k) (i : Fin k) : ℂ :=
  radialStretch (k - 1) ((nodeRadius k - (k - 1)) / 2) (((k + 1 : ℝ) : ℂ) * x.1 i)

variable {k : ℕ}

/-- The stretched region begins at a positive radius. -/
theorem natCast_sub_one_pos (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) - 1 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- The slope of the stretch of configurations is positive. -/
theorem configSlope_pos (hk : 2 ≤ k) : 0 < (nodeRadius k - ((k : ℝ) - 1)) / 2 := by
  linarith [sub_le_nodeRadius hk]

/-- The points of a configuration depend continuously on it. -/
theorem continuous_configPoints (hk : 2 ≤ k) : Continuous (configPoints k) :=
  continuous_pi fun i => (continuous_radialStretch (natCast_sub_one_pos hk) _).comp
    (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))

/-- The points of a configuration lie inside the outer circle. -/
theorem norm_configPoints_lt (hk : 2 ≤ k) (x : DiscConf k) (i : Fin k) :
    ‖configPoints k x i‖ < nodeRadius k := by
  set z := ((k + 1 : ℝ) : ℂ) * x.1 i with hz
  have hz1 : ‖z‖ < k + 1 := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_right (by positivity) (x.2.2 i)
  rw [configPoints, ← hz]
  rcases le_total ‖z‖ ((k : ℝ) - 1) with h | h
  · rw [radialStretch_of_le (natCast_sub_one_pos hk) h]
    linarith [sub_le_nodeRadius hk]
  · rw [norm_radialStretch (natCast_sub_one_pos hk) (configSlope_pos hk) h]
    nlinarith [mul_lt_mul_of_pos_left hz1 (configSlope_pos hk)]

/-- A stretch is injective. -/
theorem radialStretch_injective {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    Injective (radialStretch a l) := fun z w h => by
  have := congrArg (radialStretch a l⁻¹) h
  rw [radialStretch_radialStretch ha hl, radialStretch_radialStretch ha hl,
    inv_mul_cancel₀ hl.ne'] at this
  simpa [radialStretch] using this

/-- The points of a configuration are distinct. -/
theorem configPoints_injective (hk : 2 ≤ k) (x : DiscConf k) : Injective (configPoints k x) :=
  fun _ _ h => x.2.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity))
    (radialStretch_injective (natCast_sub_one_pos hk) (configSlope_pos hk) h))

/-- Configurations near the origin are only scaled. -/
theorem configPoints_of_le (hk : 2 ≤ k) {x : DiscConf k} {i : Fin k}
    (h : ‖((k + 1 : ℝ) : ℂ) * x.1 i‖ ≤ k - 1) :
    configPoints k x i = ((k + 1 : ℝ) : ℂ) * x.1 i :=
  radialStretch_of_le (natCast_sub_one_pos hk) h

/-- The scaled standard punctures are the hole centres. -/
theorem succ_mul_standardCoord (j : ℕ) :
    ((k + 1 : ℝ) : ℂ) * (standardCoord k j : ℂ) = holeCentre k j := by
  rw [standardCoord, holeCentre, ← Complex.ofReal_mul, mul_div_cancel₀ _ (by positivity)]

/-- The standard configurations give permutations of the hole centres. -/
theorem configPoints_stdConf (hk : 2 ≤ k) (α : Equiv.Perm (Fin k)) (i : Fin k) :
    configPoints k (stdConf k α) i = holePoint k (α i) := by
  rw [configPoints_of_le hk] <;> rw [stdConf_apply, succ_mul_standardCoord]
  · rfl
  · exact norm_holeCentre_le (α i).2

/-- A continuous path of distinct points of the model comes from a path of configurations. -/
theorem exists_path_configPoints (hk : 2 ≤ k) {c : I → Fin k → ℂ} (hc : Continuous c)
    (hinj : ∀ t, Injective (c t)) (hin : ∀ t i, ‖c t i‖ < nodeRadius k) {α β : Equiv.Perm (Fin k)}
    (h0 : ∀ i, c 0 i = holePoint k (α i)) (h1 : ∀ i, c 1 i = holePoint k (β i)) :
    ∃ γ : Path (stdConf k α) (stdConf k β), ∀ t i, configPoints k (γ t) i = c t i := by
  set a : ℝ := (k : ℝ) - 1 with ha
  set l : ℝ := (nodeRadius k - a) / 2 with hl
  have ha0 : 0 < a := natCast_sub_one_pos hk
  have hl0 : 0 < l := configSlope_pos hk
  set f : ℂ → ℂ := fun w => radialStretch a l⁻¹ w / ((k + 1 : ℝ) : ℂ) with hf
  have hne : ((k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hfinj : Injective f := fun z w h =>
    radialStretch_injective ha0 (inv_pos.2 hl0) ((div_left_inj' hne).1 h)
  have hflt : ∀ w, ‖w‖ < nodeRadius k → ‖f w‖ < 1 := fun w hw => by
    rw [hf, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_one (by positivity)]
    rcases le_total ‖w‖ a with h | h
    · rw [radialStretch_of_le ha0 h]
      linarith
    · rw [norm_radialStretch ha0 (inv_pos.2 hl0) h]
      have : l⁻¹ * (nodeRadius k - a) = 2 := by
        rw [show nodeRadius k - a = 2 * l by rw [hl]; ring]
        field_simp
      nlinarith [mul_lt_mul_of_pos_left hw (inv_pos.2 hl0)]
  have hback : ∀ w, radialStretch a l (((k + 1 : ℝ) : ℂ) * f w) = w := fun w => by
    rw [hf, mul_div_cancel₀ _ hne, radialStretch_radialStretch ha0 (inv_pos.2 hl0),
      mul_inv_cancel₀ hl0.ne']
    simp [radialStretch]
  let x : I → DiscConf k := fun t =>
    ⟨f ∘ c t, hfinj.comp (hinj t), fun i => hflt _ (hin t i)⟩
  have hx : Continuous x := Continuous.subtype_mk (continuous_pi fun i =>
    (((continuous_radialStretch ha0 _).comp ((continuous_apply i).comp hc)).div_const _)) _
  have key : ∀ t α', (∀ i, c t i = holePoint k (α' i)) → x t = stdConf k α' := fun t α' h =>
    Subtype.ext (funext fun i => by
      show f (c t i) = _
      rw [h i, stdConf_apply, hf, holePoint]
      show radialStretch a l⁻¹ (holeCentre k (α' i)) / _ = _
      rw [radialStretch_of_le ha0 (norm_holeCentre_le (α' i).2), ← succ_mul_standardCoord,
        mul_div_cancel_left₀ _ hne])
  exact ⟨⟨⟨x, hx⟩, key 0 α h0, key 1 β h1⟩, fun t i => hback _⟩

/-! ### Motions along rotation paths -/

/-- The half twist of neighbouring holes, turned only through `π s`. -/
def partialTwist (k i : ℕ) (s : ℝ) : ℂ ≃ₜ ℂ :=
  ((Planar.turnHomeo (holeCentre k (i + 1)) (-Real.pi * s) (1 / 2) (3 / 5)).trans
    (Planar.turnHomeo (holeCentre k i) (-Real.pi * s) (1 / 2) (3 / 5))).trans
      (Planar.turnHomeo (nodeCentre k i 2) (Real.pi * s) (8 / 5) (7 / 4))

/-- A partial half twist as three turns. -/
theorem partialTwist_apply (k i : ℕ) (s : ℝ) (z : ℂ) :
    partialTwist k i s z = Planar.turn (nodeCentre k i 2) (Real.pi * s) (8 / 5) (7 / 4)
      (Planar.turn (holeCentre k i) (-Real.pi * s) (1 / 2) (3 / 5)
        (Planar.turn (holeCentre k (i + 1)) (-Real.pi * s) (1 / 2) (3 / 5) z)) :=
  rfl

/-- At time zero the partial half twist is the identity. -/
theorem partialTwist_zero (k i : ℕ) : partialTwist k i 0 = 1 :=
  Homeomorph.ext fun z => by simp [partialTwist_apply, Planar.turn]

/-- At time one it is the half twist. -/
theorem partialTwist_one (k i : ℕ) : partialTwist k i 1 = adjacentTwist k i := by
  rw [partialTwist, adjacentTwist, mul_one, mul_one]

/-- The partial half twists form a continuous family. -/
theorem continuous_partialTwist (k i : ℕ) :
    Continuous fun q : I × ℂ => partialTwist k i q.1 q.2 := by
  simp only [partialTwist_apply, Planar.turn]
  have h₁ := Planar.continuous_profile (1 / 2) (3 / 5)
  have h₂ := Planar.continuous_profile (8 / 5) (7 / 4)
  fun_prop

/-- The middle of two neighbouring holes lies within `k - 2` of the origin. -/
theorem norm_nodeCentre_two_le {i : ℕ} (hi : i + 1 < k) :
    ‖nodeCentre k i 2‖ ≤ (k : ℝ) - 2 := by
  rw [nodeCentre, Complex.norm_real, Real.norm_eq_abs]
  have h : (i : ℝ) + 2 ≤ k := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := by positivity
  push_cast
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The partial half twists fix the outside of the model. -/
theorem partialTwist_apply_of_le {i : ℕ} (hi : i + 1 < k) (s : ℝ) {z : ℂ}
    (hz : nodeRadius k ≤ ‖z‖) : partialTwist k i s z = z := by
  have hR := sub_le_nodeRadius (k := k) (by omega)
  have hfar : ∀ l < k, 3 / 5 ≤ ‖z - holeCentre k l‖ := fun l hl => by
    linarith [norm_holeCentre_le (k := k) hl, norm_sub_norm_le z (holeCentre k l)]
  rw [partialTwist_apply, Planar.turn_of_ge (by norm_num) (hfar _ hi),
    Planar.turn_of_ge (by norm_num) (hfar _ (by omega)), Planar.turn_of_ge (by norm_num) ?_]
  linarith [norm_nodeCentre_two_le hi, norm_sub_norm_le z (nodeCentre k i 2)]

/-- The scaled place of a point of a rotation, and the translation of its disc. -/
theorem partialTwist_disc (i : Fin (k - 1)) (s : ℝ) (j : Fin k) :
    ‖((k + 1 : ℝ) : ℂ) * rotPoint k i true j s‖ ≤ k - 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 / 2 →
      partialTwist k i s (holeCentre k j + w) =
        ((k + 1 : ℝ) : ℂ) * rotPoint k i true j s + w := by
  have hi : (i : ℕ) + 1 < k := by omega
  have hn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < 2 / ((k : ℝ) + 1) := by positivity
  set M := nodeCentre k i 2 with hM
  have hmid : ((k + 1 : ℝ) : ℂ) * (standardMid k i : ℂ) = M := by
    rw [hM, nodeCentre, standardMid, ← Complex.ofReal_mul, mul_div_cancel₀ _ hn.ne']
    norm_num
  have hc0 : holeCentre k i = M - 1 := by rw [hM, nodeCentre_two]; ring
  have hc1 : holeCentre k (i + 1) = M + 1 := by rw [hM, holeCentre_succ, nodeCentre_two]; ring
  set e := Complex.exp ((Real.pi * s : ℝ) * Complex.I) with he
  have hinv : e * Complex.exp ((-Real.pi * s : ℝ) * Complex.I) = 1 := by
    rw [he, ← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  have hnorm : ∀ r : ℝ, ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have far : ∀ {l : ℕ} {w : ℂ}, ‖w - holeCentre k j‖ ≤ 1 / 2 → l ≠ j →
      3 / 5 ≤ ‖w - holeCentre k l‖ := fun {l w} hw hl => by
    have h1 := two_le_norm_holeCentre_sub (k := k) hl
    have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k l) w (holeCentre k j)
    rw [norm_sub_rev (holeCentre k l) w] at h2
    linarith
  by_cases hj : (j : ℕ) = i ∨ (j : ℕ) = i + 1
  · obtain ⟨ε, hε, hcj⟩ : ∃ ε : ℂ, ‖ε‖ = 1 ∧ holeCentre k j = M + ε := by
      rcases hj with h | h <;> rw [h]
      · exact ⟨-1, by simp, by rw [hc0]; ring⟩
      · exact ⟨1, by simp, hc1⟩
    have hpt : ((k + 1 : ℝ) : ℂ) * rotPoint k i true j s = M + ε * e := by
      have hclose : ‖(standardCoord k j : ℂ) - (standardMid k i : ℂ)‖ ≤
          2 / ((k : ℝ) + 1) / 2 := by
        rw [norm_standardCoord_sub_standardMid, div_right_comm, div_le_div_iff_of_pos_right hn]
        rcases hj with h | h <;> rw [h] <;> push_cast <;> norm_num
      rw [rotPoint, cond_true, DiscTwist.rotate_of_le_half hρ _ hclose, mul_add, ← mul_assoc,
        mul_sub, succ_mul_standardCoord, hmid, hcj, add_sub_cancel_left, he]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [hpt]
      have := norm_add_le M (ε * e)
      rw [norm_mul, hε, he, hnorm, mul_one] at this
      linarith [norm_nodeCentre_two_le hi]
    · rw [hpt, partialTwist_apply]
      have hw' : ‖holeCentre k j + w - holeCentre k j‖ ≤ 1 / 2 := by rwa [add_sub_cancel_left]
      set w' := w * Complex.exp ((-Real.pi * s : ℝ) * Complex.I) with hw1
      have h2 : ‖holeCentre k j + w' - holeCentre k j‖ ≤ 1 / 2 := by
        rw [add_sub_cancel_left, hw1, norm_mul, hnorm, mul_one]
        exact hw
      have hsmall : Planar.turn (holeCentre k i) (-Real.pi * s) (1 / 2) (3 / 5)
          (Planar.turn (holeCentre k (i + 1)) (-Real.pi * s) (1 / 2) (3 / 5)
            (holeCentre k j + w)) = holeCentre k j + w' := by
        rcases hj with h | h
        · rw [Planar.turn_of_ge (by norm_num) (far hw' (by omega)), ← h,
            Planar.turn_of_le (by norm_num) hw', add_sub_cancel_left]
        · rw [← h, Planar.turn_of_le (by norm_num) hw', add_sub_cancel_left,
            Planar.turn_of_ge (by norm_num) (far h2 (by omega))]
      rw [hsmall, ← hM, Planar.turn_of_le (by norm_num) ?_]
      · rw [hcj, hw1, show M + ε + w * Complex.exp ((-Real.pi * s : ℝ) * Complex.I) - M =
          ε + w * Complex.exp ((-Real.pi * s : ℝ) * Complex.I) by ring, ← he, add_mul, mul_assoc,
          mul_comm (Complex.exp _) e, hinv, mul_one]
        ring
      · rw [hcj, show M + ε + w' - M = ε + w' by ring]
        rw [add_sub_cancel_left] at h2
        linarith [norm_add_le ε w']
  · rw [not_or] at hj
    have hpt : ((k + 1 : ℝ) : ℂ) * rotPoint k i true j s = holeCentre k j := by
      rw [rotPoint, rotate_standardCoord_of_ne k hj.1 hj.2 hρ (two_div_le_three_div k),
        succ_mul_standardCoord]
    refine ⟨by rw [hpt]; exact norm_holeCentre_le j.2, fun w hw => ?_⟩
    have hw' : ‖holeCentre k j + w - holeCentre k j‖ ≤ 1 / 2 := by rwa [add_sub_cancel_left]
    rw [hpt, partialTwist_apply, Planar.turn_of_ge (by norm_num) (far hw' (Ne.symm hj.2)),
      Planar.turn_of_ge (by norm_num) (far hw' (Ne.symm hj.1)),
      Planar.turn_of_ge (by norm_num) ?_]
    have h3 : 3 ≤ ‖holeCentre k j - nodeCentre k i 2‖ := by
      rw [holeCentre, nodeCentre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      push_cast
      rcases Nat.lt_or_gt_of_ne hj.1 with h | h
      · have h' : (j : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
      · have h' : ((i : ℕ) : ℝ) + 2 ≤ j := by exact_mod_cast (show (i : ℕ) + 2 ≤ j by omega)
        exact le_trans (by linarith) (le_abs_self _)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k j) (holeCentre k j + w)
      (nodeCentre k i 2)
    rw [sub_add_cancel_left, norm_neg] at h4
    linarith

/-- A rotation run backwards from the exchanged place is the opposite rotation. -/
theorem rotPoint_false (i : Fin (k - 1)) (j : Fin k) (t : ℝ) :
    rotPoint k i false j t = rotPoint k i true (BraidGroup.adjSwap k i j) (1 - t) := by
  conv_rhs => rw [rotPoint, ← rotPoint_one k i false j]
  simp only [rotPoint, cond_true, cond_false, DiscTwist.rotate_rotate]
  congr 1
  ring

/-- The partial half twists are a motion along a rotation path. -/
theorem isDiscMotion_partialTwist (hk : 2 ≤ k) (i : Fin (k - 1)) (α : Equiv.Perm (Fin k)) :
    IsDiscMotion (nodeRadius k) (1 / 2) (fun t => configPoints k (rotPath k i true α t))
      fun t => partialTwist k i t where
  continuous := continuous_partialTwist k i
  zero := partialTwist_zero k i
  outside t _ hz := partialTwist_apply_of_le (by omega) t hz
  disc t l w hw := by
    have h := partialTwist_disc i t (α l)
    have e := rotPath_apply k i true α t l
    rw [(rotPath k i true α).source, configPoints_stdConf hk, configPoints_of_le hk
      (by rw [e]; exact h.1), e]
    exact h.2 w hw

/-- A motion along a rotation path with the labels in standard order ends at the half twist of
two neighbouring holes or at its inverse. -/
theorem exists_isDiscMotion_rotPath (hk : 2 ≤ k) (i : Fin (k - 1)) (b : Bool)
    (α : Equiv.Perm (Fin k)) :
    ∃ A, IsDiscMotion (nodeRadius k) (1 / 2) (fun t => configPoints k (rotPath k i b α t)) A ∧
      A 1 ∈ Subgroup.closure (elementaryHomeos k) := by
  have hi : (i : ℕ) + 1 < k := by omega
  have hel : adjacentTwist k i ∈ Subgroup.closure (elementaryHomeos k) :=
    Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩)
  have hP : ∀ (j : Fin k) (s : ℝ) (x : DiscConf k) (l : Fin k), x.1 l = rotPoint k i true j s →
      configPoints k x l = ((k + 1 : ℝ) : ℂ) * rotPoint k i true j s := fun j s x l h => by
    rw [configPoints_of_le hk, h]
    rw [h]
    exact (partialTwist_disc i s j).1
  have h0 : ∀ l, configPoints k (rotPath k i b α 0) l = holeCentre k (α l) := fun l => by
    rw [(rotPath k i b α).source, configPoints_stdConf hk]
    rfl
  cases b with
  | true =>
    refine ⟨_, isDiscMotion_partialTwist hk i α, ?_⟩
    show partialTwist k i ((1 : I) : ℝ) ∈ _
    rw [Icc.coe_one, partialTwist_one]
    exact hel
  | false =>
    refine ⟨fun t => partialTwist k i ((σ t : I) : ℝ) * (partialTwist k i 1)⁻¹, ⟨?_, ?_,
      fun t z hz => ?_, fun t l w hw => ?_⟩, ?_⟩
    · simp only [Homeomorph.mul_apply]
      exact Continuous.comp (g := fun q : I × ℂ => partialTwist k i q.1 q.2)
        (f := fun q : I × ℂ => (σ q.1, (partialTwist k i 1)⁻¹ q.2)) (continuous_partialTwist k i)
        ((continuous_symm.comp continuous_fst).prodMk
          (((partialTwist k i 1)⁻¹).continuous.comp continuous_snd))
    · show partialTwist k i ((σ (0 : I) : I) : ℝ) * _ = 1
      rw [symm_zero, Icc.coe_one, mul_inv_cancel]
    · rw [Homeomorph.mul_apply]
      have : (partialTwist k i 1).symm z = z :=
        (partialTwist k i 1).symm_apply_eq.2 (partialTwist_apply_of_le hi 1 hz).symm
      rw [Homeomorph.inv_def, this, partialTwist_apply_of_le hi _ hz]
    · set j := BraidGroup.adjSwap k i (α l) with hj
      have e1 : partialTwist k i 1 (holeCentre k j + w) = holeCentre k (α l) + w := by
        rw [(partialTwist_disc i 1 j).2 w hw, rotPoint_one, succ_mul_standardCoord, hj,
          BraidGroup.adjSwap, Equiv.swap_apply_self]
      have e2 : (rotPath k i false α t).1 l = rotPoint k i true j (σ t) := by
        rw [rotPath_apply, rotPoint_false, coe_symm_eq]
      rw [h0, hP j (σ t) _ l e2, Homeomorph.mul_apply, ← e1, Homeomorph.inv_def,
        Homeomorph.symm_apply_apply]
      exact (partialTwist_disc i (σ t) j).2 w hw
    · show partialTwist k i ((σ (1 : I) : I) : ℝ) * _ ∈ _
      rw [symm_one, Icc.coe_zero, partialTwist_zero, one_mul, partialTwist_one]
      exact inv_mem hel

/-! ### Words -/

/-- A word in the elementary homeomorphisms translates the holes. -/
theorem mem_translatingGroup_of_mem_closure (hk : 2 ≤ k) {w : ℂ ≃ₜ ℂ}
    (hw : w ∈ Subgroup.closure (elementaryHomeos k)) :
    w ∈ translatingGroup (holePoint k) (nodeRadius k) (1 / 2) :=
  mem_translatingGroup_iff_isModelHomeo.2 (isModelHomeo_of_mem_closure hk hw)

/-- The points of a path of configurations move continuously. -/
theorem continuous_configPoints_path (hk : 2 ≤ k) {x y : DiscConf k} (γ : Path x y) :
    Continuous fun t => configPoints k (γ t) :=
  (continuous_configPoints hk).comp γ.continuous

/-- Motions along homotopic paths of configurations have isotopic ends. -/
theorem smallIsotopic_of_homotopic (hk : 2 ≤ k) {α β : Equiv.Perm (Fin k)}
    {γ γ' : Path (stdConf k α) (stdConf k β)} {d d' : ℝ} {F F' : I → ℂ ≃ₜ ℂ} (h : γ.Homotopic γ')
    (hd : 0 < d) (hd' : 0 < d')
    (hF : IsDiscMotion (nodeRadius k) d (fun t => configPoints k (γ t)) F)
    (hF' : IsDiscMotion (nodeRadius k) d' (fun t => configPoints k (γ' t)) F') :
    SmallIsotopic (holePoint k) (nodeRadius k) (F 1) (F' 1) := by
  obtain ⟨H⟩ := h
  refine IsDiscMotion.smallIsotopic_of_homotopy (p := holePoint k) (α := α) (β := β)
    (fun u t => configPoints k (H (u, t))) ((continuous_configPoints hk).comp H.continuous)
    (fun _ _ => configPoints_injective hk _) (fun _ _ => norm_configPoints_lt hk _)
    (fun u i => ?_) (fun u i => ?_) ?_ ?_ hd hd'
  · rw [H.source, configPoints_stdConf hk]
  · rw [H.target, configPoints_stdConf hk]
  · simpa using hF
  · simpa using hF'

/-- One motion after the other along one path of configurations after the other. -/
theorem exists_isDiscMotion_trans {x y z : DiscConf k} {γ : Path x y} {γ' : Path y z} {d : ℝ}
    {F F' : I → ℂ ≃ₜ ℂ} (hF : IsDiscMotion (nodeRadius k) d (fun t => configPoints k (γ t)) F)
    (hF' : IsDiscMotion (nodeRadius k) d (fun t => configPoints k (γ' t)) F') :
    ∃ G, IsDiscMotion (nodeRadius k) d (fun t => configPoints k (γ.trans γ' t)) G ∧
      G 1 = F' 1 * F 1 := by
  refine hF.trans hF' (by simp only [Path.source, Path.target]) (fun t ht => ?_) fun t ht => ?_
  · simp only [Path.trans_apply, dif_pos ht]
    congr 2
    exact (projIcc_of_mem _ _).symm
  · rcases eq_or_lt_of_le ht with e | e
    · have e2 : 2 * (t : ℝ) - 1 ≤ 0 := by linarith
      simp only [Path.trans_apply, dif_pos e.ge, projIcc_of_le_left _ e2]
      rw [show (⟨2 * (t : ℝ), _⟩ : I) = 1 from Subtype.ext (show 2 * (t : ℝ) = 1 by linarith)]
      simp
    · simp only [Path.trans_apply, dif_neg (not_le.2 e)]
      congr 2
      exact (projIcc_of_mem _ _).symm

/-- A motion along a path of configurations between standard ones is a word in the elementary
homeomorphisms, up to isotopy translating small discs. -/
theorem exists_mem_closure_of_path (hk : 2 ≤ k) {α β : Equiv.Perm (Fin k)}
    (γ : Path (stdConf k α) (stdConf k β)) {d : ℝ} {F : I → ℂ ≃ₜ ℂ} (hd : 0 < d)
    (hF : IsDiscMotion (nodeRadius k) d (fun t => configPoints k (γ t)) F) :
    ∃ w ∈ Subgroup.closure (elementaryHomeos k),
      SmallIsotopic (holePoint k) (nodeRadius k) (F 1) w := by
  suffices h : ∀ q, IsRotWord k α β q → ∀ γ' : Path (stdConf k α) (stdConf k β),
      Path.Homotopic.Quotient.mk γ' = q → ∀ (d : ℝ) (F : I → ℂ ≃ₜ ℂ), 0 < d →
      IsDiscMotion (nodeRadius k) d (fun t => configPoints k (γ' t)) F →
      ∃ w ∈ Subgroup.closure (elementaryHomeos k),
        SmallIsotopic (holePoint k) (nodeRadius k) (F 1) w from
    h _ (isRotWord_of_path k α β γ) γ rfl d F hd hF
  clear hF hd F d γ
  intro q hq
  induction hq with
  | refl α =>
    intro γ hγ d F hd hF
    refine ⟨1, one_mem _, smallIsotopic_of_homotopic hk (Path.Homotopic.Quotient.exact
      (hγ.trans (Path.Homotopic.Quotient.mk_refl _).symm)) hd one_pos hF (F' := fun _ => 1)
      ⟨continuous_snd, rfl, fun _ _ _ => rfl, fun t i w _ => ?_⟩⟩
    simp
  | cons α β i b q _ ih =>
    intro γ hγ d F hd hF
    induction q using Path.Homotopic.Quotient.ind with
    | mk γ' =>
      obtain ⟨A, hA, hA1⟩ := exists_isDiscMotion_rotPath hk i b α
      obtain ⟨δ, hδ, F', hF'⟩ := exists_isDiscMotion (continuous_configPoints_path hk γ')
        (fun t => configPoints_injective hk _) fun t => norm_configPoints_lt hk _
      obtain ⟨w, hw, hw'⟩ := ih γ' rfl δ F' hδ hF'
      have hmin : 0 < min δ (1 / 2) := lt_min hδ one_half_pos
      obtain ⟨G, hG, hG1⟩ :=
        exists_isDiscMotion_trans (hA.mono (min_le_right δ _)) (hF'.mono (min_le_left _ _))
      refine ⟨w * A 1, mul_mem hw hA1, (smallIsotopic_of_homotopic hk (Path.Homotopic.Quotient.exact
        (hγ.trans (Path.Homotopic.Quotient.mk_trans _ _).symm)) hd hmin hF hG).trans ?_⟩
      rw [hG1]
      exact hw'.mul (SmallIsotopic.refl one_half_pos (mem_translatingGroup_of_mem_closure hk hA1))

/-- **Motions are words.**  A disc motion along paths of the hole centres to a permutation of
them is a word in the elementary homeomorphisms, up to isotopy translating small discs. -/
theorem exists_mem_closure_of_discMotion (hk : 2 ≤ k) {c : I → Fin k → ℂ} {d : ℝ}
    {F : I → ℂ ≃ₜ ℂ} (hd : 0 < d) (hF : IsDiscMotion (nodeRadius k) d c F) (hc : Continuous c)
    (hinj : ∀ t, Injective (c t)) (hin : ∀ t i, ‖c t i‖ < nodeRadius k)
    {α β : Equiv.Perm (Fin k)} (h0 : ∀ i, c 0 i = holePoint k (α i))
    (h1 : ∀ i, c 1 i = holePoint k (β i)) :
    ∃ w ∈ Subgroup.closure (elementaryHomeos k),
      SmallIsotopic (holePoint k) (nodeRadius k) (F 1) w := by
  obtain ⟨γ, hγ⟩ := exists_path_configPoints hk hc hinj hin h0 h1
  refine exists_mem_closure_of_path hk γ hd ?_
  rwa [show (fun t => configPoints k (γ t)) = c from funext fun t => funext (hγ t)]

end BordismPresentation.GenusZero

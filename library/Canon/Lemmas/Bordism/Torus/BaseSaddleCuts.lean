import Canon.Lemmas.Bordism.Torus.BaseObject
import Canon.Lemmas.Bordism.Torus.SlabCuts
import Canon.Lemmas.Bordism.Torus.SlabComposite

/-!
# Saddles with other intervals

On `B × ℝ²`, coordinates `(x, y)`, the height of a half of the hyperboloid is `ε √d` for
`d = 1 + ε (x² - y²)`, an increasing function of the saddle `x² - 1/4 - y²`.  So a slab of it
round the critical value `ε` gives the cell of the saddle, up to paths.

## Main definitions

* `HigherBord.Torus.heightFun`: the height of a half, continued smoothly.

## Main results

* `HigherBord.Torus.piZero_mk_cell_height_eq_saddle`: the slab of the height is the saddle.
-/

noncomputable section

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord.Torus

/-- The square of the height over a point of the plane. -/
def heightSq (ε : ℝ) (q : Fin (1 + 1) → ℝ) : ℝ := 1 + ε * (q 0 ^ 2 - q 1 ^ 2)

/-- The height `ε √d`, continued smoothly by values `ε r`, `r ≤ 1/2`, to small `d`. -/
def heightFun (ε : ℝ) (q : Fin (1 + 1) → ℝ) : ℝ := ε * (√(liftPos (4 * heightSq ε q)) / 2)

/-- The square of the height is smooth. -/
theorem contDiff_heightSq (ε : ℝ) : ContDiff ℝ ∞ (heightSq ε) := by unfold heightSq; fun_prop

/-- The height is smooth. -/
theorem contDiff_heightFun (ε : ℝ) : ContDiff ℝ ∞ (heightFun ε) :=
  contDiff_const.mul ((contDiff_sqrt_liftPos.comp
    (contDiff_const.mul (contDiff_heightSq ε))).div_const 2)

/-- From `1/8` on the height is `ε √d`. -/
theorem heightFun_of_le (ε : ℝ) {q : Fin (1 + 1) → ℝ} (h : 1 / 8 ≤ heightSq ε q) :
    heightFun ε q = ε * √(heightSq ε q) := by
  rw [heightFun, liftPos_of_le (by linarith), Real.sqrt_mul (by norm_num),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- Up to `1/4` the height is at most `1/2` in absolute value. -/
theorem heightFun_le_half {ε : ℝ} {q : Fin (1 + 1) → ℝ} (h : heightSq ε q ≤ 1 / 4) :
    √(liftPos (4 * heightSq ε q)) / 2 ≤ 1 / 2 := by
  have h0 := Real.smoothTransition.nonneg (16 * (4 * heightSq ε q) - 1)
  have h1 := Real.smoothTransition.le_one (16 * (4 * heightSq ε q) - 1)
  have : √(liftPos (4 * heightSq ε q)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    unfold liftPos
    nlinarith
  linarith

/-- Between the height and the saddle, where the height squared exceeds `1/8`, the derivative is
a positive multiple of `(x, -y)`. -/
theorem exists_fderiv_height_lerp {ε : ℝ} (hε : ε ^ 2 = 1) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {q : Fin (1 + 1) → ℝ} (hq : 1 / 8 < heightSq ε q) :
    ∃ c > 0, ∀ u, fderiv ℝ (fun q => (1 - p) * heightFun ε q + p * saddleFun (q 0) (q 1)) q u =
      c * (q 0 * u 0 - q 1 * u 1) := by
  have hd : 0 < heightSq ε q := by linarith
  have hev : (fun q => (1 - p) * heightFun ε q + p * saddleFun (q 0) (q 1)) =ᶠ[𝓝 q]
      fun q => (1 - p) * (ε * √(heightSq ε q)) + p * (q 0 ^ 2 - q 1 ^ 2 - 1 / 4) := by
    filter_upwards [(isOpen_lt continuous_const (contDiff_heightSq ε).continuous).mem_nhds hq]
      with w hw
    rw [heightFun_of_le ε (le_of_lt hw), saddleFun_apply]
    ring
  let prj : Fin (1 + 1) → (Fin (1 + 1) → ℝ) →L[ℝ] ℝ := fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) j
  have hj : ∀ j, HasFDerivAt (fun w : Fin (1 + 1) → ℝ => w j ^ 2) ((2 * q j) • prj j) q :=
    fun j => by simpa [prj] using (hasFDerivAt_apply (𝕜 := ℝ) j q).pow 2
  have h2 : HasFDerivAt (fun w : Fin (1 + 1) → ℝ => w 0 ^ 2 - w 1 ^ 2)
      ((2 * q 0) • prj 0 - (2 * q 1) • prj 1) q := (hj 0).sub (hj 1)
  have h := ((((h2.const_mul ε).const_add 1).sqrt hd.ne').const_mul ε |>.const_mul (1 - p)).add
    ((h2.sub_const (1 / 4)).const_mul p)
  refine ⟨(1 - p) / √(heightSq ε q) + 2 * p, ?_, fun u => ?_⟩
  · rcases hp.1.eq_or_lt with rfl | hp0
    · simp [Real.sqrt_pos.2 hd]
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 hp.2) (Real.sqrt_nonneg _))
        (by linarith)
  · rw [hev.fderiv_eq, show fderiv ℝ (fun q : Fin (1 + 1) → ℝ =>
      (1 - p) * (ε * √(heightSq ε q)) + p * (q 0 ^ 2 - q 1 ^ 2 - 1 / 4)) q = _ from h.fderiv]
    have hs : √(heightSq ε q) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    simp only [prj, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    change (1 - p) * (ε * (1 / (2 * √(heightSq ε q)) * _)) + _ = _
    field_simp
    linear_combination ((1 - p) * (q 0 * u 0 - q 1 * u 1)) * hε

variable {κ : Type} [Fintype κ] {a : κ → ℕ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- Submersion on `B × ℝ²` of the first coordinate and of a function of the plane with a multiple
of `(x, -y)` as gradient. -/
theorem submersive_plane (N : StructuredSubset F E n (PlaneSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {T : (Fin (1 + 1) → ℝ) → ℝ}
    (hT : ContDiff ℝ ∞ T) {v : PlaneSpace a} (hv : v ∈ N.carrier) {c : ℝ} (hc : 0 < c)
    (hd : ∀ u, fderiv ℝ T v.2 u = c * (v.2 0 * u 0 - v.2 1 * u 1)) :
    (v.2 1 ≠ 0 → N.IsJointlySubmersiveAt (fun w : PlaneSpace a => w.2 0) (fun w => T w.2) v) ∧
      (v.2 ≠ 0 → N.IsSubmersiveAt (fun w : PlaneSpace a => T w.2) v) := by
  have hu : ∀ u : Fin (1 + 1) → ℝ, ((0, u) : PlaneSpace a) ∈ tangentSpace N.carrier v := fun u => by
    rw [hN] at hv ⊢
    exact (mem_tangentSpace_sphereProd hv.1).2 fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _
  have e₀ : ∀ u : PlaneSpace a, fderiv ℝ (fun w : PlaneSpace a => w.2 0) v u = u.2 0 := fun u => by
    rw [show fderiv ℝ (fun w : PlaneSpace a => w.2 0) v = _ from
      ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (1 + 1)) v.2).comp v hasFDerivAt_snd :
        HasFDerivAt (fun w : PlaneSpace a => w.2 0) _ v).fderiv]
    rfl
  have e₁ : ∀ u : PlaneSpace a, fderiv ℝ (fun w : PlaneSpace a => T w.2) v u =
      c * (v.2 0 * u.2 0 - v.2 1 * u.2 1) := fun u => by
    rw [show fderiv ℝ (fun w : PlaneSpace a => T w.2) v = _ from
      ((hT.differentiable (by simp) v.2).hasFDerivAt.comp v hasFDerivAt_snd).fderiv]
    exact hd u.2
  refine ⟨fun hy w => ⟨(0, ![w.1, (v.2 0 * w.1 - w.2 / c) / v.2 1]), hu _, ?_, ?_⟩,
    fun hne => ⟨(0, ![v.2 0, -v.2 1]), hu _, ?_⟩⟩
  · rw [e₀]; rfl
  · rw [e₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · rw [e₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine mul_ne_zero hc.ne' fun h => hne (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
      simp only [Pi.zero_apply] <;> nlinarith [sq_nonneg (v.2 0), sq_nonneg (v.2 1)]

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The levels `3ε/4` and `20ε`, in increasing order.  For `ε ≠ 0` the critical value `ε` of the
height lies between them. -/
def halfLevels (ε : ℝ) : Fin (1 + 1) →o ℝ :=
  Cuts.two (min (3 / 4 * ε) (20 * ε)) (max (3 / 4 * ε) (20 * ε)) min_le_max

/-- The critical value lies strictly between the two levels. -/
theorem mem_Ioo_halfLevels {ε : ℝ} (hε : ε ≠ 0) :
    ε ∈ Ioo (halfLevels ε 0) (halfLevels ε (Fin.last 1)) := by
  rw [halfLevels, Cuts.two_zero, Cuts.two_last, mem_Ioo, min_lt_iff, lt_max_iff]
  rcases hε.lt_or_gt with h | h
  · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
  · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩

/-- **The slab of the height of a half is the saddle**, up to paths. -/
theorem piZero_mk_cell_height_eq_saddle (N : StructuredSubset F E n (PlaneSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : N.Fits (pairMap (fun v : PlaneSpace a => v.2 0) fun v => heightFun ε v.2)
      (Cuts.around (Cuts.two (-30) 30 (by norm_num)) (halfLevels ε)
        (show (0 : ℝ) < 1 / 5 by norm_num)))
    (h' : N.Fits (planeMap (fun x _ => x) saddleFun ∘ Prod.snd) Cuts.saddleSlab) :
    SSet.π₀.mk (N.cell (pairMap (fun v : PlaneSpace a => v.2 0) fun v => heightFun ε v.2)
        (contDiff_pairMap ((contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_snd)
          ((contDiff_heightFun ε).comp contDiff_snd)) _ h) =
      SSet.π₀.mk (N.cell _ ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd) _ h') := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hs : ContDiff ℝ ∞ fun v : PlaneSpace a => v.2 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_snd
  have ht₀ : ContDiff ℝ ∞ fun v : PlaneSpace a => heightFun ε v.2 :=
    (contDiff_heightFun ε).comp contDiff_snd
  have hsad : ContDiff ℝ ∞ fun q : Fin (1 + 1) → ℝ => saddleFun (q 0) (q 1) :=
    contDiff_pi.1 (contDiff_planeMap_cupFun_apply 0) 1
  have ht₁ : ContDiff ℝ ∞ fun v : PlaneSpace a => saddleFun (v.2 0) (v.2 1) :=
    hsad.comp contDiff_snd
  have hsadd : ∀ q : Fin (1 + 1) → ℝ, saddleFun (q 0) (q 1) = ε * (heightSq ε q - 1) - 1 / 4 :=
    fun q => by
      rw [saddleFun_apply, heightSq]
      linear_combination (-(q 0 ^ 2 - q 1 ^ 2)) * hε2
  let Kbox : Set (PlaneSpace a) :=
    sphereProd a ×ˢ univ.pi fun _ : Fin (1 + 1) => Icc (-(100 : ℝ)) 100
  have hKbox : IsCompact Kbox :=
    (isCompact_sphereProd a).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hKM : Kbox ⊆ N.carrier := fun v hv => hN ▸ ⟨hv.1, mem_univ _⟩
  -- over the outer strips `d` stays between `1/4` and `440`
  have key : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ N.carrier, |v.2 0| ≤ 31 →
      (1 - p) * heightFun ε v.2 + p * saddleFun (v.2 0) (v.2 1) ∈
        Icc ((1 - p) * halfLevels ε 0 + p * (-1 / 2) - 1 / 5)
          ((1 - p) * halfLevels ε (Fin.last 1) + p * 0 + 1 / 5) →
      v ∈ Kbox ∧ 1 / 4 < heightSq ε v.2 ∧ heightSq ε v.2 < 440 := by
    intro p hp v hv hx ⟨hlo, hhi⟩
    obtain ⟨hx0, hx1⟩ := abs_le.1 hx
    have hd : 1 / 4 < heightSq ε v.2 ∧ heightSq ε v.2 < 440 := by
      rw [hsadd] at hlo hhi
      constructor
      · by_contra hle
        have h4 := heightFun_le_half (not_lt.1 hle)
        have h0 := Real.sqrt_nonneg (liftPos (4 * heightSq ε v.2))
        rcases hε with rfl | rfl
        · norm_num [halfLevels, heightFun] at hlo
          nlinarith [hp.1, hp.2]
        · norm_num [halfLevels, heightFun] at hhi
          nlinarith [hp.1, hp.2]
      · by_contra hge
        have h20 : 209 / 10 ≤ √(liftPos (4 * heightSq ε v.2)) / 2 := by
          rw [le_div_iff₀ (by norm_num), liftPos_of_le (by linarith),
            Real.le_sqrt (by norm_num) (by linarith)]
          linarith
        rcases hε with rfl | rfl
        · norm_num [halfLevels, heightFun] at hhi
          nlinarith [hp.1, hp.2]
        · norm_num [halfLevels, heightFun] at hlo
          nlinarith [hp.1, hp.2]
    refine ⟨⟨(hN ▸ hv : v ∈ sphereProd a ×ˢ univ).1, fun j _ => ?_⟩, hd⟩
    have hq : v.2 1 ^ 2 ≤ 2000 := by
      have h2 : heightSq ε v.2 = 1 + ε * (v.2 0 ^ 2 - v.2 1 ^ 2) := rfl
      rcases hε with rfl | rfl <;> nlinarith
    obtain rfl | rfl : j = 0 ∨ j = 1 := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (by omega)]
    · exact ⟨by linarith, by linarith⟩
    · constructor <;> nlinarith
  have hz : ∀ {v : PlaneSpace a}, v.2 = 0 → heightSq ε v.2 = 1 := fun h => by simp [h, heightSq]
  -- the levels move to those of the saddle
  have hmid : N.Fits (pairMap (fun v : PlaneSpace a => v.2 0)
      fun v => saddleFun (v.2 0) (v.2 1))
      (Cuts.around (Cuts.two (-30) 30 (by norm_num)) (Cuts.two (-1 / 2) 0 (by norm_num))
        (show (0 : ℝ) < 1 / 5 by norm_num)) := by
    refine ⟨⟨Kbox, hKM, hKbox, fun v hv hb => ?_⟩, StructuredSubset.transversal_around hs ht₁
      (by norm_num) (fun v hv hb ⟨j, hj⟩ => ?_) fun v hv hb ⟨j, hj⟩ => ?_⟩
    all_goals
      obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := Cuts.inBox_around_iff.1 hb
      simp [pairMap] at hx0 hx1 hy0 hy1
      obtain ⟨hK, hd, hd'⟩ := key 1 ⟨zero_le_one, le_rfl⟩ v hv
        (abs_le.2 ⟨by linarith, by linarith⟩)
        ⟨by norm_num; linarith, by norm_num; linarith⟩
    · exact hK
    all_goals
      obtain ⟨c, hc, hd₁⟩ := exists_fderiv_height_lerp hε2 (p := 1) ⟨zero_le_one, le_rfl⟩
        (show 1 / 8 < heightSq ε v.2 by linarith)
      simp only [sub_self, zero_mul, one_mul, zero_add] at hd₁
      obtain ⟨hj', hsub⟩ := submersive_plane N hN hsad hv hc hd₁
    · refine hj' fun hy => ?_
      obtain ⟨ha, hb'⟩ := abs_le.1 hj
      simp only [saddleFun_apply, hy] at hy0 hy1
      fin_cases j <;> simp at ha hb' <;> nlinarith
    · refine hsub fun hv0 => ?_
      obtain ⟨ha, hb'⟩ := abs_le.1 hj
      fin_cases j <;> simp [saddleFun_apply, hv0] at ha hb' <;> linarith
  -- the intervals of the first direction move to those of the saddle
  have hsmall : N.Fits (pairMap (fun v : PlaneSpace a => v.2 0)
      fun v => saddleFun (v.2 0) (v.2 1))
      (Cuts.around (Cuts.two (-1) 1 (by norm_num)) (Cuts.two (-1 / 2) 0 (by norm_num))
        (show (0 : ℝ) < 1 / 16 by norm_num)) := by
    refine ⟨⟨Kbox, hKM, hKbox, fun v hv hb => ?_⟩, StructuredSubset.transversal_around hs ht₁
      (by norm_num) (fun v hv hb ⟨j, hj⟩ => ?_) fun v hv hb ⟨j, hj⟩ => ?_⟩
    all_goals
      obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := Cuts.inBox_around_iff.1 hb
      simp [pairMap] at hx0 hx1 hy0 hy1
      obtain ⟨hK, hd, hd'⟩ := key 1 ⟨zero_le_one, le_rfl⟩ v hv
        (abs_le.2 ⟨by linarith, by linarith⟩)
        ⟨by norm_num; linarith, by norm_num; linarith⟩
    · exact hK
    all_goals
      obtain ⟨c, hc, hd₁⟩ := exists_fderiv_height_lerp hε2 (p := 1) ⟨zero_le_one, le_rfl⟩
        (show 1 / 8 < heightSq ε v.2 by linarith)
      simp only [sub_self, zero_mul, one_mul, zero_add] at hd₁
      obtain ⟨hj', hsub⟩ := submersive_plane N hN hsad hv hc hd₁
    · refine hj' fun hy => ?_
      obtain ⟨ha, hb'⟩ := abs_le.1 hj
      simp only [saddleFun_apply, hy] at hy0 hy1
      fin_cases j <;> simp at ha hb' <;> nlinarith
    · refine hsub fun hv0 => ?_
      obtain ⟨ha, hb'⟩ := abs_le.1 hj
      fin_cases j <;> simp [saddleFun_apply, hv0] at ha hb' <;> linarith
  have e₁ := N.piZero_mk_cell_pairMap_eq hs ht₀ hs ht₁ _ _ h hmid hKbox hKM
    fun p hp v hv hsv htv => by
      simp only [← add_mul, sub_add_cancel, one_mul, Cuts.two_zero, Cuts.two_last] at hsv htv ⊢
      obtain ⟨hK, hd, hd'⟩ := key p hp v hv (abs_le.2 ⟨by linarith [hsv.1], by linarith [hsv.2]⟩)
        htv
      obtain ⟨c, hc, hdp⟩ := exists_fderiv_height_lerp hε2 hp
        (show 1 / 8 < heightSq ε v.2 by linarith)
      obtain ⟨hj', hsub⟩ := submersive_plane N hN
        (T := fun q => (1 - p) * heightFun ε q + p * saddleFun (q 0) (q 1))
        ((contDiff_const.mul (contDiff_heightFun ε)).add (contDiff_const.mul hsad)) hv hc hdp
      refine ⟨hK, fun j hj => hj' fun hy => ?_, fun j hj => hsub fun hv0 => ?_⟩
      · obtain ⟨ha, hb'⟩ := abs_le.1 hj
        simp only [heightSq, hy] at hd hd'
        fin_cases j <;> simp at ha hb' <;> rcases hε with rfl | rfl <;> nlinarith
      · obtain ⟨ha, hb'⟩ := abs_le.1 hj
        have h1 := hz hv0
        rw [heightFun_of_le _ (by rw [h1]; norm_num), hsadd, h1, Real.sqrt_one] at ha hb'
        rcases hε with rfl | rfl <;> fin_cases j <;> norm_num [halfLevels] at ha hb' <;>
          linarith [hp.1, hp.2]
  have e₂ := N.piZero_mk_cell_pairMap_eq hs ht₁ hs ht₁ _ _ hmid hsmall hKbox hKM
    fun p hp v hv hsv htv => by
      simp only [← add_mul, sub_add_cancel, one_mul, Cuts.two_zero, Cuts.two_last] at hsv htv ⊢
      have h1 := htv.1
      have h2 := htv.2
      obtain ⟨hK, hd, hd'⟩ := key 1 ⟨zero_le_one, le_rfl⟩ v hv
        (abs_le.2 ⟨by linarith [hsv.1, hp.1, hp.2], by linarith [hsv.2, hp.1, hp.2]⟩)
        ⟨by norm_num; linarith [hp.1, hp.2], by norm_num; linarith [hp.1, hp.2]⟩
      obtain ⟨c, hc, hdp⟩ := exists_fderiv_height_lerp hε2 (p := 1) ⟨zero_le_one, le_rfl⟩
        (show 1 / 8 < heightSq ε v.2 by linarith)
      simp only [sub_self, zero_mul, one_mul, zero_add] at hdp
      obtain ⟨hj', hsub⟩ := submersive_plane N hN hsad hv hc hdp
      refine ⟨hK, fun j hj => hj' fun hy => ?_, fun j hj => hsub fun hv0 => ?_⟩
      · obtain ⟨ha, hb'⟩ := abs_le.1 hj
        simp only [saddleFun_apply, hy] at h1 h2
        fin_cases j <;> simp at ha hb' <;> nlinarith [hp.1, hp.2]
      · obtain ⟨ha, hb'⟩ := abs_le.1 hj
        fin_cases j <;> simp [saddleFun_apply, hv0] at ha hb' <;> linarith [hp.1, hp.2]
  -- the same intervals as in the saddle
  have hf : pairMap (fun v : PlaneSpace a => v.2 0) (fun v => saddleFun (v.2 0) (v.2 1)) =
      planeMap (fun x _ => x) saddleFun ∘ Prod.snd := rfl
  have hsmall' : N.Fits (planeMap (fun x _ => x) saddleFun ∘ Prod.snd)
      (Cuts.around (Cuts.two (-1) 1 (by norm_num)) (Cuts.two (-1 / 2) 0 (by norm_num))
        (show (0 : ℝ) < 1 / 16 by norm_num)) := hf ▸ hsmall
  have hbox₃ : ∀ (p : Icc (0 : ℝ) 1) y, (Cuts.lerp Cuts.saddleSlab
      (Cuts.around (Cuts.two (-1) 1 (by norm_num)) (Cuts.two (-1 / 2) 0 (by norm_num))
        (show (0 : ℝ) < 1 / 16 by norm_num)) p).InBox y → Cuts.saddleSlab.InBox y :=
    fun p y hy => by
    obtain ⟨hl₀, hr₀⟩ := hy 0
    obtain ⟨hl₁, hr₁⟩ := hy 1
    change (1 - p.1) * (-9 / 8) + p.1 * (-1 - 1 / 16) < y 0 at hl₀
    change y 0 < (1 - p.1) * (9 / 8) + p.1 * (1 + 1 / 16) at hr₀
    change (1 - p.1) * (-9 / 16) + p.1 * (-1 / 2 - 1 / 16) < y 1 at hl₁
    change y 1 < (1 - p.1) * (1 / 16) + p.1 * (0 + 1 / 16) at hr₁
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show -9 / 8 < y 0
      linarith [p.2.1, p.2.2]
    · show y 0 < 9 / 8
      linarith [p.2.1, p.2.2]
    · show -9 / 16 < y 1
      linarith [p.2.1, p.2.2]
    · show y 1 < 1 / 16
      linarith [p.2.1, p.2.2]
  let J := Cuts.around (Cuts.two (-1) 1 (by norm_num)) (Cuts.two (-1 / 2) 0 (by norm_num))
    (show (0 : ℝ) < 1 / 16 by norm_num)
  have hstrip : ∀ i j, Cuts.saddleSlab.left i j ≤ J.left i j ∧
      J.right i j ≤ Cuts.saddleSlab.right i j :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  rotate_left
  · change (-9 / 8 : ℝ) ≤ -1 - 1 / 16 ∧ (-1 + 1 / 16 : ℝ) ≤ -7 / 8
    norm_num
  · change (7 / 8 : ℝ) ≤ 1 - 1 / 16 ∧ (1 + 1 / 16 : ℝ) ≤ 9 / 8
    norm_num
  · change (-9 / 16 : ℝ) ≤ -1 / 2 - 1 / 16 ∧ (-1 / 2 + 1 / 16 : ℝ) ≤ -7 / 16
    norm_num
  · change (-1 / 16 : ℝ) ≤ 0 - 1 / 16 ∧ (0 + 1 / 16 : ℝ) ≤ 1 / 16
    norm_num
  have e₃ := N.piZero_mk_cell_eq_of_cuts ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd)
    h' hsmall' hbox₃ fun p i j v hv hb ha hb' w => by
      obtain ⟨hl, hr⟩ := hstrip i j
      change (1 - p.1) * Cuts.saddleSlab.left i j + p.1 * J.left i j ≤ _ at ha
      change _ ≤ (1 - p.1) * Cuts.saddleSlab.right i j + p.1 * J.right i j at hb'
      exact h'.2 i j v hv (hbox₃ p _ hb) (by nlinarith [p.2.1]) (by nlinarith [p.2.1]) w
  exact (e₁.trans e₂).trans e₃.symm

end HigherBord.Torus

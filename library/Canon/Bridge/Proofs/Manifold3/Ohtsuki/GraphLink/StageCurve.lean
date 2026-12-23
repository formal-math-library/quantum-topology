/-
The halves of the bands at a node, moved from the graph link into the coordinate planes.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.HalfAtlas
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeEnds
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeSlots

/-!
# The halves at a node during the isotopy

During `[0, 1]` the three turns move by `Clasper.GraphLink.nodeCurve` in a slab of half height
`η`; during `[1, 2]` the slab grows to half height `1`; during `[2, 3]` the heights alone change,
over the beginnings of the legs, so that afterwards the halves lie in the coordinate planes of
their slots until the surface of the node is lifted into these.

## Main definitions and results

* `GraphLink.stageCurve`: the moving halves, as polar graphs in their slots.
* `GraphLink.contDiffOn_stageCurve`, `GraphLink.deriv_stageCurve_ne_zero`,
  `GraphLink.injOn_stageCurve`: they are smooth, regular and disjoint.
* `GraphLink.stageCurve_mem_halfSet`, `GraphLink.stageHeight_eq_zero`: where they stay.
* `GraphLink.stageCurve_zero`, `GraphLink.nodePoint_stageCurve_three`: the two ends.
-/

open Set Function Real
open scoped ContDiff

noncomputable section

namespace Manifold3.GraphLink

open Clasper (slotDir slotRot slotDir_eq_cases contDiff_slotRot)
open Clasper.Polar (polarPoint)
open Clasper.ModelBridge (step step_eq_one step_eq_zero step_nonneg step_le_one contDiff_step
  breadth reach reach_pos starBack)
open Clasper.GraphLink (nodeCurve nodeRadius nodeHeight mirrorSign mirrorMap planeHeight
  ovalRadius axialA axialB legWeight breadth_pos)
open Canon.Clasper (nodeTurn)

/-- The height of the slab in which the halves move, in units of that of the core. -/
def stageFactor (η u : ℝ) : ℝ := η + (1 - η) * smoothTransition (u - 1)

/-- The height over the slot at which the last shape lies in the coordinate plane of the node,
until the surface of the node is lifted into that plane. -/
def planarHeight (φ : ℝ) : ℝ :=
  (1 - liftStep (ovalRadius φ * cos φ)) * planeHeight φ (ovalRadius φ)

/-- The height of a moving half, before reversal. -/
def stageHeight (η u φ : ℝ) : ℝ :=
  stageFactor η u *
    ((1 - smoothTransition (u - 2)) * nodeHeight u φ + smoothTransition (u - 2) * planarHeight φ)

/-- The half at the slot `j` at the time `u`, for the form `b` of the tangle. -/
def stageCurve (η : ℝ) (b : Bool) (u : ℝ) (j : Fin 3) (φ : ℝ) : ℝ × ℂ :=
  slotRot j (polarPoint φ (nodeRadius u φ) (mirrorSign b * stageHeight η u φ))

variable {η u φ : ℝ} {b : Bool} {i j : Fin 3}

theorem stageFactor_of_le (η : ℝ) (h : u ≤ 1) : stageFactor η u = η := by
  rw [stageFactor, smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem stageFactor_of_ge (η : ℝ) (h : 2 ≤ u) : stageFactor η u = 1 := by
  rw [stageFactor, smoothTransition.one_of_one_le (by linarith)]; ring

theorem stageFactor_mem (h : η ≤ 1) (u : ℝ) : stageFactor η u ∈ Icc η 1 := by
  have h0 := smoothTransition.nonneg (u - 1)
  have h1 := smoothTransition.le_one (u - 1)
  constructor <;> rw [stageFactor] <;> nlinarith

/-- In the plane the halves follow the moving turns. -/
theorem stageCurve_snd (η : ℝ) (b : Bool) (u : ℝ) (j : Fin 3) (φ : ℝ) :
    (stageCurve η b u j φ).2 = (nodeCurve b u j φ).2 := rfl

theorem stageCurve_fst (η : ℝ) (b : Bool) (u : ℝ) (j : Fin 3) (φ : ℝ) :
    (stageCurve η b u j φ).1 = mirrorSign b * stageHeight η u φ := rfl

/-- Until `u = 1` the halves are the moving turns with their heights scaled down. -/
theorem stageCurve_of_le_one (η : ℝ) (b : Bool) (j : Fin 3) (φ : ℝ) (h : u ≤ 1) :
    stageCurve η b u j φ = (η * (nodeCurve b u j φ).1, (nodeCurve b u j φ).2) := by
  refine Prod.ext ?_ rfl
  rw [stageCurve_fst, stageHeight, stageFactor_of_le η h,
    smoothTransition.zero_of_nonpos (by linarith)]
  simp [nodeCurve, slotRot, polarPoint]
  ring

/-- **The start.** -/
theorem stageCurve_zero (η : ℝ) (b : Bool) (j : Fin 3) (φ : ℝ) :
    stageCurve η b 0 j φ = (η * (nodeCurve b 0 j φ).1, (nodeCurve b 0 j φ).2) :=
  stageCurve_of_le_one η b j φ zero_le_one

theorem slotX_stageCurve (η : ℝ) (b : Bool) (u : ℝ) (j : Fin 3) (φ : ℝ) :
    slotX j (stageCurve η b u j φ).2 = nodeRadius u φ * cos φ := by
  simp only [stageCurve, slotRot, polarPoint, slotX_slotDir_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

theorem slotY_stageCurve (η : ℝ) (b : Bool) (u : ℝ) (j : Fin 3) (φ : ℝ) :
    slotY j (stageCurve η b u j φ).2 = nodeRadius u φ * sin φ := by
  simp only [stageCurve, slotRot, polarPoint, slotY_slotDir_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-! ### The legs -/

/-- From `cos φ = 4/5` on the last shape is the two legs. -/
theorem ovalRadius_eq_leg (h : 4 / 5 ≤ cos φ) : ovalRadius φ = 8 / 5 / |sin φ| := by
  rw [ovalRadius, Clasper.GraphLink.frontWeight_eq_one (by linarith),
    Clasper.GraphLink.sideRadius, Clasper.GraphLink.dropWeight_eq_one h]
  ring

theorem nodeRadius_eq_leg (u : ℝ) (h : 21 / 25 ≤ cos φ) : nodeRadius u φ = 8 / 5 / |sin φ| := by
  obtain ⟨e1, e2⟩ := Clasper.GraphLink.radius_eq_leg h
  rw [nodeRadius, e1, e2]; ring

theorem nodeRadius_mul_cos_le (u : ℝ) (h : cos φ ≤ 21 / 25) :
    nodeRadius u φ * cos φ ≤ 5 / 2 := by
  simpa [← stageCurve_snd 1, slotX_stageCurve] using
    Clasper.GraphLink.slotX_nodeCurve_le false u 0 0 h

theorem ovalRadius_mul_cos_le (h : cos φ ≤ 21 / 25) : ovalRadius φ * cos φ ≤ 5 / 2 := by
  simpa [Clasper.GraphLink.nodeRadius_one] using nodeRadius_mul_cos_le 1 h

theorem lt_cos_of_lt_nodeRadius_mul_cos (h : 5 / 2 < nodeRadius u φ * cos φ) :
    21 / 25 < cos φ :=
  lt_of_not_ge fun h' => (nodeRadius_mul_cos_le u h').not_gt h

theorem alongShift_eq_zero (j : Fin 3) (k y : ℝ) {x : ℝ} (h : x ≤ 253 / 100) :
    alongShift j k x y = 0 := by
  simp [alongShift, straightStep, growStep,
    step_eq_zero (show (253 / 100 : ℝ) < 127 / 50 by norm_num) h,
    step_eq_zero (show (127 / 50 : ℝ) < 51 / 20 by norm_num) (by linarith : x ≤ 127 / 50)]

theorem planarHeight_eq (h : cos φ ≤ 21 / 25) :
    planarHeight φ = planeHeight φ (ovalRadius φ) := by
  rw [planarHeight, liftStep, step_eq_zero (by norm_num)
    (by linarith [ovalRadius_mul_cos_le h])]
  ring

/-- Short of the legs only the scale of the heights changes. -/
theorem stageHeight_eq_mul (η u : ℝ) (h : cos φ ≤ 81 / 100) :
    stageHeight η u φ = stageFactor η u * nodeHeight u φ := by
  rcases le_or_gt u 2 with hu | hu
  · rw [stageHeight, smoothTransition.zero_of_nonpos (by linarith : u - 2 ≤ 0)]; ring
  · have e : nodeHeight u φ = planeHeight φ (ovalRadius φ) := by
      simp [nodeHeight, Clasper.GraphLink.legWeight_eq_zero h,
        Clasper.GraphLink.stage_of_ge (j := 2) (v := u) (by norm_num; linarith)]
    rw [stageHeight, planarHeight_eq (by linarith), e]; ring

/-- From `63/25` on the halves are at height `0`. -/
theorem stageHeight_eq_zero (η : ℝ) (h : 63 / 25 ≤ nodeRadius u φ * cos φ) :
    stageHeight η u φ = 0 := by
  have hc := lt_cos_of_lt_nodeRadius_mul_cos (u := u) (φ := φ) (by linarith)
  rw [nodeRadius_eq_leg u hc.le] at h
  rw [stageHeight, nodeHeight, Clasper.GraphLink.legWeight_eq_one hc.le, planarHeight,
    ovalRadius_eq_leg (by linarith), liftStep, step_eq_one (by norm_num) h]
  ring

theorem abs_planarHeight_le_one (h : cos φ < 1) : |planarHeight φ| ≤ 1 := by
  set x := ovalRadius φ * cos φ with hx
  rcases le_or_gt (63 / 25) x with hl | hl
  · rw [planarHeight, ← hx, liftStep, step_eq_one (by norm_num) hl]; simp
  have hR1 := Clasper.GraphLink.one_le_ovalRadius h
  have hR : ovalRadius φ ≤ 3 := by
    rcases le_or_gt (cos φ) (21 / 25) with hc | hc
    · have := Clasper.GraphLink.nodeRadius_le 1 hc
      rw [Clasper.GraphLink.nodeRadius_one] at this
      linarith
    · nlinarith
  have hs : |√3 / 2 * cos φ + 3 / 2 * sin φ| ≤ 3 := by
    have h3 : √3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ √3 / 2 by positivity)]
    nlinarith [abs_cos_le_one φ, abs_sin_le_one φ, abs_nonneg (cos φ), abs_nonneg (sin φ)]
  have hp : |planeHeight φ (ovalRadius φ)| ≤ 1 := by
    have hR0 : 0 ≤ ovalRadius φ / breadth := div_nonneg (by linarith) breadth_pos.le
    have hR3 : ovalRadius φ / breadth ≤ 3 := by
      rw [div_le_iff₀ breadth_pos, breadth]; linarith
    rw [planeHeight, abs_div, abs_mul, abs_of_nonneg hR0]
    have := mul_le_mul hR3 hs (abs_nonneg _) (by norm_num)
    norm_num
    linarith
  rw [planarHeight, liftStep, abs_mul, abs_of_nonneg (sub_nonneg.2 step_le_one)]
  exact mul_le_one₀ (sub_le_self _ step_nonneg) (abs_nonneg _) hp

theorem abs_stageHeight_le (hη : 0 < η) (h1 : η ≤ 1) (u : ℝ) (h : cos φ < 1) :
    |stageHeight η u φ| ≤ stageFactor η u := by
  obtain ⟨a, -⟩ := stageFactor_mem h1 u
  have hin := (convex_Icc (-1 : ℝ) 1) (abs_le.1 (Clasper.GraphLink.abs_nodeHeight_lt u h).le)
    (abs_le.1 (abs_planarHeight_le_one h)) (sub_nonneg.2 (smoothTransition.le_one (u - 2)))
    (smoothTransition.nonneg (u - 2)) (sub_add_cancel 1 _)
  rw [stageHeight, abs_mul, abs_of_pos (hη.trans_le a)]
  exact mul_le_of_le_one_right (hη.le.trans a) (abs_le.2 hin)

/-! ### The range -/

theorem arctan_range_subset :
    Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13)) ⊆ Ioo 0 (2 * π) := by
  have h0 : 0 < arctan (8 / 13) := by rw [← arctan_zero]; exact arctan_strictMono (by norm_num)
  exact fun φ hφ => ⟨h0.trans_le hφ.1, by linarith [hφ.2]⟩

theorem mem_range_iff_cos (hφ : φ ∈ Ioo 0 (2 * π)) :
    (φ ∈ Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13)) ↔ cos φ ≤ cos (arctan (8 / 13))) ∧
      ((φ = arctan (8 / 13) ∨ φ = 2 * π - arctan (8 / 13)) ↔
        cos φ = cos (arctan (8 / 13))) := by
  set α := arctan (8 / 13)
  have h0 : 0 < α := by rw [← arctan_zero]; exact arctan_strictMono (by norm_num)
  have h1 : α < π / 2 := arctan_lt_pi_div_two _
  have ha : α ∈ Icc 0 π := ⟨h0.le, by linarith [pi_pos]⟩
  rcases le_or_gt φ π with hp | hp
  · have hf : φ ∈ Icc 0 π := ⟨hφ.1.le, hp⟩
    rw [strictAntiOn_cos.le_iff_ge hf ha, injOn_cos.eq_iff hf ha]
    exact ⟨⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩,
      ⟨fun h => h.resolve_right (by intro e; linarith), Or.inl⟩⟩
  · have hf : 2 * π - φ ∈ Icc 0 π := ⟨by linarith [hφ.2], by linarith⟩
    rw [← cos_two_pi_sub φ, strictAntiOn_cos.le_iff_ge hf ha, injOn_cos.eq_iff hf ha]
    exact ⟨⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩,
      ⟨fun h => by linarith [h.resolve_left (by intro e; linarith)],
        fun h => Or.inr (by linarith)⟩⟩

theorem nodeRadius_mul_cos_iff (u : ℝ) (hφ : φ ∈ Ioo 0 (2 * π)) :
    (nodeRadius u φ * cos φ ≤ 13 / 5 ↔ cos φ ≤ cos (arctan (8 / 13))) ∧
      (nodeRadius u φ * cos φ = 13 / 5 ↔ cos φ = cos (arctan (8 / 13))) := by
  obtain ⟨hc1, -, hc85⟩ := Clasper.GraphLink.cos_arctan_strand
  rcases le_or_gt (cos φ) (21 / 25) with hc | hc
  · have hx := nodeRadius_mul_cos_le u hc
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hs := abs_pos.2 (Clasper.GraphLink.sin_ne_zero_of_cos
    (Clasper.GraphLink.cos_lt_one_of_mem hφ) (by linarith))
  have h0 : 0 < cos (arctan (8 / 13)) := by linarith
  have hca : 233 * cos (arctan (8 / 13)) ^ 2 = 169 := by
    rw [hc1, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [nodeRadius_eq_leg u hc.le, div_mul_eq_mul_div, div_le_iff₀ hs, div_eq_iff hs.ne']
  have hsq : |sin φ| ^ 2 = 1 - cos φ ^ 2 := by rw [sq_abs, Real.sin_sq]
  constructor <;> constructor <;> intro h
  · exact (pow_le_pow_iff_left₀ (by linarith) h0.le two_ne_zero).1 (by nlinarith)
  · have := pow_le_pow_left₀ (by linarith) h 2
    nlinarith
  · exact (pow_left_inj₀ (by linarith) h0.le two_ne_zero).1 (by nlinarith)
  · rw [h] at hsq ⊢; nlinarith

/-- The range of the parameter is that of the abscissas up to the middle of the band. -/
theorem mem_range_iff (u : ℝ) (hφ : φ ∈ Ioo 0 (2 * π)) :
    nodeRadius u φ * cos φ ≤ 13 / 5 ↔
      φ ∈ Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13)) := by
  rw [(nodeRadius_mul_cos_iff u hφ).1, (mem_range_iff_cos hφ).1]

/-- Only the two ends of a half are over the middle of its band. -/
theorem slotX_stageCurve_eq_iff (η : ℝ) (b : Bool) (u : ℝ) (j : Fin 3)
    (hφ : φ ∈ Ioo 0 (2 * π)) :
    slotX j (stageCurve η b u j φ).2 = 13 / 5 ↔
      φ = arctan (8 / 13) ∨ φ = 2 * π - arctan (8 / 13) := by
  rw [slotX_stageCurve, (nodeRadius_mul_cos_iff u hφ).2, (mem_range_iff_cos hφ).2]

theorem slotX_stageCurve_le_of_ne (η : ℝ) (b : Bool) (u : ℝ) (hij : i ≠ j) (h : cos φ < 1) :
    slotX i (stageCurve η b u j φ).2 ≤ 5 / 2 := by
  rcases le_or_gt (cos φ) (21 / 25) with hc | hc
  · exact Clasper.GraphLink.slotX_nodeCurve_le b u j i hc
  have hs := abs_pos.2 (Clasper.GraphLink.sin_ne_zero_of_cos h (by linarith))
  have hR := Clasper.GraphLink.one_le_nodeRadius u h
  refine (slotX_le_of_ne hij ?_).trans ?_
  · rw [slotY_stageCurve, nodeRadius_eq_leg u hc.le, abs_mul,
      abs_of_pos (show 0 < 8 / 5 / |sin φ| by positivity), div_mul_cancel₀ _ hs.ne']
    norm_num
  · rw [slotX_stageCurve]
    nlinarith [mul_pos (show 0 < nodeRadius u φ by linarith) (show 0 < cos φ by linarith)]

/-- The halves at the other slots are short of the middle of a band. -/
theorem slotX_stageCurve_lt (η : ℝ) (b : Bool) (u : ℝ) (hij : i ≠ j)
    (hφ : φ ∈ Ioo 0 (2 * π)) : slotX i (stageCurve η b u j φ).2 < 13 / 5 :=
  (slotX_stageCurve_le_of_ne η b u hij (Clasper.GraphLink.cos_lt_one_of_mem hφ)).trans_lt
    (by norm_num)

/-- **The halves stay in the slab, which is thick only over the core.** -/
theorem stageCurve_mem_halfSet (hη : 0 < η) (h1 : η ≤ 1) (b : Bool) (u : ℝ) (j : Fin 3)
    (hφ : φ ∈ Icc (arctan (8 / 13)) (2 * π - arctan (8 / 13))) :
    stageCurve η b u j φ ∈ halfSet η := by
  have hJ := arctan_range_subset hφ
  have hc1 := Clasper.GraphLink.cos_lt_one_of_mem hJ
  have hR := Clasper.GraphLink.one_le_nodeRadius u hc1
  set z := (stageCurve η b u j φ).2
  have hxj : slotX j z ≤ 13 / 5 := by
    rw [slotX_stageCurve]; exact (mem_range_iff u hJ).2 hφ
  have hxi : ∀ i, i ≠ j → slotX i z ≤ 5 / 2 := fun i hi =>
    slotX_stageCurve_le_of_ne η b u hi hc1
  have hz : z ∈ nodeHalf := by
    refine ⟨?_, fun i => ?_⟩
    · rcases le_or_gt (cos φ) (21 / 25) with hc | hc
      · left
        have e : ‖z‖ = nodeRadius u φ := by
          simp [z, stageCurve, slotRot, polarPoint, Clasper.GraphLink.norm_slotDir,
            Complex.norm_exp_ofReal_mul_I, abs_of_pos (show 0 < nodeRadius u φ by linarith)]
        linarith [Clasper.GraphLink.nodeRadius_le u hc]
      · right
        refine ⟨j, ?_, ?_⟩
        · show 0 ≤ slotX j z
          rw [slotX_stageCurve]; nlinarith
        · show |slotY j z| ≤ 11 / 5
          have hs := abs_pos.2 (Clasper.GraphLink.sin_ne_zero_of_cos hc1 (by linarith))
          rw [slotY_stageCurve, nodeRadius_eq_leg u hc.le, abs_mul,
            abs_of_pos (show 0 < 8 / 5 / |sin φ| by positivity), div_mul_cancel₀ _ hs.ne']
          norm_num
    · show slotX i z ≤ 13 / 5
      rcases eq_or_ne i j with rfl | hi
      · exact hxj
      · linarith [hxi i hi]
  have hh : |(stageCurve η b u j φ).1| = |stageHeight η u φ| := by
    rw [stageCurve_fst, abs_mul, Clasper.GraphLink.abs_mirrorSign, one_mul]
  refine ⟨hz, ?_⟩
  rcases le_or_gt (63 / 25) (slotX j z) with hl | hl
  · left
    rw [hh, stageHeight_eq_zero η (by rwa [slotX_stageCurve] at hl), abs_zero]
    exact hη.le
  · refine Or.inr ⟨?_, hz, fun i => ?_⟩
    · rw [hh]
      exact (abs_stageHeight_le hη h1 u hc1).trans (stageFactor_mem h1 u).2
    · show slotX i z ≤ 253 / 100
      rcases eq_or_ne i j with rfl | hi
      · linarith
      · linarith [hxi i hi]

/-! ### Disjointness -/

theorem exp_ofReal_injOn {x y : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hy : y ∈ Ioo 0 (2 * π))
    (h : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I)) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hn' : x = y + n * (2 * π) := by simpa using congrArg Complex.im hn
  have a1 : (n : ℝ) < 1 := by nlinarith [pi_pos, hx.2, hy.1]
  have a2 : (-1 : ℝ) < n := by nlinarith [pi_pos, hx.1, hy.2]
  have b1 : n < 1 := by exact_mod_cast a1
  have b2 : -1 < n := by exact_mod_cast a2
  obtain rfl : n = 0 := by omega
  simpa using hn'

/-- Far along one slot a direction points away from the other two. -/
theorem cos_le_fifth_of_ne {ψ : ℝ} (hij : i ≠ j) (hc : 4 / 5 ≤ cos φ)
    (h : slotDir j * Complex.exp (φ * Complex.I) = slotDir i * Complex.exp (ψ * Complex.I)) :
    cos ψ ≤ 1 / 5 := by
  have h' : slotDir j * ((4 : ℝ) * Complex.exp (φ * Complex.I)) =
      slotDir i * ((4 : ℝ) * Complex.exp (ψ * Complex.I)) := by
    linear_combination ((4 : ℝ) : ℂ) * h
  have hs : |sin φ| ≤ 3 / 5 :=
    abs_le_of_sq_le_sq (by nlinarith [Real.sin_sq_add_cos_sq φ]) (by norm_num)
  have hle := slotX_le_of_ne hij (ζ := slotDir j * ((4 : ℝ) * Complex.exp (φ * Complex.I))) <| by
    rw [slotY_slotDir_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, abs_mul]
    norm_num
    linarith
  rw [slotX_slotDir_mul, h', slotX_slotDir_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hle
  linarith

/-- **The halves are simple and disjoint.** -/
theorem injOn_stageCurve (hη : 0 < η) (b : Bool) (u : ℝ) :
    InjOn (fun x : Fin 3 × ℝ => stageCurve η b u x.1 x.2) (univ ×ˢ Ioo 0 (2 * π)) := by
  rintro ⟨j, φ⟩ ⟨-, hφ⟩ ⟨i, ψ⟩ ⟨-, hψ⟩ he
  have h1 := Clasper.GraphLink.cos_lt_one_of_mem hφ
  have h2 := Clasper.GraphLink.cos_lt_one_of_mem hψ
  have hR1 := Clasper.GraphLink.one_le_nodeRadius u h1
  have hR2 := Clasper.GraphLink.one_le_nodeRadius u h2
  simp only [stageCurve, slotRot, polarPoint, Prod.mk.injEq] at he
  obtain ⟨hH, hz⟩ := he
  have hR : nodeRadius u φ = nodeRadius u ψ := by
    have := congrArg (‖·‖) hz
    simpa [Clasper.GraphLink.norm_slotDir, Complex.norm_exp_ofReal_mul_I,
      abs_of_pos (show (0 : ℝ) < nodeRadius u φ by linarith),
      abs_of_pos (show (0 : ℝ) < nodeRadius u ψ by linarith)] using this
  have hdir : slotDir j * Complex.exp (φ * Complex.I) =
      slotDir i * Complex.exp (ψ * Complex.I) := by
    rw [hR, mul_left_comm, mul_left_comm _ ((nodeRadius u ψ : ℝ) : ℂ)] at hz
    exact mul_left_cancel₀ (by exact_mod_cast (show nodeRadius u ψ ≠ 0 by linarith)) hz
  rcases eq_or_ne j i with rfl | hji
  · exact Prod.ext rfl (exp_ofReal_injOn hφ hψ (mul_left_cancel₀ (Complex.exp_ne_zero _) hdir))
  -- two turns meet only short of the legs, and there they keep the order of their heights
  have hlow : cos φ ≤ 81 / 100 ∧ cos ψ ≤ 81 / 100 := by
    constructor <;> by_contra hn <;> rw [not_le] at hn
    · linarith [Clasper.GraphLink.five_halves_le_nodeRadius u (φ := φ) (by linarith) h1,
        Clasper.GraphLink.nodeRadius_le_two u (cos_le_fifth_of_ne hji.symm (by linarith) hdir)]
    · linarith [Clasper.GraphLink.five_halves_le_nodeRadius u (φ := ψ) (by linarith) h2,
        Clasper.GraphLink.nodeRadius_le_two u (cos_le_fifth_of_ne hji (by linarith) hdir.symm)]
  have hf : 0 < stageFactor η u := by
    rw [stageFactor]
    nlinarith [smoothTransition.nonneg (u - 1),
      mul_nonneg hη.le (sub_nonneg.2 (smoothTransition.le_one (u - 1)))]
  rw [stageHeight_eq_mul η u hlow.1, stageHeight_eq_mul η u hlow.2] at hH
  have hH' : nodeHeight u φ = nodeHeight u ψ :=
    mul_left_cancel₀ hf.ne' (mul_left_cancel₀ (Clasper.GraphLink.mirrorSign_ne_zero b) hH)
  refine Clasper.GraphLink.injOn_nodeCurve b u ⟨trivial, hφ⟩ ⟨trivial, hψ⟩ ?_
  simp only [nodeCurve, slotRot, polarPoint, hH', hz]

/-! ### Smoothness -/

theorem contDiffAt_planarHeight (h : cos φ < 1) : ContDiffAt ℝ ∞ planarHeight φ := by
  have ho := Clasper.GraphLink.contDiffAt_ovalRadius h
  refine (contDiffAt_const.sub ((contDiff_step.contDiffAt).comp φ
    (ho.mul contDiff_cos.contDiffAt))).mul ?_
  exact ((ho.div_const _).mul
    ((contDiffAt_const.mul contDiff_cos.contDiffAt).add
      (contDiffAt_const.mul contDiff_sin.contDiffAt))).div_const _

theorem contDiffAt_stageHeight (η u : ℝ) (h : cos φ < 1) :
    ContDiffAt ℝ ∞ (uncurry (stageHeight η)) (u, φ) := by
  have hf : ContDiff ℝ ∞ (stageFactor η) :=
    contDiff_const.add (contDiff_const.mul
      (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have ht : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => smoothTransition (x.1 - 2)) (u, φ) :=
    (smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffAt
  exact (hf.comp contDiff_fst).contDiffAt.mul
    (((contDiffAt_const.sub ht).mul (Clasper.GraphLink.contDiffAt_nodeHeight u h)).add
      (ht.mul ((contDiffAt_planarHeight h).comp (u, φ) contDiffAt_snd)))

/-- **The family is smooth.** -/
theorem contDiffOn_stageCurve (η : ℝ) (b : Bool) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => stageCurve η b x.1 j x.2) (univ ×ˢ Ioo 0 (2 * π)) := by
  rintro ⟨u, φ⟩ ⟨-, hφ⟩
  have h := Clasper.GraphLink.cos_lt_one_of_mem hφ
  refine ((contDiff_slotRot j).contDiffAt.comp (u, φ) ?_).contDiffWithinAt
  exact (contDiffAt_const.mul (contDiffAt_stageHeight η u h)).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp (u, φ)
        (Clasper.GraphLink.contDiffAt_nodeRadius u h)).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp (u, φ) contDiffAt_snd).mul
        contDiffAt_const).cexp)

/-- **The halves are regular.** -/
theorem deriv_stageCurve_ne_zero (η : ℝ) (b : Bool) (u : ℝ) (j : Fin 3)
    (hφ : φ ∈ Ioo 0 (2 * π)) : deriv (stageCurve η b u j) φ ≠ 0 := by
  have h := Clasper.GraphLink.cos_lt_one_of_mem hφ
  have hd : ∀ {f : ℝ → ℝ → ℝ}, ContDiffAt ℝ ∞ (uncurry f) (u, φ) →
      HasDerivAt (f u) (deriv (f u) φ) φ := fun hf =>
    ((hf.comp φ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  have he : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (φ * Complex.I) * Complex.I) φ := by
    simpa using ((hasDerivAt_id φ).ofReal_comp.mul_const Complex.I).cexp
  have hp : HasDerivAt (stageCurve η b u j) _ φ :=
    ((hd (contDiffAt_stageHeight η u h)).const_mul (mirrorSign b)).prodMk
      (((hd (Clasper.GraphLink.contDiffAt_nodeRadius u h)).ofReal_comp.mul he).const_mul
        (slotDir j))
  rw [hp.deriv]
  intro e
  have e2 := congrArg (fun p : ℝ × ℂ => slotY j p.2 * cos φ - slotX j p.2 * sin φ) e
  simp [slotY_slotDir_mul, slotX_slotDir_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at e2
  have hz : slotY j (0 : ℂ) = 0 ∧ slotX j (0 : ℂ) = 0 := by simp [slotX, slotY]
  rw [hz.1, hz.2] at e2
  nlinarith [Clasper.GraphLink.one_le_nodeRadius u h, Real.sin_sq_add_cos_sq φ]

/-! ### The end -/

theorem mirrorMap_stageCurve_three (η : ℝ) (b : Bool) (j : Fin 3) (φ : ℝ) :
    mirrorMap b (stageCurve η b 3 j φ) =
      slotRot j (polarPoint φ (ovalRadius φ) (planarHeight φ)) := by
  have hR : nodeRadius 3 φ = ovalRadius φ := by
    simp [nodeRadius, Clasper.GraphLink.stage_of_ge (j := 1) (v := 3) (by norm_num)]
  refine Prod.ext ?_ ?_
  · simp only [mirrorMap, stageCurve_fst, stageHeight,
      stageFactor_of_ge η (show (2 : ℝ) ≤ 3 by norm_num),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 2 by norm_num)]
    cases b <;> simp [mirrorSign, slotRot, polarPoint]
  · simp [mirrorMap, stageCurve, slotRot, polarPoint, hR]

/-- **At the end the halves are in the coordinate planes of their slots**, with the coordinate
along moved only beyond the core. -/
theorem nodePoint_stageCurve_three (η : ℝ) (b : Bool) (k : ℝ) (j : Fin 3)
    (hφ : φ ∈ Ioo 0 (2 * π)) :
    nodePoint k (mirrorMap b (stageCurve η b 3 j φ)) =
      slotPoint j
        (k * axialA φ + alongShift j k (ovalRadius φ * cos φ) (ovalRadius φ * sin φ))
        (k * axialB φ) 0 := by
  have hc := Clasper.GraphLink.cos_lt_one_of_mem hφ
  have hre : (polarPoint φ (ovalRadius φ) (planarHeight φ)).2.re = ovalRadius φ * cos φ := by
    simp [polarPoint, Complex.exp_ofReal_mul_I_re]
  have him : (polarPoint φ (ovalRadius φ) (planarHeight φ)).2.im = ovalRadius φ * sin φ := by
    simp [polarPoint, Complex.exp_ofReal_mul_I_im]
  rw [mirrorMap_stageCurve_three]
  have key : nodePoint k (slotRot j (polarPoint φ (ovalRadius φ) (planarHeight φ))) =
      nodeTurn j (k • starPoint (polarPoint φ (ovalRadius φ) (planarHeight φ)) +
        bandShift j k (ovalRadius φ * cos φ) (ovalRadius φ * sin φ)) := by
    rcases le_or_gt (cos φ) (21 / 25) with hl | hl
    · have hall : ∀ i, slotX i
          (slotRot j (polarPoint φ (ovalRadius φ) (planarHeight φ))).2 ≤ 251 / 100 := fun i => by
        have := Clasper.GraphLink.slotX_nodeCurve_le b 1 j i hl
        simp only [nodeCurve, Clasper.GraphLink.nodeRadius_one, slotRot, polarPoint] at this ⊢
        linarith
      rw [nodePoint_eq_smul k hall, starPoint_slotRot,
        bandShift_eq_zero _ _ _ (by linarith [ovalRadius_mul_cos_le hl]), add_zero, nodeTurn_smul]
    · have hs := abs_pos.2 (Clasper.GraphLink.sin_ne_zero_of_cos hc (by linarith))
      have hR := Clasper.GraphLink.one_le_ovalRadius hc
      have hx : -(1 / 2) ≤ (polarPoint φ (ovalRadius φ) (planarHeight φ)).2.re := by
        rw [hre]; nlinarith
      have hy : |(polarPoint φ (ovalRadius φ) (planarHeight φ)).2.im| ≤ 12 / 5 := by
        rw [him, ovalRadius_eq_leg (by linarith), abs_mul,
          abs_of_pos (show 0 < 8 / 5 / |sin φ| by positivity), div_mul_cancel₀ _ hs.ne']
        norm_num
      have := nodePoint_slotRot k j (h := planarHeight φ) hx hy
      rwa [hre, him] at this
  rw [key]
  have hb := breadth_pos.ne'
  have h3 : √3 ≠ 0 := by positivity
  ext l
  simp only [bandShift, planarHeight, planeHeight, axialA, axialB]
  generalize liftStep (ovalRadius φ * cos φ) = L
  generalize alongShift j k (ovalRadius φ * cos φ) (ovalRadius φ * sin φ) = S
  fin_cases j <;> fin_cases l <;>
    simp [nodeTurn, slotPoint, starPoint, starBack, polarPoint, reach,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
      show (1 : Fin 3) - 2 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] <;>
    field_simp <;> ring

end Manifold3.GraphLink

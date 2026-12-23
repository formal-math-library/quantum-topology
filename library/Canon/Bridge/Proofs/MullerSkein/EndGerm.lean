import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftPath
import Canon.Lemmas.Analysis.RadialGerm

/-!
# The twist of a curve at its end in a box

A curve that starts at a marked point is twisted inside a box there towards a slope, at fixed
distance from the point. The twists form a smooth family of immersed curves, and the last one
leaves the boundary transversally.

## Main definitions and results

* `Canon.MarkedSurface.BoundaryBox.EndGerm`: the start of a curve in polar coordinates of a box;
* `Canon.MarkedSurface.BoundaryBox.exists_endGerm`: every immersed curve has one;
* `Canon.MarkedSurface.BoundaryBox.EndGerm.push`: the twisted curves, with
  `contMDiffOn_push`, `velocity_push_ne_zero`, `push_mem_boundary_iff`, `coord_velocity_push`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {p : S.carrier}

/-- A parameter counted from one of the two ends of the unit interval. -/
def fromEndTime (b : Bool) (t : ℝ) : ℝ := bif b then 1 - t else t

@[simp] lemma fromEndTime_false (t : ℝ) : fromEndTime false t = t := rfl

@[simp] lemma fromEndTime_true (t : ℝ) : fromEndTime true t = 1 - t := rfl

lemma fromEndTime_mem {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fromEndTime b t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [ht.1, ht.2]

@[simp] lemma fromEndTime_fromEndTime (b : Bool) (t : ℝ) :
    fromEndTime b (fromEndTime b t) = t := by
  cases b <;> simp

lemma fromEndTime_zero (b : Bool) : fromEndTime b 0 = endParam b := by cases b <;> simp [endParam]

lemma contDiff_fromEndTime (b : Bool) : ContDiff ℝ ∞ (fromEndTime b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

namespace BoundaryBox

variable (B : BoundaryBox S p)

lemma point_zero : B.point 0 = p := by rw [← B.coord_self, B.point_coord p B.mem_nbhd]

lemma contMDiffOn_point_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : α → EuclideanSpace ℝ (Fin 2)} {s : Set α} (hf : ContDiffOn ℝ ∞ f s)
    (h : ∀ x ∈ s, f x ∈ B.coord '' B.nbhd) :
    ContMDiffOn 𝓘(ℝ, α) (𝓡∂ 2) ∞ (fun x => B.point (f x)) s :=
  B.contMDiffOn_point.comp hf.contMDiffOn h

/-- A curve has velocity zero where its coordinates have. -/
lemma velocity_eq_zero_of_coord {δ : ℝ → S.carrier} {U : Set ℝ} (hU : IsOpen U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (htU : t ∈ U)
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1 ∩ U, δ x ∈ B.nbhd)
    (hd : DifferentiableWithinAt ℝ (fun x => B.coord (δ x)) (Icc 0 1 ∩ U) t)
    (h0 : derivWithin (fun x => B.coord (δ x)) (Icc 0 1 ∩ U) t = 0) :
    curveVelocityWithin S true δ t = 0 := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1 ∩ U) t :=
    (((uniqueDiffOn_Icc zero_lt_one).inter hU) t ⟨ht, htU⟩).uniqueMDiffWithinAt
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) δ (Icc 0 1) t (1 : ℝ) = 0
  rw [← mfderivWithin_inter (hU.mem_nhds htU),
    mfderivWithin_congr_of_mem (f := fun x => B.point (B.coord (δ x)))
      (fun x hx => (B.point_coord _ (hmem x hx)).symm) ⟨ht, htU⟩,
    show (fun x => B.point (B.coord (δ x))) = B.point ∘ fun x => B.coord (δ x) from rfl,
    mfderivWithin_comp t ((B.contMDiffOn_point _ (mem_image_of_mem _ (hmem t ⟨ht, htU⟩))
      ).mdifferentiableWithinAt (by simp)) hd.mdifferentiableWithinAt
      (fun x hx => mem_image_of_mem _ (hmem x hx)) hu]
  have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun x => B.coord (δ x)) (Icc 0 1 ∩ U) t (1 : ℝ) =
      derivWithin (fun x => B.coord (δ x)) (Icc 0 1 ∩ U) t := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  show mfderivWithin (𝓡 2) (𝓡∂ 2) B.point (B.coord '' B.nbhd) _
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun x => B.coord (δ x)) (Icc 0 1 ∩ U) t (1 : ℝ)) = 0
  rw [e, h0]
  exact map_zero _

/-- The twist fixes the origin. -/
lemma twist_zero (σ : ℝ) (a : ℝ → ℝ) : HalfPolar.twist σ a 0 = 0 := by
  ext i
  fin_cases i <;> simp [HalfPolar.twist, HalfPolar.point]

/-- The start of the curve `δ` in the box, in polar coordinates: it is the parameter times a
curve `q` in the domain of the coordinates, its norm increases, and `G` gives its slope at each
norm. -/
structure EndGerm (δ : ℝ → S.carrier) where
  /-- The length of the window. -/
  width : ℝ
  /-- The coordinates divided by the parameter. -/
  q : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- The slope at each distance from the point. -/
  G : ℝ → ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 4
  mem : ∀ τ ∈ Icc 0 width, δ τ ∈ B.nbhd
  contDiffOn_q : ContDiffOn ℝ ∞ q (Icc 0 width)
  eq_smul : ∀ τ ∈ Icc 0 width, B.coord (δ τ) = τ • q τ
  mem_domain : ∀ τ ∈ Icc 0 width, q τ ∈ HalfPolar.domain
  q_nonneg : 0 ≤ q 0 0
  strictMono : StrictMonoOn (fun τ => ‖B.coord (δ τ)‖) (Icc 0 width)
  continuousOn_G : ContinuousOn G (Ioc 0 ‖B.coord (δ width)‖)
  slope_eq : ∀ τ ∈ Ioc 0 width, HalfPolar.slope (B.coord (δ τ)) = G ‖B.coord (δ τ)‖
  surj : ∀ r ∈ Ioc 0 ‖B.coord (δ width)‖, ∃ τ ∈ Ioc 0 width, ‖B.coord (δ τ)‖ = r

/-- A twist of a family of points by a family of amounts is smooth. -/
lemma contDiffOn_twist_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {σ : ℝ}
    {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) {u : α → ℝ} {f : α → EuclideanSpace ℝ (Fin 2)}
    {s : Set α} (hu : ContDiffOn ℝ ∞ u s) (hf : ContDiffOn ℝ ∞ f s)
    (hdom : ∀ x ∈ s, f x ∈ HalfPolar.domain) :
    ContDiffOn ℝ ∞ (fun x => HalfPolar.twist σ (fun r => A (u x, r)) (f x)) s :=
  ContDiffOn.comp (f := fun x => (u x, f x))
    (HalfPolar.contDiffOn_twist (P := ℝ) (σ := σ) (A := A) hA) (hu.prodMk hf)
    fun x hx => ⟨mem_univ _, hdom x hx⟩

/-- An immersed curve from the point of a box has a germ there. -/
theorem exists_endGerm {δ : ℝ → S.carrier} (hδ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ (Icc 0 1))
    (hv : curveVelocityWithin S true δ 0 ≠ 0) (h0 : δ 0 = p) : Nonempty (B.EndGerm δ) := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨w, hw, hw4, hmem⟩ : ∃ w > 0, w ≤ 1 / 4 ∧ ∀ τ ∈ Icc (0 : ℝ) w, δ τ ∈ B.nbhd := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hδ.continuousOn 0 h00).preimage_mem_nhdsWithin
        (B.isOpen_nbhd.mem_nhds (h0.symm ▸ B.mem_nbhd : δ 0 ∈ B.nbhd)))
    refine ⟨min (ε / 2) (1 / 4), lt_min (half_pos hε) (by norm_num), min_le_right _ _,
      fun τ hτ => hsub ⟨?_, ⟨hτ.1, hτ.2.trans ((min_le_right _ _).trans (by norm_num))⟩⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    linarith [hτ.2, min_le_left (ε / 2) (1 / 4)]
  have hI : Icc (0 : ℝ) w ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  have hz : ContDiffOn ℝ ∞ (fun τ => B.coord (δ τ)) (Icc 0 w) :=
    contMDiffOn_iff_contDiffOn.1 (B.contMDiffOn_coord.comp (hδ.mono hI) hmem)
  have hz0 : B.coord (δ 0) = 0 := by rw [h0, B.coord_self]
  have hder : derivWithin (fun τ => B.coord (δ τ)) (Icc 0 w) 0 ≠ 0 := fun h => by
    have e : Icc (0 : ℝ) 1 ∩ Iio w ⊆ Icc 0 w := fun x hx => ⟨hx.1.1, le_of_lt hx.2⟩
    have hd := (hz.differentiableOn (by simp) 0 ⟨le_rfl, hw.le⟩).mono e
    refine hv (B.velocity_eq_zero_of_coord isOpen_Iio h00 hw
      (fun x hx => hmem x (e hx)) hd ?_)
    rw [((hz.differentiableOn (by simp) 0 ⟨le_rfl, hw.le⟩).hasDerivWithinAt.mono e).derivWithin
      (((uniqueDiffOn_Icc zero_lt_one).inter isOpen_Iio) 0 ⟨h00, hw⟩), h]
  obtain ⟨w', q, G, hw', hw'le, hq, -, hzq, hq0, hmono, hG, hslope, hsurj⟩ :=
    HalfPolar.exists_window hw hz hz0
      (fun τ hτ => B.coord_nonneg _ (hmem τ hτ)) hder
  exact ⟨⟨w', q, G, hw', hw'le.trans hw4, fun τ hτ => hmem τ ⟨hτ.1, hτ.2.trans hw'le⟩, hq,
    fun τ hτ => (hzq τ hτ).1, fun τ hτ => (hzq τ hτ).2, hq0, hmono, hG, hslope, hsurj⟩⟩

namespace EndGerm

variable {B} {δ : ℝ → S.carrier} (g : B.EndGerm δ)

/-- The amount of the twist at the time `u` and the distance `r` from the point, inside the
radius `ρ`. -/
def amount (ρ : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.smoothTransition x.1 / 2 * Real.smoothTransition ((ρ - x.2) / (ρ / 2))

lemma contDiff_amount (ρ : ℝ) : ContDiff ℝ ∞ (amount ρ) :=
  ((Real.smoothTransition.contDiff.comp contDiff_fst).div_const 2).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_snd).div_const _))

lemma amount_mem (ρ : ℝ) (x : ℝ × ℝ) : amount ρ x ∈ Icc (0 : ℝ) (1 / 2) := by
  have a := Real.smoothTransition.nonneg x.1
  have b := Real.smoothTransition.le_one x.1
  have c := Real.smoothTransition.nonneg ((ρ - x.2) / (ρ / 2))
  have d := Real.smoothTransition.le_one ((ρ - x.2) / (ρ / 2))
  constructor <;> simp only [amount] <;> nlinarith

lemma amount_of_le {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) {r : ℝ} (hr : ρ ≤ r) : amount ρ (u, r) = 0 := by
  simp [amount, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (show ρ - r ≤ 0 by linarith) (half_pos hρ).le)]

lemma amount_of_le_half {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) {r : ℝ} (hr : r ≤ ρ / 2) :
    amount ρ (u, r) = Real.smoothTransition u / 2 := by
  rw [amount, Real.smoothTransition.one_of_one_le
    ((one_le_div (half_pos hρ)).2 (show ρ / 2 ≤ ρ - r by linarith)), mul_one]

/-- The curve twisted towards the slope `σ` inside the radius `ρ`, at the time `u`. -/
def push (g : B.EndGerm δ) (σ ρ : ℝ) (u τ : ℝ) : S.carrier :=
  if τ < g.width then B.point (HalfPolar.twist σ (fun r => amount ρ (u, r)) (B.coord (δ τ)))
  else δ τ

include g in
lemma coord_mem_domain {τ : ℝ} (hτ : τ ∈ Ioc 0 g.width) :
    B.coord (δ τ) ∈ HalfPolar.domain := by
  rw [g.eq_smul τ (Ioc_subset_Icc_self hτ)]
  exact HalfPolar.smul_mem_domain hτ.1 (g.mem_domain τ (Ioc_subset_Icc_self hτ))

include g in
lemma coord_zero : B.coord (δ 0) = 0 := by
  rw [g.eq_smul 0 ⟨le_rfl, g.width_pos.le⟩, zero_smul]

include g in
lemma apply_zero : δ 0 = p := by
  rw [← B.point_coord _ (g.mem 0 ⟨le_rfl, g.width_pos.le⟩), g.coord_zero, ← B.coord_self,
    B.point_coord p B.mem_nbhd]

include g in
lemma norm_pos {τ : ℝ} (hτ : τ ∈ Ioc 0 g.width) : 0 < ‖B.coord (δ τ)‖ :=
  norm_pos_iff.2 (HalfPolar.ne_zero (g.coord_mem_domain hτ))

variable {σ ρ : ℝ} (hσ : |σ| < 1) (hρ : 0 < ρ) (hρw : ρ < ‖B.coord (δ g.width)‖) (hρ1 : ρ ≤ 1)

include g in
lemma twist_mem (hσ : |σ| < 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (u : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc 0 g.width) :
    HalfPolar.twist σ (fun r => amount ρ (u, r)) (B.coord (δ τ)) ∈ B.coord '' B.nbhd := by
  set z := B.coord (δ τ)
  have hz : 0 ≤ z 0 := B.coord_nonneg _ (g.mem τ hτ)
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · refine ⟨p, B.mem_nbhd, ?_⟩
    rw [B.coord_self, show z = 0 from g.coord_zero, twist_zero]
  by_cases hr : ρ ≤ ‖z‖
  · rw [HalfPolar.twist_of_eq_zero (g.coord_mem_domain ⟨hτ0, hτ.2⟩) (amount_of_le hρ u hr)]
    exact mem_image_of_mem _ (g.mem τ hτ)
  · refine B.mem_image _ (HalfPolar.twist_apply_zero_nonneg hz hσ.le
      ⟨(amount_mem ρ _).1, (amount_mem ρ _).2.trans (by norm_num)⟩) fun i => ?_
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (by rw [HalfPolar.norm_twist]; linarith [not_le.1 hr])

include hσ hρ hρ1 in
/-- In the window the twisted curve is given by its coordinates. -/
lemma coord_push (u : ℝ) {τ : ℝ} (hτ : τ ∈ Ico 0 g.width) :
    g.push σ ρ u τ ∈ B.nbhd ∧ B.coord (g.push σ ρ u τ) =
      HalfPolar.twist σ (fun r => amount ρ (u, r)) (B.coord (δ τ)) := by
  rw [push, if_pos hτ.2]
  exact B.point_mem (g.twist_mem hσ hρ hρ1 u (Ico_subset_Icc_self hτ))

include hρ in
/-- Far from the point the curve is not moved. -/
lemma push_of_le (u : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (h : τ < g.width → ρ ≤ ‖B.coord (δ τ)‖) : g.push σ ρ u τ = δ τ := by
  unfold push
  split_ifs with hw
  · rw [HalfPolar.twist_of_eq_zero (g.coord_mem_domain ⟨hτ, hw.le⟩) (amount_of_le hρ u (h hw)),
      B.point_coord _ (g.mem τ ⟨hτ.le, hw.le⟩)]
  · rfl

include hσ hρ hρ1 in
lemma push_zero (u : ℝ) : g.push σ ρ u 0 = δ 0 := by
  obtain ⟨hn, hc⟩ := g.coord_push hσ hρ hρ1 u ⟨le_rfl, g.width_pos⟩
  rw [g.coord_zero, twist_zero] at hc
  rw [← B.point_coord _ hn, hc, B.point_zero, g.apply_zero]

/-- At time `0` nothing is moved. -/
lemma push_time_zero {τ : ℝ} (hτ : 0 ≤ τ) : g.push σ ρ 0 τ = δ τ := by
  unfold push
  split_ifs with hw
  · rcases hτ.eq_or_lt with rfl | hτ0
    · rw [g.coord_zero, twist_zero, B.point_zero, g.apply_zero]
    · rw [HalfPolar.twist_of_eq_zero (g.coord_mem_domain ⟨hτ0, hw.le⟩) (by simp [amount]),
        B.point_coord _ (g.mem τ ⟨hτ, hw.le⟩)]
  · rfl

/-- The coordinates of the twisted curve divided by the parameter, where the twist is constant. -/
def scaled (g : B.EndGerm δ) (σ : ℝ) (u τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  HalfPolar.twist σ (fun _ => Real.smoothTransition u / 2) (g.q τ)

include hσ hρ hρ1 in
lemma coord_push_eq_smul (u : ℝ) {τ : ℝ} (hτ : τ ∈ Ico 0 g.width)
    (hr : ‖B.coord (δ τ)‖ ≤ ρ / 2) : B.coord (g.push σ ρ u τ) = τ • g.scaled σ u τ := by
  rw [(g.coord_push hσ hρ hρ1 u hτ).2]
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · rw [zero_smul, g.coord_zero, twist_zero]
  · rw [g.eq_smul τ (Ico_subset_Icc_self hτ)] at hr ⊢
    exact HalfPolar.twist_smul hτ0 (amount_of_le_half hρ u hr)

lemma contDiffOn_scaled :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => g.scaled σ x.1 x.2) (univ ×ˢ Icc 0 g.width) := by
  have hA : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition x.1 / 2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).div_const 2
  exact contDiffOn_twist_comp (u := fun x : ℝ × ℝ => x.1) (f := fun x : ℝ × ℝ => g.q x.2) hA
    contDiff_fst.contDiffOn (g.contDiffOn_q.comp contDiff_snd.contDiffOn fun x hx => hx.2)
    fun x hx => g.mem_domain _ hx.2

include hσ hρ hρ1 in
/-- Inside the window, off the point, the twisted curves form a smooth family. -/
lemma contMDiffOn_push_window (hδ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun x : ℝ × ℝ =>
        B.point (HalfPolar.twist σ (fun r => amount ρ (x.1, r)) (B.coord (δ x.2))))
      {x | 0 < x.2 ∧ x.2 < g.width} := by
  have hz : ContDiffOn ℝ ∞ (fun τ => B.coord (δ τ)) (Icc 0 g.width) :=
    contMDiffOn_iff_contDiffOn.1 (B.contMDiffOn_coord.comp
      (hδ.mono fun τ hτ => ⟨hτ.1, hτ.2.trans (by linarith [g.width_le])⟩) g.mem)
  exact B.contMDiffOn_point_comp (contDiffOn_twist_comp (u := fun x : ℝ × ℝ => x.1)
    (f := fun x : ℝ × ℝ => B.coord (δ x.2)) (contDiff_amount ρ) contDiff_fst.contDiffOn
    (hz.comp contDiff_snd.contDiffOn fun x hx => ⟨hx.1.le, hx.2.le⟩)
    fun x hx => g.coord_mem_domain ⟨hx.1, hx.2.le⟩)
    fun x hx => g.twist_mem hσ hρ hρ1 x.1 ⟨hx.1.le, hx.2.le⟩

include g in
lemma exists_norm_eq {r : ℝ} (hr : 0 < r) (hrw : r < ‖B.coord (δ g.width)‖) :
    ∃ a ∈ Ioo 0 g.width, ‖B.coord (δ a)‖ = r ∧
      (∀ τ ∈ Icc 0 g.width, τ ≤ a → ‖B.coord (δ τ)‖ ≤ r) ∧
      ∀ τ ∈ Icc 0 g.width, a ≤ τ → r ≤ ‖B.coord (δ τ)‖ := by
  obtain ⟨a, ha, e⟩ := g.surj r ⟨hr, hrw.le⟩
  refine ⟨a, ⟨ha.1, ha.2.lt_of_ne fun h => hrw.ne (by rw [← e, h])⟩, e,
    fun τ hτ h => ?_, fun τ hτ h => ?_⟩
  · exact e ▸ g.strictMono.monotoneOn hτ (Ioc_subset_Icc_self ha) h
  · exact e ▸ g.strictMono.monotoneOn (Ioc_subset_Icc_self ha) hτ h

include hσ hρ hρw hρ1 in
/-- The twisted curves form a smooth family. -/
theorem contMDiffOn_push (hδ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun x : ℝ × ℝ => g.push σ ρ x.1 x.2)
      (univ ×ˢ Icc 0 1) := by
  obtain ⟨a, ha, hae, hale, hage⟩ := g.exists_norm_eq hρ hρw
  obtain ⟨b, hb, hbe, hble, -⟩ := g.exists_norm_eq (half_pos hρ) (by linarith)
  refine ContMDiffOn.mono (s := ((univ ×ˢ Icc (0 : ℝ) 1) ∩ {x | x.2 < b}) ∪
    ((univ ×ˢ Icc (0 : ℝ) 1) ∩ {x | 0 < x.2 ∧ x.2 < g.width}) ∪
    ((univ ×ˢ Icc (0 : ℝ) 1) ∩ {x | a < x.2})) ?_ fun x hx => ?_
  swap
  · rcases lt_or_ge x.2 b with h | h
    · exact .inl (.inl ⟨hx, h⟩)
    rcases lt_or_ge x.2 g.width with h' | h'
    · exact .inl (.inr ⟨hx, hb.1.trans_le h, h'⟩)
    · exact .inr ⟨hx, ha.2.trans_le h'⟩
  intro x hx
  have hwin : ∀ τ, 0 ≤ τ → τ < g.width → τ ∈ Icc (0 : ℝ) g.width := fun τ h h' => ⟨h, h'.le⟩
  rcases (show x ∈ (univ ×ˢ Icc (0 : ℝ) 1) ∧ (x.2 < b ∨ (0 < x.2 ∧ x.2 < g.width) ∨ a < x.2) by
    rcases hx with (h | h) | h
    exacts [⟨h.1, .inl h.2⟩, ⟨h.1, .inr (.inl h.2)⟩, ⟨h.1, .inr (.inr h.2)⟩]) with ⟨hx', h⟩
  suffices hmain : ∀ U : Set (ℝ × ℝ), IsOpen U → x ∈ U → ∀ f : ℝ × ℝ → S.carrier,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f ((univ ×ˢ Icc 0 1) ∩ U) →
      EqOn (fun x : ℝ × ℝ => g.push σ ρ x.1 x.2) f ((univ ×ˢ Icc 0 1) ∩ U) →
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun x : ℝ × ℝ => g.push σ ρ x.1 x.2)
        (univ ×ˢ Icc 0 1) x by
    refine ContMDiffWithinAt.mono ?_ (union_subset (union_subset inter_subset_left
      inter_subset_left) inter_subset_left)
    rcases h with h | ⟨h, h'⟩ | h
    · -- near the point
      refine hmain {x | x.2 < b} (isOpen_lt continuous_snd continuous_const) h
        (fun x => B.point (x.2 • g.scaled σ x.1 x.2)) ?_ fun y hy => ?_
      · refine B.contMDiffOn_point_comp (contDiff_snd.contDiffOn.smul
          (g.contDiffOn_scaled.mono fun y hy => ⟨mem_univ _, hy.1.2.1, (hy.2.trans hb.2).le⟩))
          fun y hy => ?_
        rw [← g.coord_push_eq_smul hσ hρ hρ1 y.1 ⟨hy.1.2.1, hy.2.trans hb.2⟩
          (hble _ (hwin _ hy.1.2.1 (hy.2.trans hb.2)) hy.2.le)]
        exact mem_image_of_mem _ (g.coord_push hσ hρ hρ1 y.1 ⟨hy.1.2.1, hy.2.trans hb.2⟩).1
      · show _ = B.point _
        rw [← g.coord_push_eq_smul hσ hρ hρ1 y.1 ⟨hy.1.2.1, hy.2.trans hb.2⟩
          (hble _ (hwin _ hy.1.2.1 (hy.2.trans hb.2)) hy.2.le), B.point_coord _
          (g.coord_push hσ hρ hρ1 y.1 ⟨hy.1.2.1, hy.2.trans hb.2⟩).1]
    · -- inside the window
      refine hmain {x | 0 < x.2 ∧ x.2 < g.width}
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)) ⟨h, h'⟩
        (fun x => B.point (HalfPolar.twist σ (fun r => amount ρ (x.1, r)) (B.coord (δ x.2))))
        ?_ fun y hy => if_pos hy.2.2
      exact (g.contMDiffOn_push_window hσ hρ hρ1 hδ).mono inter_subset_right
    · -- outside
      refine hmain {x | a < x.2} (isOpen_lt continuous_const continuous_snd) h
        (fun x => δ x.2) ?_ fun y hy => g.push_of_le hρ y.1 (ha.1.trans hy.2)
          fun hw => hage _ ⟨hy.1.2.1, hw.le⟩ (le_of_lt hy.2)
      exact hδ.comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn fun y hy => hy.1.2
  intro U hU hxU f hf he
  exact ((hf x ⟨hx', hxU⟩).congr he (he ⟨hx', hxU⟩)).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (hU.mem_nhds hxU))

include hσ hρ hρw hρ1 in
/-- The twisted curves are immersed. -/
theorem velocity_push_ne_zero (hδ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ (Icc 0 1))
    (hv : ∀ τ ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true δ τ ≠ 0) (u : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : curveVelocityWithin S true (g.push σ ρ u) τ ≠ 0 := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g.push σ ρ u) (Icc 0 1) :=
    (g.contMDiffOn_push hσ hρ hρw hρ1 hδ).comp
      (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)).contMDiffOn
      fun x hx => ⟨mem_univ u, hx⟩
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · intro h0
    obtain ⟨b, hb, -, hble, -⟩ := g.exists_norm_eq (half_pos hρ) (by linarith)
    have hd := B.hasDerivWithinAt_coord (a := true) (hp.mdifferentiableOn (by simp) 0 hτ)
      (g.coord_push hσ hρ hρ1 u ⟨le_rfl, g.width_pos⟩).1
    rw [h0, map_zero] at hd
    have hsub : Ico (0 : ℝ) b ⊆ Icc 0 1 := fun x hx =>
      ⟨hx.1, by linarith [hx.2, hb.2, g.width_le]⟩
    have h1 : HasDerivWithinAt (fun τ => τ • g.scaled σ u τ) (g.scaled σ u 0) (Ico 0 b) 0 := by
      have hs : DifferentiableWithinAt ℝ (g.scaled σ u) (Ico 0 b) 0 :=
        ((g.contDiffOn_scaled.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun x hx => ⟨mem_univ u, hx⟩).differentiableOn (by simp) 0
            ⟨le_rfl, g.width_pos.le⟩).mono fun x hx => ⟨hx.1, (hx.2.trans hb.2).le⟩
      simpa using (hasDerivWithinAt_id (0 : ℝ) (Ico 0 b)).fun_smul hs.hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun τ => τ • g.scaled σ u τ) 0 (Ico 0 b) 0 :=
      (hd.mono hsub).congr (fun x hx => (g.coord_push_eq_smul hσ hρ hρ1 u
        ⟨hx.1, hx.2.trans hb.2⟩ (hble _ ⟨hx.1, (hx.2.trans hb.2).le⟩ hx.2.le)).symm)
        (by simp [g.coord_push_eq_smul hσ hρ hρ1 u ⟨le_rfl, g.width_pos⟩
          (hble _ ⟨le_rfl, g.width_pos.le⟩ hb.1.le)])
    have := (uniqueDiffOn_Ico 0 b 0 ⟨le_rfl, hb.1⟩).eq_deriv _ h1 h2
    exact HalfPolar.ne_zero
      (HalfPolar.twist_mem_domain (g.mem_domain 0 ⟨le_rfl, g.width_pos.le⟩)) this
  intro h0
  rcases lt_or_ge τ g.width with hw | hw
  · have hU : IsOpen (Ioo (0 : ℝ) g.width) := isOpen_Ioo
    set s := Icc (0 : ℝ) 1 ∩ Ioo 0 g.width
    have hs : UniqueDiffWithinAt ℝ s τ :=
      ((uniqueDiffOn_Icc zero_lt_one).inter hU) τ ⟨hτ, hτ0, hw⟩
    have hy := (B.hasDerivWithinAt_coord (a := true) (hp.mdifferentiableOn (by simp) τ hτ)
      (g.coord_push hσ hρ hρ1 u ⟨hτ0.le, hw⟩).1).mono (inter_subset_left : s ⊆ Icc 0 1)
    rw [h0, map_zero] at hy
    have hinv : EqOn (fun x => B.coord (δ x))
        (fun x => HalfPolar.untwist σ (fun r => amount ρ (u, r)) (B.coord (g.push σ ρ u x))) s :=
      fun x hx => by
        show B.coord (δ x) = HalfPolar.untwist σ _ (B.coord (g.push σ ρ u x))
        rw [(g.coord_push hσ hρ hρ1 u ⟨hx.2.1.le, hx.2.2⟩).2, HalfPolar.untwist_twist
          (g.coord_mem_domain ⟨hx.2.1, hx.2.2.le⟩)
          (by linarith [(amount_mem ρ (u, ‖B.coord (δ x)‖)).2])]
    have hdom : B.coord (g.push σ ρ u τ) ∈ HalfPolar.domain := by
      rw [(g.coord_push hσ hρ hρ1 u ⟨hτ0.le, hw⟩).2]
      exact HalfPolar.twist_mem_domain (g.coord_mem_domain ⟨hτ0, hw.le⟩)
    have hun : HasFDerivAt (HalfPolar.untwist σ fun r => amount ρ (u, r))
        _ (B.coord (g.push σ ρ u τ)) :=
      (((HalfPolar.contDiffOn_untwist (σ := σ) (a := fun r => amount ρ (u, r))
      ((contDiff_amount ρ).comp (contDiff_const.prodMk contDiff_id))
      fun r => by linarith [(amount_mem ρ (u, r)).2]).contDiffAt
      (HalfPolar.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)).hasFDerivAt
    have hz : HasDerivWithinAt (fun x => B.coord (δ x)) _ s τ :=
      (hun.comp_hasDerivWithinAt (f := fun x => B.coord (g.push σ ρ u x)) τ hy).congr
        (fun x hx => hinv hx) (hinv ⟨hτ, hτ0, hw⟩)
    rw [map_zero] at hz
    exact hv τ hτ (B.velocity_eq_zero_of_coord hU hτ ⟨hτ0, hw⟩
      (fun x hx => g.mem x ⟨hx.2.1.le, hx.2.2.le⟩) hz.differentiableWithinAt
      (hz.derivWithin hs))
  · obtain ⟨a, ha, -, -, hage⟩ := g.exists_norm_eq hρ hρw
    refine hv τ hτ (Eq.trans ?_ h0)
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) δ (Icc 0 1) τ (1 : ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (g.push σ ρ u) (Icc 0 1) τ (1 : ℝ)
    have he : (g.push σ ρ u) =ᶠ[𝓝[Icc 0 1] τ] δ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (ha.2.trans_le hw))]
        with x hx
      exact g.push_of_le hρ u (ha.1.trans hx) fun hxw => hage _ ⟨(ha.1.trans hx).le, hxw.le⟩ hx.le
    rw [he.mfderivWithin_eq (he.self_of_nhdsWithin hτ)]
    rfl

include hσ hρ hρ1 in
/-- Past the point the twisted curves stay in the interior. -/
theorem push_mem_boundary_iff (hb : ∀ τ ∈ Icc (0 : ℝ) (3 / 4), δ τ ∈ S.boundary ↔ τ = 0)
    (u : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 4)) : g.push σ ρ u τ ∈ S.boundary ↔ τ = 0 := by
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · rw [g.push_zero hσ hρ hρ1 u]
    exact hb 0 hτ
  refine iff_of_false (fun h => ?_) hτ0.ne'
  by_cases hw : τ < g.width
  · obtain ⟨hn, hc⟩ := g.coord_push hσ hρ hρ1 u ⟨hτ0.le, hw⟩
    have h0 := (B.coord_zero_iff _ hn).2 h
    rw [hc] at h0
    have hn' := g.mem τ ⟨hτ0.le, hw.le⟩
    refine absurd h0 (HalfPolar.twist_apply_zero_pos_of_pos ?_ hσ
      ⟨(amount_mem ρ _).1, (amount_mem ρ _).2.trans (by norm_num)⟩).ne'
    exact (B.coord_nonneg _ hn').lt_of_ne fun e =>
      hτ0.ne' ((hb τ hτ).1 ((B.coord_zero_iff _ hn').1 e.symm))
  · rw [g.push_of_le hρ u hτ0 fun h' => absurd h' hw] at h
    exact hτ0.ne' ((hb τ hτ).1 h)

include hσ hρ hρw hρ1 in
/-- The velocity at the start of the last twisted curve, in the box. -/
theorem coord_velocity_push (hδ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ (Icc 0 1)) :
    differential (𝓡∂ 2) (𝓡 2) B.coord p (curveVelocityWithin S true (g.push σ ρ 1) 0) =
      g.scaled σ 1 0 := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g.push σ ρ 1) (Icc 0 1) :=
    (g.contMDiffOn_push hσ hρ hρw hρ1 hδ).comp
      (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)).contMDiffOn
      fun x hx => ⟨mem_univ _, hx⟩
  obtain ⟨b, hb, -, hble, -⟩ := g.exists_norm_eq (half_pos hρ) (by linarith)
  have hmem := (g.coord_push hσ hρ hρ1 1 ⟨le_rfl, g.width_pos⟩).1
  have hd := B.hasDerivWithinAt_coord (a := true)
    (hp.mdifferentiableOn (by simp) 0 (left_mem_Icc.2 zero_le_one)) hmem
  rw [g.push_zero hσ hρ hρ1 1, g.apply_zero] at hd
  have hsub : Ico (0 : ℝ) b ⊆ Icc 0 1 := fun x hx =>
    ⟨hx.1, by linarith [hx.2, hb.2, g.width_le]⟩
  have h1 : HasDerivWithinAt (fun τ => τ • g.scaled σ 1 τ) (g.scaled σ 1 0) (Ico 0 b) 0 := by
    have hs : DifferentiableWithinAt ℝ (g.scaled σ 1) (Ico 0 b) 0 :=
      ((g.contDiffOn_scaled.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun x hx => ⟨mem_univ _, hx⟩).differentiableOn (by simp) 0
          ⟨le_rfl, g.width_pos.le⟩).mono fun x hx => ⟨hx.1, (hx.2.trans hb.2).le⟩
    simpa using (hasDerivWithinAt_id (0 : ℝ) (Ico 0 b)).fun_smul hs.hasDerivWithinAt
  have hsm : ∀ x ∈ Ico (0 : ℝ) b, x • g.scaled σ 1 x = B.coord (g.push σ ρ 1 x) := fun x hx =>
    (g.coord_push_eq_smul hσ hρ hρ1 1 ⟨hx.1, hx.2.trans hb.2⟩
      (hble _ ⟨hx.1, (hx.2.trans hb.2).le⟩ hx.2.le)).symm
  exact (uniqueDiffOn_Ico 0 b 0 ⟨le_rfl, hb.1⟩).eq_deriv _
    ((hd.mono hsub).congr hsm (hsm 0 ⟨le_rfl, hb.1⟩)) h1

include g in
/-- Near the point the slope tends to that of the velocity. -/
theorem tendsto_G : Tendsto g.G (𝓝[>] 0) (𝓝 (HalfPolar.slope (g.q 0))) := by
  have hc : ContinuousWithinAt (fun τ => HalfPolar.slope (g.q τ)) (Icc 0 g.width) 0 :=
    ((HalfPolar.contDiffOn_slope.continuousOn.continuousAt (HalfPolar.isOpen_domain.mem_nhds
      (g.mem_domain 0 ⟨le_rfl, g.width_pos.le⟩))).comp_continuousWithinAt
        (g.contDiffOn_q.continuousOn 0 ⟨le_rfl, g.width_pos.le⟩))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hsub⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
  set η' := min (η / 2) g.width
  have hη' : η' ∈ Ioc 0 g.width := ⟨lt_min (half_pos hη) g.width_pos, min_le_right _ _⟩
  refine ⟨‖B.coord (δ η')‖, g.norm_pos hη', fun r hr0 hr => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hr
  have hrw : r ≤ ‖B.coord (δ g.width)‖ := hr.le.trans
    (g.strictMono.monotoneOn (Ioc_subset_Icc_self hη') ⟨g.width_pos.le, le_rfl⟩ hη'.2)
  obtain ⟨τ, hτ, rfl⟩ := g.surj r ⟨hr0, hrw⟩
  have hτη : τ < η' := by
    by_contra hle
    exact absurd hr (not_lt.2
      (g.strictMono.monotoneOn (Ioc_subset_Icc_self hη') (Ioc_subset_Icc_self hτ) (not_lt.1 hle)))
  rw [← g.slope_eq τ hτ, g.eq_smul τ (Ioc_subset_Icc_self hτ), HalfPolar.slope_smul hτ.1]
  refine hsub (Ioc_subset_Icc_self hτ) ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
  linarith [min_le_left (η / 2) g.width, hτη, hτ.1]

end EndGerm

end BoundaryBox

end Canon.MarkedSurface

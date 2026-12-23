/-
Planar networks from drawings.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.TurnedBox
import Canon.Lemmas.Planar.BoxCircle
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PictureRegions
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Strands

/-!
# Planar networks from drawings

A drawing without ends has discs about its vertices. Turned standard boxes are put into these discs.
Then the rest of the drawing consists of the curves of a planar network, whose positive regions are
the white regions of the drawing.

## Main definitions

* `Checks.BoxTangle.IsClosedDrawing`: a drawing without ends.
* `Checks.BoxTangle.IsPlaced`: boxes in the discs of a drawing.
* `Checks.BoxTangle.IsNetworkOf`: a labelled network is cut out of a drawing.

## Main results

* `Checks.BoxTangle.IsClosedDrawing.exists_curveSystem`: the curves.
* `Checks.BoxTangle.IsClosedDrawing.eventually_isShadedAt`: the regions next to them at the boxes.
* `Checks.BoxTangle.IsClosedDrawing.exists_network`: the network.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (discs shade)
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type} {m : ι → ℕ} {w : List (ShadedPlanar.Slice ι)} {v : ι → ℂ} {ρ : ι → ℝ}
  {D : Set ℂ} {J : ℕ → ℂ ≃ₜ ℂ} {c : ι → ℂ ≃ₜ ℂ}

/-- The set `D` is a drawing without ends of the list `w`, whose discs `i` have `2 m i` marked
points and lie in white regions. About every vertex `v i` there is a disc of radius `2 ρ i` in which
`D` consists of the rays to the marked points. -/
structure IsClosedDrawing (m : ι → ℕ) (w : List (ShadedPlanar.Slice ι)) (v : ι → ℂ) (ρ : ι → ℝ)
    (D : Set ℂ) : Prop where
  isDrawing : ∃ s t r, IsDrawing (fun i => (false, m i)) v s t r ∅ w ∅ D
  isShaded : IsShaded (fun i => (false, m i)) false w
  mem : ∀ i, i ∈ discs w
  pos : ∀ i, 0 < ρ i
  disjoint : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j))
  mem_iff : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), z ∈ D ↔ z - v i ∈ cone (2 * m i)

/-- The charts `c i` place turned standard boxes in the discs about the vertices `v i`. -/
structure IsPlaced (J : ℕ → ℂ ≃ₜ ℂ) (m : ι → ℕ) (v : ι → ℂ) (ρ : ι → ℝ) (c : ι → ℂ ≃ₜ ℂ) :
    Prop where
  isTurn : ∀ k, ∃ s, IsTurn k s (J k)
  isOrientedDiffeo : ∀ i, IsOrientedDiffeo (c i)
  apply_eq : ∀ i z, c i z = v i + ρ i * J (m i) z

/-- What the boxes leave of the drawing. -/
def rest (m : ι → ℕ) (c : ι → ℂ ≃ₜ ℂ) (D : Set ℂ) : Set ℂ :=
  D \ ⋃ i, c i '' interior (standardBox (m i))

/-- The marked points of the boxes. -/
def boxMarks (m : ι → ℕ) (c : ι → ℂ ≃ₜ ℂ) : Set ℂ :=
  {p | ∃ i j, c i (standardBoxMark (m i) j) = p}

/-- There are such charts. -/
theorem exists_isPlaced (hJ : ∀ k, ∃ s, IsTurn k s (J k)) (m : ι → ℕ) (v : ι → ℂ)
    (hρ : ∀ i, 0 < ρ i) : ∃ c, IsPlaced J m v ρ c := by
  refine ⟨fun i => (J (m i)).trans (PlaneDiffeo.affineHomeomorph 0 (v i) (ρ i) (hρ i).ne'), hJ,
    fun i => ?_, fun i z => ?_⟩
  · obtain ⟨s, hs⟩ := hJ (m i)
    exact isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 hs.diffeo).trans
      (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph 0 (v i) (hρ i)))
  · rw [Homeomorph.trans_apply, PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]

/-! ### Turned boxes in a drawing -/

namespace IsPlaced

variable (hc : IsPlaced J m v ρ c)
include hc

/-- The boxes lie in the discs about the vertices. -/
theorem box_subset {i : ι} (hρ : 0 < ρ i) : c i '' standardBox (m i) ⊆ ball (v i) (ρ i) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hs⟩ := hc.isTurn (m i)
  have h1 := mem_ball_zero_iff.1 (hs.subset (mem_image_of_mem _ hz))
  rw [hc.apply_eq, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hρ.le]
  exact mul_lt_of_lt_one_right hρ h1

/-- The centre of a box is the vertex. -/
theorem apply_centre (i : ι) : c i (centre (m i)) = v i := by
  obtain ⟨s, hs⟩ := hc.isTurn (m i)
  have h1 := hs.norm_eq (centre (m i))
  rw [sub_self, norm_zero, mul_zero, norm_eq_zero] at h1
  rw [hc.apply_eq, h1, mul_zero, add_zero]

/-- The ray through a marked point of a box. -/
theorem apply_spoke (i : ι) (j : Fin (2 * m i)) {t : ℝ} (ht : 1 / 2 ≤ t) :
    c i (centre (m i) + t * (standardBoxMark (m i) j - centre (m i))) =
      v i + t * (c i (standardBoxMark (m i) j) - v i) := by
  obtain ⟨s, hs⟩ := hc.isTurn (m i)
  rw [hc.apply_eq, hc.apply_eq, hs.apply_spoke j ht]
  ring

/-- The chart of a box along the string at a marked point. -/
theorem eventually_symm_eq (i : ι) (j : Fin (2 * m i)) : ∀ᶠ t : ℝ in 𝓝 0, (c i).symm
    (c i (standardBoxMark (m i) j) + t • (c i (standardBoxMark (m i) j) - v i)) =
      centre (m i) + (1 + t : ℝ) * (standardBoxMark (m i) j - centre (m i)) := by
  filter_upwards [lt_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)] with t ht
  rw [Homeomorph.symm_apply_eq, hc.apply_spoke i j (by linarith), Complex.real_smul]
  push_cast
  ring

/-- The derivative of the inverse chart of a box along the string at a marked point. -/
theorem fderiv_symm (i : ι) (j : Fin (2 * m i)) :
    fderiv ℝ (c i).symm (c i (standardBoxMark (m i) j)) (c i (standardBoxMark (m i) j) - v i) =
      standardBoxMark (m i) j - centre (m i) := by
  set p := c i (standardBoxMark (m i) j)
  have h1 : HasDerivAt (fun t : ℝ => p + t • (p - v i)) (p - v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p - v i)).const_add p
  have h2 : HasFDerivAt (c i).symm (fderiv ℝ (c i).symm p) (p + (0 : ℝ) • (p - v i)) := by
    rw [zero_smul, add_zero]
    exact ((hc.isOrientedDiffeo i).2.1.differentiable (by simp) p).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => centre (m i) + (1 + t : ℝ) *
      (standardBoxMark (m i) j - centre (m i))) (standardBoxMark (m i) j - centre (m i)) 0 := by
    have h4 := (((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp.mul_const
      (standardBoxMark (m i) j - centre (m i))).const_add (centre (m i))
    simpa using h4
  exact (h2.comp_hasDerivAt 0 h1).unique (h3.congr_of_eventuallyEq (hc.eventually_symm_eq i j))

/-- The distance from the edge of a box grows along the string at a marked point. -/
theorem hasFDerivAt_edgeHeight (i : ι) (j : Fin (2 * m i)) :
    DifferentiableAt ℝ (edgeHeight (m i) j ∘ (c i).symm) (c i (standardBoxMark (m i) j)) ∧
      fderiv ℝ (edgeHeight (m i) j ∘ (c i).symm) (c i (standardBoxMark (m i) j))
        (c i (standardBoxMark (m i) j) - v i) = 1 / 2 := by
  have h1 := (hc.isOrientedDiffeo i).2.1.differentiable (by simp) (c i (standardBoxMark (m i) j))
  have h2 : DifferentiableAt ℝ (edgeHeight (m i) j) ((c i).symm (c i (standardBoxMark (m i) j))) :=
    (contDiff_edgeHeight j).differentiable (by simp) _
  refine ⟨h2.comp _ h1, ?_⟩
  rw [fderiv_comp _ h2 h1, ContinuousLinearMap.comp_apply, hc.fderiv_symm, fderiv_edgeHeight]

/-- A marked point of a box is not the vertex. -/
theorem mark_ne (i : ι) (hρ : 0 < ρ i) (j : Fin (2 * m i)) :
    c i (standardBoxMark (m i) j) - v i ≠ 0 := by
  obtain ⟨s, hs⟩ := hc.isTurn (m i)
  have h1 := half_le_norm_mark j
  have h2 := hs.pos
  rw [hc.apply_eq, add_sub_cancel_left, ← norm_pos_iff, norm_mul, hs.norm_eq, Complex.norm_real,
    Real.norm_of_nonneg hρ.le]
  positivity

end IsPlaced

namespace IsClosedDrawing

variable (h : IsClosedDrawing m w v ρ D)
include h

/-- The drawing has finitely many vertices. -/
theorem finite : Finite ι :=
  finite_univ_iff.1 ((List.finite_toSet (discs w)).subset fun i _ => h.mem i)

variable (hc : IsPlaced J m v ρ c)
include hc

/-- The drawing near a turned box. -/
theorem apply_mem_iff {i : ι} {z : ℂ} (hz : ‖J (m i) z‖ ≤ 2) :
    c i z ∈ D ↔ J (m i) z ∈ cone (2 * m i) := by
  have hρ := h.pos i
  rw [hc.apply_eq, h.mem_iff i, add_sub_cancel_left, mul_mem_cone_iff hρ]
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, mul_comm]
  gcongr

/-- The marked points of the boxes belong to the drawing, with a part of the rays through them. -/
theorem spoke_mem (i : ι) (j : Fin (2 * m i)) {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    v i + t * (c i (standardBoxMark (m i) j) - v i) ∈ D := by
  obtain ⟨s, hs⟩ := hc.isTurn (m i)
  obtain ⟨r, hr, hj⟩ := hs.exists_apply_mark j
  have hρ := h.pos i
  have h1 : ‖J (m i) (standardBoxMark (m i) j)‖ < 1 :=
    mem_ball_zero_iff.1 (hs.subset (mem_image_of_mem _ (standardBoxMark_mem j)))
  rw [hc.apply_eq, add_sub_cancel_left, h.mem_iff i, add_sub_cancel_left]
  · refine Or.inr ⟨j, j.2, t * (ρ i * r), mul_nonneg ht (mul_pos hρ hr.1).le, ?_⟩
    rw [hj]
    push_cast
    ring
  · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg ht]
    exact mul_le_mul ht2 (mul_le_of_le_one_right hρ.le h1.le) (by positivity) two_pos.le

/-- The drawing crosses the edges of the boxes at their marked points. -/
theorem exists_mark {i : ι} {z : ℂ} (hz : z ∈ standardBox (m i))
    (hzi : z ∉ interior (standardBox (m i))) (hzD : c i z ∈ D) :
    ∃ j, z = standardBoxMark (m i) j := by
  obtain ⟨s, hs⟩ := hc.isTurn (m i)
  have h1 := mem_ball_zero_iff.1 (hs.subset (mem_image_of_mem _ hz))
  have h0 : J (m i) z ≠ 0 := fun h2 => by
    refine hzi (ball_centre_subset _ (mem_ball_iff_norm.2 ?_))
    have h3 := hs.norm_eq z
    rw [h2, norm_zero, eq_comm, mul_eq_zero, or_iff_right hs.pos.ne'] at h3
    rw [h3]
    norm_num
  obtain ⟨j, hj, t, ht, h2⟩ := ((h.apply_mem_iff hc (by linarith)).1 hzD).resolve_left h0
  obtain ⟨r, hr, hjr⟩ := hs.exists_apply_mark ⟨j, hj⟩
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have ht0 : 0 < t := ht.lt_of_ne fun h3 => h0 (by rw [h2, ← h3, Complex.ofReal_zero, zero_mul])
  have h3 : z = (J (m i)).symm ((t / r : ℝ) * J (m i) (standardBoxMark (m i) ⟨j, hj⟩)) := by
    rw [Homeomorph.eq_symm_apply, h2, hjr]
    push_cast
    field_simp
  obtain ⟨h4, h5⟩ := hs.symm_mul_mem_iff ⟨j, hj⟩ (div_pos ht0 hr.1)
  rw [← h3] at h4 h5
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [h3, le_antisymm (h4.1 hz) (not_lt.1 fun h6 => hzi (h5.2 h6)), Complex.ofReal_one, one_mul,
    Homeomorph.symm_apply_apply]

/-- Different boxes do not meet. -/
theorem disjoint_box {i i' : ι} (hi : i ≠ i') :
    Disjoint (c i '' standardBox (m i)) (c i' '' standardBox (m i')) := by
  have h1 : ∀ i, c i '' standardBox (m i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    (hc.box_subset (h.pos i)).trans (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith [h.pos i])))
  exact (h.disjoint hi).mono (h1 i) (h1 i')

/-- The marked points belong to the strings. -/
theorem boxMarks_subset : boxMarks m c ⊆ rest m c D := by
  rintro _ ⟨i, j, rfl⟩
  refine ⟨by simpa using h.spoke_mem hc i j zero_le_one one_le_two, fun h1 => ?_⟩
  obtain ⟨i', z, hz, h2⟩ := mem_iUnion.1 h1
  by_cases hi : i' = i
  · subst hi
    rw [(c i').injective h2] at hz
    exact ((eventually_mem_interior_standardBox j).self_of_nhds.1 hz).ne (edgeHeight_mark j)
  · exact disjoint_left.1 (h.disjoint_box hc hi) ⟨z, interior_subset hz, h2⟩
      ⟨_, standardBoxMark_mem j, rfl⟩

/-- Away from the marked points the strings do not meet the boxes. -/
theorem notMem_box {p : ℂ} (hp : p ∈ rest m c D) (hp' : p ∉ boxMarks m c) (i : ι) :
    p ∉ c i '' standardBox (m i) := by
  rintro ⟨z, hz, rfl⟩
  obtain ⟨j, rfl⟩ := h.exists_mark hc hz (fun h1 => hp.2 (mem_iUnion.2 ⟨i, z, h1, rfl⟩)) hp.1
  exact hp' ⟨i, j, rfl⟩

omit hc in
/-- A drawing without ends is compact. -/
theorem isCompact : IsCompact D := by
  obtain ⟨s, t, r, hD⟩ := h.isDrawing
  refine (isCompact_Icc (a := -r) (b := r)).reProdIm (isCompact_Icc (a := s) (b := t))
    |>.of_isClosed_subset hD.isClosed fun z hz => ?_
  obtain ⟨h1, h2⟩ := abs_lt.1 (hD.abs_re_lt z hz)
  exact ⟨⟨h1.le, h2.le⟩, le_of_not_ge fun h3 => (hD.below z h3).1 hz,
    le_of_not_ge fun h3 => (hD.above z h3).1 hz⟩

/-- Near a marked point of a box the strings lie beyond the edge. -/
theorem eventually_mem_rest_iff (i : ι) (j : Fin (2 * m i)) :
    ∀ᶠ q in 𝓝 (c i (standardBoxMark (m i) j)), q ∈ D →
      (q ∈ rest m c D ↔ 0 ≤ edgeHeight (m i) j ((c i).symm q)) := by
  have hfin := h.finite
  have h1 : ∀ᶠ q in 𝓝 (c i (standardBoxMark (m i) j)), ∀ i', i' ≠ i →
      q ∉ c i' '' standardBox (m i') := eventually_all.2 fun i' => by
    by_cases hi : i' = i
    · exact .of_forall fun _ h => absurd hi h
    · filter_upwards [((c i').isClosedMap _ (isClosed_standardBox _)).isOpen_compl.mem_nhds
        (disjoint_right.1 (h.disjoint_box hc hi) ⟨_, standardBoxMark_mem j, rfl⟩)] with q hq _
      exact hq
  have h2 := (c i).symm.continuous.tendsto (c i (standardBoxMark (m i) j))
  rw [(c i).symm_apply_apply] at h2
  filter_upwards [h1, h2.eventually (eventually_mem_interior_standardBox j)] with q h3 h4 h5
  rw [← not_lt, ← h4, rest, Set.mem_sdiff, and_iff_right h5, not_iff_not, mem_iUnion]
  refine ⟨fun ⟨i', z, hz, h6⟩ => ?_, fun h6 => ⟨i, _, h6, (c i).apply_symm_apply q⟩⟩
  by_cases hi : i' = i
  · subst hi
    rwa [← h6, (c i').symm_apply_apply]
  · exact absurd ⟨z, interior_subset hz, h6⟩ (h3 i' hi)

/-- A drawing is a line near the marked points of the boxes. -/
theorem eventually_line (i : ι) (j : Fin (2 * m i)) : ∀ᶠ t : ℝ in 𝓝 0,
    c i (standardBoxMark (m i) j) + t • (c i (standardBoxMark (m i) j) - v i) ∈ D := by
  filter_upwards [Icc_mem_nhds neg_one_lt_zero one_pos] with t ht
  have h1 := h.spoke_mem hc i j (t := 1 + t) (by linarith [ht.1]) (by linarith [ht.2])
  convert h1 using 1
  rw [Complex.real_smul]
  push_cast
  ring

/-- What the boxes leave of a drawing is near its points the regular zero set of a function, whose
sign is the shading. -/
theorem exists_hasSide {p : ℂ} (hp : p ∈ rest m c D) : ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧
    fderiv ℝ f p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, HasSide D {a | IsShadedAt false D a} f q := by
  obtain ⟨s, t, r, hD⟩ := h.isDrawing
  have hv : ∀ i, v i ≠ p := by
    rintro i rfl
    exact hp.2 (mem_iUnion.2 ⟨i, centre (m i), ball_centre_subset _ (mem_ball_self one_half_pos),
      hc.apply_centre i⟩)
  obtain ⟨f, hf, hfp, hfD⟩ := hD.exists_contDiff h.isShaded (q := p) fun i _ => hv i
  exact ⟨f, hf, hfp hp.1, hfD⟩

/-- **The strings of a drawing with boxes.** What the boxes leave of the drawing consists of smooth
curves, which have a shaded region on their right and a white one on their left. -/
theorem exists_curveSystem : ∃ C : CurveSystem, C.support = rest m c D ∧
    BijOn C.endpoint univ (boxMarks m c) ∧ ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ r : ℝ in 𝓝[>] 0,
      C.curve s t + r * Complex.I * deriv (C.curve s) t ∉ D ∪ {a | IsShadedAt false D a} ∧
        C.curve s t - r * Complex.I * deriv (C.curve s) t ∈ {a | IsShadedAt false D a} \ D := by
  have hfin := h.finite
  refine exists_curveSystem_of_hasSide (P := {a | IsShadedAt false D a}) (h.isCompact.diff
    (isOpen_iUnion fun i => (c i).isOpenMap _ isOpen_interior)) sdiff_subset (h.boxMarks_subset hc)
    (fun p hp => h.exists_hasSide hc hp) (fun p hp => ?_) ?_
  · have h1 : p ∉ ⋃ i, c i '' standardBox (m i) := by
      rw [mem_iUnion, not_exists]
      exact h.notMem_box hc hp.1 hp.2
    filter_upwards [(isClosed_iUnion_of_finite fun i => (c i).isClosedMap _
      (isClosed_standardBox _)).isOpen_compl.mem_nhds h1] with q h2 h3
    exact ⟨h3, fun h4 => h2 (iUnion_mono (fun i => image_mono interior_subset) h4)⟩
  · rintro _ ⟨i, j, rfl⟩
    obtain ⟨h1, h2⟩ := hc.hasFDerivAt_edgeHeight i j
    exact ⟨_, _, h1, by rw [Function.comp_apply, (c i).symm_apply_apply, edgeHeight_mark],
      by rw [h2]; norm_num, h.eventually_line hc i j, h.eventually_mem_rest_iff hc i j⟩

end IsClosedDrawing

/-! ### The shading next to the strings at a box -/

/-- The upward directions that belong to marked points. -/
theorem dir_mem_cone_iff {n : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dir x ∈ cone n ↔ ∃ j < n, ((j : ℝ) + 1) / (n + 1) = x := by
  have h : IsVertexAt n (cone n) 0 := .of_forall fun w => by rw [sub_zero]
  obtain ⟨u, hu, hu0⟩ := ((h.eventually_ray hx).and self_mem_nhdsWithin).exists
  rwa [zero_add, mul_mem_cone_iff hu0] at hu

/-- An upward direction turned by an angle. -/
theorem exp_mul_dir (θ x : ℝ) :
    Complex.exp (θ * Complex.I) * dir x = dir (x - θ * (2 / Real.pi)) := by
  have h : θ + (3 * Real.pi / 4 - x * (Real.pi / 2)) =
      3 * Real.pi / 4 - (x - θ * (2 / Real.pi)) * (Real.pi / 2) := by
    field_simp
    ring
  rw [dir, dir, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, h]

namespace IsClosedDrawing

variable (h : IsClosedDrawing m w v ρ D)
include h

/-- The shading of a sector between two neighbouring strings at a vertex. -/
theorem isShadedAt_sector {i : ι} {j : ℕ} (hj : j ≤ 2 * m i) {x R : ℝ}
    (hx : x ∈ Ioo ((j : ℝ) / ((2 * m i : ℕ) + 1)) ((j + 1) / ((2 * m i : ℕ) + 1)))
    (hR : R ∈ Ioc 0 (2 * ρ i)) :
    IsShadedAt false D (v i + R * dir x) ↔ shade false j = true := by
  obtain ⟨s, t, r, hD⟩ := h.isDrawing
  have hρ := h.pos i
  have hn : (0 : ℝ) < (2 * m i : ℕ) + 1 := by positivity
  have hj' : (j : ℝ) ≤ (2 * m i : ℕ) := by exact_mod_cast hj
  obtain ⟨u, hu, hu0⟩ := ((hD.eventually_isShadedAt_gap h.isShaded (h.mem i) hj).and
    (Ioo_mem_nhdsGT (show 0 < 2 * ρ i by positivity))).exists
  set F : ℝ × ℝ → ℂ := fun q => v i + q.2 * dir q.1 with hF
  set G : Set (ℝ × ℝ) := Ioo ((j : ℝ) / ((2 * m i : ℕ) + 1)) ((j + 1) / ((2 * m i : ℕ) + 1)) ×ˢ
    Ioc 0 (2 * ρ i) with hG
  have hFc : Continuous F := by
    unfold F dir
    fun_prop
  have h1 : F '' G ⊆ Dᶜ := by
    rintro _ ⟨⟨y, R⟩, ⟨hy, hR⟩, rfl⟩
    have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨(by positivity : (0 : ℝ) ≤ _).trans hy.1.le,
      hy.2.le.trans ((div_le_one hn).2 (by linarith))⟩
    rw [mem_compl_iff, hF, h.mem_iff i, add_sub_cancel_left, mul_mem_cone_iff hR.1,
      dir_mem_cone_iff hy1]
    · rintro ⟨l, -, rfl⟩
      have h2 := (div_lt_div_iff_of_pos_right hn).1 hy.1
      have h3 := (div_lt_div_iff_of_pos_right hn).1 hy.2
      have h4 : j < l + 1 := by exact_mod_cast h2
      have h5 : l + 1 < j + 1 := by exact_mod_cast h3
      omega
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, dir,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.1.le]
      exact hR.2
  have h2 : IsPreconnected (F '' G) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioc).image _ hFc.continuousOn
  have h3 : v i + u * gapDir (2 * m i) j ∈ F '' G :=
    ⟨((j + 1 / 2) / ((2 * m i : ℕ) + 1), u), ⟨⟨(div_lt_div_iff_of_pos_right hn).2 (by linarith),
      (div_lt_div_iff_of_pos_right hn).2 (by linarith)⟩, hu0.1, hu0.2.le⟩, rfl⟩
  exact (hD.isShadedAt_iff h.isShaded disjoint_compl_left (h2.subset_connectedComponentIn
    (F := Dᶜ) ⟨(x, R), ⟨hx, hR⟩, rfl⟩ h1 h3)).trans hu

/-- The shading on the left and on the right of a string that leaves a box. -/
theorem eventually_isShadedAt (hc : IsPlaced J m v ρ c) (i : ι) (j : Fin (2 * m i)) :
    ∀ᶠ r : ℝ in 𝓝 0, r ≠ 0 → (IsShadedAt false D (c i (standardBoxMark (m i) j) +
      r * (Complex.I * (c i (standardBoxMark (m i) j) - v i))) ↔
        shade false (if 0 < r then j else j + 1) = true) := by
  obtain ⟨s, hs⟩ := hc.isTurn (m i)
  obtain ⟨q, hq, hj⟩ := hs.exists_apply_mark j
  have hρ := h.pos i
  have hn : (0 : ℝ) < (2 * m i : ℕ) + 1 := by positivity
  set x : ℝ := ((j : ℕ) + 1) / ((2 * m i : ℕ) + 1) with hx
  have hd : c i (standardBoxMark (m i) j) - v i = (ρ i * q : ℝ) * dir x := by
    rw [hc.apply_eq, add_sub_cancel_left, hj, markDir_eq, ← hx]
    push_cast
    ring
  have h0 : Tendsto (fun r : ℝ => (1 + r * Complex.I).arg * (2 / Real.pi)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun r : ℝ => (1 + r * Complex.I).arg * (2 / Real.pi)) 0 := by
      refine ContinuousAt.mul (ContinuousAt.comp (g := Complex.arg) ?_ (by fun_prop))
        continuousAt_const
      simpa using Complex.continuousAt_arg (x := 1) (by simp)
    simpa [ContinuousAt] using h1
  filter_upwards [h0.eventually (Ioo_mem_nhds (neg_neg_of_pos (one_div_pos.2 hn))
    (one_div_pos.2 hn)), Icc_mem_nhds neg_one_lt_zero one_pos] with r h1 h2 h3
  set θ := (1 + r * Complex.I).arg
  set N := ‖1 + r * Complex.I‖
  have h4 : c i (standardBoxMark (m i) j) +
      r * (Complex.I * (c i (standardBoxMark (m i) j) - v i)) =
        v i + (N * (ρ i * q) : ℝ) * dir (x - θ * (2 / Real.pi)) := by
    have h5 : (N : ℂ) * Complex.exp (θ * Complex.I) = 1 + r * Complex.I :=
      Complex.norm_mul_exp_arg_mul_I _
    rw [← exp_mul_dir, Complex.ofReal_mul, mul_assoc, mul_left_comm _ (Complex.exp _),
      ← mul_assoc (N : ℂ), ← hd, h5]
    ring
  have h6 : N * (ρ i * q) ∈ Ioc 0 (2 * ρ i) := by
    have h7 : 1 ≤ N := by simpa using Complex.abs_re_le_norm (1 + r * Complex.I)
    have h8 : N ≤ 2 := (norm_add_le _ _).trans (by
      have := abs_le.2 h2
      simp only [norm_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      linarith)
    have h9 := mul_pos hρ hq.1
    exact ⟨by positivity, mul_le_mul h8 (mul_le_of_le_one_right hρ.le hq.2.le) h9.le two_pos.le⟩
  have h10 : (1 + r * Complex.I).im = r := by simp
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  rw [h4]
  split_ifs with h7
  · refine h.isShadedAt_sector (by omega) ⟨?_, ?_⟩ h6
    · rw [add_div] at hx
      linarith [h1.2]
    · have h8 : 0 < θ := (Complex.arg_nonneg_iff.2 (by rw [h10]; exact h7.le)).lt_of_ne fun h8 =>
        h3 (h10 ▸ (Complex.arg_eq_zero_iff.1 h8.symm).2)
      have := mul_pos h8 hpi
      linarith
  · have h8 : θ < 0 := Complex.arg_neg_iff.2 (by rw [h10]; exact lt_of_le_of_ne (not_lt.1 h7) h3)
    have h9 := mul_neg_of_neg_of_pos h8 hpi
    refine h.isShadedAt_sector (by omega) ⟨?_, ?_⟩ h6
    · rw [Nat.cast_succ]
      linarith
    · rw [Nat.cast_succ, add_div, ← hx]
      linarith [h1.1]

variable {C : CurveSystem} (hC : C.support = rest m c D)
include hC

/-- The strings leave the boxes along the rays through their marked points. -/
theorem exists_deriv_eq (hc : IsPlaced J m v ρ c) {x : Fin C.m × Bool} {i : ι} {j : Fin (2 * m i)}
    (hx : C.endpoint x = c i (standardBoxMark (m i) j)) : ∃ a : ℝ, a ≠ 0 ∧
      deriv (C.curve (.inl x.1)) (bif x.2 then 1 else 0) =
        a • (c i (standardBoxMark (m i) j) - v i) := by
  have ht : (bif x.2 then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rcases x.2
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, C.curve (.inl x.1) t ∈ rest m c D := fun t ht =>
    hC.subset (mem_iUnion.2 ⟨.inl x.1, t, ht, rfl⟩)
  obtain ⟨f, hf, hfp, hfD⟩ := h.exists_hasSide hc (hγ _ ht)
  refine exists_deriv_eq_smul (C.smooth _) (C.regular _ _) ht (fun t ht => (hγ t ht).1)
    (hf.differentiable (by simp) _) hfp (hfD.mono fun q hq => hq.1) (hc.mark_ne i (h.pos i) j) ?_
  rw [show C.curve (.inl x.1) (bif x.2 then 1 else 0) = _ from hx]
  exact h.eventually_line hc i j

/-- No string ends at an odd marked point of a box: it leaves the box there. -/
theorem endpoint_ne (hc : IsPlaced J m v ρ c)
    (hside : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsShadedAt false D (C.curve s t - r * Complex.I * deriv (C.curve s) t)) (a : Fin C.m) {i : ι}
    {j : Fin (2 * m i)} (hj : Even (j : ℕ)) :
    C.endpoint (a, true) ≠ c i (standardBoxMark (m i) j) := by
  intro hx
  obtain ⟨b, hb, hd⟩ := h.exists_deriv_eq hC hc hx
  have hx' : C.curve (.inl a) 1 = c i (standardBoxMark (m i) j) := hx
  have hd' : deriv (C.curve (.inl a)) 1 = b • (c i (standardBoxMark (m i) j) - v i) := hd
  have hb' : 0 < b := by
    by_contra hb'
    have hb₀ : b < 0 := lt_of_le_of_ne (not_lt.1 hb') hb
    have h1 : Tendsto (fun r : ℝ => -b * r) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul (-b)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    obtain ⟨r, h2, h3, hr⟩ := ((h1.eventually (h.eventually_isShadedAt hc i j)).and
      ((hside (.inl a) 1 ⟨zero_le_one, le_rfl⟩).and self_mem_nhdsWithin)).exists
    have hr' : 0 < -b * r := mul_pos (neg_pos.2 hb₀) hr
    have h4 := h2 hr'.ne'
    rw [if_pos hr'] at h4
    rw [hx', hd'] at h3
    have h5 : c i (standardBoxMark (m i) j) + (-b * r : ℝ) *
        (Complex.I * (c i (standardBoxMark (m i) j) - v i)) = c i (standardBoxMark (m i) j) -
          r * Complex.I * b • (c i (standardBoxMark (m i) j) - v i) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [h5] at h4
    obtain ⟨l, hl⟩ := hj
    have h6 := h4.1 h3
    rw [hl, ← two_mul, ShadedPlanar.shade_two_mul] at h6
    exact Bool.false_ne_true h6
  -- the string does not enter the box
  obtain ⟨h1, h2⟩ := hc.hasFDerivAt_edgeHeight i j
  have h3 : HasDerivAt (C.curve (.inl a)) (deriv (C.curve (.inl a)) 1) 1 :=
    ((C.smooth _).differentiable (by simp) 1).hasDerivAt
  rw [← hx'] at h1 h2 hd'
  have h4 := h1.hasFDerivAt.comp_hasDerivAt 1 h3
  rw [hd', map_smul, h2] at h4
  have h5 := h.eventually_mem_rest_iff hc i j
  rw [← hx'] at h5
  have h6 := (h4.tendsto_slope.eventually (lt_mem_nhds (mul_pos hb' one_half_pos))).filter_mono
    (nhdsWithin_mono 1 fun t (ht : t ∈ Iio 1) => ne_of_lt ht)
  obtain ⟨t, h7, h8, h9⟩ := (h6.and (((h3.continuousAt.eventually h5).filter_mono
    nhdsWithin_le_nhds).and (Ico_mem_nhdsLT zero_lt_one))).exists
  have h10 := hC.subset (mem_iUnion.2 ⟨.inl a, t, ⟨h9.1, h9.2.le⟩, rfl⟩)
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, hx', (c i).symm_apply_apply, edgeHeight_mark, sub_zero] at h7
  exact h7.not_ge (div_nonpos_of_nonneg_of_nonpos ((h8 h10.1).1 h10) (by linarith [h9.2]))

/-- The white regions of the drawing are the positive regions of a coherent orientation. -/
theorem isCoherent (hc : IsPlaced J m v ρ c) (hE : range C.endpoint = boxMarks m c)
    (hside : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ r : ℝ in 𝓝[>] 0,
      C.curve s t + r * Complex.I * deriv (C.curve s) t ∉ D ∪ {a | IsShadedAt false D a} ∧
        C.curve s t - r * Complex.I * deriv (C.curve s) t ∈ {a | IsShadedAt false D a} \ D)
    {B : Set ℂ} (hB : B = ⋃ i, c i '' standardBox (m i)) :
    C.IsCoherent B {z ∈ (C.support ∪ B)ᶜ | ¬IsShadedAt false D z} := by
  have hfin := h.finite
  obtain ⟨s, t, r, hD⟩ := h.isDrawing
  have hCD : C.support ⊆ D := hC.trans_subset sdiff_subset
  have hBc : IsClosed B :=
    hB ▸ isClosed_iUnion_of_finite fun i => (c i).isClosedMap _ (isClosed_standardBox _)
  have hDB : Disjoint (C.support ∪ B)ᶜ D := disjoint_left.2 fun z hz hzD => hz (by
    by_cases h1 : z ∈ ⋃ i, c i '' interior (standardBox (m i))
    · exact Or.inr (hB ▸ iUnion_mono (fun i => image_mono interior_subset) h1)
    · exact Or.inl (hC ▸ ⟨hzD, h1⟩))
  refine ⟨fun z hz => hz.1, fun x hx y hy => ⟨connectedComponentIn_subset _ _ hy, fun h1 =>
    hx.2 ((hD.isShadedAt_iff h.isShaded hDB hy).2 h1)⟩, fun s t ht hst => ?_⟩
  have h1 : C.curve s t ∉ B := by
    rw [hB, mem_iUnion, not_exists]
    exact h.notMem_box hc (hC ▸ mem_iUnion.2 ⟨s, t, ht, rfl⟩) (hE ▸ hst)
  have h2 : ∀ a : ℂ, Tendsto (fun r : ℝ => C.curve s t + r * a) (𝓝[>] 0) (𝓝 (C.curve s t)) :=
    fun a => by
      have h3 : Continuous fun r : ℝ => C.curve s t + r * a := by fun_prop
      exact (h3.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hside s t ht, (h2 (Complex.I * deriv (C.curve s) t)).eventually
    (hBc.isOpen_compl.mem_nhds h1), (h2 (-(Complex.I * deriv (C.curve s) t))).eventually
    (hBc.isOpen_compl.mem_nhds h1)] with r h3 h4 h5
  rw [← mul_assoc] at h4
  rw [mul_neg, ← sub_eq_add_neg, ← mul_assoc] at h5
  exact ⟨⟨fun h6 => h6.elim (fun h6 => h3.1 (Or.inl (hCD h6))) h4, fun h6 => h3.1 (Or.inr h6)⟩,
    fun h6 => h6.elim (fun h6 => h3.2.2 (hCD h6)) h5, fun h6 => h6.2 h3.2.1⟩

end IsClosedDrawing

/-! ### The network of a drawing -/

/-- The labelled network `N` is cut out of the drawing `D`. Its boxes are placed by the charts `c i`
and have the labels `f i`, its strings are the rest of the drawing, and its positive regions are the
white ones. -/
structure IsNetworkOf {L : ℕ → Type*} (f : ι → Sigma L) (c : ι → ℂ ≃ₜ ℂ) (D : Set ℂ)
    (N : LabelledPlanarNetwork L) (e : ι ≃ Fin N.b) : Prop where
  size : ∀ i, N.size (e i) = (f i).1
  chart : ∀ i, N.chart (e i) = c i
  label : ∀ i h, (⟨N.size (e i), N.label (e i) h⟩ : Sigma L) = f i
  support : N.curves.support = rest (fun i => (f i).1) c D
  endpoint : range N.curves.endpoint = boxMarks (fun i => (f i).1) c
  coherent : N.curves.IsCoherent (boxUnion N.size N.chart)
    {z ∈ (N.curves.support ∪ boxUnion N.size N.chart)ᶜ | ¬IsShadedAt false D z}

/-- **A labelled planar network is cut out of every drawing without ends.** -/
theorem IsClosedDrawing.exists_network {L : ℕ → Type*} {f : ι → Sigma L}
    (h : IsClosedDrawing (fun i => (f i).1) w v ρ D) (hc : IsPlaced J (fun i => (f i).1) v ρ c) :
    ∃ N e, IsNetworkOf f c D N e := by
  have hfin := h.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨C, hC, hE, hside⟩ := h.exists_curveSystem hc
  have hE' : range C.endpoint = boxMarks (fun i => (f i).1) c := by rw [← image_univ, hE.image_eq]
  have hB : boxUnion (fun k => (f (e.symm k)).1) (fun k => c (e.symm k)) =
      ⋃ i, c i '' standardBox (f i).1 :=
    e.symm.surjective.iUnion_comp fun i => c i '' standardBox (f i).1
  have hcoh := h.isCoherent hC hc hE' hside hB
  refine ⟨{
    b := n
    size k := (f (e.symm k)).1
    chart k := c (e.symm k)
    chart_diffeo k := hc.isOrientedDiffeo _
    disjoint k k' hk := h.disjoint_box hc (e.symm.injective.ne hk)
    curves := C
    interior := disjoint_left.2 fun p hp => by
      rw [hB, mem_iUnion, not_exists]
      exact h.notMem_box hc (hC ▸ hp.1) (hE' ▸ hp.2)
    transversal x k j hx := by
      obtain ⟨a, ha, h1⟩ := h.exists_deriv_eq hC hc hx
      rw [h1, hx, map_smul, hc.fderiv_symm, standardBoxMark_sub_centre, Complex.smul_im]
      split_ifs <;> simpa using ha
    ends := by
      convert hE using 1
      ext p
      exact (e.symm.surjective.exists (p := fun i => ∃ j, c i (standardBoxMark (f i).1 j) = p)).symm
    exits a k j hj :=
      h.endpoint_ne hC hc (fun s t ht => (hside s t ht).mono fun r hr => hr.2.1) a hj
    coherent := ⟨_, hcoh⟩
    label k _ := (f (e.symm k)).2 }, e, fun i => ?_, fun i => ?_, fun i _ => ?_, hC, hE', hcoh⟩
  · simp
  · simp
  · simp

end Checks.BoxTangle

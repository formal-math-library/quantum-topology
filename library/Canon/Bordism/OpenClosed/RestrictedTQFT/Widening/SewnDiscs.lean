/-
Two discs with one interval each, sewn to a disc with free boundary.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Disc
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The disc as a sewing of two discs

The disc with an interval at the top of its boundary and the disc with an interval at the bottom
are sewn along the intervals to the disc whose boundary is free.

* `OpenClosedSewnDiscs.oneArc t δ`: the disc with one interval, at the angles from `t` to `t + 1`.
* `OpenClosedSewnDiscs.freeDisc`: the disc with free boundary.
* `OpenClosedSewnDiscs.toHalf σ`: the projective transformation of the disc that takes the short
  arc at the top, for `σ = 1`, or at the bottom, for `σ = -1`, to half a circle, followed by the
  affine map on each vertical line that presses this half circle to the horizontal diameter.
* `OpenClosedSewnDiscs.isSewing_freeDisc`: the sewing.
-/

open Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace OpenClosedSewnDiscs

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory OpenClosedHalfStrip
open Skein Skein.HalfPlaneBand Skein.HalfPlaneMoebius

/-! ### Arcs -/

/-- Angles less than `2 π` apart have different points, unless they agree. -/
theorem discPt_eq_of_abs_lt {s t : ℝ} (h : discPt s = discPt t) (hd : |s - t| < 2 * Real.pi) :
    s = t := by
  obtain ⟨m, hm⟩ := discPt_eq h
  rcases eq_or_ne m 0 with rfl | hne
  · simpa using hm
  · exfalso
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hd
    nlinarith [Real.two_pi_pos]

theorem discPt_add_two_pi (t : ℝ) : discPt (t + 2 * Real.pi) = discPt t := by
  simpa using discPt_add_int_mul t 1

/-- An arc of less than a full turn is a segment of the boundary. -/
theorem isPieceOf_arc {a b : ℝ} (hab : a < b) (hlt : b - a < 2 * Real.pi) (ε : Bool) :
    Piece.IsPieceOf ((𝓡∂ 2).boundary (ClosedBall 2))
      (discEdge a b, Sum.inr (edgeEnds ε a b)) := by
  have hinj : Function.Injective (discEdgeParam a b) := fun s t h => by
    have hd : |(a + (s : ℝ) * (b - a)) - (a + (t : ℝ) * (b - a))| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]
    have := discPt_eq_of_abs_lt h hd
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel this))
  have hemb := ((continuous_discEdgeParam a b).isClosedEmbedding hinj).isEmbedding
  cases ε
  · refine ⟨discEdge_subset_boundary a b, discEdgeParam a b ∘ unitInterval.symm,
      hemb.comp unitInterval.symmHomeomorph.isEmbedding, ?_, ?_, ?_⟩
    · exact (unitInterval.symmHomeomorph.surjective.range_comp (discEdgeParam a b)).trans
        (range_discEdgeParam hab)
    · simp [discEdgeParam]
    · simp [discEdgeParam]
  · refine ⟨discEdge_subset_boundary a b, discEdgeParam a b, hemb,
      range_discEdgeParam hab, ?_, ?_⟩
    · simp [discEdgeParam]
    · simp [discEdgeParam]

/-- The two pieces of `oneArc t δ`. -/
def arcPiece (t : ℝ) (δ : Bool) : Fin 2 → Piece (ClosedBall 2)
  | 0 => (discEdge t (t + 1), Sum.inr (edgeEnds δ t (t + 1)))
  | 1 => (discEdge (t + 1) (t + 2 * Real.pi),
      Sum.inr (edgeEnds true (t + 1) (t + 2 * Real.pi)))

theorem one_lt_two_pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]

theorem mem_arcs {t : ℝ} {z : ClosedBall 2}
    (hz : z ∈ discEdge t (t + 1) ∩ discEdge (t + 1) (t + 2 * Real.pi)) :
    z = discPt t ∨ z = discPt (t + 1) := by
  obtain ⟨⟨a, ha, rfl⟩, b, hb, e⟩ := hz
  rcases eq_or_lt_of_le hb.1 with h | h
  · exact Or.inr (e.symm.trans (by rw [h]))
  · have hb' : discPt (b - 2 * Real.pi) = discPt b := by
      simpa using (discPt_add_two_pi (b - 2 * Real.pi)).symm
    rcases eq_or_lt_of_le hb.2 with h' | h'
    · exact Or.inl (e.symm.trans (by rw [h', discPt_add_two_pi]))
    · have hd : |b - a| < 2 * Real.pi := by
        rw [abs_lt]
        constructor <;> linarith [ha.1, ha.2, one_lt_two_pi]
      have := discPt_eq_of_abs_lt e hd
      linarith [ha.2]

/-- The disc with an interval at the angles from `t` to `t + 1`, read counterclockwise for
`δ = true`, and free boundary elsewhere. -/
def oneArc (t : ℝ) (δ : Bool) : OpenClosedBorderedSurface.{0} Unit where
  W := ClosedBall 2
  orientation := ClosedBall.orientation 2
  n := 2
  piece := arcPiece t δ
  label := ![none, some ()]
  isPieceOf := by
    have := one_lt_two_pi
    intro i
    fin_cases i
    · exact isPieceOf_arc (by linarith) (by linarith) δ
    · exact isPieceOf_arc (by linarith) (by linarith) true
  boundary_subset := by
    rw [← range_discPt]
    rintro z ⟨s, rfl⟩
    obtain ⟨r, hr, e⟩ := exists_mem_Ico_discPt (s - t)
    obtain ⟨m, hm⟩ := discPt_eq e
    have e' : discPt s = discPt (r + t) := by
      rw [show s = r + t + m * (2 * Real.pi) by linarith, discPt_add_int_mul]
    rw [e']
    rcases le_total r 1 with h | h
    · exact mem_iUnion.2 ⟨0, r + t, ⟨by linarith [hr.1], by linarith⟩, rfl⟩
    · exact mem_iUnion.2 ⟨1, r + t, ⟨by linarith, by linarith [hr.2]⟩, rfl⟩
  meet := by
    intro i j hij z hz
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ⟨?_, by simp⟩
      simp only [arcPiece, ends_edge]
      exact mem_arcs hz
    · refine ⟨?_, by simp⟩
      simp only [arcPiece, ends_edge, discPt_add_two_pi]
      exact (mem_arcs hz.symm).symm
    · exact absurd rfl hij
  ends_subset := by
    have := one_lt_two_pi
    intro i z hz
    fin_cases i <;> simp only [arcPiece, ends_edge] at hz
    · refine ⟨1, by decide, ?_⟩
      rcases hz with rfl | rfl
      · exact discPt_add_two_pi t ▸ right_mem_discEdge (by linarith)
      · exact left_mem_discEdge (by linarith)
    · refine ⟨0, by decide, ?_⟩
      rcases hz with rfl | rfl
      · exact right_mem_discEdge (by linarith)
      · exact (discPt_add_two_pi t).symm ▸ left_mem_discEdge (by linarith)

/-- The disc with free boundary. -/
def freeDisc : OpenClosedBorderedSurface.{0} Unit where
  W := ClosedBall 2
  orientation := ClosedBall.orientation 2
  n := 1
  piece := fun _ => (range discPt, Sum.inl true)
  label := fun _ => some ()
  isPieceOf := fun _ => ⟨discPt 0, discPt_mem_boundary 0, by
    rw [← range_discPt]
    exact (isPreconnected_range continuous_discPt).connectedComponentIn (mem_range_self 0)⟩
  boundary_subset := by
    rw [← range_discPt]
    exact subset_iUnion (fun _ : Fin 1 => range discPt) 0
  meet := fun i j hij => absurd (Subsingleton.elim i j) hij
  ends_subset := fun _ z hz => absurd hz (Set.notMem_empty z)

instance : PreconnectedSpace (ClosedBall 2) := inferInstance

theorem freeBoundary_oneArc (t : ℝ) (δ : Bool) (x : (oneArc t δ).W) :
    ∃ k, (oneArc t δ).label k ≠ none ∧
      (connectedComponent x ∩ ((oneArc t δ).piece k).carrier).Nonempty :=
  ⟨(1 : Fin 2), Option.some_ne_none (), discPt (t + 1),
    (Set.ext_iff.1 (PreconnectedSpace.connectedComponent_eq_univ (X := ClosedBall 2) x) _).2
      trivial, left_mem_discEdge (by linarith [one_lt_two_pi])⟩

theorem isString_oneArc (t : ℝ) (δ : Bool) :
    IsString (oneArc t δ) δ (some ((), ())) (0 : Fin 2) := by
  have := one_lt_two_pi
  have h0 : discPt t ∈ discEdge (t + 1) (t + 2 * Real.pi) :=
    discPt_add_two_pi t ▸ right_mem_discEdge (by linarith)
  have h1 : discPt (t + 1) ∈ discEdge (t + 1) (t + 2 * Real.pi) :=
    left_mem_discEdge (by linarith)
  cases δ
  · exact ⟨rfl, hasDirection_discEdge_rev (by linarith) le_rfl, rfl, _, _, _, rfl,
      ⟨(1 : Fin 2), h1, rfl⟩, (1 : Fin 2), h0, rfl⟩
  · exact ⟨rfl, hasDirection_discEdge (by linarith) le_rfl, rfl, _, _, _, rfl,
      ⟨(1 : Fin 2), h0, rfl⟩, (1 : Fin 2), h1, rfl⟩

theorem eq_zero_of_isString {t : ℝ} {δ e : Bool} {s : Option (Unit × Unit)} {k : Fin 2}
    (h : IsString (oneArc t δ) e s k) : k = 0 ∧ δ = e := by
  fin_cases k
  · exact ⟨rfl, (isString_oneArc t δ).2.1.eq h.2.1⟩
  · exact absurd h.1 (Option.some_ne_none ())

/-! ### The map onto half a disc -/

/-- The height of the ends of an arc of length one centred at the top. -/
def chord : ℝ := Real.cos (1 / 2)

/-- Half the width of such an arc. -/
def halfArc : ℝ := Real.sin (1 / 2)

theorem halfArc_pos : 0 < halfArc :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

theorem halfArc_sq : halfArc ^ 2 = 1 - chord ^ 2 := Real.sin_sq (1 / 2)

theorem chord_pos : 0 < chord :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

theorem chord_lt_one : chord < 1 := by nlinarith [halfArc_pos, halfArc_sq, chord_pos]

variable {σ : ℝ}

theorem abs_le_one_of_sign (hσ : σ = 1 ∨ σ = -1) {v : ℝ} (h : |v| ≤ 1) : 0 < 1 - σ * chord * v := by
  have := abs_le.1 h
  have := chord_pos
  have := chord_lt_one
  rcases hσ with rfl | rfl <;> nlinarith

/-- The first coordinate of the projective transformation. -/
def projX (σ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ := halfArc * q 0 / (1 - σ * chord * q 1)

/-- The second coordinate of the projective transformation. -/
def projY (σ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 1 - σ * chord) / (1 - σ * chord * q 1)

/-- The height after pressing. -/
def pressY (σ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (projY σ q - σ * Real.sqrt (1 - projX σ q ^ 2)) / 2

/-- The map in coordinates. -/
def halfPlaneMap (σ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[projX σ q, pressY σ q]

theorem coord_bounds (p : ClosedBall 2) : p.val 0 ^ 2 + p.val 1 ^ 2 ≤ 1 ∧ |p.val 1| ≤ 1 := by
  have h : ‖p.val‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (ClosedBall.norm_val_le p)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h
  exact ⟨h, abs_le.2 ⟨by nlinarith [sq_nonneg (p.val 0)], by nlinarith [sq_nonneg (p.val 0)]⟩⟩

/-- The projective transformation moves the unit circle to itself. -/
theorem proj_sq (hσ : σ = 1 ∨ σ = -1) {q : EuclideanSpace ℝ (Fin 2)} (hq : |q 1| ≤ 1) :
    (1 - projX σ q ^ 2 - projY σ q ^ 2) * (1 - σ * chord * q 1) ^ 2 =
      halfArc ^ 2 * (1 - q 0 ^ 2 - q 1 ^ 2) := by
  have := (abs_le_one_of_sign hσ hq).ne'
  rw [projX, projY, halfArc_sq]
  field_simp
  rcases hσ with rfl | rfl <;> linear_combination -(q 0 ^ 2) * halfArc_sq

theorem proj_mem (hσ : σ = 1 ∨ σ = -1) (p : ClosedBall 2) :
    projX σ p.val ^ 2 + projY σ p.val ^ 2 ≤ 1 := by
  obtain ⟨h, hv⟩ := coord_bounds p
  have h1 := proj_sq hσ hv
  have h2 : 0 < (1 - σ * chord * p.val 1) ^ 2 := pow_pos (abs_le_one_of_sign hσ hv) 2
  nlinarith [mul_nonneg (sq_nonneg halfArc) (sub_nonneg.2 h)]

theorem abs_projY_le (hσ : σ = 1 ∨ σ = -1) (p : ClosedBall 2) :
    |projY σ p.val| ≤ Real.sqrt (1 - projX σ p.val ^ 2) :=
  Real.abs_le_sqrt (by linarith [proj_mem hσ p])

theorem sign_mul_pressY (hσ : σ = 1 ∨ σ = -1) (p : ClosedBall 2) : σ * pressY σ p.val ≤ 0 := by
  have h := abs_le.1 (abs_projY_le hσ p)
  rcases hσ with rfl | rfl <;> simp only [pressY] <;> linarith

theorem pressY_sq_le (hσ : σ = 1 ∨ σ = -1) (p : ClosedBall 2) :
    projX σ p.val ^ 2 + pressY σ p.val ^ 2 ≤ 1 := by
  have h := abs_le.1 (abs_projY_le hσ p)
  have h0 := proj_mem hσ p
  have hs := Real.sq_sqrt (show 0 ≤ 1 - projX σ p.val ^ 2 by nlinarith)
  have : pressY σ p.val ^ 2 ≤ 1 - projX σ p.val ^ 2 := by
    rcases hσ with rfl | rfl <;> simp only [pressY] <;> nlinarith
  linarith

theorem norm_halfPlaneMap_le (hσ : σ = 1 ∨ σ = -1) (p : ClosedBall 2) :
    ‖halfPlaneMap σ p.val‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [halfPlaneMap, Real.norm_eq_abs, sq_abs]
  simpa using pressY_sq_le hσ p

/-- The map of the disc onto its lower half for `σ = 1`, onto its upper half for `σ = -1`. -/
def toHalf (hσ : σ = 1 ∨ σ = -1) (p : ClosedBall 2) : ClosedBall 2 :=
  ClosedBall.mk (halfPlaneMap σ p.val) (norm_halfPlaneMap_le hσ p)

theorem toHalf_val_zero (hσ : σ = 1 ∨ σ = -1) (p : ClosedBall 2) :
    (toHalf hσ p).val 0 = projX σ p.val := rfl

theorem continuous_toHalf (hσ : σ = 1 ∨ σ = -1) : Continuous (toHalf hσ) := by
  refine Continuous.subtype_mk ?_ _
  have hd : ∀ p : ClosedBall 2, 1 - σ * chord * p.val 1 ≠ 0 := fun p =>
    (abs_le_one_of_sign hσ (coord_bounds p).2).ne'
  have hc : ∀ i : Fin 2, Continuous fun p : ClosedBall 2 => p.val i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp ClosedBall.continuous_val
  have hden : Continuous fun p : ClosedBall 2 => 1 - σ * chord * p.val 1 :=
    continuous_const.sub (continuous_const.mul (hc 1))
  have hX : Continuous fun p : ClosedBall 2 => projX σ p.val :=
    (continuous_const.mul (hc 0)).div hden hd
  have hY : Continuous fun p : ClosedBall 2 => projY σ p.val :=
    ((hc 1).sub continuous_const).div hden hd
  unfold halfPlaneMap pressY
  fun_prop

theorem injective_toHalf (hσ : σ = 1 ∨ σ = -1) : Function.Injective (toHalf hσ) := by
  intro p q h
  have h0 : projX σ p.val = projX σ q.val := congrArg (fun r : ClosedBall 2 => r.val 0) h
  have h1 : pressY σ p.val = pressY σ q.val := congrArg (fun r : ClosedBall 2 => r.val 1) h
  have h2 : projY σ p.val = projY σ q.val := by
    simp only [pressY, h0] at h1
    linarith
  have dp := abs_le_one_of_sign hσ (coord_bounds p).2
  have dq := abs_le_one_of_sign hσ (coord_bounds q).2
  simp only [projY, div_eq_div_iff dp.ne' dq.ne'] at h2
  have hv : p.val 1 = q.val 1 := by
    have hk := pow_pos halfArc_pos 2
    have : halfArc ^ 2 * (p.val 1 - q.val 1) = 0 := by
      rw [halfArc_sq]
      rcases hσ with rfl | rfl <;> linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hk.ne')
  simp only [projX, hv, div_left_inj' dq.ne'] at h0
  exact ClosedBall.ext (PiLp.ext fun i => by
    fin_cases i
    · exact mul_left_cancel₀ halfArc_pos.ne' h0
    · exact hv)

theorem exists_toHalf_eq (hσ : σ = 1 ∨ σ = -1) {z : ClosedBall 2} (hz : σ * z.val 1 ≤ 0) :
    ∃ p, toHalf hσ p = z := by
  obtain ⟨hb, -⟩ := coord_bounds z
  have hh := Real.sq_sqrt (show 0 ≤ 1 - z.val 0 ^ 2 by nlinarith)
  set h := Real.sqrt (1 - z.val 0 ^ 2) with hdef
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have hzh : |z.val 1| ≤ h := Real.abs_le_sqrt (by linarith)
  set F := 2 * z.val 1 + σ * h with hF
  have hFh : |F| ≤ h := by
    rw [abs_le] at hzh ⊢
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hF1 : F ^ 2 ≤ 1 - z.val 0 ^ 2 := by rw [← hh]; exact sq_le_sq.2 (by rwa [abs_of_nonneg h0])
  have hFabs : |F| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hd : 0 < 1 + σ * chord * F := by
    simpa using abs_le_one_of_sign hσ (v := -F) (by rwa [abs_neg])
  set v := (F + σ * chord) / (1 + σ * chord * F) with hv
  have hden : (1 - σ * chord * v) * (1 + σ * chord * F) = halfArc ^ 2 := by
    rw [hv, halfArc_sq]
    field_simp
    rcases hσ with rfl | rfl <;> ring
  have hk := pow_pos halfArc_pos 2
  have hd' : 0 < 1 - σ * chord * v := (mul_pos_iff_of_pos_right hd).1 (hden ▸ hk)
  set u := z.val 0 * (1 - σ * chord * v) / halfArc with hu
  set q : EuclideanSpace ℝ (Fin 2) := !₂[u, v] with hq
  have q0 : q 0 = u := rfl
  have q1 : q 1 = v := rfl
  have hX : projX σ q = z.val 0 := by
    rw [projX, q0, q1, hu]
    field_simp [hd'.ne', halfArc_pos.ne']
  have hvm : v * (1 + σ * chord * F) = F + σ * chord := div_mul_cancel₀ _ hd.ne'
  have hY : projY σ q = F := by
    rw [projY, q1, div_eq_iff hd'.ne']
    linear_combination hvm
  have hcv : |v| ≤ 1 := by
    have := abs_le.1 hFabs
    have := chord_pos
    have := chord_lt_one
    rw [hv, abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith
  have hn : ‖q‖ ≤ 1 := by
    have h1 := proj_sq hσ (q := q) (by rwa [q1])
    rw [hX, hY] at h1
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.2 hF1) (sq_nonneg (1 - σ * chord * q 1))]
  refine ⟨ClosedBall.mk q hn, ClosedBall.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i
  · exact hX
  · change pressY σ q = z.val 1
    rw [pressY, hX, hY, ← hdef, hF]
    ring

theorem range_toHalf (hσ : σ = 1 ∨ σ = -1) : range (toHalf hσ) = {z | σ * z.val 1 ≤ 0} :=
  Set.ext fun _ => ⟨fun ⟨p, hp⟩ => hp ▸ sign_mul_pressY hσ p, exists_toHalf_eq hσ⟩

/-- The first angle of the arc which goes to the diameter. -/
def arcStart (σ : ℝ) : ℝ := Real.pi - σ * (Real.pi / 2) - 1 / 2

theorem discPt_arc (hσ : σ = 1 ∨ σ = -1) (φ : ℝ) :
    (discPt (arcStart σ + 1 / 2 + φ)).val 0 = -σ * Real.sin φ ∧
      (discPt (arcStart σ + 1 / 2 + φ)).val 1 = σ * Real.cos φ := by
  rw [discPt_val_zero, discPt_val_one, arcStart]
  rcases hσ with rfl | rfl
  · rw [show Real.pi - 1 * (Real.pi / 2) - 1 / 2 + 1 / 2 + φ = φ + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp
  · rw [show Real.pi - (-1) * (Real.pi / 2) - 1 / 2 + 1 / 2 + φ = (φ + Real.pi / 2) + Real.pi by
      ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp

theorem chord_le_cos_iff {φ : ℝ} (h : |φ| ≤ Real.pi) : chord ≤ Real.cos φ ↔ |φ| ≤ 1 / 2 := by
  rw [← Real.cos_abs φ, chord]
  constructor
  · intro hc
    by_contra hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) h (not_le.1 hlt)
    linarith
  · intro hle
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_gt_three]) hle

/-- The boundary points beyond the chord form the arc. -/
theorem mem_arc_iff (hσ : σ = 1 ∨ σ = -1) {p : ClosedBall 2} :
    p ∈ discEdge (arcStart σ) (arcStart σ + 1) ↔
      p.val 0 ^ 2 + p.val 1 ^ 2 = 1 ∧ chord ≤ σ * p.val 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨e0, e1⟩ := discPt_arc hσ (t - arcStart σ - 1 / 2)
    rw [show arcStart σ + 1 / 2 + (t - arcStart σ - 1 / 2) = t by ring] at e0 e1
    have hφ : |t - arcStart σ - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc := (chord_le_cos_iff (hφ.trans (by linarith [Real.pi_gt_three]))).2 hφ
    rw [e0, e1]
    have hs := Real.sin_sq_add_cos_sq (t - arcStart σ - 1 / 2)
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith
  · rintro ⟨hn, hc⟩
    have hp : p ∈ range discPt := by
      rw [range_discPt, ClosedBall.boundary_eq]
      change ‖p.val‖ = 1
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using hn
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨φ, hφ, e⟩ : ∃ φ, |φ| ≤ Real.pi ∧ discPt s = discPt (arcStart σ + 1 / 2 + φ) := by
      obtain ⟨r, hr, e⟩ := exists_mem_Ico_discPt (s - arcStart σ - 1 / 2 + Real.pi)
      obtain ⟨m, hm⟩ := discPt_eq e
      refine ⟨r - Real.pi, abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
      rw [show s = arcStart σ + 1 / 2 + (r - Real.pi) + m * (2 * Real.pi) by linarith,
        discPt_add_int_mul]
    rw [e] at hc ⊢
    rw [(discPt_arc hσ φ).2] at hc
    have h := abs_le.1 ((chord_le_cos_iff hφ).1 (by rcases hσ with rfl | rfl <;> linarith))
    exact ⟨_, ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩

/-- Exactly the arc goes to the diameter. -/
theorem pressY_eq_zero_iff (hσ : σ = 1 ∨ σ = -1) (p : ClosedBall 2) :
    pressY σ p.val = 0 ↔ p ∈ discEdge (arcStart σ) (arcStart σ + 1) := by
  rw [mem_arc_iff hσ]
  obtain ⟨hb, hv⟩ := coord_bounds p
  have hd := abs_le_one_of_sign hσ hv
  have hq := proj_sq hσ hv
  have hs0 := Real.sqrt_nonneg (1 - projX σ p.val ^ 2)
  have hm := proj_mem hσ p
  have hs := Real.sq_sqrt (show 0 ≤ 1 - projX σ p.val ^ 2 by nlinarith)
  have hk := pow_pos halfArc_pos 2
  have hY : σ * projY σ p.val * (1 - σ * chord * p.val 1) = σ * p.val 1 - chord := by
    rw [projY, mul_assoc, div_mul_cancel₀ _ hd.ne']
    rcases hσ with rfl | rfl <;> ring
  constructor
  · intro h
    have hF : σ * projY σ p.val = Real.sqrt (1 - projX σ p.val ^ 2) := by
      simp only [pressY] at h
      rcases hσ with rfl | rfl <;> linarith
    refine ⟨?_, by nlinarith⟩
    have hzero : 1 - projX σ p.val ^ 2 - projY σ p.val ^ 2 = 0 := by
      rw [← hs, ← hF]
      rcases hσ with rfl | rfl <;> ring
    rw [hzero, zero_mul] at hq
    nlinarith
  · rintro ⟨hn, hc⟩
    have hzero : 1 - projX σ p.val ^ 2 - projY σ p.val ^ 2 = 0 := by
      have : 1 - p.val 0 ^ 2 - p.val 1 ^ 2 = 0 := by linarith
      rw [this, mul_zero] at hq
      exact (mul_eq_zero.1 hq).resolve_right (pow_ne_zero _ hd.ne')
    have hpos : 0 ≤ σ * projY σ p.val :=
      (mul_nonneg_iff_of_pos_right hd).1 (hY ▸ sub_nonneg.2 hc)
    have hF : Real.sqrt (1 - projX σ p.val ^ 2) = σ * projY σ p.val := by
      rw [show 1 - projX σ p.val ^ 2 = (σ * projY σ p.val) ^ 2 by
        rcases hσ with rfl | rfl <;> linarith, Real.sqrt_sq hpos]
    rw [pressY, hF]
    rcases hσ with rfl | rfl <;> ring

theorem image_arc (hσ : σ = 1 ∨ σ = -1) :
    toHalf hσ '' discEdge (arcStart σ) (arcStart σ + 1) = {z | z.val 1 = 0} := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (pressY_eq_zero_iff hσ p).2 hp
  · intro (hz : z.val 1 = 0)
    obtain ⟨p, rfl⟩ := exists_toHalf_eq hσ (z := z) (by rw [hz, mul_zero])
    exact ⟨p, (pressY_eq_zero_iff hσ p).1 hz, rfl⟩

/-- The ends of the arc go to the ends of the diameter. -/
theorem toHalf_ends (hσ : σ = 1 ∨ σ = -1) :
    (toHalf hσ (discPt (arcStart σ + 1 / 2 + σ * (1 / 2)))).val 0 = -1 ∧
      (toHalf hσ (discPt (arcStart σ + 1 / 2 - σ * (1 / 2)))).val 0 = 1 := by
  have hk := halfArc_pos
  have hk2 := halfArc_sq
  have hden : 0 < halfArc ^ 2 := pow_pos hk 2
  obtain ⟨a0, a1⟩ := discPt_arc hσ (σ * (1 / 2))
  obtain ⟨b0, b1⟩ := discPt_arc hσ (-(σ * (1 / 2)))
  rw [← sub_eq_add_neg] at b0 b1
  rw [toHalf_val_zero, toHalf_val_zero, projX, projX, a0, a1, b0, b1, Real.sin_neg, Real.cos_neg]
  have e : Real.sin (σ * (1 / 2)) = σ * halfArc ∧ Real.cos (σ * (1 / 2)) = chord := by
    rcases hσ with rfl | rfl <;> simp [halfArc, chord, Real.sin_neg, Real.cos_neg]
  rw [e.1, e.2, show σ * chord * (σ * chord) = chord ^ 2 by rcases hσ with rfl | rfl <;> ring,
    ← hk2, div_eq_iff hden.ne', div_eq_iff hden.ne']
  rcases hσ with rfl | rfl <;> constructor <;> ring

/-- The free arc goes to the boundary circle. -/
theorem toHalf_mem_boundary (hσ : σ = 1 ∨ σ = -1) {p : ClosedBall 2}
    (hp : p.val 0 ^ 2 + p.val 1 ^ 2 = 1) (hc : σ * p.val 1 ≤ chord) :
    toHalf hσ p ∈ range discPt := by
  rw [range_discPt, ClosedBall.boundary_eq]
  obtain ⟨-, hv⟩ := coord_bounds p
  have hd := abs_le_one_of_sign hσ hv
  have hq := proj_sq hσ hv
  have hm := proj_mem hσ p
  have hs := Real.sq_sqrt (show 0 ≤ 1 - projX σ p.val ^ 2 by nlinarith)
  have hzero : 1 - projX σ p.val ^ 2 - projY σ p.val ^ 2 = 0 := by
    rw [show 1 - p.val 0 ^ 2 - p.val 1 ^ 2 = 0 by linarith, mul_zero] at hq
    exact (mul_eq_zero.1 hq).resolve_right (pow_ne_zero _ hd.ne')
  have hY : σ * projY σ p.val * (1 - σ * chord * p.val 1) = σ * p.val 1 - chord := by
    rw [projY, mul_assoc, div_mul_cancel₀ _ hd.ne']
    rcases hσ with rfl | rfl <;> ring
  have hneg : σ * projY σ p.val ≤ 0 := by nlinarith
  have hF : Real.sqrt (1 - projX σ p.val ^ 2) = -(σ * projY σ p.val) := by
    rw [show 1 - projX σ p.val ^ 2 = (-(σ * projY σ p.val)) ^ 2 by
      rcases hσ with rfl | rfl <;> linarith, Real.sqrt_sq (by linarith)]
  change ‖halfPlaneMap σ p.val‖ = 1
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [halfPlaneMap, pressY, hF, Real.norm_eq_abs, sq_abs]
  rcases hσ with rfl | rfl <;> simp <;> linarith

/-! ### Orientation -/

/-- Off the boundary the map is differentiable and its derivative has positive determinant. -/
theorem exists_hasFDerivAt_halfPlaneMap (hσ : σ = 1 ∨ σ = -1) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ^ 2 + q 1 ^ 2 < 1) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (halfPlaneMap σ) D q ∧
      0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hv : |q 1| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hd := abs_le_one_of_sign hσ hv
  have h0 := Surface.DiscTriangle.hasFDerivAt_coord q 0
  have h1 := Surface.DiscTriangle.hasFDerivAt_coord q 1
  have hden : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => 1 - σ * chord * z 1)
      (-((σ * chord) • (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) q := (h1.const_mul (σ * chord)).const_sub 1
  obtain ⟨X', hX, hX0⟩ : ∃ X' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (projX σ) X' q ∧
      X' (EuclideanSpace.single 0 1) = halfArc / (1 - σ * chord * q 1) := by
    refine ⟨_, hasFDerivAt_div (h0.const_mul halfArc) hden hd.ne', ?_⟩
    simp
    field_simp
  obtain ⟨F', hF, hF0, hF1⟩ : ∃ F' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (projY σ) F' q ∧ F' (EuclideanSpace.single 0 1) = 0 ∧
      F' (EuclideanSpace.single 1 1) = halfArc ^ 2 / (1 - σ * chord * q 1) ^ 2 := by
    refine ⟨_, hasFDerivAt_div (h1.sub_const (σ * chord)) hden hd.ne', ?_, ?_⟩
    · simp
    · simp [halfArc_sq]
      rcases hσ with rfl | rfl <;> field_simp <;> ring
  have hlt : 0 < 1 - projX σ q ^ 2 := by
    have h2 := proj_sq hσ hv
    have h3 : 0 < halfArc ^ 2 * (1 - q 0 ^ 2 - q 1 ^ 2) :=
      mul_pos (pow_pos halfArc_pos 2) (by linarith)
    rw [← h2] at h3
    nlinarith [pos_of_mul_pos_left h3 (sq_nonneg _), sq_nonneg (projY σ q)]
  have hsq : HasFDerivAt (fun z => Real.sqrt (1 - projX σ z ^ 2)) _ q :=
    ((hX.pow 2).const_sub 1).sqrt hlt.ne'
  obtain ⟨G', hG, hGX⟩ : ∃ G' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (pressY σ) G' q ∧ ∃ r : ℝ, G' = (1 / 2 : ℝ) • F' + r • X' := by
    have h := (hF.sub (hsq.const_mul σ)).mul_const (1 / 2 : ℝ)
    refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_),
      -(1 / 2) * σ * (1 / (2 * Real.sqrt (1 - projX σ q ^ 2))) * -(2 * projX σ q), ?_⟩
    · simp [pressY]
      ring
    · refine ContinuousLinearMap.ext fun v => ?_
      simp
      ring
  obtain ⟨r, rfl⟩ := hGX
  refine ⟨planeMap X' ((1 / 2 : ℝ) • F' + r • X'), ?_, ?_⟩
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact hX.hasFDerivWithinAt
    · exact hG.hasFDerivWithinAt
  · rw [det_planeMap]
    simp only [add_apply, smul_apply, hF0, hF1,
      smul_eq_mul]
    have hk := halfArc_pos
    have e : X' (EuclideanSpace.single 0 1) *
          (1 / 2 * (halfArc ^ 2 / (1 - σ * chord * q 1) ^ 2) +
            r * X' (EuclideanSpace.single 1 1)) -
        X' (EuclideanSpace.single 1 1) * (1 / 2 * 0 + r * X' (EuclideanSpace.single 0 1)) =
        X' (EuclideanSpace.single 0 1) * (1 / 2 * (halfArc ^ 2 / (1 - σ * chord * q 1) ^ 2)) := by
      ring
    rw [e, hX0]
    positivity

theorem sq_lt_one_of_not_mem_boundary {p : ClosedBall 2}
    (hp : p ∉ (𝓡∂ 2).boundary (ClosedBall 2)) : p.val 0 ^ 2 + p.val 1 ^ 2 < 1 := by
  rw [ClosedBall.boundary_eq] at hp
  have h : ‖p.val‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne (ClosedBall.norm_val_le p) hp) two_ne_zero
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- The map preserves the orientation off the boundary. -/
theorem preservesAt_toHalf (hσ : σ = 1 ∨ σ = -1) {p : ClosedBall 2}
    (hp : p ∉ (𝓡∂ 2).boundary (ClosedBall 2)) :
    (ClosedBall.orientation 2).PreservesAt (ClosedBall.orientation 2) (toHalf hσ) p := by
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_halfPlaneMap hσ (sq_lt_one_of_not_mem_boundary hp)
  have hDm : MDifferentiableAt (𝓡 2) (𝓡 2) (halfPlaneMap σ) p.val :=
    hD.hasMFDerivAt.mdifferentiableAt
  have hval : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (ClosedBall.val : ClosedBall 2 → _) p :=
    (ClosedBall.contMDiff_val p).mdifferentiableAt (by simp)
  have hG : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (halfPlaneMap σ) p.val :=
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl hD.hasMFDerivAt.mfderiv hdet
  have hcomp := hG.comp (ClosedBall.preserves_val p) hDm hval
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := ClosedBall.val)
    (ClosedBall.preserves_val (toHalf hσ p)) hcomp
    ((ClosedBall.contMDiff_val (toHalf hσ p)).mdifferentiableAt (by simp)) ?_
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      U (halfPlaneMap σ p.val) ≠ ClosedBall.pole 2 := by
    by_cases h : halfPlaneMap σ p.val = ClosedBall.pole 2
    · exact ⟨LinearIsometryEquiv.neg ℝ, by simpa [h] using ClosedBall.neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using h⟩
  rw [mdifferentiableAt_iff_target_of_mem_source (y := toHalf hσ p) (mem_chart_source _ _)]
  refine ⟨(continuous_toHalf hσ).continuousAt, ?_⟩
  obtain ⟨V, hV, hev⟩ := ClosedBall.extChartAt_eq_inversion (toHalf hσ p)
  refine MDifferentiableAt.congr_of_eventuallyEq ?_
    ((continuous_toHalf hσ).continuousAt.eventually hev)
  exact MDifferentiableAt.comp (g := fun v : EuclideanSpace ℝ (Fin 2) =>
      EuclideanGeometry.inversion (ClosedBall.pole 2) (Real.sqrt 2) (V v)) p
    (DifferentiableAt.inversion (differentiableAt_const _) (differentiableAt_const _)
      V.differentiable.differentiableAt hV).mdifferentiableAt (hDm.comp p hval)

/-! ### The sewing -/

theorem one_sign : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl

theorem neg_one_sign : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl

/-- The disc with one outgoing interval, at the top. -/
abbrev unitDisc : OpenClosedBorderedSurface.{0} Unit := oneArc (arcStart 1) false

/-- The disc with one incoming interval, at the bottom. -/
abbrev counitDisc : OpenClosedBorderedSurface.{0} Unit := oneArc (arcStart (-1)) true

theorem free_subset (hσ : σ = 1 ∨ σ = -1) :
    toHalf hσ '' discEdge (arcStart σ + 1) (arcStart σ + 2 * Real.pi) ⊆ range discPt := by
  rintro _ ⟨p, hp, rfl⟩
  have hb : p.val 0 ^ 2 + p.val 1 ^ 2 = 1 := by
    have h := discEdge_subset_boundary _ _ hp
    rw [ClosedBall.boundary_eq] at h
    have h2 : ‖p.val‖ ^ 2 = 1 := by rw [show ‖p.val‖ = 1 from h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  refine toHalf_mem_boundary hσ hb ?_
  by_contra hlt
  have hin := (mem_arc_iff hσ).2 ⟨hb, (not_le.1 hlt).le⟩
  have hends : p = discPt (arcStart σ) ∨ p = discPt (arcStart σ + 1) := mem_arcs ⟨hin, hp⟩
  obtain ⟨-, a1⟩ := discPt_arc hσ (-(1 / 2))
  obtain ⟨-, b1⟩ := discPt_arc hσ (1 / 2)
  rw [add_neg_cancel_right] at a1
  rw [show arcStart σ + 1 / 2 + 1 / 2 = arcStart σ + 1 by ring] at b1
  rcases hends with rfl | rfl
  · rw [a1, Real.cos_neg, ← mul_assoc] at hlt
    rcases hσ with rfl | rfl <;> simp [chord] at hlt
  · rw [b1, ← mul_assoc] at hlt
    rcases hσ with rfl | rfl <;> simp [chord] at hlt

theorem left_end_one :
    (toHalf one_sign (discPt (arcStart 1 + 1))).val 0 = -1 ∧
      (toHalf one_sign (discPt (arcStart 1))).val 0 = 1 := by
  have h := toHalf_ends one_sign
  rwa [show arcStart 1 + 1 / 2 + (1 : ℝ) * (1 / 2) = arcStart 1 + 1 by ring,
    show arcStart 1 + 1 / 2 - (1 : ℝ) * (1 / 2) = arcStart 1 by ring] at h

theorem left_end_neg :
    (toHalf neg_one_sign (discPt (arcStart (-1)))).val 0 = -1 ∧
      (toHalf neg_one_sign (discPt (arcStart (-1) + 1))).val 0 = 1 := by
  have h := toHalf_ends neg_one_sign
  rwa [show arcStart (-1) + 1 / 2 + (-1 : ℝ) * (1 / 2) = arcStart (-1) by ring,
    show arcStart (-1) + 1 / 2 - (-1 : ℝ) * (1 / 2) = arcStart (-1) + 1 by ring] at h

/-- **The disc with free boundary is the two discs sewn along their intervals.** -/
theorem isSewing_freeDisc :
    IsSewing unitDisc counitDisc freeDisc (Fin.elim0 : Fin 0 → Fin 2) (![0] : Fin 1 → Fin 2)
      (![0] : Fin 1 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 1)
      (Fin.elim0 : Fin 0 → Fin 1) := by
  have hon : ∀ {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ),
      t ∈ Icc (arcStart σ) (arcStart σ + 1) → (toHalf hσ (discPt t)).val 1 = 0 :=
    fun hσ t ht => (pressY_eq_zero_iff hσ _).2 ⟨t, ht, rfl⟩
  refine ⟨toHalf one_sign, toHalf neg_one_sign, continuous_toHalf _, injective_toHalf _,
    continuous_toHalf _, injective_toHalf _, fun p hp => preservesAt_toHalf _ hp,
    fun p hp => preservesAt_toHalf _ hp, ?_, ?_, fun k => ?_, fun i => i.elim0, fun i => i.elim0,
    fun i c hc => ?_, fun i c hc => ?_⟩
  · change range (toHalf one_sign) ∪ range (toHalf neg_one_sign) = univ
    rw [range_toHalf, range_toHalf]
    refine eq_univ_of_forall fun z => ?_
    rcases le_total (z.val 1) 0 with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  · refine Eq.trans ?_ ((iUnion_const (ι := Fin 1)
      (toHalf one_sign '' discEdge (arcStart 1) (arcStart 1 + 1))).symm.trans
        (iUnion_congr fun k => by fin_cases k; rfl))
    refine (congrArg₂ (· ∩ ·) (range_toHalf one_sign) (range_toHalf neg_one_sign)).trans ?_
    rw [image_arc]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      linarith
    · intro h
      simp [h]
  · fin_cases k
    refine ⟨(image_arc one_sign).trans (image_arc neg_one_sign).symm, ?_⟩
    intro I₁ x₁ y₁ I₂ x₂ y₂ e₁ e₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (congrArg Prod.snd e₁))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (congrArg Prod.snd e₂))
    have hl : (arcStart 1) ∈ Icc (arcStart 1) (arcStart 1 + 1) := ⟨le_rfl, by linarith⟩
    have hr : (arcStart 1 + 1) ∈ Icc (arcStart 1) (arcStart 1 + 1) := ⟨by linarith, le_rfl⟩
    have hl' : (arcStart (-1)) ∈ Icc (arcStart (-1)) (arcStart (-1) + 1) :=
      ⟨le_rfl, by linarith⟩
    have hr' : (arcStart (-1) + 1) ∈ Icc (arcStart (-1)) (arcStart (-1) + 1) :=
      ⟨by linarith, le_rfl⟩
    constructor <;> refine ClosedBall.ext (PiLp.ext fun i => ?_) <;> fin_cases i
    · exact left_end_one.1.trans left_end_neg.1.symm
    · exact (hon _ _ hr).trans (hon _ _ hl').symm
    · exact left_end_one.2.trans left_end_neg.2.symm
    · exact (hon _ _ hl).trans (hon _ _ hr').symm
  · fin_cases i
    · exact absurd hc (by change ¬ (none : Option Unit) = some c; simp)
    · exact ⟨(0 : Fin 1), hc, free_subset one_sign⟩
  · fin_cases i
    · exact absurd hc (by change ¬ (none : Option Unit) = some c; simp)
    · exact ⟨(0 : Fin 1), hc, free_subset neg_one_sign⟩

end OpenClosedSewnDiscs

end

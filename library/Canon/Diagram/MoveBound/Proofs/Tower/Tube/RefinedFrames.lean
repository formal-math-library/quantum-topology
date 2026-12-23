/-
Tube frames along refined polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Image
import Canon.Diagram.MoveBound.Proofs.Tower.Positions
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Sections
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tube frames along refined polygons

Every edge of embedded polygons is cut into `r` equal parts.  Sections given at the old vertices,
across both edges, are joined along every edge by sections turning at a constant rate, with any
whole number of extra turns on the first edge of each component.  When `r` is large compared with
the turns, this is a tube frame of the refined polygons.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.uniformPlaces`, `LowDimensionalTopology.Tower.Tube.edgeAngle`.
* `LowDimensionalTopology.Tower.Tube.refinedNormal`, `LowDimensionalTopology.Tower.Tube.refinedOffset`.

## Main results

* `LowDimensionalTopology.Tower.Tube.isImage_uniform`, `LowDimensionalTopology.Tower.Tube.isEmbedded_uniform`.
* `LowDimensionalTopology.Tower.Tube.exists_sections`: embedded polygons have sections at all vertices.
* `LowDimensionalTopology.Tower.Tube.isTubeFrame_refined`.
-/

open Set Reidemeister
open Knot (cross)
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {k m r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The places that cut every edge into `r` equal parts. -/
def uniformPlaces (r : ℕ) (j : ℤ) : ℝ :=
  j / r

/-- They are places. -/
theorem isPlaces_uniform [NeZero r] : IsPlaces m (m * r) (uniformPlaces r) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  exact ⟨fun a b h => div_lt_div_of_pos_right (Int.cast_lt.2 h) hr, fun j => by
    simp only [uniformPlaces]
    push_cast
    field_simp⟩

/-- All corners are among them. -/
theorem hasCorners_uniform [NeZero r] (v : Fin k × ZMod m → E) :
    HasCorners v fun _ => uniformPlaces r := fun _ x ⟨n, hn, _⟩ => by
  refine ⟨n * r, hn ▸ ?_⟩
  simp only [uniformPlaces]
  push_cast
  field_simp [NeZero.ne r]

/-- The refined polygons are embedded. -/
theorem isEmbedded_uniform [NeZero m] [NeZero r] (hm : 2 ≤ m) {v : Fin k × ZMod m → E}
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) :
    IsEmbedded (cyclicNext (Fin k) (m * r)) (poly v fun _ => uniformPlaces r) :=
  isEmbedded_poly (hm.trans (Nat.le_mul_of_pos_right m (NeZero.pos r))) hv
    (fun _ => isPlaces_uniform) (hasCorners_uniform v)

/-- The curve of the refined polygons is the old one, slowed down. -/
theorem polyCurve_uniform [NeZero m] [NeZero r] (v : Fin k × ZMod m → E) (i : Fin k) (t : ℝ) :
    polyCurve (poly (m' := m * r) v fun _ => uniformPlaces r) i t = polyCurve v i (t / r) := by
  have hr : (0 : ℤ) < r := by exact_mod_cast NeZero.pos r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set j := ⌊t⌋
  set n := j / (r : ℤ)
  have e : j % r + r * n = j := Int.emod_add_mul_ediv j r
  have h0 := Int.emod_nonneg j hr.ne'
  have h1 := Int.emod_lt_of_pos j hr
  have hlo : (n : ℝ) * r ≤ j := by
    exact_mod_cast (show n * r ≤ j by rw [mul_comm]; omega)
  have hhi : (j : ℝ) + 1 ≤ ((n : ℝ) + 1) * r := by
    exact_mod_cast (show j + 1 ≤ (n + 1) * r by rw [add_mul, one_mul, mul_comm]; omega)
  have hf := Int.fract_nonneg t
  have hf' := Int.fract_lt_one t
  have ht : (j : ℝ) + Int.fract t = t := Int.floor_add_fract t
  have hmem : ∀ x ∈ Icc (j : ℝ) (j + 1), x / r ∈ Icc (n : ℝ) (n + 1) := fun x hx =>
    ⟨(le_div_iff₀ hr').2 (by linarith [hx.1]), (div_le_iff₀ hr').2 (by linarith [hx.2])⟩
  rw [polyCurve_eq_edgePoint, edgePoint_poly (fun _ => isPlaces_uniform)]
  simp only [uniformPlaces]
  push_cast
  rw [polyCurve_eq_add_stepVec v i (hmem _ ⟨le_rfl, by linarith⟩),
    polyCurve_eq_add_stepVec v i (hmem _ ⟨by linarith, le_rfl⟩),
    polyCurve_eq_add_stepVec v i (hmem t ⟨by linarith, by linarith⟩)]
  conv_rhs => rw [← ht, add_div, add_sub_right_comm]
  rw [add_div, add_sub_right_comm]
  module

/-- The refined polygons have the image of the old ones. -/
theorem isImage_uniform [NeZero m] [NeZero r]
    (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) :
    IsImage id v (poly (m' := m * r) v fun _ => uniformPlaces r) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  refine fun i => ⟨fun t => t / r, continuous_id.div_const _,
    fun a b h => div_lt_div_of_pos_right h hr, fun t => ?_, polyCurve_uniform v i⟩
  push_cast
  field_simp

/-- The old vertex and the number of steps past it. -/
def refinedIndex (m r : ℕ) (x : Fin k × ZMod (m * r)) : (Fin k × ZMod m) × ℕ :=
  ((x.1, ((x.2.val / r : ℕ) : ZMod m)), x.2.val % r)

/-- The index of the vertex `l` steps past the old vertex `n`. -/
theorem refinedIndex_natCast [NeZero r] (i : Fin k) (n : ℕ) {l : ℕ} (hl : l < r) :
    refinedIndex m r (i, ((n * r + l : ℕ) : ZMod (m * r))) = ((i, (n : ZMod m)), l) := by
  have h1 : (n * r + l) / r = n := by
    rw [add_comm, Nat.add_mul_div_right _ _ (NeZero.pos r), Nat.div_eq_of_lt hl, zero_add]
  have h2 : (n * r + l) % r = l := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  simp only [refinedIndex, ZMod.val_natCast]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · simp only [mul_comm m r, Nat.mod_mul_right_div_self, h1, ZMod.natCast_mod]
  · simp only [Nat.mod_mod_of_dvd _ (dvd_mul_left r m), h2]

/-- Every vertex is some steps past an old one. -/
theorem exists_refinedIndex [NeZero m] [NeZero r] (x : Fin k × ZMod (m * r)) :
    ∃ (n l : ℕ), l < r ∧ x = (x.1, ((n * r + l : ℕ) : ZMod (m * r))) :=
  ⟨x.2.val / r, x.2.val % r, Nat.mod_lt _ (NeZero.pos r), Prod.ext rfl (by
    simp [Nat.div_add_mod'])⟩

variable (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
  (n : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
  (b c : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (t : Fin k → ℤ)

/-- The direction of an edge. -/
def edgeDir (a : Fin k × ZMod m) : EuclideanSpace ℝ (Fin 3) :=
  ‖edgeVec (cyclicNext (Fin k) m) v a‖⁻¹ • edgeVec (cyclicNext (Fin k) m) v a

/-- The angle of turning along an edge: the least one joining the two sections, and on the first
edge of each component the given number of whole turns more. -/
def edgeAngle (a : Fin k × ZMod m) : ℝ :=
  Complex.arg ⟨⟪b a, b (cyclicNext (Fin k) m a)⟫,
    ⟪cross (edgeDir v a) (b a), b (cyclicNext (Fin k) m a)⟫⟩ +
  if a.2 = 0 then t a.1 * (2 * Real.pi) else 0

/-- The first vector of the section some steps past an old vertex. -/
def stepFst (r : ℕ) (a : Fin k × ZMod m) (l : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  turn (edgeDir v a) (b a) (l * (edgeAngle v b t a / r))

/-- The second vector of the section some steps past an old vertex. -/
def stepSnd (r : ℕ) (a : Fin k × ZMod m) (l : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if l = 0 then c a else cross (edgeDir v a) (stepFst v b t r a l)

/-- The plane of the section some steps past an old vertex. -/
def stepNormal (a : Fin k × ZMod m) (l : ℕ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  if l = 0 then n a else innerₛₗ ℝ (edgeVec (cyclicNext (Fin k) m) v a)

/-- The planes at the vertices of the refined polygons. -/
def refinedNormal (r : ℕ) (x : Fin k × ZMod (m * r)) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  stepNormal v n (refinedIndex m r x).1 (refinedIndex m r x).2

/-- The offsets at the vertices of the refined polygons. -/
def refinedOffset (r : ℕ) (x : Fin k × ZMod (m * r)) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  sectionOffset (stepFst v b t r (refinedIndex m r x).1 (refinedIndex m r x).2)
    (stepSnd v b c t r (refinedIndex m r x).1 (refinedIndex m r x).2)

variable {v n b c t}

/-- At an old vertex the frame is the given one. -/
theorem refined_vertex [NeZero r] (i : Fin k) (j : ℕ) :
    refinedNormal v n r (i, ((j * r : ℕ) : ZMod (m * r))) = n (i, (j : ZMod m)) ∧
      refinedOffset v b c t r (i, ((j * r : ℕ) : ZMod (m * r))) =
        sectionOffset (b (i, (j : ZMod m))) (c (i, (j : ZMod m))) := by
  have h := refinedIndex_natCast (m := m) i j (NeZero.pos r)
  rw [add_zero] at h
  rw [refinedNormal, refinedOffset, h]
  simp [stepNormal, stepSnd, stepFst, turn_zero]

/-- Embedded polygons have sections across both edges at every vertex. -/
theorem exists_sections (hv : IsEmbedded (cyclicNext (Fin k) m) v) :
    ∃ (n : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
      (b c : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)),
      (∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n a) (b a) (c a)) ∧
      ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n (cyclicNext (Fin k) m a))
        (b (cyclicNext (Fin k) m a)) (c (cyclicNext (Fin k) m a)) := by
  have hinj := cyclicNext_injective (Fin k) m
  have h : ∀ a, ∃ n b c, IsSection (edgeVec (cyclicNext (Fin k) m) v (a.1, a.2 - 1)) n b c ∧
      IsSection (edgeVec (cyclicNext (Fin k) m) v a) n b c := fun a => by
    have ha : cyclicNext (Fin k) m (a.1, a.2 - 1) = a := by simp [cyclicNext]
    have hne := fun x => sub_ne_zero.2 (hv.ne_next x).symm
    refine exists_isSection (hne _) (hne _) fun h0 => ?_
    have h3 := ((isEmbedded_iff hinj v).1 hv).2.2 (a.1, a.2 - 1)
    simp only [edgeVec, ha] at h0 h3
    refine h3 ?_
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0, norm_sub_rev (v a)]
    module
  choose n b c h₁ h₂ using h
  refine ⟨n, b, c, h₂, fun a => ?_⟩
  have := h₁ (cyclicNext (Fin k) m a)
  simpa [cyclicNext] using this

variable [NeZero m] [NeZero r]

/-- The vertex some steps past an old one. -/
theorem poly_uniform_natCast (i : Fin k) (j : ℕ) {l : ℕ} (hl : l ≤ r) :
    poly v (fun _ => uniformPlaces r) (i, ((j * r + l : ℕ) : ZMod (m * r))) =
      v (i, (j : ZMod m)) + ((l : ℝ) / r) • edgeVec (cyclicNext (Fin k) m) v (i, (j : ZMod m)) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  rw [← Int.cast_natCast, poly_intCast (fun _ => isPlaces_uniform), uniformPlaces,
    Int.cast_natCast, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hr.ne',
    ← Int.cast_natCast (R := ℝ) j,
    polyCurve_intCast_add v i _ ⟨by positivity, (div_le_one hr).2 (Nat.cast_le.2 hl)⟩,
    Int.cast_natCast, edgePoint_eq_add, edgeVec]

variable (hout : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n a) (b a) (c a))
  (hin : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n (cyclicNext (Fin k) m a))
    (b (cyclicNext (Fin k) m a)) (c (cyclicNext (Fin k) m a)))

omit [NeZero m] [NeZero r] in
include hout in
/-- Past an old vertex the sections are across its edge. -/
theorem isSection_step (a : Fin k × ZMod m) (l : ℕ) :
    IsSection (edgeVec (cyclicNext (Fin k) m) v a) (stepNormal v n a l) (stepFst v b t r a l)
      (stepSnd v b c t r a l) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simpa [stepNormal, stepSnd, stepFst, turn_zero] using hout a
  · have hd : edgeVec (cyclicNext (Fin k) m) v a ≠ 0 := fun h => by
      simpa [h] using (hout a).pos
    rw [stepNormal, if_neg hl, stepSnd, if_neg hl, stepFst]
    exact isSection_turn hd (hout a).norm_eq (hout a).inner_eq _

omit [NeZero m] in
include hout hin in
/-- One step further the section is across the same edge and has turned once. -/
theorem isSection_succ (i : Fin k) (j : ℕ) {l : ℕ} (hl : l < r) :
    ∃ n' b' c', IsSection (edgeVec (cyclicNext (Fin k) m) v (i, (j : ZMod m))) n' b' c' ∧
      refinedNormal v n r (i, ((j * r + (l + 1) : ℕ) : ZMod (m * r))) = n' ∧
      refinedOffset v b c t r (i, ((j * r + (l + 1) : ℕ) : ZMod (m * r))) = sectionOffset b' c' ∧
      b' = turn (edgeDir v (i, (j : ZMod m))) (stepFst v b t r (i, (j : ZMod m)) l)
        (edgeAngle v b t (i, (j : ZMod m)) / r) := by
  set a : Fin k × ZMod m := (i, (j : ZMod m))
  obtain ⟨hn, hb⟩ := (hout a).norm_dir
  have hstep : ∀ l : ℕ, turn (edgeDir v a) (stepFst v b t r a l) (edgeAngle v b t a / r) =
      stepFst v b t r a (l + 1) := fun l => by
    rw [stepFst, stepFst, edgeDir, turn_turn hn hb]
    congr 1
    push_cast
    ring
  rcases Nat.lt_or_ge (l + 1) r with h | h
  · refine ⟨_, _, _, isSection_step hout a (l + 1), ?_, ?_, (hstep l).symm⟩
    · rw [refinedNormal, refinedIndex_natCast i j h]
    · rw [refinedOffset, refinedIndex_natCast i j h]
  · obtain rfl : r = l + 1 := by omega
    have ha : cyclicNext (Fin k) m a = (i, ((j + 1 : ℕ) : ZMod m)) := by simp [a, cyclicNext]
    have := refined_vertex (v := v) (n := n) (b := b) (c := c) (t := t) (r := l + 1) i (j + 1)
    rw [show (j + 1) * (l + 1) = j * (l + 1) + (l + 1) by ring, ← ha] at this
    refine ⟨_, _, _, hin a, this.1, this.2, ?_⟩
    rw [hstep, stepFst, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero l)), edgeAngle]
    have h2 := hin a
    have e := eq_turn_arg hn (hout a).norm_eq hb h2.norm_eq
      (by rw [real_inner_smul_left, h2.inner_eq, mul_zero])
    conv_lhs => rw [← e]
    split_ifs
    · simp [turn, edgeDir, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · rw [add_zero, edgeDir]

include hout hin in
/-- **The refined polygons with slowly turning sections have a tube frame.** -/
theorem isTubeFrame_refined (hr : ∀ i, 7000 * ((t i).natAbs + 1) ≤ r) :
    IsTubeFrame (cyclicNext (Fin k) (m * r)) (poly v fun _ => uniformPlaces r)
      (refinedNormal v n r) (refinedOffset v b c t r) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hnext : ∀ (i : Fin k) (j l : ℕ), cyclicNext (Fin k) (m * r)
      (i, ((j * r + l : ℕ) : ZMod (m * r))) = (i, ((j * r + (l + 1) : ℕ) : ZMod (m * r))) :=
    fun i j l => by simp [cyclicNext, add_assoc]
  have hedge : ∀ (i : Fin k) (j : ℕ) {l : ℕ}, l < r →
      poly v (fun _ => uniformPlaces r) (i, ((j * r + (l + 1) : ℕ) : ZMod (m * r))) -
        poly v (fun _ => uniformPlaces r) (i, ((j * r + l : ℕ) : ZMod (m * r))) =
      (r : ℝ)⁻¹ • edgeVec (cyclicNext (Fin k) m) v (i, (j : ZMod m)) := fun i j l hl => by
    rw [poly_uniform_natCast i j (show l + 1 ≤ r from hl), poly_uniform_natCast i j hl.le,
      add_sub_add_left_eq_sub,
      ← sub_smul, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div]
  refine ⟨fun x i => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (isSection_step hout _ _).map_sectionOffset i
  all_goals
    obtain ⟨j, l, hl, hx⟩ := exists_refinedIndex x
    rw [hx, hnext, hedge _ _ hl]
  · rw [map_smul, refinedNormal, refinedIndex_natCast _ _ hl, smul_eq_mul]
    exact mul_pos (inv_pos.2 hr0) (isSection_step (t := t) (r := r) hout _ _).pos
  · obtain ⟨n', b', c', hs, hn', -, -⟩ := isSection_succ (t := t) hout hin x.1 j hl
    rw [map_smul, hn', smul_eq_mul]
    exact mul_pos (inv_pos.2 hr0) hs.pos
  · set a : Fin k × ZMod m := (x.1, (j : ZMod m))
    set d := edgeVec (cyclicNext (Fin k) m) v a
    obtain ⟨n', b', c', hs, -, ho, hb'⟩ := isSection_succ (t := t) hout hin x.1 j hl
    have hu := isSection_step (t := t) (r := r) hout a l
    have hd0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by simpa [d, h] using (hout a).pos
    refine ⟨innerₛₗ ℝ (((r : ℝ) / ‖d‖ ^ 2) • d), sideView d (stepFst v b t r a l), ?_, ?_,
      fun i => ⟨?_, ?_⟩⟩
    · rw [innerₛₗ_apply_apply, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp
    · rw [map_smul, sideView_self hu.inner_eq, smul_zero]
    · rw [refinedOffset, refinedIndex_natCast _ _ hl,
        hu.sideView_sectionOffset hu.norm_eq hu.inner_eq (δ := 0) (turn_zero _ _).symm]
      simp
    · rw [ho]
      refine hs.norm_sideView_sub_le hu.norm_eq hu.inner_eq hb' ?_ i
      have hpi := Real.pi_le_four
      have hA : |edgeAngle v b t a| ≤ 7 * (((t x.1).natAbs : ℝ) + 1) := by
        rw [edgeAngle]
        refine (abs_add_le _ _).trans ?_
        have h1 := Complex.abs_arg_le_pi (⟨⟪b a, b (cyclicNext (Fin k) m a)⟫,
          ⟪cross (edgeDir v a) (b a), b (cyclicNext (Fin k) m a)⟫⟩ : ℂ)
        have h2 : |if a.2 = 0 then (t a.1 : ℝ) * (2 * Real.pi) else 0| ≤
            ((t x.1).natAbs : ℝ) * (2 * Real.pi) := by
          split_ifs
          · rw [abs_mul, abs_of_pos Real.two_pi_pos, Nat.cast_natAbs, Int.cast_abs]
          · rw [abs_zero]; positivity
        have := Real.pi_lt_d2
        have := Real.pi_pos
        nlinarith [Nat.cast_nonneg (α := ℝ) (t x.1).natAbs]
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
      have : (7000 : ℝ) * (((t x.1).natAbs : ℝ) + 1) ≤ r := by exact_mod_cast hr x.1
      linarith

end LowDimensionalTopology.Tower.Tube

/-
Turning offsets along a polygon and the corner lines of its tubes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.OffsetLinking
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.RefinedFrames

/-!
# Turning offsets

Along every edge the offset turns from the section at its beginning to the section at its end, as
fast as a given profile says.  The corner line of a tube of the refined polygon is at offsets that
move to the evenly turning ones across the edges.

## Main definitions

* `LowDimensionalTopology.Tower.turnField`: the turning offsets.
* `LowDimensionalTopology.Tower.cornerLine`: the first corner line of a thin tube.

## Main results

* `LowDimensionalTopology.Tower.exists_pos_linksTimes_turnField`: the profile does not matter.
* `LowDimensionalTopology.Tower.exists_pos_linksTimes_cornerLine`: corner lines and turning offsets link
  equally often.
-/

open Set Filter Reidemeister
open Knot (cross)
open scoped Topology RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower

open Tube

variable {k m r : ℕ} {v b c : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
  {n : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {t : Fin k → ℤ} {i : Fin k}

/-- Functions on the intervals between neighbouring integers that agree at the ends give a
continuous function. -/
theorem continuous_stepGlue {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {f : ℤ → X → ℝ → E} (hf : ∀ j, Continuous fun p : X × ℝ => f j p.1 p.2)
    (hglue : ∀ j z, f j z 1 = f (j + 1) z 0) :
    Continuous fun p : X × ℝ => f ⌊p.2⌋ p.1 (Int.fract p.2) := by
  have hfin : LocallyFinite fun j : ℤ => Icc (j : ℝ) (j + 1) := fun x => by
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset fun j ⟨y, hy, hy'⟩ => ?_⟩
    have h1 : ((⌊x⌋ - 2 : ℤ) : ℝ) ≤ j := by
      push_cast; linarith [hy.2, hy'.1, Int.floor_le x]
    have h2 : (j : ℝ) ≤ ((⌊x⌋ + 2 : ℤ) : ℝ) := by
      push_cast; linarith [hy.1, hy'.2, Int.lt_floor_add_one x]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine (hfin.preimage_continuous continuous_snd).continuous
    (iUnion_eq_univ_iff.2 fun p => ⟨⌊p.2⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩)
    (fun j => isClosed_Icc.preimage continuous_snd) fun j => ?_
  refine ((hf j).comp (continuous_fst.prodMk
    (continuous_snd.sub (continuous_const (y := (j : ℝ)))))).continuousOn.congr fun p hp => ?_
  rcases hp.2.lt_or_eq with h | h
  · have e : ⌊p.2⌋ = j := Int.floor_eq_iff.2 ⟨hp.1, h⟩
    simp [Int.fract, e]
  · have e : p.2 = ((j + 1 : ℤ) : ℝ) := by simpa using h
    have h' := hglue j p.1
    simp [e, h']

variable (hout : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n a) (b a) (c a))
  (hin : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n (cyclicNext (Fin k) m a))
    (b (cyclicNext (Fin k) m a)) (c (cyclicNext (Fin k) m a)))

include hout hin in
/-- The angle along an edge turns its first section into its last. -/
theorem turn_edgeAngle (a : Fin k × ZMod m) :
    Tube.turn (edgeDir v a) (b a) (edgeAngle v b t a) = b (cyclicNext (Fin k) m a) := by
  obtain ⟨hn, hb⟩ := (hout a).norm_dir
  have e := eq_turn_arg hn (hout a).norm_eq hb (hin a).norm_eq
    (by rw [real_inner_smul_left, (hin a).inner_eq, mul_zero])
  conv_rhs => rw [← e]
  rw [edgeAngle]
  split_ifs
  · simp [Tube.turn, edgeDir, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · rw [add_zero, edgeDir]

include hout in
/-- A turned section vector is a unit vector across its edge. -/
theorem turn_edge (a : Fin k × ZMod m) (θ : ℝ) :
    ‖Tube.turn (edgeDir v a) (b a) θ‖ = 1 ∧
      ⟪edgeVec (cyclicNext (Fin k) m) v a, Tube.turn (edgeDir v a) (b a) θ⟫ = 0 :=
  have h := isSection_turn (fun h => by simpa [h] using (hout a).pos) (hout a).norm_eq
    (hout a).inner_eq θ
  ⟨h.norm_eq, h.inner_eq⟩

include hout in
/-- Two turned section vectors of one edge. -/
theorem inner_turn_turn (a : Fin k × ZMod m) (α β : ℝ) :
    ⟪Tube.turn (edgeDir v a) (b a) α, Tube.turn (edgeDir v a) (b a) β⟫ = Real.cos (α - β) := by
  obtain ⟨hd, hdb⟩ := (hout a).norm_dir
  simp only [Tube.turn, edgeDir, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [inner_cross_cross, real_inner_comm (b a) (cross _ (b a)), inner_cross_right, hdb,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hd, (hout a).norm_eq, Real.cos_sub]
  ring

/-- The offsets that turn along every edge as the profile `ψ` says. -/
def turnField (v b : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (t : Fin k → ℤ) (i : Fin k)
    (ψ : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Tube.turn (edgeDir v (i, (⌊x⌋ : ZMod m))) (b (i, (⌊x⌋ : ZMod m)))
    (edgeAngle v b t (i, (⌊x⌋ : ZMod m)) * ψ (Int.fract x))

/-- Turning offsets repeat after every round. -/
theorem periodic_turnField (ψ : ℝ → ℝ) : Function.Periodic (turnField v b t i ψ) (m : ℝ) :=
  fun x => by simp [turnField, Int.floor_add_natCast, Int.fract_add_natCast]

include hout hin in
/-- On a closed edge interval the offsets are turned sections of that edge. -/
theorem turnField_eq {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (j : ℤ) {x : ℝ}
    (hx : x ∈ Icc (j : ℝ) (j + 1)) :
    turnField v b t i ψ x = Tube.turn (edgeDir v (i, (j : ZMod m))) (b (i, (j : ZMod m)))
      (edgeAngle v b t (i, (j : ZMod m)) * ψ (x - j)) := by
  rcases hx.2.lt_or_eq with h | h
  · rw [turnField, Int.fract, Int.floor_eq_iff.2 ⟨hx.1, h⟩]
  · subst h
    rw [turnField, Int.fract, show ⌊(j : ℝ) + 1⌋ = j + 1 by simp]
    simp [h0, h1, turn_zero, turn_edgeAngle hout hin, cyclicNext]

include hout hin in
/-- Turning offsets are across the edges. -/
theorem isAcross_turnField {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (x : ℝ) :
    IsAcross v i x (turnField v b t i ψ x) := by
  refine ⟨fun h => ?_, fun j hj => ?_⟩
  · have := (turn_edge hout (i, (⌊x⌋ : ZMod m))
      (edgeAngle v b t (i, (⌊x⌋ : ZMod m)) * ψ (Int.fract x))).1
    rw [show Tube.turn _ _ _ = turnField v b t i ψ x from rfl, h, norm_zero] at this
    exact zero_ne_one this
  · rw [turnField_eq hout hin h0 h1 j hj]
    exact (turn_edge hout _ _).2

include hout hin in
/-- Turning offsets vary continuously with the parameter and the profile. -/
theorem continuous_turnField {Ψ : ℝ → ℝ → ℝ} (hΨ : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2)
    (h0 : ∀ u, Ψ u 0 = 0) (h1 : ∀ u, Ψ u 1 = 1) :
    Continuous fun p : ℝ × ℝ => turnField v b t i (Ψ p.1) p.2 := by
  refine continuous_stepGlue (f := fun j u s => Tube.turn (edgeDir v (i, (j : ZMod m)))
    (b (i, (j : ZMod m))) (edgeAngle v b t (i, (j : ZMod m)) * Ψ u s))
    (fun j => ?_) fun j u => ?_
  · unfold Tube.turn
    fun_prop
  · simp [h0, h1, turn_zero, turn_edgeAngle hout hin, cyclicNext]

include hout hin in
/-- **The profile does not matter.** -/
theorem exists_pos_linksTimes_turnField [NeZero m] (hv : IsEmbedded (cyclicNext (Fin k) m) v)
    {ψ ψ' : ℝ → ℝ} (hψ : Continuous ψ) (hψ' : Continuous ψ') (h0 : ψ 0 = 0) (h1 : ψ 1 = 1)
    (h0' : ψ' 0 = 0) (h1' : ψ' 1 = 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ ε' ∈ Ioc (0 : ℝ) ε₀, ∀ z,
      LinksTimes v i (offsetCurve v i ε (turnField v b t i ψ)) z →
        LinksTimes v i (offsetCurve v i ε' (turnField v b t i ψ')) z := by
  set Ψ : ℝ → ℝ → ℝ := fun u s => (1 - u) * ψ s + u * ψ' s with hΨ
  have e0 : Ψ 0 = ψ := by funext s; simp [hΨ]
  have e1 : Ψ 1 = ψ' := by funext s; simp [hΨ]
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_linksTimes_of_fields hv (i := i)
    (fun u => turnField v b t i (Ψ u))
    (continuous_turnField hout hin (by fun_prop) (fun u => by simp [hΨ, h0, h0'])
      fun u => by simp [hΨ, h1, h1'])
    (fun u => periodic_turnField _)
    fun u _ => isAcross_turnField hout hin (by simp [hΨ, h0, h0']) (by simp [hΨ, h1, h1'])
  rw [e0, e1] at h
  exact ⟨ε₀, hε₀, h⟩

/-- The first corner line of the tube of thickness `ε` round the refined polygon, run through in
`2π`. -/
def cornerLine (v b c : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (t : Fin k → ℤ) (r : ℕ)
    (ε : ℝ) (i : Fin k) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Tube.cornerLoop (poly (m' := m * r) v fun _ => uniformPlaces r) (refinedOffset v b c t r) ε i u

/-- The offsets of the first corner line. -/
def cornerField (v b c : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (t : Fin k → ℤ) (r : ℕ)
    (i : Fin k) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polyCurve (fun y : Fin k × ZMod (m * r) => refinedOffset v b c t r y 0) i (x * r)

/-- The corner line is a curve at offsets. -/
theorem cornerLine_eq [NeZero m] [NeZero r] (ε : ℝ) :
    cornerLine v b c t r ε i = offsetCurve v i ε (cornerField v b c t r i) := by
  funext u
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have e : u * ((m : ℝ) / (2 * Real.pi)) * r = u * ((m * r : ℕ) / (2 * Real.pi)) := by
    push_cast; ring
  rw [cornerLine, Tube.cornerLoop, offsetCurve, cornerField, ← e, ← mul_div_cancel_right₀
    (u * ((m : ℝ) / (2 * Real.pi))) hr, ← polyCurve_uniform (r := r),
    mul_div_cancel_right₀ _ hr]
  simp only [polyCurve_eq_edgePoint, edgePoint]
  module

/-- The first corner is at the end of the first vector of its section. -/
theorem sectionOffset_zero (p q : EuclideanSpace ℝ (Fin 3)) : sectionOffset p q 0 = p := by
  simp [sectionOffset, refTriangle]

/-- Angles along edges are bounded by the turns. -/
theorem abs_edgeAngle_le (a : Fin k × ZMod m) :
    |edgeAngle v b t a| ≤ 7 * (((t a.1).natAbs : ℝ) + 1) := by
  rw [edgeAngle]
  refine (abs_add_le _ _).trans ?_
  have h1 := Complex.abs_arg_le_pi (⟨⟪b a, b (cyclicNext (Fin k) m a)⟫,
    ⟪cross (edgeDir v a) (b a), b (cyclicNext (Fin k) m a)⟫⟩ : ℂ)
  have h2 : |if a.2 = 0 then (t a.1 : ℝ) * (2 * Real.pi) else 0| ≤
      ((t a.1).natAbs : ℝ) * (2 * Real.pi) := by
    split_ifs
    · rw [abs_mul, abs_of_pos Real.two_pi_pos, Nat.cast_natAbs, Int.cast_abs]
    · rw [abs_zero]; positivity
  nlinarith [Real.pi_lt_d2, Real.pi_pos, Nat.cast_nonneg (α := ℝ) (t a.1).natAbs]

include hout hin in
/-- The corner offsets are combinations of two nearby turned sections. -/
theorem exists_cornerField_eq [NeZero m] [NeZero r] (x : ℝ) :
    ∃ (l : ℕ) (s : ℝ), l < r ∧ s ∈ Ico (0 : ℝ) 1 ∧ Int.fract x = ((l : ℝ) + s) / r ∧
      cornerField v b c t r i x =
        (1 - s) • Tube.turn (edgeDir v (i, (⌊x⌋ : ZMod m))) (b (i, (⌊x⌋ : ZMod m)))
            (edgeAngle v b t (i, (⌊x⌋ : ZMod m)) * (l / r)) +
          s • Tube.turn (edgeDir v (i, (⌊x⌋ : ZMod m))) (b (i, (⌊x⌋ : ZMod m)))
            (edgeAngle v b t (i, (⌊x⌋ : ZMod m)) * ((l + 1) / r)) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  obtain ⟨q, l, hl, hx⟩ := exists_refinedIndex (r := r)
    ((i, (⌊x * r⌋ : ZMod (m * r))) : Fin k × ZMod (m * r))
  have hq : ((⌊x * r⌋ : ℤ) : ZMod (m * r)) = (((q * r + l : ℕ) : ℤ) : ZMod (m * r)) := by
    simpa using (Prod.mk.inj hx).2
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (m * r)).1 hq.symm
  set s := Int.fract (x * r)
  have hs : s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hzR : (⌊x * r⌋ : ℝ) - (q * r + l) = m * r * z := by exact_mod_cast hz
  have hxe : x = ((q + m * z : ℤ) : ℝ) + ((l : ℝ) + s) / r := by
    have := Int.floor_add_fract (x * r)
    push_cast
    field_simp
    linarith
  have hlr : ((l : ℝ) + s) / r ∈ Ico (0 : ℝ) 1 := by
    refine ⟨by have := hs.1; positivity, (div_lt_one hr).2 ?_⟩
    have : ((l : ℝ) + 1) ≤ r := by exact_mod_cast hl
    linarith [hs.2]
  have hfl : ⌊x⌋ = q + m * z := Int.floor_eq_iff.2
    ⟨by linarith [hlr.1], by linarith [hlr.2]⟩
  have ha : ((⌊x⌋ : ℤ) : ZMod m) = (q : ZMod m) := by rw [hfl]; push_cast; simp
  refine ⟨l, s, hl, hs, by rw [Int.fract, hfl]; linarith, ?_⟩
  rw [ha, cornerField, polyCurve_eq_edgePoint, edgePoint]
  have hnext : cyclicNext (Fin k) (m * r) (i, (((q * r + l : ℕ) : ℤ) : ZMod (m * r))) =
      (i, ((q * r + (l + 1) : ℕ) : ZMod (m * r))) := by
    simp [cyclicNext, add_assoc]
  rw [hq, hnext, Int.cast_natCast]
  obtain ⟨n', b', c', -, -, ho, hb'⟩ := isSection_succ (t := t) hout hin i q hl
  obtain ⟨hn, hb⟩ := (hout (i, (q : ZMod m))).norm_dir
  rw [ho, refinedOffset, refinedIndex_natCast i q hl, sectionOffset_zero, sectionOffset_zero, hb',
    stepFst, edgeDir, turn_turn hn hb]
  congr 3 <;> ring

include hout hin in
/-- Between the corner offsets and the turning ones all offsets are across the edges. -/
theorem isAcross_blend [NeZero m] [NeZero r] (hr : ∀ i, 7000 * ((t i).natAbs + 1) ≤ r) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    IsAcross v i x ((1 - u) • cornerField v b c t r i x + u • turnField v b t i id x) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  obtain ⟨l, s, hl, hs, hfr, he⟩ := exists_cornerField_eq (r := r) (i := i) (t := t) hout hin x
  set a : Fin k × ZMod m := (i, (⌊x⌋ : ZMod m))
  set A := edgeAngle v b t a
  have hA : |A| / r ≤ 1 / 1000 := by
    rw [div_le_iff₀ hr0]
    have : (7000 : ℝ) * (((t i).natAbs : ℝ) + 1) ≤ r := by exact_mod_cast hr i
    linarith [abs_edgeAngle_le (v := v) (b := b) (t := t) a]
  have hcos : ∀ d, |d| ≤ 1 → 0 < Real.cos (A * d / r) := fun d hd => by
    refine Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_)
    rw [abs_div, abs_mul, abs_of_pos hr0]
    calc |A| * |d| / r ≤ |A| / r := by gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hd
      _ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hf : turnField v b t i id x = Tube.turn (edgeDir v a) (b a) (A * ((l + s) / r)) := by
    rw [turnField, hfr]; rfl
  have hpos : 0 < ⟪(1 - u) • cornerField v b c t r i x + u • turnField v b t i id x,
      turnField v b t i id x⟫ := by
    simp only [inner_add_left, real_inner_smul_left, he, hf, inner_turn_turn hout,
      sub_self, Real.cos_zero]
    have h1 := hcos (-s) (by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2.le)
    have h2 := hcos (1 - s) (by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1])
    rw [show A * (l / r) - A * ((l + s) / r) = A * -s / r by ring,
      show A * ((l + 1) / r) - A * ((l + s) / r) = A * (1 - s) / r by ring]
    rcases hu.2.lt_or_eq with h | rfl
    · have hmin : 0 < (1 - s) * Real.cos (A * -s / r) + s * Real.cos (A * (1 - s) / r) := by
        nlinarith [mul_pos (sub_pos.2 hs.2) h1, mul_nonneg hs.1 h2.le]
      nlinarith [mul_pos (sub_pos.2 h) hmin, hu.1]
    · simp
  refine ⟨fun h => by simp [h] at hpos, fun j hj => ?_⟩
  by_cases hint : Int.fract x = 0
  · have hl0 : (l : ℝ) = 0 ∧ s = 0 := by
      rw [hint, eq_comm, div_eq_zero_iff, or_iff_left hr0.ne'] at hfr
      constructor <;> linarith [hs.1, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    have e : (1 - u) • cornerField v b c t r i x + u • turnField v b t i id x =
        turnField v b t i id x := by
      simp only [he, hf, hl0]
      simp [turn_zero]
      module
    rw [e]
    exact (isAcross_turnField hout hin rfl rfl x).2 j hj
  · obtain rfl : j = ⌊x⌋ := by
      rcases hj.2.lt_or_eq with h | h
      · exact (Int.floor_eq_iff.2 ⟨hj.1, h⟩).symm
      · exact absurd (by simp [h]) hint
    simp only [he, hf, inner_add_right, real_inner_smul_right]
    simp [a, (turn_edge hout _ _).2]

include hout hin in
/-- The corner offsets are continuous, periodic and across the edges. -/
theorem exists_pos_forall_cornerLine_notMem [NeZero m] [NeZero r]
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hr : ∀ i, 7000 * ((t i).natAbs + 1) ≤ r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ u, cornerLine v b c t r ε i u ∉ range (polyCurve v i) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hC : Continuous (cornerField v b c t r i) :=
    (continuous_polyCurve _ i).comp (continuous_id.mul continuous_const)
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_offset_notMem hv (i := i)
    (S := (fun x => (x, cornerField v b c t r i x)) '' Icc (0 : ℝ) m)
    (isCompact_Icc.image (continuous_id.prodMk hC)) (by
      rintro _ ⟨x, -, rfl⟩
      simpa using isAcross_blend (t := t) (r := r) (i := i) hout hin hr
        (left_mem_Icc.2 zero_le_one) x)
  refine ⟨ε₀, hε₀, fun ε hε u => ?_⟩
  rw [cornerLine_eq]
  have hper : Function.Periodic (fun x => polyCurve v i x + ε • cornerField v b c t r i x)
      (m : ℝ) := fun x => by
    simp only [periodic_polyCurve v i x, cornerField, add_mul, ← Nat.cast_mul,
      periodic_polyCurve _ i (x * r)]
  obtain ⟨y, hy, hye⟩ := hper.exists_mem_Ico₀ hm (u * (m / (2 * Real.pi)))
  simp only [offsetCurve] at hye ⊢
  rw [hye]
  exact h ε hε (y, _) ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩

include hout hin in
/-- **Corner lines and turning offsets link equally often.** -/
theorem exists_pos_linksTimes_cornerLine [NeZero m] [NeZero r]
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hr : ∀ i, 7000 * ((t i).natAbs + 1) ≤ r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ ε' ∈ Ioc (0 : ℝ) ε₀, ∀ z,
      (LinksTimes v i (cornerLine v b c t r ε i) z →
          LinksTimes v i (offsetCurve v i ε' (turnField v b t i id)) z) ∧
        (LinksTimes v i (offsetCurve v i ε (turnField v b t i id)) z →
          LinksTimes v i (cornerLine v b c t r ε' i) z) := by
  set O : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u x =>
    (1 - u) • cornerField v b c t r i x + u • turnField v b t i id x with hO
  have hC : Continuous (cornerField v b c t r i) :=
    (continuous_polyCurve _ i).comp (continuous_id.mul continuous_const)
  have hT : Continuous fun p : ℝ × ℝ => turnField v b t i id p.2 :=
    continuous_turnField hout hin (Ψ := fun _ => id) continuous_snd (fun _ => rfl) fun _ => rfl
  have hperC : Function.Periodic (cornerField v b c t r i) (m : ℝ) := fun x => by
    rw [cornerField, cornerField, add_mul, ← Nat.cast_mul, periodic_polyCurve _ i]
  have hcont : Continuous fun p : ℝ × ℝ => O p.1 p.2 := by simp only [hO]; fun_prop
  have hper : ∀ u, Function.Periodic (O u) (m : ℝ) := fun u x => by
    simp only [hO, hperC x, periodic_turnField id x]
  have hacross : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, IsAcross v i x (O u x) := fun u hu x =>
    isAcross_blend hout hin hr hu x
  have e0 : O 0 = cornerField v b c t r i := by funext x; simp [hO]
  have e1 : O 1 = turnField v b t i id := by funext x; simp [hO]
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_linksTimes_of_fields hv O hcont hper hacross
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_linksTimes_of_fields hv (fun u => O (1 - u))
    (hcont.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (by fun_prop))
    (fun u => hper _) fun u hu => hacross _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ε' hε' z => ?_⟩
  rw [cornerLine_eq, cornerLine_eq, ← e0, ← e1]
  refine ⟨h1 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ ε' ⟨hε'.1, hε'.2.trans (min_le_left _ _)⟩ z,
    fun h => ?_⟩
  have := h2 ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ ε' ⟨hε'.1, hε'.2.trans (min_le_right _ _)⟩ z
  simp only [sub_zero, sub_self] at this
  exact this h

end LowDimensionalTopology.Tower

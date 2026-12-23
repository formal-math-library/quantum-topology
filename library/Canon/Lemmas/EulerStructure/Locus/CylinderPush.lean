/-
Two maps of a solid torus which agree on the boundary and on a meridian disc.
-/
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# Homotopies off a point of a solid torus

Two maps which agree outside a solid torus and on one meridian disc of it are homotopic, off a
point of the torus, relative to the outside: cut along the disc the solid torus is a cylinder,
and a cylinder without its centre is pushed onto its boundary.

## Main results

* `Knot.Tube.exists_homotopy_off_point`: the homotopy.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace SmoothEulerStructure.Locus

/-- The circle coordinate measured from the middle of the period. -/
private def middle (t : ℝ) : ℝ := 2 * π * Int.fract (t / (2 * π)) - π

private theorem abs_middle_le (t : ℝ) : |middle t| ≤ π := by
  have h0 := Int.fract_nonneg (t / (2 * π))
  have h1 := (Int.fract_lt_one (t / (2 * π))).le
  have := Real.pi_pos
  rw [middle, abs_le]
  constructor <;> nlinarith

/-- The size of a point of the cylinder: one on the boundary. -/
private def size (p : ℝ × ℂ) : ℝ := max (|middle p.1| / π) (min 1 ‖p.2‖)

private theorem size_le_one (p : ℝ × ℂ) : size p ≤ 1 :=
  max_le ((div_le_one Real.pi_pos).2 (abs_middle_le p.1)) (min_le_left _ _)

private theorem size_nonneg (p : ℝ × ℂ) : 0 ≤ size p :=
  le_max_of_le_left (div_nonneg (abs_nonneg _) Real.pi_pos.le)

private theorem continuous_size : Continuous size := by
  have h : Continuous fun t : ℝ => |middle t| := by
    refine ((ContinuousOn.comp_fract'' (f := fun x : ℝ => |2 * π * x - π|)
      (by fun_prop) ?_).comp (continuous_id.div_const (2 * π)))
    rw [mul_zero, mul_one, zero_sub, abs_neg, two_mul, add_sub_cancel_right]
  exact ((h.comp continuous_fst).div_const π).max
    (continuous_const.min continuous_snd.norm)

/-- The displacement of the circle coordinate, times the size. -/
private def shift (p : ℝ × ℂ) : ℝ := middle p.1 * (1 - size p)

private theorem continuous_shift : Continuous shift := by
  let f : ℂ → ℝ → ℝ := fun z x =>
    (2 * π * x - π) * (1 - max (|2 * π * x - π| / π) (min 1 ‖z‖))
  have hends : ∀ z, f z 0 = f z 1 := fun z => by
    have e0 : |2 * π * 0 - π| / π = 1 := by simp [abs_of_pos Real.pi_pos, Real.pi_ne_zero]
    have e1 : |2 * π * 1 - π| / π = 1 := by
      rw [mul_one, two_mul, add_sub_cancel_right, abs_of_pos Real.pi_pos, div_self Real.pi_ne_zero]
    simp only [f, e0, e1, max_eq_left (min_le_left _ _)]
    ring
  have h := ((show Continuous (Function.uncurry f) by
    simp only [f]; fun_prop).continuousOn.comp_fract' hends)
  exact h.comp (continuous_snd.prodMk (continuous_fst.div_const (2 * π)))

/-- The push towards the boundary of the cylinder. -/
private def push (s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + s * shift p / size p, (1 + s * (1 - size p) / size p) • p.2)

private theorem push_zero (p : ℝ × ℂ) : push 0 p = p := by simp [push]

private theorem norm_push_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    ‖(push s p).2‖ ≤ 1 := by
  rcases (size_nonneg p).eq_or_lt with h | h
  · simp [push, ← h, hp]
  have hz : ‖p.2‖ ≤ size p := le_max_of_le_right (le_min hp le_rfl)
  have h1 := sub_nonneg.2 (size_le_one p)
  have h2 : 0 ≤ 1 + s * (1 - size p) / size p :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg hs.1 h1) h.le)
  rw [push, norm_smul, Real.norm_of_nonneg h2, one_add_div h.ne', div_mul_eq_mul_div,
    div_le_one h]
  nlinarith [mul_le_mul_of_nonneg_left hz (mul_nonneg hs.1 h1), norm_nonneg p.2,
    mul_le_mul_of_nonneg_right hs.2 h1, mul_le_mul_of_nonneg_left hz h.le]

/-- The pushed point lies on the boundary. -/
private theorem push_one {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) (h0 : size p ≠ 0) :
    ‖(push 1 p).2‖ = 1 ∨ ∃ k : ℤ, (push 1 p).1 = k * (2 * π) := by
  have hpos : 0 < size p := lt_of_le_of_ne (size_nonneg p) (Ne.symm h0)
  rcases max_choice (|middle p.1| / π) (min 1 ‖p.2‖) with h | h
  · right
    have hs : |middle p.1| = π * size p := by
      show _ = π * max _ _
      rw [h]
      field_simp
    have e : (push 1 p).1 = p.1 - middle p.1 + middle p.1 / size p := by
      simp only [push, shift]
      field_simp
      ring
    have em : p.1 - middle p.1 = π + ⌊p.1 / (2 * π)⌋ * (2 * π) := by
      rw [middle, Int.fract]
      field_simp
      ring
    rw [e, em]
    rcases abs_cases (middle p.1) with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] at hs
    · refine ⟨⌊p.1 / (2 * π)⌋ + 1, ?_⟩
      rw [hs, mul_div_assoc, div_self h0]
      push_cast
      ring
    · refine ⟨⌊p.1 / (2 * π)⌋, ?_⟩
      rw [show middle p.1 = -(π * size p) by linarith, neg_div, mul_div_assoc, div_self h0]
      ring
  · left
    have hs : size p = ‖p.2‖ := by
      show max _ _ = _
      rw [h, min_eq_right hp]
    have hz : 0 < ‖p.2‖ := hs ▸ hpos
    simp only [push, norm_smul, hs]
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one (div_nonneg (by linarith) hz.le))]
    field_simp
    ring

end SmoothEulerStructure.Locus

namespace Knot.Tube

open SmoothEulerStructure.Locus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {l : Link (𝓡 3) M 1}

/-- **A homotopy off a point.**  Two maps equal outside the open solid torus and on the meridian
disc `t = 0` are homotopic off the point `(π, 0)` through values of the two maps, and the
homotopy is constant outside. -/
theorem exists_homotopy_off_point [T2Space M] (V : Tube l) {Y : Type*} [TopologicalSpace Y]
    {A : Set M} (hV : V.closedTube ⊆ A) {f f' : M → Y} (hf : ContinuousOn f A)
    (hf' : ContinuousOn f' A) (hout : ∀ x ∈ A, x ∉ V.openTube → f' x = f x)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → f' (V 0 (0, z)) = f (V 0 (0, z))) :
    ∃ H : M → C(I, Y), ContinuousOn H (A \ {V 0 (π, 0)}) ∧
      (∀ x ∈ A \ {V 0 (π, 0)}, H x 0 = f x ∧ H x 1 = f' x) ∧
      (∀ x ∈ A \ {V 0 (π, 0)}, ∀ s, ∃ y ∈ A, H x s = f y ∨ H x s = f' y) ∧
      ∀ x ∈ A, x ∉ V.openTube → ∀ s, H x s = f x := by
  classical
  have hmem : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → V 0 p ∈ A := fun p hp =>
    hV (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩)
  let D : Set (ℝ × ℂ) := {p | ‖p.2‖ ≤ 1 ∧ size p ≠ 0}
  let S : Set ((ℝ × ℂ) × ℝ) := D ×ˢ Icc (0 : ℝ) 1
  have hP : ContinuousOn (fun q : (ℝ × ℂ) × ℝ => push q.2 q.1) S := by
    have hN : ContinuousOn (fun q : (ℝ × ℂ) × ℝ => size q.1) S :=
      (continuous_size.comp continuous_fst).continuousOn
    exact (continuous_fst.comp continuous_fst).continuousOn.add
      ((continuous_snd.continuousOn.mul (continuous_shift.comp continuous_fst).continuousOn).div hN
        fun q hq => hq.1.2) |>.prodMk
      ((continuousOn_const.add ((continuous_snd.continuousOn.mul
        (continuousOn_const.sub hN)).div hN fun q hq => hq.1.2)).smul
        (continuous_snd.comp continuous_fst).continuousOn)
  have hVP : ∀ q ∈ S, V 0 (push q.2 q.1) ∈ A := fun q hq => hmem _ (norm_push_le hq.2 hq.1.1)
  have hcomp : ∀ {F : M → Y}, ContinuousOn F A →
      ContinuousOn (fun q : (ℝ × ℂ) × ℝ => F (V 0 (push q.2 q.1))) S := fun hF =>
    hF.comp ((V.continuous 0).comp_continuousOn hP) hVP
  -- the two pushes agree at the end
  have hend : ∀ p ∈ D, f' (V 0 (push 1 p)) = f (V 0 (push 1 p)) := by
    intro p hp
    have hle := norm_push_le (s := 1) ⟨zero_le_one, le_rfl⟩ hp.1
    rcases push_one hp.1 hp.2 with h | ⟨k, hk⟩
    · refine hout _ (hmem _ hle) fun hm => ?_
      obtain ⟨i, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hm
      rw [(V.injective e).2.1, mem_ball_zero_iff] at hq
      exact hq.ne h
    · have e : V 0 (push 1 p) = V 0 (0, (push 1 p).2) := by
        rw [show push 1 p = (0 + k * (2 * π), (push 1 p).2) from
          Prod.ext (by rw [zero_add, hk]) rfl, V.apply_add_int_mul]
      rw [e]
      exact hdisc _ hle
  let c : (ℝ × ℂ) × ℝ → Y := fun q =>
    if q.2 ≤ 1 / 2 then f (V 0 (push (2 * q.2) q.1)) else f' (V 0 (push (2 - 2 * q.2) q.1))
  have hc : ContinuousOn c S := by
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have e := frontier_le_subset_eq (f := fun q : (ℝ × ℂ) × ℝ => q.2) (g := fun _ => 1 / 2)
        continuous_snd continuous_const hq.2
      rw [show (q.2 : ℝ) = 1 / 2 from e, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num]
      exact (hend _ hq.1.1).symm
    · refine (hcomp hf).comp (f := fun q : (ℝ × ℂ) × ℝ => (q.1, 2 * q.2)) (by fun_prop)
        fun q hq => ⟨hq.1.1, by linarith [hq.1.2.1], ?_⟩
      have : q.2 ≤ 1 / 2 := (isClosed_le continuous_snd continuous_const).closure_subset hq.2
      linarith
    · refine (hcomp hf').comp (f := fun q : (ℝ × ℂ) × ℝ => (q.1, 2 - 2 * q.2)) (by fun_prop)
        fun q hq => ⟨hq.1.1, ?_, ?_⟩
      · linarith [hq.1.2.2]
      · have : 1 / 2 ≤ q.2 := closure_minimal (fun r hr => le_of_lt (not_le.1 hr))
          (isClosed_le continuous_const continuous_snd) hq.2
        linarith
  have hu : Continuous fun q : D × I => c (q.1, q.2) :=
    hc.comp_continuous (f := fun q : D × I => (((q.1 : ℝ × ℂ)), (q.2 : ℝ))) (by fun_prop)
      fun q => ⟨q.1.2, q.2.2⟩
  let g : ℝ × ℂ → C(I, Y) := fun p =>
    if h : p ∈ D then (ContinuousMap.curry ⟨_, hu⟩) ⟨p, h⟩ else ContinuousMap.const I (f (V 0 p))
  have hgv : ∀ p ∈ D, ∀ s : I, g p s = c (p, s) := fun p hp s => by
    simp only [g, dif_pos hp]
    rfl
  have hper : ∀ t z, g (t + 2 * π, z) = g (t, z) := by
    intro t z
    have hm : middle (t + 2 * π) = middle t := by
      simp only [middle]
      rw [show (t + 2 * π) / (2 * π) = t / (2 * π) + 1 by field_simp, Int.fract_add_one]
    have hsz : size (t + 2 * π, z) = size (t, z) := by simp only [size, hm]
    have hD : ((t + 2 * π, z) ∈ D) ↔ ((t, z) ∈ D) := by simp only [D, mem_ofPred_eq, hsz]
    by_cases h : (t, z) ∈ D
    · ext s
      rw [hgv _ h, hgv _ (hD.2 h)]
      have e : ∀ r, V 0 (push r (t + 2 * π, z)) = V 0 (push r (t, z)) := fun r => by
        simp only [push, shift, hsz, hm]
        rw [show t + 2 * π + r * (middle t * (1 - size (t, z))) / size (t, z) =
          t + r * (middle t * (1 - size (t, z))) / size (t, z) + 2 * π by ring, V.periodic]
      simp only [c, e]
    · simp only [g, dif_neg h, dif_neg (hD.not.2 h), V.periodic]
  have hsub : ∀ p, V 0 p ∈ A \ {V 0 (π, 0)} → ‖p.2‖ ≤ 1 → p ∈ D := by
    refine fun p hp hn => ⟨hn, fun h0 => hp.2 ?_⟩
    have h1 : middle p.1 = 0 := by
      have h := (max_le_iff.1 h0.le).1
      rw [div_le_iff₀ Real.pi_pos, zero_mul] at h
      exact abs_nonpos_iff.1 h
    have h2 : p.2 = 0 := norm_le_zero_iff.1 ((min_le_iff.1 (max_le_iff.1 h0.le).2).resolve_left
      (by norm_num))
    have e : p = (π + ⌊p.1 / (2 * π)⌋ * (2 * π), (0 : ℂ)) := by
      refine Prod.ext ?_ h2
      rw [middle, Int.fract] at h1
      field_simp at h1
      simp only
      linarith
    show V 0 p = _
    rw [e, V.apply_add_int_mul]
  obtain ⟨H, hHc, hHin, hHout⟩ := V.exists_replace 1 (f := fun x => ContinuousMap.const I (f x))
    (A := A \ {V 0 (π, 0)})
    (ContinuousMap.continuous_const'.comp_continuousOn (hf.mono sdiff_subset))
    (fun _ => g)
    (fun i => by
      rw [Fin.fin_one_eq_zero i]
      refine (continuousOn_iff_continuous_domRestrict.2 ?_).mono fun p hp => hsub p hp.1 hp.2
      have : D.domRestrict g = ⇑(ContinuousMap.curry ⟨_, hu⟩) := funext fun p => dif_pos p.2
      rw [this]
      exact map_continuous _)
    (fun _ => hper)
    (fun i p hp hA => by
      rw [Fin.fin_one_eq_zero i] at hA ⊢
      ext s
      have hD := hsub p hA hp.le
      have h1 : size p = 1 := le_antisymm (size_le_one p)
        (le_max_of_le_right (le_min le_rfl hp.ge))
      have hP1 : ∀ r, push r p = p := fun r => by simp [push, shift, h1]
      rw [hgv p hD]
      simp only [c, hP1, ContinuousMap.const_apply]
      split_ifs with h
      · rfl
      · exact hout _ hA.1 fun hm => by
          obtain ⟨j, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hm
          rw [(V.injective e).2.1, mem_ball_zero_iff] at hq
          exact hq.ne hp)
  refine ⟨H, hHc, fun x hx => ?_, fun x hx s => ?_, fun x hxA hx s => ?_⟩
  · by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V 0 p = x
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hHin 0 p hp, hgv p (hsub p hx hp), hgv p (hsub p hx hp)]
      norm_num [c, push_zero]
    · simp only [not_exists, not_and] at h
      rw [hHout x fun i p hp => by rw [Fin.fin_one_eq_zero i]; exact h p hp]
      refine ⟨rfl, (hout x hx.1 fun hm => ?_).symm⟩
      obtain ⟨i, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hm
      exact h q (mem_ball_zero_iff.1 hq).le (Fin.fin_one_eq_zero i ▸ e)
  · by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V 0 p = x
    · obtain ⟨p, hp, rfl⟩ := h
      have hD := hsub p hx hp
      rw [hHin 0 p hp, hgv p hD]
      simp only [c]
      split_ifs with hs
      · exact ⟨_, hmem _ (norm_push_le ⟨by linarith [s.2.1], by linarith⟩ hp), .inl rfl⟩
      · exact ⟨_, hmem _ (norm_push_le ⟨by linarith [s.2.2], by linarith⟩ hp), .inr rfl⟩
    · simp only [not_exists, not_and] at h
      rw [hHout x fun i p hp => by rw [Fin.fin_one_eq_zero i]; exact h p hp]
      exact ⟨x, hx.1, .inl rfl⟩
  · by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V 0 p = x
    · obtain ⟨p, hp, rfl⟩ := h
      have h1 : ‖p.2‖ = 1 := le_antisymm hp (not_lt.1 fun hlt =>
        hx (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩))
      have hne : V 0 p ∉ ({V 0 (π, 0)} : Set M) := fun e => by
        rw [(V.injective (mem_singleton_iff.1 e)).2.1, norm_zero] at h1
        exact zero_ne_one h1
      have hsz : size p = 1 := le_antisymm (size_le_one p)
        (le_max_of_le_right (le_min le_rfl h1.ge))
      rw [hHin 0 p hp, hgv p (hsub p ⟨hxA, hne⟩ hp)]
      simp only [c, show ∀ r, push r p = p from fun r => by simp [push, shift, hsz]]
      split_ifs with hs
      · rfl
      · exact hout _ hxA hx
    · simp only [not_exists, not_and] at h
      rw [hHout x fun i p hp => by rw [Fin.fin_one_eq_zero i]; exact h p hp]
      rfl

end Knot.Tube

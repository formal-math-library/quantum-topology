import Canon.Lemmas.CobordismProgram.StableGluing.Retraction
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Extensions over cylinders and the projection of the boundary of a cube

A map on the bottom and the sides of a cylinder over a cube extends over the cylinder, and the
boundary of a cube with one face removed projects onto that face.

## Main results

* `CobordismProgram.StableGluing.exists_cylinder_extension`: extension over the cylinder.
* `CobordismProgram.StableGluing.exists_face_projection`: the projection and its section.
-/

open Set
open scoped unitInterval Topology

namespace CobordismProgram.StableGluing

/-- The boundary of a cube is closed. -/
theorem isClosed_cubeBoundary (d : ℕ) : IsClosed (Cube.boundary (Fin d)) := by
  have : Cube.boundary (Fin d) = ⋃ i, {x | x i = 0} ∪ {x | x i = 1} := by
    ext x
    simp only [Cube.boundary, mem_iUnion, mem_union, mem_ofPred_eq]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply i)
    continuous_const).union (isClosed_eq (continuous_apply i) continuous_const)

open Classical in
/-- A map on the bottom and the sides of a cylinder over a cube extends over the cylinder. -/
theorem exists_cylinder_extension {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    {A : (Fin d → I) → Z} (hA : Continuous A) {B : I × (Fin d → I) → Z}
    (hB : ContinuousOn B (univ ×ˢ Cube.boundary (Fin d)))
    (h : ∀ x ∈ Cube.boundary (Fin d), B (0, x) = A x) :
    ∃ L : C(I × (Fin d → I), Z), (∀ x, L (0, x) = A x) ∧
      ∀ s, ∀ x ∈ Cube.boundary (Fin d), L (s, x) = B (s, x) := by
  obtain ⟨r, hr, hid⟩ := exists_cylinder_retraction d
  let F : I × (Fin d → I) → Z := fun p => if p.1 = 0 then A p.2 else B p
  have hFB : ∀ s, ∀ x ∈ Cube.boundary (Fin d), F (s, x) = B (s, x) := fun s x hx => by
    by_cases h0 : s = 0
    · subst h0; exact (if_pos rfl).trans (h x hx).symm
    · exact if_neg h0
  have hF : ContinuousOn F {p | p.1 = 0 ∨ p.2 ∈ Cube.boundary (Fin d)} :=
    ContinuousOn.union_of_isClosed ((hA.comp continuous_snd).continuousOn.congr
      fun _ hp => if_pos hp)
      ((hB.mono fun _ hp => ⟨trivial, hp⟩).congr fun p hp => hFB p.1 p.2 hp)
      (isClosed_eq continuous_fst continuous_const)
      ((isClosed_cubeBoundary d).preimage continuous_snd)
  refine ⟨⟨fun p => F (r p), hF.comp_continuous r.continuous hr⟩, fun x => ?_, fun s x hx => ?_⟩
  · show F (r (0, x)) = _
    rw [hid (0, x) (Or.inl rfl)]
    exact if_pos rfl
  · show F (r (s, x)) = _
    rw [hid (s, x) (Or.inr hx)]
    exact hFB s x hx

/-- The boundary of a cube without its bottom projects onto the bottom, and lifts back. -/
theorem exists_face_projection (d : ℕ) :
    ∃ (P : C(Fin (d + 1) → I, Fin d → I)) (Q : C(Fin d → I, Fin (d + 1) → I)),
      (∀ x, Q x ∈ Cube.boundary (Fin (d + 1))) ∧
      (∀ x ∈ Cube.boundary (Fin d), Q x 0 = 0) ∧
      (∀ y : Fin (d + 1) → I, (y 0 = 1 ∨ (fun i => y i.succ) ∈ Cube.boundary (Fin d)) →
        Q (P y) = y ∧ (y 0 = 0 → P y ∈ Cube.boundary (Fin d))) := by
  let w : (Fin d → I) → Fin d → ℝ := fun x i => 2 * (x i : ℝ) - 1
  have hwc : Continuous w := by fun_prop
  have hw : ∀ x i, |w x i| ≤ 1 := fun x i => by
    rw [abs_le]; constructor <;> simp only [w] <;> linarith [(x i).2.1, (x i).2.2]
  let b : (Fin d → I) → ℝ := fun x => max 1 (2 * ‖w x‖)
  have hb : ∀ x, 1 ≤ b x ∧ b x ≤ 2 := fun x => ⟨le_max_left _ _, max_le one_le_two (by
    linarith [(pi_norm_le_iff_of_nonneg (x := w x) zero_le_one).2 fun i => by
      simpa only [Real.norm_eq_abs] using hw x i])⟩
  have hbc : Continuous b := continuous_const.max (continuous_const.mul (continuous_norm.comp hwc))
  have hne : ∀ x, b x ≠ 0 := fun x => by linarith [(hb x).1]
  have hq : ∀ x i, (2 * w x i / b x + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun x i => by
    have h0 : 0 < b x := by linarith [(hb x).1]
    have h1 : |w x i| ≤ ‖w x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w x) i
    have h2 : |2 * w x i / b x| ≤ 1 := by
      rw [abs_div, abs_of_pos h0, div_le_one h0, abs_mul, abs_two]
      linarith [le_max_right 1 (2 * ‖w x‖)]
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    constructor <;> linarith
  have h0' : ∀ x, 2 / b x - 1 ∈ Icc (0 : ℝ) 1 := fun x => by
    have h0 : 0 < b x := by linarith [(hb x).1]
    constructor
    · have : 1 ≤ 2 / b x := (le_div_iff₀ h0).2 (by linarith [(hb x).2])
      linarith
    · have : 2 / b x ≤ 2 := (div_le_iff₀ h0).2 (by linarith [(hb x).1])
      linarith
  let Q : C(Fin d → I, Fin (d + 1) → I) := ⟨fun x => Fin.cons (α := fun _ => I) ⟨2 / b x - 1, h0' x⟩
    fun i => ⟨(2 * w x i / b x + 1) / 2, hq x i⟩, continuous_pi (Fin.cases (by
      simp only [Fin.cons_zero]
      exact ((continuous_const.div hbc hne).sub continuous_const).subtype_mk _) fun i => by
      simp only [Fin.cons_succ]
      exact ((((continuous_const.mul ((continuous_apply i).comp hwc)).div hbc hne).add
        continuous_const).div_const 2).subtype_mk _)⟩
  have hp : ∀ (y : Fin (d + 1) → I) (i : Fin d),
      (w (fun i => y i.succ) i / (1 + (y 0 : ℝ)) + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun y i => by
    have h0 : (0 : ℝ) < 1 + (y 0 : ℝ) := by linarith [(y 0).2.1]
    have h2 : |w (fun i => y i.succ) i / (1 + (y 0 : ℝ))| ≤ 1 := by
      rw [abs_div, abs_of_pos h0, div_le_one h0]
      linarith [hw (fun i => y i.succ) i, (y 0).2.1]
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    constructor <;> linarith
  let P : C(Fin (d + 1) → I, Fin d → I) :=
    ⟨fun y i => ⟨(w (fun i => y i.succ) i / (1 + (y 0 : ℝ)) + 1) / 2, hp y i⟩,
      continuous_pi fun i => Continuous.subtype_mk (Continuous.div_const (Continuous.add
        (Continuous.div ((by fun_prop : Continuous fun y : Fin (d + 1) → I =>
          w (fun i => y i.succ) i)) (by fun_prop) fun y => by linarith [(y 0).2.1])
        continuous_const) 2) _⟩
  have hb2 : ∀ x ∈ Cube.boundary (Fin d), b x = 2 := fun x ⟨i, hi⟩ => by
    refine le_antisymm (hb x).2 ?_
    have h1 : |w x i| = 1 := by rcases hi with hi | hi <;> norm_num [w, hi]
    have h2 : |w x i| ≤ ‖w x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w x) i
    linarith [le_max_right 1 (2 * ‖w x‖)]
  refine ⟨P, Q, fun x => ?_, fun x hx => Subtype.ext ?_, fun y hy => ?_⟩
  · rcases max_choice 1 (2 * ‖w x‖) with hc | hc
    · refine ⟨0, Or.inr (Subtype.ext ?_)⟩
      show 2 / b x - 1 = ((1 : I) : ℝ)
      rw [show b x = 1 from hc]
      norm_num
    · have hpos : 0 < ‖w x‖ := by
        have : b x = 2 * ‖w x‖ := hc
        linarith [(hb x).1]
      obtain ⟨i, hi⟩ : ∃ i, |w x i| = ‖w x‖ := by
        by_contra hno
        push Not at hno
        exact lt_irrefl _ ((pi_norm_lt_iff hpos).2 fun i => lt_of_le_of_ne
          (norm_le_pi_norm (w x) i) (by simpa [Real.norm_eq_abs] using hno i))
      refine ⟨i.succ, ?_⟩
      have hzi : 2 * w x i / b x = w x i / ‖w x‖ := by
        rw [show b x = 2 * ‖w x‖ from hc, mul_div_mul_left _ _ two_ne_zero]
      rcases abs_choice (w x i) with hs | hs
      · refine Or.inr (Subtype.ext ?_)
        show (2 * w x i / b x + 1) / 2 = ((1 : I) : ℝ)
        rw [hzi, show w x i = ‖w x‖ by linarith, div_self hpos.ne']
        norm_num
      · refine Or.inl (Subtype.ext ?_)
        show (2 * w x i / b x + 1) / 2 = ((0 : I) : ℝ)
        rw [hzi, show w x i = -‖w x‖ by linarith, neg_div, div_self hpos.ne']
        norm_num
  · show 2 / b x - 1 = ((0 : I) : ℝ)
    rw [hb2 x hx]
    norm_num
  · have h0 : (0 : ℝ) < 1 + (y 0 : ℝ) := by linarith [(y 0).2.1]
    have hwP : w (P y) = (1 + (y 0 : ℝ))⁻¹ • w fun i => y i.succ := by
      funext i
      show 2 * ((w (fun i => y i.succ) i / (1 + (y 0 : ℝ)) + 1) / 2) - 1 = _
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    have hn : ‖w fun i => y i.succ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      simpa only [Real.norm_eq_abs] using hw (fun i => y i.succ) i
    have hbP : b (P y) = 2 / (1 + (y 0 : ℝ)) := by
      show max 1 (2 * ‖w (P y)‖) = _
      rw [hwP, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0]
      rcases hy with hy | ⟨i, hi⟩
      · rw [hy, Set.Icc.coe_one]
        norm_num
        linarith
      · have h1 : |w (fun i => y i.succ) i| = 1 := by
          rcases hi with hi | hi <;> norm_num [w, hi]
        have h2 : |w (fun i => y i.succ) i| ≤ ‖w fun i => y i.succ‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w fun i => y i.succ) i
        rw [show ‖w fun i => y i.succ‖ = 1 by linarith, mul_one, ← div_eq_mul_inv]
        exact max_eq_right ((le_div_iff₀ h0).2 (by linarith [(y 0).2.2]))
    constructor
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> refine Subtype.ext ?_
      · show 2 / b (P y) - 1 = (y 0 : ℝ)
        rw [hbP, div_div_cancel₀ two_ne_zero]
        ring
      · show (2 * w (P y) i / b (P y) + 1) / 2 = (y i.succ : ℝ)
        rw [hbP, hwP, Pi.smul_apply, smul_eq_mul]
        field_simp
        simp only [w]
        ring
    · intro hy0
      have hP : P y = fun i => y i.succ := funext fun i => Subtype.ext (by
        show (w (fun i => y i.succ) i / (1 + (y 0 : ℝ)) + 1) / 2 = (y i.succ : ℝ)
        rw [hy0, Set.Icc.coe_zero, add_zero, div_one]
        simp only [w]
        ring)
      rw [hP]
      exact hy.resolve_left (by rw [hy0]; exact zero_ne_one)

end CobordismProgram.StableGluing

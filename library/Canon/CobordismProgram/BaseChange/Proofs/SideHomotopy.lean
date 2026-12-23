import Canon.Lemmas.CobordismProgram.StableGluing.Basic
import Canon.Models.WeakEquivalence.BallHelp

/-!
# Solving a lifting problem by a homotopy with lifted sides

A lifting problem of a cube is solved by a homotopy of the given map, not relative to the
boundary, that ends at a lifted map and whose restriction to the boundary is lifted compatibly:
the cube is shrunk to its middle and the homotopy on the boundary fills the collar.

## Main results

* `CobordismProgram.StableGluing.solvable_of_homotopy`
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

universe u

namespace CobordismProgram.StableGluing

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) {k m : ℕ}

/-- A homotopy of the given map to a lifted one, with lifted sides, solves a problem. -/
theorem solvable_of_homotopy {γ : (Fin m → I) → X.space k} {H : (Fin m → I) → Y.space k}
    (G : C(I × (Fin m → I), Y.space k)) (hG : ∀ x, G (0, x) = H x)
    (g : C(Fin m → I, X.space k)) (hg : ∀ x, SequentialSpectrum.Hom.app f k (g x) = G (1, x))
    (side : C(I × Cube.boundary (Fin m), X.space k)) (hs₀ : ∀ x, side (0, x) = γ x)
    (hs₁ : ∀ x : Cube.boundary (Fin m), side (1, x) = g x)
    (hs : ∀ p : I × Cube.boundary (Fin m),
      SequentialSpectrum.Hom.app f k (side p) = G (p.1, p.2)) :
    Solvable f (fun _ => univ) k m γ H := by
  classical
  let r : I → (Fin m → I) → Fin m → I := fun s x i => projIcc 0 1 zero_le_one (1 / 2 +
    (1 + (s : ℝ)) / max 1 (2 * (1 + (s : ℝ)) * ‖WeakEquivalence.cubeOff x‖) *
      WeakEquivalence.cubeOff x i)
  let c : (Fin m → I) → I := fun x =>
    projIcc 0 1 zero_le_one (2 * WeakEquivalence.cubeMargin x)
  have hoff : Continuous fun p : I × (Fin m → I) => WeakEquivalence.cubeOff p.2 :=
    WeakEquivalence.continuous_cubeOff.comp continuous_snd
  have hs' : Continuous fun p : I × (Fin m → I) => 1 + (p.1 : ℝ) :=
    continuous_const.add (continuous_subtype_val.comp continuous_fst)
  have hr : Continuous fun p : I × (Fin m → I) => r p.1 p.2 := continuous_pi fun i =>
    continuous_projIcc.comp (continuous_const.add ((hs'.div
      (continuous_const.max ((continuous_const.mul hs').mul hoff.norm))
      fun p => (zero_lt_one.trans_le (le_max_left _ _)).ne').mul
        ((continuous_apply i).comp hoff)))
  have hc : Continuous c :=
    continuous_projIcc.comp (continuous_const.mul WeakEquivalence.continuous_cubeMargin)
  have hval : ∀ (x : Fin m → I) i, projIcc 0 1 zero_le_one
      (1 / 2 + WeakEquivalence.cubeOff x i) = x i := fun x i => by
    simp only [WeakEquivalence.cubeOff, add_sub_cancel]
    exact projIcc_val _ _
  have hr₀ : ∀ x, r 0 x = x := fun x => funext fun i => by
    simp only [r, Icc.coe_zero, add_zero, mul_one]
    rw [max_eq_left (by linarith [WeakEquivalence.norm_cubeOff_le x]), div_one, one_mul]
    exact hval x i
  have hrb : ∀ s x, x ∈ Cube.boundary (Fin m) → r s x = x := fun s x hx => funext fun i => by
    have h : 2 * ‖WeakEquivalence.cubeOff x‖ = 1 := by
      have := (WeakEquivalence.cubeMargin_eq_zero_iff x).2 hx
      rw [WeakEquivalence.cubeMargin] at this
      linarith
    have h' : 2 * (1 + (s : ℝ)) * ‖WeakEquivalence.cubeOff x‖ = 1 + s := by
      linear_combination (1 + (s : ℝ)) * h
    simp only [r, h']
    rw [max_eq_right (by linarith [s.2.1]), div_self (by linarith [s.2.1]), one_mul]
    exact hval x i
  have hcb : ∀ x ∈ Cube.boundary (Fin m), c x = 0 := fun x hx => by
    simp only [c, (WeakEquivalence.cubeMargin_eq_zero_iff x).2 hx, mul_zero]
    exact projIcc_left _
  have hcm : ∀ x : Fin m → I, 1 / 2 ≤ WeakEquivalence.cubeMargin x → c x = 1 := fun x hx =>
    projIcc_of_right_le _ (by linarith)
  have hr₁ : ∀ x : Fin m → I, WeakEquivalence.cubeMargin x ≤ 1 / 2 →
      r 1 x ∈ Cube.boundary (Fin m) := fun x hx => by
    rw [WeakEquivalence.cubeMargin] at hx
    rw [← WeakEquivalence.cubeMargin_eq_zero_iff, WeakEquivalence.cubeMargin]
    have hn := WeakEquivalence.norm_cubeOff_le x
    have hN : 1 / 4 ≤ ‖WeakEquivalence.cubeOff x‖ := by linarith
    have e : WeakEquivalence.cubeOff (r 1 x) =
        (2 * ‖WeakEquivalence.cubeOff x‖)⁻¹ • WeakEquivalence.cubeOff x := by
      funext i
      have hle : |WeakEquivalence.cubeOff x i| ≤ ‖WeakEquivalence.cubeOff x‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)
      have hb : |(2 * ‖WeakEquivalence.cubeOff x‖)⁻¹ * WeakEquivalence.cubeOff x i| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
        linarith
      obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
      have hw : (1 + (1 : ℝ)) / (2 * (1 + 1) * ‖WeakEquivalence.cubeOff x‖) =
          (2 * ‖WeakEquivalence.cubeOff x‖)⁻¹ := by field_simp
      simp only [r, Icc.coe_one, Pi.smul_apply, smul_eq_mul]
      rw [max_eq_right (by linarith), hw, WeakEquivalence.cubeOff]
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      simp
    rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
    ring
  -- the lift
  let inner : Set (Fin m → I) := {x | 1 / 2 ≤ WeakEquivalence.cubeMargin x}
  have houter : IsClosed {x : Fin m → I | WeakEquivalence.cubeMargin x ≤ 1 / 2} :=
    isClosed_le WeakEquivalence.continuous_cubeMargin continuous_const
  let L : (Fin m → I) → X.space k := fun x =>
    if h : WeakEquivalence.cubeMargin x ≤ 1 / 2 then side (c x, ⟨r 1 x, hr₁ x h⟩) else g (r 1 x)
  have hLi : ∀ x ∈ inner, L x = g (r 1 x) := fun x hx => by
    by_cases h : WeakEquivalence.cubeMargin x ≤ 1 / 2
    · simp only [L, dif_pos h, hcm x hx]
      exact hs₁ _
    · exact dif_neg h
  have hr1c : Continuous (r 1) := hr.comp (continuous_const.prodMk continuous_id)
  have hL : Continuous L := by
    rw [← continuousOn_univ, show (univ : Set (Fin m → I)) =
      {x | WeakEquivalence.cubeMargin x ≤ 1 / 2} ∪ inner from
        (eq_univ_of_forall fun x => show WeakEquivalence.cubeMargin x ≤ 1 / 2 ∨
          1 / 2 ≤ WeakEquivalence.cubeMargin x from le_total _ _).symm]
    refine ContinuousOn.union_of_isClosed ?_ ((g.continuous.comp hr1c).continuousOn.congr hLi)
      houter (isClosed_le continuous_const WeakEquivalence.continuous_cubeMargin)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (side.continuous.comp ((hc.comp continuous_subtype_val).prodMk
      ((hr1c.comp continuous_subtype_val).subtype_mk fun x => hr₁ x.1 x.2))).congr fun x => ?_
    simp only [domRestrict_apply, L, dif_pos (show WeakEquivalence.cubeMargin x.1 ≤ 1 / 2 from x.2)]
    rfl
  refine .solved ⟨⟨L, fun p => G (p.1 * c p.2, r p.1 p.2), hL,
    G.continuous.comp (((continuous_fst.mul (hc.comp continuous_snd))).prodMk hr),
    fun x => by rw [zero_mul, hr₀]; exact hG x, fun x => ?_, fun x hx => ?_, fun s x hx => ?_,
    fun _ => trivial⟩⟩
  · simp only [L, one_mul]
    split_ifs with h
    · exact (hs (c x, ⟨r 1 x, hr₁ x h⟩)).symm
    · rw [hcm x (le_of_not_ge h)]
      exact (hg _).symm
  · have h : WeakEquivalence.cubeMargin x ≤ 1 / 2 := by
      rw [(WeakEquivalence.cubeMargin_eq_zero_iff x).2 hx]; norm_num
    simp only [L, dif_pos h, hcb x hx]
    exact (hs₀ _).trans (congrArg γ (hrb 1 x hx))
  · simp only [hcb x hx, mul_zero, hrb s x hx]
    exact hG x

end CobordismProgram.StableGluing

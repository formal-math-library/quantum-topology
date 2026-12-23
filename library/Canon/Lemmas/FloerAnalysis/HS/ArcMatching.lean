/-
A map of the disc is moved on one arc of its boundary along the straight homotopy of angles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Collar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Matching on an arc

Let a map of the disc into the symmetric product run on an arc of the boundary shorter than the
circle through tuples on the curves of a family, at given angles.  Then it is homotopic to one
that runs there at other angles with the same values at the ends, through maps that keep every
other point of the boundary and stay on the torus of the family on the arc.

## Main results

* `FloerAnalysis.HS.exists_homotopy_on_arc`: the homotopy.
-/

noncomputable section

open Set Metric
open scoped Real unitInterval
open HeegaardFloer HeegaardFloer.ModelDisk

namespace FloerAnalysis.HS

/-- The angle about the middle `m` of a point of the circle, measured from the argument. -/
def arcAngle (m : ℝ) (z : ℂ) : ℝ :=
  m + (z * Complex.exp (-(m * Complex.I))).arg

/-- The points of an arc of half length `h < π` about `m` are those of its angles. -/
theorem arcAngle_mem {m h : ℝ} (h₀ : 0 ≤ h) (hπ : h < π) {z : ℂ} (hz : ‖z‖ = 1)
    (hre : Real.cos h ≤ (z * Complex.exp (-(m * Complex.I))).re) :
    arcAngle m z ∈ Icc (m - h) (m + h) ∧ Complex.exp (arcAngle m z * Complex.I) = z ∧
      z * Complex.exp (-(m * Complex.I)) ∈ Complex.slitPlane := by
  set w := z * Complex.exp (-(m * Complex.I)) with hw
  have hn : ‖w‖ = 1 := by
    rw [hw, norm_mul, hz, one_mul, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I]
  have hcos : Real.cos h ≤ Real.cos |w.arg| := by
    rw [Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)), hn, div_one]
    exact hre
  have habs : |w.arg| ≤ h := (Real.strictAntiOn_cos.le_iff_ge ⟨h₀, hπ.le⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩).1 hcos
  refine ⟨?_, ?_, Complex.mem_slitPlane_iff_arg.2 ⟨fun e => ?_, norm_ne_zero_iff.1
    (hn ▸ one_ne_zero)⟩⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.1 habs
    simp only [arcAngle, ← hw, mem_Icc]
    constructor <;> linarith
  · have e := Complex.norm_mul_exp_arg_mul_I w
    rw [hn, Complex.ofReal_one, one_mul] at e
    rw [arcAngle, ← hw, Complex.ofReal_add, add_mul, Complex.exp_add, e, hw,
      mul_comm z, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rw [e, abs_of_pos Real.pi_pos] at habs
    exact hπ.not_ge habs

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {c : Fin d → Circle → S}

/-- **The homotopy on an arc.** -/
theorem exists_homotopy_on_arc (hc : ∀ k, Continuous (c k))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) {α β : ℝ} (hαβ : α ≤ β)
    (hlen : β < α + 2 * π) {V W : Fin d → ℝ → ℝ} (hV : IsBoundaryLift c u α β V)
    (hW : ∀ k, ContinuousOn (W k) (Icc α β)) (hα : ∀ k, W k α = V k α)
    (hβ : ∀ k, W k β = V k β) :
    ∃ U : C(I × closedBall (0 : ℂ) 1, SymmetricProductSpace S d), (∀ z, U (0, z) = u z) ∧
      (∀ (r : I) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
        (∀ s ∈ Ioo α β, (z : ℂ) ≠ Complex.exp (s * Complex.I)) → U (r, z) = u z) ∧
      ∀ (r : I) (z : closedBall (0 : ℂ) 1), ∀ s ∈ Icc α β, (z : ℂ) = Complex.exp (s * Complex.I) →
        U (r, z) = SymmetricProductSpace.mk fun k => c k (Circle.exp
          ((1 - (r : ℝ)) * V k s + (r : ℝ) * W k s)) := by
  classical
  set m := (α + β) / 2 with hm
  set h := (β - α) / 2 with hh
  have h₀ : 0 ≤ h := by linarith
  have hπ : h < π := by linarith
  have hm1 : m - h = α := by rw [hm, hh]; ring
  have hm2 : m + h = β := by rw [hm, hh]; ring
  let A : Set (I × sphere (0 : ℂ) 1) :=
    {p | Real.cos h ≤ ((p.2 : ℂ) * Complex.exp (-(m * Complex.I))).re}
  have hspec := fun (z : sphere (0 : ℂ) 1)
    (hz : Real.cos h ≤ ((z : ℂ) * Complex.exp (-(m * Complex.I))).re) =>
      arcAngle_mem h₀ hπ (mem_sphere_zero_iff_norm.1 z.2) hz
  let H₁ : I × sphere (0 : ℂ) 1 → SymmetricProductSpace S d := fun p =>
    SymmetricProductSpace.mk fun k => c k (Circle.exp
      ((1 - (p.1 : ℝ)) * V k (arcAngle m p.2) + (p.1 : ℝ) * W k (arcAngle m p.2)))
  have hH₁ : ContinuousOn H₁ A := by
    refine SymmetricProductSpace.mk.continuous.comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    refine ((hc k).comp Circle.exp.continuous).comp_continuousOn ?_
    have hg : ContinuousOn (fun p : I × sphere (0 : ℂ) 1 => arcAngle m p.2) A := fun p hp =>
      (continuousAt_const.add ((Complex.continuousAt_arg (hspec p.2 hp).2.2).comp
        (f := fun q : I × sphere (0 : ℂ) 1 => (q.2 : ℂ) * Complex.exp (-(m * Complex.I)))
        (by fun_prop))).continuousWithinAt
    have hmaps : MapsTo (fun p : I × sphere (0 : ℂ) 1 => arcAngle m p.2) A (Icc α β) :=
      fun p hp => hm1 ▸ hm2 ▸ (hspec p.2 hp).1
    exact ContinuousOn.add (ContinuousOn.mul (by fun_prop) ((hV.1 k).comp hg hmaps))
      (ContinuousOn.mul (by fun_prop) ((hW k).comp hg hmaps))
  -- at the ends of the arc the homotopy is the map
  have hfix : ∀ (r : I) (z : sphere (0 : ℂ) 1),
      Real.cos h = ((z : ℂ) * Complex.exp (-(m * Complex.I))).re →
      H₁ (r, z) = u ⟨z.1, sphere_subset_closedBall z.2⟩ := by
    intro r z hz
    obtain ⟨h₁, h₂, -⟩ := hspec z hz.le
    set w := (z : ℂ) * Complex.exp (-(m * Complex.I))
    have hn : ‖w‖ = 1 := by
      rw [norm_mul, mem_sphere_zero_iff_norm.1 z.2, one_mul, ← neg_mul, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I]
    have habs : |w.arg| = h := Real.injOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
      ⟨h₀, hπ.le⟩ (by rw [Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)),
        hn, div_one, hz])
    have hend : arcAngle m z = α ∨ arcAngle m z = β := by
      rcases (abs_eq h₀).1 habs with e | e
      · exact Or.inr (by rw [arcAngle, e, hm2])
      · exact Or.inl (by rw [arcAngle, e, ← sub_eq_add_neg, hm1])
    rw [hm1, hm2] at h₁
    have hu := hV.2 _ h₁
    rw [h₂, diskExtension, dif_pos (sphere_subset_closedBall z.2)] at hu
    rw [← hu]
    refine congrArg SymmetricProductSpace.mk (funext fun k => congrArg (c k) ?_)
    rcases hend with e | e <;> simp only [e, hα, hβ] <;> congr 1 <;> ring
  let H : C(I × sphere (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun p => if Real.cos h ≤ ((p.2 : ℂ) * Complex.exp (-(m * Complex.I))).re then H₁ p
      else u ⟨(p.2 : ℂ), sphere_subset_closedBall p.2.2⟩,
      continuous_if_le continuous_const (by fun_prop) hH₁ (by fun_prop)
        fun p hp => hfix p.1 p.2 hp⟩
  have hH0 : ∀ z, H (0, z) = u ⟨z.1, sphere_subset_closedBall z.2⟩ := fun z => by
    simp only [H, ContinuousMap.coe_mk]
    split_ifs with hz
    · obtain ⟨h₁, h₂, -⟩ := hspec z hz
      have hu := hV.2 _ (hm1 ▸ hm2 ▸ h₁)
      rw [h₂, diskExtension, dif_pos (sphere_subset_closedBall z.2)] at hu
      simp only [H₁, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      exact hu
    · rfl
  obtain ⟨U, hU0, hU1⟩ := DomainDetermines.exists_homotopy_extension u H hH0
  refine ⟨U, hU0, fun r z hz hoff => ?_, fun r z s hs hzs => ?_⟩
  · rw [hU1 r z hz]
    simp only [H, ContinuousMap.coe_mk]
    split_ifs with hz'
    · obtain ⟨h₁, h₂, -⟩ := hspec ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ hz'
      rw [hm1, hm2] at h₁
      refine hfix r ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ ?_
      have hend : arcAngle m z = α ∨ arcAngle m z = β := by
        by_contra hne
        obtain ⟨e₁, e₂⟩ := not_or.1 hne
        exact hoff _ ⟨lt_of_le_of_ne h₁.1 (Ne.symm e₁), lt_of_le_of_ne h₁.2 e₂⟩ h₂.symm
      rw [← h₂, ← Complex.exp_add]
      rcases hend with e | e <;> rw [e, show ∀ a b : ℂ, a * Complex.I + -(b * Complex.I) =
        (a - b) * Complex.I from fun a b => by ring, ← Complex.ofReal_sub,
        Complex.exp_ofReal_mul_I_re]
      · rw [← hm1, sub_sub_cancel_left, Real.cos_neg]
      · rw [← hm2, add_sub_cancel_left]
    · rfl
  · have hn : ‖(z : ℂ)‖ = 1 := by rw [hzs, Complex.norm_exp_ofReal_mul_I]
    have e : (z : ℂ) * Complex.exp (-(m * Complex.I)) = Complex.exp ((s - m : ℝ) * Complex.I) := by
      rw [hzs, ← Complex.exp_add]; push_cast; ring_nf
    have habs : |s - m| ≤ h := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcond : Real.cos h ≤ ((z : ℂ) * Complex.exp (-(m * Complex.I))).re := by
      rw [e, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (s - m)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ.le habs
    have harg : arcAngle m z = s := by
      obtain ⟨hl, hr⟩ := abs_le.1 habs
      rw [arcAngle, e, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
      ring
    rw [hU1 r z hn]
    simp only [H, ContinuousMap.coe_mk, if_pos hcond, H₁, harg]

end FloerAnalysis.HS

end

/-
Comparing two parametrisations of a circle of a surface.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsReparam
import Canon.Lemmas.MarkedSurface.CircleReparam

/-!
# Two parametrisations of one circle

Two maps, each injective and continuous on a round circle, with one image and one value at the
lowest points differ by an increasing lift of a homeomorphism of the circle which fixes the
lowest point, or by such a lift followed by the reflection of the angle.

## Main result

* `BordismPresentation.GenusZero.exists_circleLift_compare`.
-/

open Set Metric Function

noncomputable section

namespace BordismPresentation.GenusZero

theorem continuous_circlePoint (a : ℂ) (r : ℝ) : Continuous (circlePoint a r) := by
  unfold circlePoint
  fun_prop

theorem periodic_circlePoint (a : ℂ) (r : ℝ) : Periodic (circlePoint a r) 1 := fun x => by
  simp only [circlePoint]
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

theorem eq_add_int_of_circlePoint_eq {a : ℂ} {r : ℝ} (hr : r ≠ 0) {x y : ℝ}
    (h : circlePoint a r x = circlePoint a r y) : ∃ k : ℤ, y = x + k := by
  rw [circlePoint, circlePoint, add_right_inj, mul_left_inj' (by exact_mod_cast hr),
    Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hk' := congrArg Complex.im hk
  simp at hk'
  refine ⟨-k, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_⟩
  push_cast
  linarith

theorem range_circlePoint (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    range (circlePoint a r) = sphere a r := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_sphere, dist_eq_norm, norm_circlePoint_sub a hr]
  · intro hz
    rw [mem_sphere, dist_eq_norm] at hz
    refine ⟨turnAngle (z - a), ?_⟩
    have := exp_turnAngle (z - a)
    rw [hz] at this
    rw [circlePoint, this, add_sub_cancel]

/-- **Two parametrisations of one circle differ by a lift, up to the direction.** -/
theorem exists_circleLift_compare {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : ℂ → Y}
    {a b : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hf : ContinuousOn f (sphere a r))
    (hfi : InjOn f (sphere a r)) (hg : ContinuousOn g (sphere b s)) (hgi : InjOn g (sphere b s))
    (himg : g '' sphere b s ⊆ f '' sphere a r)
    (h0 : f (circlePoint a r 0) = g (circlePoint b s 0)) :
    ∃ G : CircleLift, (∀ x, g (circlePoint b s x) = f (circlePoint a r (G.toFun x))) ∨
      ∀ x, g (circlePoint b s x) = f (circlePoint a r (-G.toFun x)) := by
  have hm : ∀ x, circlePoint a r x ∈ sphere a r := fun x =>
    (range_circlePoint a hr.le).subset (mem_range_self x)
  have hm' : ∀ x, circlePoint b s x ∈ sphere b s := fun x =>
    (range_circlePoint b hs.le).subset (mem_range_self x)
  obtain ⟨φ, d, hφc, hd, hφp, hφ⟩ := Canon.MarkedSurface.exists_reparam_of_periodic
    (c := f ∘ circlePoint a r) (g := g ∘ circlePoint b s)
    (hf.comp_continuous (continuous_circlePoint a r) hm) ((periodic_circlePoint a r).comp f)
    (fun x y h => eq_add_int_of_circlePoint_eq hr.ne' (hfi (hm x) (hm y) h))
    (hg.comp_continuous (continuous_circlePoint b s) hm') ((periodic_circlePoint b s).comp g)
    (fun x y h => eq_add_int_of_circlePoint_eq hs.ne' (hgi (hm' x) (hm' y) h))
    (by rw [range_comp, range_comp, range_circlePoint b hs.le, range_circlePoint a hr.le]
        exact himg)
  simp only [comp_apply] at hφ
  obtain ⟨k, hk⟩ := eq_add_int_of_circlePoint_eq hr.ne'
    (hfi (hm (φ 0)) (hm 0) ((hφ 0).trans h0.symm))
  -- the lift normalised at the lowest point, with the direction taken out
  let G : ℝ → ℝ := fun x => d * (φ x + k)
  have hG1 : ∀ x, G (x + 1) = G x + 1 := fun x => by
    simp only [G, hφp]
    rcases hd with rfl | rfl <;> ring
  have hGi : ∀ x y, G x = G y → x = y := fun x y h => by
    have hxy : φ x = φ y := by
      rcases hd with rfl | rfl <;> simp only [G] at h <;> linarith
    obtain ⟨j, hj⟩ := eq_add_int_of_circlePoint_eq hs.ne'
      (hgi (hm' x) (hm' y) (by rw [← hφ x, ← hφ y, hxy]))
    have hper : Periodic (fun y => G y - y) 1 := fun y => by
      simp only [hG1]
      ring
    have := hper.int_mul j x
    simp only [mul_one] at this
    rw [← hj] at this
    linarith
  have hGc : Continuous G := continuous_const.mul (hφc.add continuous_const)
  have hG0 : G 0 = 0 := by simp only [G]; rw [← hk, mul_zero]
  have hGm : StrictMono G := by
    rcases hGc.strictMono_of_inj hGi with h | h
    · exact h
    · have := h (show (0 : ℝ) < 0 + 1 by norm_num)
      rw [hG1] at this
      linarith
  refine ⟨⟨G, hGc, hGm, hG1, hG0⟩, ?_⟩
  have hint : ∀ y, circlePoint a r (y + k) = circlePoint a r y := fun y => by
    simpa using (periodic_circlePoint a r).int_mul k y
  rcases hd with rfl | rfl
  · exact .inl fun x => by dsimp only; rw [show G x = φ x + k by simp [G], hint, hφ]
  · exact .inr fun x => by dsimp only; rw [show -G x = φ x + k by simp [G], hint, hφ]

end BordismPresentation.GenusZero

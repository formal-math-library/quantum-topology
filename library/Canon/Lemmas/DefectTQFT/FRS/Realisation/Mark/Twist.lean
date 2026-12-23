/-
Isotopies which turn the circles around the centre of a disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.RadialSqueeze
import Canon.Lemmas.DefectTQFT.FRS.Net.Ray

/-!
# Twists of discs

In the coordinates of an interior disc with centre `c` the twist by `f` turns the circle of radius
`ρ` by the angle `f ρ`; for an `f` that vanishes near the centre and near the circle it is an
isotopy of the surface supported in an annulus.

## Main definitions

* `DefectTQFT.Net.turn`, `DefectTQFT.Net.twist`: turns and twists of the plane.

## Main results

* `DefectTQFT.Net.Disc.exists_twist`: the isotopy of the surface.
-/

open Set Metric Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.Net

/-- The turn by the angle `α` about the origin. -/
def turn (α : ℝ) (v : Plane) : Plane :=
  !₂[cos α * v 0 - sin α * v 1, sin α * v 0 + cos α * v 1]

/-- The twist of the plane about `c`: the circle of radius `ρ` is turned by `f ρ`. -/
def twist (c : Plane) (f : ℝ → ℝ) (z : Plane) : Plane :=
  c + turn (f (dist z c)) (z - c)

/-- Turns preserve the norm. -/
theorem norm_turn (α : ℝ) (v : Plane) : ‖turn α v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, turn]
  simp
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * sin_sq_add_cos_sq α

/-- Turning back. -/
theorem turn_neg_turn (α : ℝ) (v : Plane) : turn (-α) (turn α v) = v := by
  ext i
  fin_cases i <;> simp [turn]
  · linear_combination v 0 * sin_sq_add_cos_sq α
  · linear_combination v 1 * sin_sq_add_cos_sq α

@[simp] theorem turn_zero (v : Plane) : turn 0 v = v := by
  ext i
  fin_cases i <;> simp [turn]

/-- A turn adds to the angle. -/
theorem turn_smul_dir (α ρ a : ℝ) : turn α (ρ • dir a) = ρ • dir (a + α) := by
  ext i
  fin_cases i <;> simp [turn, cos_add, sin_add] <;> ring

variable {c : Plane}

/-- The twist keeps the distance from the centre. -/
theorem dist_twist (f : ℝ → ℝ) (z : Plane) : dist (twist c f z) c = dist z c := by
  rw [twist, dist_eq_norm, add_sub_cancel_left, norm_turn, ← dist_eq_norm]

/-- The opposite twist undoes the twist. -/
theorem twist_neg_twist (f : ℝ → ℝ) (z : Plane) :
    twist c (fun ρ => -f ρ) (twist c f z) = z := by
  rw [twist, dist_twist, twist, add_sub_cancel_left, turn_neg_turn, add_sub_cancel]

/-- The twist in polar coordinates. -/
theorem twist_polar (f : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (a : ℝ) :
    twist c f (polar c ρ a) = polar c ρ (a + f ρ) := by
  rw [twist, dist_polar, abs_of_nonneg hρ, polar, add_sub_cancel_left, turn_smul_dir, ← polar]

/-- Where the angle is zero the twist rests. -/
theorem twist_of_eq_zero {f : ℝ → ℝ} {z : Plane} (h : f (dist z c) = 0) : twist c f z = z := by
  rw [twist, h, turn_zero, add_sub_cancel]

/-- An angle vanishing near zero is smooth in the point. -/
theorem contDiff_comp_dist {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a)
    (h0 : ∀ ρ < a, f ρ = 0) : ContDiff ℝ ∞ fun z : Plane => f (dist z c) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z c with rfl | hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z ha] with w hw
    exact h0 _ (mem_ball.1 hw)
  · exact hf.contDiffAt.comp z (contDiffAt_id.dist ℝ contDiffAt_const hz)

/-- The twist is smooth in time and point together. -/
theorem contDiff_twist {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a)
    (h0 : ∀ ρ < a, f ρ = 0) :
    ContDiff ℝ ∞ fun p : ℝ × Plane => twist c (fun ρ => smoothTransition p.1 * f ρ) p.2 := by
  have hα : ContDiff ℝ ∞ fun p : ℝ × Plane => smoothTransition p.1 * f (dist p.2 c) :=
    (smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_comp_dist hf ha h0).comp contDiff_snd)
  have hi : ∀ i : Fin 2, ContDiff ℝ ∞ fun p : ℝ × Plane => (p.2 - c) i := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp (contDiff_snd.sub contDiff_const)
  refine contDiff_const.add (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  · exact ((contDiff_cos.comp hα).mul (hi 0)).sub ((contDiff_sin.comp hα).mul (hi 1))
  · exact ((contDiff_sin.comp hα).mul (hi 0)).add ((contDiff_cos.comp hα).mul (hi 1))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X]

/-- **The twist of a disc.** For an angle supported in `(a, b)` there is an isotopy supported in
the closed ring of these radii which turns the circle of radius `ρ` by `f ρ`. -/
theorem Disc.exists_twist (D : Disc X) (hD : D.radius < D.centre 0) {a b : ℝ} (ha : 0 < a)
    (hb : b < D.radius) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ ρ ∉ Icc a b, f ρ = 0) :
    ∃ ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X,
      ψ.support = D.coord.symm '' (closedBall D.centre b \ ball D.centre a) ∧
      ∀ ρ ∈ Ico 0 D.radius, ∀ θ, ψ.toFun 1 (D.coord.symm (polar D.centre ρ θ)) =
        D.coord.symm (polar D.centre ρ (θ + f ρ)) := by
  have hlt : ∀ ρ < a, f ρ = 0 := fun ρ hρ => h0 ρ fun h => h.1.not_gt hρ
  set κ : ℝ → Plane → Plane := fun s => twist D.centre fun ρ => smoothTransition s * f ρ
  have hκ : ContDiff ℝ ∞ fun p : ℝ × Plane => κ p.1 p.2 := contDiff_twist hf ha hlt
  have hinv : ∀ s z, twist D.centre (fun ρ => -(smoothTransition s * f ρ)) (κ s z) = z :=
    fun s z => twist_neg_twist _ z
  have hdinv : ∀ s, Differentiable ℝ
      (twist D.centre fun ρ => -(smoothTransition s * f ρ)) := fun s => by
    have h := ((contDiff_twist (c := D.centre) hf.neg ha fun ρ hρ => by simp [hlt ρ hρ]).comp
      (contDiff_const (c := s) |>.prodMk contDiff_id)).differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    simpa [Function.comp_def] using h
  obtain ⟨φ, hφs, hφ⟩ := Clasper.SupportedIsotopy.exists_ofFamily (κ := κ) hκ
    (IsCompact.diff (isCompact_closedBall D.centre b) (isOpen_ball (x := D.centre) (ε := a)))
    (fun z => twist_of_eq_zero (by simp [smoothTransition.zero_of_nonpos le_rfl]))
    (fun s z hz => twist_of_eq_zero (by
      rw [h0 _ fun h => hz ⟨mem_closedBall.2 h.2, fun h' => h.1.not_gt (mem_ball.1 h')⟩, mul_zero]))
    (fun s => Function.LeftInverse.injective (hinv s))
    (fun s z => by
      have hd : Differentiable ℝ (κ s) :=
        (hκ.comp (contDiff_const (c := s) |>.prodMk contDiff_id)).differentiable (by simp)
      have h := (((hdinv s) (κ s z)).hasFDerivAt.comp z (hd z).hasFDerivAt).unique
        ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall (hinv s)))
      exact Function.LeftInverse.injective fun v => congrArg (fun L => L v) h)
  obtain ⟨hs, ht, hbij⟩ := D.parametrisation hD
  obtain ⟨ψ, hψs, hψ, -⟩ := φ.exists_push isOpen_ball
    (by simp [ModelWithCorners.interior_eq_univ]) hs (D.coord.symm.injOn.mono ht) hbij
    (hφs ▸ sdiff_subset.trans (closedBall_subset_ball hb))
  refine ⟨ψ, hψs.trans (by rw [hφs]), fun ρ hρ θ => ?_⟩
  rw [hψ 1 _ (mem_ball.2 (by rw [dist_polar, abs_of_nonneg hρ.1]; exact hρ.2)), hφ]
  show D.coord.symm (twist D.centre _ _) = _
  rw [twist_polar _ hρ.1, smoothTransition.one_of_one_le le_rfl, one_mul]

end DefectTQFT.Net

end

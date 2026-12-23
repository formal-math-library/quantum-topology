/-
The diagram of the standing unknot.
-/
import Canon.Lemmas.CGP.Modification.UnknotVelocity
import Canon.Lemmas.RibbonGraph.BandFigure
import Canon.Lemmas.RibbonGraph.Examples
import Canon.Lemmas.RibbonGraph.InManifold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The diagram of the standing unknot
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology Real

noncomputable section

namespace CGP.StandingUnknot

/-! ### The curves -/

/-- The standing circle by its angle. -/
def angleCurve (θ : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + Real.cos θ / 4, 1 / 2 + Real.sin θ / 4)

theorem contDiff_angleCurve : ContDiff ℝ ∞ angleCurve := by
  unfold angleCurve
  fun_prop

theorem hasDerivAt_angleCurve (θ : ℝ) :
    HasDerivAt angleCurve (velocity 0 (angleCurve θ)) θ := by
  have h2 := ((Real.hasDerivAt_cos θ).div_const 4).const_add (1 / 2)
  have h3 := ((Real.hasDerivAt_sin θ).div_const 4).const_add (1 / 2)
  refine ((hasDerivAt_const θ (1 / 2 : ℝ)).prodMk (h2.prodMk h3)).congr_deriv ?_
  rw [velocity_zero]
  simp only [angleCurve, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem angleCurve_mem_circle (θ : ℝ) : angleCurve θ ∈ circle := by
  refine ⟨rfl, ?_⟩
  simp only [angleCurve]
  linear_combination (1 / 16 : ℝ) * Real.sin_sq_add_cos_sq θ

theorem periodic_angleCurve : Function.Periodic angleCurve (2 * π) := by
  intro θ
  simp only [angleCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem angleCurve_eq {θ θ' : ℝ} (h : angleCurve θ = angleCurve θ') :
    ∃ k : ℤ, θ - θ' = 2 * π * k := by
  simp only [angleCurve, Prod.mk.injEq, true_and] at h
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (by linarith [h.1]) (by linarith [h.2]))

theorem exists_angle {p : ℝ × ℝ × ℝ} (hp : p ∈ circle) :
    ∃ θ ∈ Ico (0 : ℝ) (2 * π), angleCurve θ = p := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hc⟩ := hp
  dsimp only at hx hc
  subst hx
  set w : ℂ := ⟨4 * (y - 1 / 2), 4 * (z - 1 / 2)⟩ with hw
  have hn : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hw]
    rw [show (4 * (y - 1 / 2)) ^ 2 + (4 * (z - 1 / 2)) ^ 2 = 1 by linear_combination 16 * hc,
      Real.sqrt_one]
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨θ, hθ, he⟩ := periodic_angleCurve.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg w)
  refine ⟨θ, hθ, he.symm.trans ?_⟩
  simp only [angleCurve, Complex.cos_arg hw0, Complex.sin_arg, hn, div_one, Prod.mk.injEq,
    true_and]
  simp only [hw]
  constructor <;> ring

/-- The standing circle, of period `1`. -/
def circleStrand (s : ℝ) : ℝ × ℝ × ℝ :=
  angleCurve (2 * π * s)

theorem hasDerivAt_circleStrand (s : ℝ) :
    HasDerivAt circleStrand ((2 * π) • velocity 0 (circleStrand s)) s :=
  (hasDerivAt_angleCurve (2 * π * s)).scomp s
    (by simpa using (hasDerivAt_id s).const_mul (2 * π))

theorem image_circleStrand : circleStrand '' Icc 0 1 = circle := by
  have hpi := Real.two_pi_pos
  ext p
  constructor
  · rintro ⟨s, -, rfl⟩
    exact angleCurve_mem_circle _
  · intro hp
    obtain ⟨θ, ⟨ha, hb⟩, rfl⟩ := exists_angle hp
    refine ⟨θ / (2 * π), ⟨div_nonneg ha hpi.le, (div_le_one hpi).2 hb.le⟩, ?_⟩
    simp only [circleStrand, mul_div_cancel₀ _ hpi.ne']

/-! ### The squares of the two coupons -/

theorem circle_subset_openCube : circle ⊆ openCube := by
  rintro p ⟨hx, hc⟩
  have hy : |p.2.1 - 1 / 2| ≤ 1 / 4 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have hz : |p.2.2 - 1 / 2| ≤ 1 / 4 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  rw [abs_le] at hy hz
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩

/-! ### The diagrams -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two vectors, a nonzero one orthogonal to the first coordinate direction and that direction,
are independent. -/
theorem linearIndependent_frame {v : ℝ × ℝ × ℝ} (h1 : v.1 = 0) (h2 : v ≠ 0) :
    LinearIndependent ℝ ![v, ((1 : ℝ), (0 : ℝ), (0 : ℝ))] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hb : b = 0 := by simpa [h1] using congrArg Prod.fst hab
  refine ⟨?_, hb⟩
  rw [hb, zero_smul, add_zero, smul_eq_zero] at hab
  exact hab.resolve_right h2

theorem velocity_zero_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ circle) : velocity 0 p ≠ 0 := by
  intro h
  rw [velocity_zero] at h
  simp only [Prod.mk_eq_zero, neg_eq_zero] at h
  have := hp.2
  rw [h.2.1, h.2.2] at this
  norm_num at this

/-- The diagram of the standing circle, coloured `P`. -/
def circleDiagram (P : C) : Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := annulusGraph true
  colouring := ⟨fun _ => P, fun c => c.elim0⟩
  strand := fun _ => circleStrand
  framing := fun _ _ => (1, 0, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [Boundary.empty] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_angleCurve.comp (contDiff_const.mul contDiff_id)
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro _ s _
    rw [(hasDerivAt_circleStrand s).deriv]
    exact linearIndependent_frame (by simp [velocity])
      (smul_ne_zero Real.two_pi_pos.ne' (velocity_zero_ne_zero (angleCurve_mem_circle _)))
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ _ =>
    ⟨fun s => by
      simp only [circleStrand, mul_add, mul_one]
      exact periodic_angleCurve _, fun _ => rfl⟩
  strand_injective := by
    intro r r' s s' hs hs' h
    refine ⟨Subsingleton.elim (α := Fin 1) r r', ?_⟩
    obtain ⟨k, hk⟩ := angleCurve_eq h
    have hk' : s - s' = k := by
      have h2 : 2 * π * (s - s') = 2 * π * k := by linarith
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h2
    have h1 : |s - s'| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    rw [hk'] at h1
    have h2 : |k| ≤ 1 := by exact_mod_cast h1
    have h4 : k = -1 ∨ k = 0 ∨ k = 1 := by
      have := abs_le.1 h2
      omega
    rcases h4 with rfl | rfl | rfl
    · exact Or.inr ⟨rfl, by rw [hk']; norm_num⟩
    · exact Or.inl (by simpa [sub_eq_zero] using hk')
    · exact Or.inr ⟨rfl, by rw [hk']; norm_num⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun _ s _ _ => circle_subset_openCube (angleCurve_mem_circle _)
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ hb
    exact absurd hb.1 (by simp [annulusGraph])

variable {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

/-! ### The figures -/

/-- The figure of the standing circle is a band. -/
theorem circleDiagram_figure (P : C) :
    (circleDiagram P).figure = (bandFigure circle (velocity 0) P, ∅) := by
  refine Prod.ext ?_ (eq_empty_of_forall_notMem (by rintro _ ⟨c, -⟩; exact c.elim0))
  rw [← image_circleStrand, ← curve_eq_bandFigure (τ := deriv circleStrand)
    (fun s _ => ⟨2 * π, Real.two_pi_pos, (hasDerivAt_circleStrand s).deriv⟩)]
  ext z
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨s, hs, a, ha, b, hb, c, ?_⟩
    simp [circleDiagram, annulusGraph, outward]
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨(0 : Fin 1), s, hs, a, ha, b, hb, c, ?_⟩
    simp [circleDiagram, annulusGraph, outward]

theorem circleDiagram_support (P : C) : (circleDiagram P).support = circle := by
  rw [Diagram.support_eq_figure, circleDiagram_figure]
  simp [image_fst_bandFigure]

end CGP.StandingUnknot

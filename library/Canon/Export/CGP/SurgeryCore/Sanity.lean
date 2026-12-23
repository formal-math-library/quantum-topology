import Canon.Export.CGP.SurgeryCore
import Canon.Manifold3.SurgeryMap
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for cores of surgery tori

* A component has at most one core in a Hausdorff manifold, and none for the identity map.
* A surgery along the parallels of a tube has a core for each component: the core of its glued
  solid torus, outside the image of the link complement, an injective curve.
* For the round unknot the map to the angle about the core in its meridian disc has the circle
  itself as the core.
-/

noncomputable section

namespace Export.SurgeryCoreTest

open Filter Set
open scoped Manifold Topology ContDiff

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {M : Type*} [TopologicalSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) Y n}

/-- Cores are unique. -/
theorem core_unique [T2Space M] {Tb : Knot.Tube L} {g : Y → M} {i : Fin n} {c c' : Circle → M}
    (h : IsSurgeryCore Tb g i c) (h' : IsSurgeryCore Tb g i c') : c = c' :=
  funext fun z => tendsto_nhds_unique (h 0 z) (h' 0 z)

/-- The identity has no core: near a component it shrinks meridians to different points. -/
theorem not_core_id [T2Space Y] (Tb : Knot.Tube L) (i : Fin n) :
    ¬ ∃ c, IsSurgeryCore Tb (id : Y → Y) i c := by
  rintro ⟨c, h⟩
  have hlim : ∀ a, L i a = c 1 := fun a => by
    have hc : Continuous fun ε : ℝ => Tb i (a, (ε : ℂ) * (1 : Circle)) :=
      (Tb.contMDiff i).continuous.comp
        (continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const))
    have := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (h a 1)
    simpa [Tb.core] using this
  have e : Tb i (0, 0) = Tb i (1, 0) := by rw [Tb.core, Tb.core, hlim, hlim]
  obtain ⟨k, hk⟩ := Tb.exists_int_of_apply_eq e
  rcases lt_trichotomy k 0 with hk' | rfl | hk'
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk'
    nlinarith [Real.pi_gt_three]
  · norm_num at hk
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    nlinarith [Real.pi_gt_three]

/-- Surgery along the parallels has cores, injective curves outside the image of the link
complement. -/
theorem exists_core [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [ChartedSpace H' M] [IsManifold I' ∞ M] {oY : Manifold.Orientation (𝓡 3) Y}
    {oM : Manifold.Orientation I' M} {Tb : Knot.Tube L} {g : Y → M}
    (hg : Manifold3.IsSurgeryMap oY Tb 0 1 oM g) (i : Fin n) :
    ∃ c : Circle → M, IsSurgeryCore Tb g i c ∧ Function.Injective c ∧
      ∀ z, c z ∉ g '' L.complement := by
  obtain ⟨-, -, h, r, s, -, -, -, hh, -, -, hdet, hglue, hinj, hcore⟩ := hg
  have hr : r i = -1 := by have := hdet i; simp at this; omega
  refine ⟨fun z => h i (-Complex.arg z, 0), fun a z => ?_, fun z z' e => ?_, fun z => ?_⟩
  · set t := -Complex.arg (z : ℂ)
    set θ := a - (s i : ℝ) * t
    have hc : Tendsto (fun ε : ℝ => h i (t, (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (𝓝[>] 0) (𝓝 (h i (t, 0))) := by
      have := ((hh i).continuous.comp (continuous_const.prodMk
        (Complex.continuous_ofReal.mul continuous_const) :
          Continuous fun ε : ℝ => (t, (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).tendsto 0
      simpa [Function.comp_def] using this.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hy : Tb i (a, (ε : ℂ) * z) ∈ L.complement := by
      rw [Knot.Link.mem_complement]
      intro j u e
      have := (Tb.injective ((Tb.core j u).trans e)).2.1
      simp [hε.ne'] at this
    have key := hglue i ⟨_, hy⟩ t (Real.log ε) θ
    have e1 : Complex.exp ((Real.log ε : ℂ) + (((0 : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)
        = (ε : ℂ) * z := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hε, hr]
      congr 1
      rw [show ((((0 : ℝ) * θ + ((-1 : ℤ) : ℝ) * t : ℝ)) : ℂ) = (Complex.arg (z : ℂ) : ℂ) by
        push_cast; simp [t]]
      rw [← Circle.coe_exp, Circle.exp_arg]
    have e2 : Complex.exp ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I) =
        (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hε]
    rw [e2] at key
    exact (key (by simp only [Pi.zero_apply, Pi.one_apply, Int.cast_zero, Int.cast_one]
                   rw [e1]; simp [θ])).symm
  · obtain ⟨-, -, k, hk⟩ := hinj i i _ _ 0 0 e
    have : Circle.exp (Complex.arg (z' : ℂ)) = Circle.exp (Complex.arg (z : ℂ)) :=
      Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    simpa [Circle.exp_arg] using this.symm
  · rintro ⟨y, hy, e⟩
    exact hcore i _ ⟨⟨y, hy⟩, e⟩

/-- The angle of a point about the round unknot in the coordinates of its exponential tube. -/
def discAngle (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  let ζ : ℂ := ⟨Real.log (q 0 ^ 2 + q 1 ^ 2) / 2, q 2⟩
  ζ / (‖ζ‖ : ℂ)

/-- For the round unknot the angle map has the unit circle as the core. -/
theorem core_unknot :
    IsSurgeryCore FoamCat.KirbyColour.HandledUnknot.unknotTube discAngle 0 fun z => (z : ℂ) := by
  intro a z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set w : ℂ := (ε : ℂ) * z with hw
  rw [FoamCat.KirbyColour.HandledUnknot.unknotTube_apply]
  have hlog : Real.log ((Real.exp w.re * Real.cos a) ^ 2 + (Real.exp w.re * Real.sin a) ^ 2) / 2 =
      w.re := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.log_pow, Real.log_exp]
    push_cast; ring
  have hd : discAngle !₂[Real.exp w.re * Real.cos a, Real.exp w.re * Real.sin a, w.im] =
      w / (‖w‖ : ℂ) := by
    simp [discAngle, hlog]
  rw [hd, hw, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le,
    mul_div_cancel_left₀ _ (by exact_mod_cast hε.ne' : (ε : ℂ) ≠ 0)]

end Export.SurgeryCoreTest

end

import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Homotopy.Path

/-!
# A small round loop at the vertex

The circle of radius `1/8` about `(1/8, 1/2)` lies in the strip, is tangent to the vertical line
through `(0, 1/2)` and meets it there only.

## Main results

* `DefectTQFT.AGS.exists_smallLoop`: a contractible simple loop at `(0, 1/2)` that stays to the
  right of the line `x = 0` away from its ends.
-/

open Set

noncomputable section

namespace DefectTQFT.AGS

/-- The point at time `t` of the circle shrunk by the factor `1 - s`. -/
def smallCirclePoint (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - s) / 8 * (1 - Real.cos (2 * Real.pi * t)),
    1 / 2 + (1 - s) / 8 * Real.sin (2 * Real.pi * t)]

theorem smallCirclePoint_mem {n : ℕ} (P : Surface.GluingPattern n) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1) (t : ℝ) : (smallCirclePoint s t, (0 : ℝ)) ∈ GluingPattern.points P := by
  have h1 := Real.sin_le_one (2 * Real.pi * t)
  have h2 := Real.neg_one_le_sin (2 * Real.pi * t)
  exact Or.inl ⟨by simp [smallCirclePoint]; nlinarith, by simp [smallCirclePoint]; nlinarith, rfl⟩

/-- A contractible simple loop at `(0, 1/2)` to the right of the line `x = 0`. -/
theorem exists_smallLoop {n : ℕ} (P : Surface.GluingPattern n) (p : GluingPattern.Carrier.{0} P)
    (hp : p.down.1 = ((!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))) :
    ∃ γ : Path p p, InjOn γ (Ico 0 1) ∧ (∀ t, (γ t).down.1.1 0 = 0 → t = 0 ∨ t = 1) ∧
      γ.Homotopic (Path.refl p) := by
  have hcont : Continuous fun q : ℝ × ℝ => smallCirclePoint q.1 q.2 := by
    unfold smallCirclePoint
    fun_prop
  let H : unitInterval × unitInterval → GluingPattern.Carrier.{0} P := fun q =>
    ULift.up ⟨(smallCirclePoint q.1 q.2, 0), smallCirclePoint_mem P q.1.2.1 q.1.2.2 _⟩
  have hH : Continuous H := continuous_uliftUp.comp <| Continuous.subtype_mk
    ((hcont.comp (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd))).prodMk continuous_const) _
  have hend : ∀ s : unitInterval, ∀ t : ℝ, Real.cos (2 * Real.pi * t) = 1 →
      Real.sin (2 * Real.pi * t) = 0 → smallCirclePoint s t = !₂[0, 1 / 2] := fun s t hc hs => by
    simp [smallCirclePoint, hc, hs]
  have h0 : ∀ s, H (s, 0) = p := fun s => ULift.ext _ _ <| Subtype.ext <| by
    rw [hp]
    exact congrArg (Prod.mk · (0 : ℝ)) (hend s _ (by simp) (by simp))
  have h1 : ∀ s, H (s, 1) = p := fun s => ULift.ext _ _ <| Subtype.ext <| by
    rw [hp]
    exact congrArg (Prod.mk · (0 : ℝ)) (hend s _ (by simp) (by simp))
  let γ : Path p p :=
    ⟨⟨fun t => H (0, t), hH.comp (Continuous.prodMk_right _)⟩, h0 0, h1 0⟩
  have hx : ∀ t : unitInterval, (γ t).down.1.1 0 = 1 / 8 * (1 - Real.cos (2 * Real.pi * t)) :=
    fun t => by
      show smallCirclePoint 0 t 0 = _
      simp [smallCirclePoint]
  refine ⟨γ, ?_, fun t ht => ?_, ⟨⟨⟨⟨H, hH⟩, fun t => rfl, fun t => ?_⟩, ?_⟩⟩⟩
  · intro a ha b hb hab
    have hv := congrArg (fun m : GluingPattern.Carrier.{0} P => m.down.1.1) hab
    have hc : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * b) := by
      have : smallCirclePoint 0 a 0 = smallCirclePoint 0 b 0 :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hv
      simpa [smallCirclePoint] using this
    have hs : Real.sin (2 * Real.pi * a) = Real.sin (2 * Real.pi * b) := by
      have : smallCirclePoint 0 a 1 = smallCirclePoint 0 b 1 :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hv
      simpa [smallCirclePoint] using this
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have hk' : (a : ℝ) - b = k := by
      have : 2 * Real.pi * ((a : ℝ) - b - k) = 0 := by linear_combination hk
      simpa [Real.pi_ne_zero, sub_eq_zero] using this
    have ha' : (a : ℝ) < 1 := ha.2
    have hb' : (b : ℝ) < 1 := hb.2
    have hk1 : (k : ℝ) < 1 := by linarith [b.2.1]
    have hk2 : (-1 : ℝ) < k := by linarith [a.2.1]
    have : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hk1
      have h2 : -1 < k := by exact_mod_cast hk2
      omega
    exact Subtype.ext (by rw [this] at hk'; simpa [sub_eq_zero] using hk')
  · rw [hx] at ht
    have hc : Real.cos (2 * Real.pi * t) = 1 := by linarith
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
    have hk' : (k : ℝ) = t := by
      have : 2 * Real.pi * ((k : ℝ) - t) = 0 := by linear_combination hk
      simpa [Real.pi_ne_zero, sub_eq_zero] using this
    have h1 : (0 : ℤ) ≤ k := by exact_mod_cast hk' ▸ t.2.1
    have h2 : k ≤ 1 := by exact_mod_cast hk' ▸ t.2.2
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hk'.symm))
    · exact Or.inr (Subtype.ext (by simpa using hk'.symm))
  · refine ULift.ext _ _ (Subtype.ext ?_)
    show (smallCirclePoint 1 t, (0 : ℝ)) = p.down.1
    rw [hp]
    simp [smallCirclePoint]
  · rintro s t (rfl | rfl)
    · exact (h0 s).trans (h0 0).symm
    · exact (h1 s).trans (h1 0).symm

end DefectTQFT.AGS

import Canon.Lemmas.Jordan.AnnulusFilling

/-!
# Closed curves as maps of the unit circle

The point of the unit circle at the angle `2 π s` is called `turn s`.  A closed curve that is
given on an interval of length one is a map of the circle, and a simple one, which runs in a
Jordan curve `J`, extends to a homeomorphism from the closed unit disc onto the closed domain of
`J`: this is the Schoenflies theorem in the form in which it is used for the faces of a drawing.

## Main results

* `Checks.PlaneMap.exists_circle_map`: the map of the circle belonging to a closed curve.
* `Checks.PlaneMap.exists_disc_map`: the extension of a simple closed curve to the disc.
-/

open Set Metric Topology Jordan

namespace Checks.PlaneMap

/-- The point of the unit circle at the angle `2 π s`. -/
noncomputable def turn (s : ℝ) : ℂ :=
  Circle.exp (2 * Real.pi * s)

/-- The point `turn s` depends continuously on `s`. -/
theorem continuous_turn : Continuous turn := by
  unfold turn
  fun_prop

/-- The point `turn s` has norm one. -/
@[simp]
theorem norm_turn (s : ℝ) : ‖turn s‖ = 1 :=
  Circle.norm_coe _

/-- The point `turn s` lies on the unit circle. -/
theorem turn_mem_sphere (s : ℝ) : turn s ∈ sphere (0 : ℂ) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_turn s)

/-- The angle zero gives the point `1`. -/
@[simp]
theorem turn_zero : turn 0 = 1 := by
  simp [turn]

/-- Angles that are added give points that are multiplied. -/
theorem turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  simp [turn, mul_add]

/-- Two numbers give the same point of the circle exactly when they differ by an integer. -/
theorem turn_eq_turn_iff {s t : ℝ} : turn s = turn t ↔ ∃ n : ℤ, s = t + n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective h)
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi) * (s - (t + n)) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · linarith
  · rintro ⟨n, rfl⟩
    have h : Circle.exp (2 * Real.pi * (t + n)) = Circle.exp (2 * Real.pi * t) :=
      Circle.exp_eq_exp.2 ⟨n, by ring⟩
    exact congrArg ((↑) : Circle → ℂ) h

/-- A whole turn more leads to the same point. -/
theorem turn_add_one (s : ℝ) : turn (s + 1) = turn s :=
  turn_eq_turn_iff.2 ⟨1, by simp⟩

/-- A whole turn leads back to `1`. -/
@[simp]
theorem turn_one : turn 1 = 1 := by
  rw [← zero_add (1 : ℝ), turn_add_one, turn_zero]

/-- The points of the unit circle are the values of `turn` on any interval of length one. -/
theorem exists_turn_eq (a : ℝ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ s ∈ Ico a (a + 1), turn s = z := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨z, hz⟩
  refine ⟨toIcoMod one_pos a (θ / (2 * Real.pi)), toIcoMod_mem_Ico one_pos a _, ?_⟩
  have h : turn (θ / (2 * Real.pi)) = z := by
    have hpi : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    rw [turn, hpi, hθ]
  rw [← h, turn_eq_turn_iff]
  exact ⟨-toIcoDiv one_pos a (θ / (2 * Real.pi)), by
    rw [toIcoMod]; push_cast; simp only [zsmul_eq_mul, mul_one]; ring⟩

/-- On a half-open interval of length one `turn` takes no value twice. -/
theorem injOn_turn (a : ℝ) : InjOn turn (Ico a (a + 1)) := by
  intro s hs t ht h
  obtain ⟨n, hn⟩ := turn_eq_turn_iff.1 h
  have h1 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
  have h3 : n = 0 := by
    have h4 : n < 1 := by exact_mod_cast h1
    have h5 : -1 < n := by exact_mod_cast h2
    omega
  rw [hn, h3]
  simp

/-- A closed curve, given on the interval from `0` to `1`, is a map of the circle. -/
theorem exists_circle_map {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    (hinj : InjOn g (Ico 0 1)) :
    ∃ β : Circle → ℂ, Continuous β ∧ Function.Injective β ∧
      ∀ s ∈ Icc (0 : ℝ) 1, β (Circle.exp (2 * Real.pi * s)) = g s := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set f : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco 1 0 g with hf
  have hfc : Continuous f := AddCircle.liftIco_continuous (by simpa using h01) (by simpa using hg)
  have hfcoe : ∀ t ∈ Ico (0 : ℝ) 1, f (t : AddCircle (1 : ℝ)) = g t := fun t ht =>
    AddCircle.liftIco_coe_apply (by simpa using ht)
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have he : ∀ s : ℝ, e.symm (Circle.exp (2 * Real.pi * s)) = (s : AddCircle (1 : ℝ)) := by
    intro s
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  refine ⟨f ∘ e.symm, hfc.comp e.symm.continuous, ?_, fun s hs => ?_⟩
  · refine Function.Injective.comp (fun x y hxy => ?_) e.symm.injective
    have hsurj : ∀ x : AddCircle (1 : ℝ), ∃ t ∈ Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = x := by
      intro x
      have h := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ x
      simpa using h
    obtain ⟨s, hs, rfl⟩ := hsurj x
    obtain ⟨t, ht, rfl⟩ := hsurj y
    rw [hfcoe s hs, hfcoe t ht] at hxy
    rw [hinj hs ht hxy]
  · rw [Function.comp_apply, he]
    rcases hs.2.eq_or_lt with rfl | hlt
    · have h : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
      rw [h, hfcoe 0 ⟨le_rfl, one_pos⟩, h01]
    · exact hfcoe s ⟨hs.1, hlt⟩

/-- A simple closed curve, given on the interval from `0` to `1`, extends to a homeomorphism from
the closed unit disc onto the closed domain which it bounds. -/
theorem exists_disc_map {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    (hinj : InjOn g (Ico 0 1)) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
      H '' ball 0 1 = inside (g '' Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, H (turn s) = g s := by
  obtain ⟨β, hβ, hβinj, hβg⟩ := exists_circle_map hg h01 hinj
  obtain ⟨H, hH, hHinj, himg, hHβ⟩ :=
    schoenflies continuous_subtype_val Circle.coe_injective hβ hβinj
  have hrange : range β = g '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨s, hs, hsζ⟩ := exists_turn_eq 0 (z := (ζ : ℂ)) ζ.2
      rw [zero_add] at hs
      refine ⟨s, Ico_subset_Icc_self hs, ?_⟩
      rw [← hβg s (Ico_subset_Icc_self hs)]
      exact congrArg β (Circle.coe_injective hsζ)
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, hβg s hs⟩
  have hcell : cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [range_coe_circle, cell_sphere one_pos]
  rw [hcell] at hH hHinj himg
  refine ⟨H, hH, hHinj, ?_, fun s hs => (hHβ _).trans (hβg s hs)⟩
  have hsphere : H '' sphere 0 1 = g '' Icc 0 1 := by
    rw [← range_coe_circle, ← range_comp, ← hrange]
    exact congrArg range (funext hHβ)
  rw [← inside_image_sphere hH hHinj, hsphere]

end Checks.PlaneMap

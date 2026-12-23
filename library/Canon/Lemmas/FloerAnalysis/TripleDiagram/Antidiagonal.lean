/-
The circle on the torus on which the two angles add up to half a turn.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleComplement
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Mathlib.Tactic

/-!
# The antidiagonal of the torus

The circle of the torus on which the two angles add up to `π` crosses the meridian and the
longitude through the angle `π` once each, misses their common point and does not separate the
torus.  The three circles together cut off two triangles without the point `(1, 1)`.

## Main results

* `FloerAnalysis.Antidiagonal.transverse_lower`, `transverse_upper`, `no_triple_point`: general
  position with the meridian and the longitude.
* `FloerAnalysis.Antidiagonal.mem_component`: the complement is connected.
* `FloerAnalysis.Antidiagonal.exists_region`: a region without the point `(1, 1)`.
-/

open Set HeegaardFloer TorusSphereMaps
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Antidiagonal

/-- The antidiagonal, a family of one circle. -/
abbrev circle : Fin (1 + 1 - 1) → Circle → AngleTorus := fun _ => TorusTriple.curve 2

/-- The antidiagonal is transverse to the meridian. -/
theorem transverse_lower (i j : Fin (1 + 1 - 1)) (s t : Circle) :
    ((starRingEnd ℂ) (velocity (lowerCircle i) s) * velocity (circle j) t).im ≠ 0 := by
  rw [show velocity (lowerCircle i) s = 1 from AngleTorus.deriv_chartAt_fst _ s,
    TorusTriple.velocity_curve_two]
  simp

/-- The antidiagonal is transverse to the longitude. -/
theorem transverse_upper (i j : Fin (1 + 1 - 1)) (s t : Circle) :
    ((starRingEnd ℂ) (velocity (upperCircle i) s) * velocity (circle j) t).im ≠ 0 := by
  rw [show velocity (upperCircle i) s = Complex.I from AngleTorus.deriv_chartAt_snd _ s,
    TorusTriple.velocity_curve_two]
  simp

/-- The antidiagonal misses the common point of the meridian and the longitude. -/
theorem no_triple_point (i j l : Fin (1 + 1 - 1)) :
    range (lowerCircle i) ∩ range (upperCircle j) ∩ range (circle l) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p ⟨⟨⟨u, rfl⟩, v, hv⟩, t, ht⟩
  have h1 : t = Circle.exp π := (congrArg Prod.fst ht).trans (congrArg Prod.fst hv).symm
  have h2 : Circle.exp π * t⁻¹ = Circle.exp π := congrArg Prod.snd ht
  rw [h1, mul_inv_cancel] at h2
  exact Circle.exp_pi_ne_one h2.symm

/-- The point `(1, 1)` is off the antidiagonal. -/
theorem notMem_circle : AngleTorus.mk 1 1 ∉ ⋃ i, range (circle i) := fun h => by
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
  have h1 : u = 1 := congrArg Prod.fst hu
  have h2 : Circle.exp π * u⁻¹ = 1 := congrArg Prod.snd hu
  rw [h1, inv_one, mul_one] at h2
  exact Circle.exp_pi_ne_one h2

/-- The complement of the antidiagonal is connected and holds the point `(1, 1)`. -/
theorem mem_component {p : AngleTorus} (hp : p ∉ ⋃ i, range (circle i)) :
    AngleTorus.mk 1 1 ∈ connectedComponentIn (⋃ i, range (circle i))ᶜ p := by
  refine IsPreconnected.subset_connectedComponentIn ?_ hp subset_rfl notMem_circle
  have : Nonempty (Fin (1 + 1 - 1)) := ⟨(0 : Fin 1)⟩
  rw [show ⋃ i, range (circle i) = range (TorusTriple.curve 2) from
    iUnion_const (range (TorusTriple.curve 2))]
  exact TorusTriple.isPreconnected_compl_range_curve 2

/-- The three circles cut off a region without the point `(1, 1)`. -/
theorem exists_region : ∃ p ∉ ⋃ k, range (lowerCircle k) ∪ range (upperCircle k) ∪
      range (circle k), AngleTorus.mk 1 1 ∉ connectedComponentIn
        (⋃ k, range (lowerCircle k) ∪ range (upperCircle k) ∪ range (circle k))ᶜ p := by
  set C := ⋃ k, range (lowerCircle k) ∪ range (upperCircle k) ∪ range (circle k)
  have hC : ∀ q ∉ C, q.1 ≠ Circle.exp π ∧ q.2 ≠ Circle.exp π ∧ q.2 ≠ Circle.exp π * q.1⁻¹ :=
    fun q hq => ⟨fun h => hq (mem_iUnion.2 ⟨0, Or.inl (Or.inr ⟨q.2, Prod.ext h.symm rfl⟩)⟩),
      fun h => hq (mem_iUnion.2 ⟨0, Or.inl (Or.inl ⟨q.1, Prod.ext rfl h.symm⟩)⟩),
      fun h => hq (mem_iUnion.2 ⟨0, Or.inr ⟨q.1, Prod.ext rfl h.symm⟩⟩)⟩
  let f : AngleTorus → ℝ := fun q => (q.1 : ℂ).arg + (q.2 : ℂ).arg
  have hslit : ∀ u : Circle, u ≠ Circle.exp π → (u : ℂ) ∈ Complex.slitPlane := fun u hu =>
    Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hu (by rw [← h, Circle.exp_arg]), u.coe_ne_zero⟩
  have hf : ContinuousOn f Cᶜ := fun q hq => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.add ?_ ?_)
    · exact ContinuousAt.comp (g := Complex.arg) (f := fun q : AngleTorus => (q.1 : ℂ))
        (Complex.continuousAt_arg (hslit _ (hC q hq).1))
        (continuous_subtype_val.comp AngleTorus.continuous_fst).continuousAt
    · exact ContinuousAt.comp (g := Complex.arg) (f := fun q : AngleTorus => (q.2 : ℂ))
        (Complex.continuousAt_arg (hslit _ (hC q hq).2.1))
        (continuous_subtype_val.comp AngleTorus.continuous_snd).continuousAt
  have hne : ∀ q ∉ C, f q ≠ π := fun q hq h => (hC q hq).2.2 <| by
    have h' : ((q.2 : Circle) : ℂ).arg = π - ((q.1 : Circle) : ℂ).arg := eq_sub_of_add_eq' h
    have e := Circle.exp_arg q.2
    rw [h', Circle.exp_sub, Circle.exp_arg, div_eq_mul_inv] at e
    exact e.symm
  have hπ := Real.pi_pos
  have harg : ∀ {a b : ℝ}, -π < a → a ≤ π → -π < b → b ≤ π → Circle.exp a = Circle.exp b → a = b :=
    fun ha ha' hb hb' h => by
      have := congrArg (fun u : Circle => (u : ℂ).arg) h
      simpa only [Circle.arg_exp ha ha', Circle.arg_exp hb hb'] using this
  have hp : AngleTorus.mk (Circle.exp (3 * π / 4)) (Circle.exp (3 * π / 4)) ∉ C := fun h => by
    obtain ⟨k, (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩⟩ := mem_iUnion.1 h
    · have := harg (by linarith) le_rfl (by linarith) (by linarith) (congrArg Prod.snd hu)
      linarith
    · have := harg (by linarith) le_rfl (by linarith) (by linarith) (congrArg Prod.fst hu)
      linarith
    · have h1 : u = Circle.exp (3 * π / 4) := congrArg Prod.fst hu
      have h2 : Circle.exp π * u⁻¹ = Circle.exp (3 * π / 4) := congrArg Prod.snd hu
      rw [h1, ← div_eq_mul_inv, ← Circle.exp_sub] at h2
      have := harg (by linarith) (by linarith) (by linarith) (by linarith) h2
      linarith
  refine ⟨_, hp, fun h => ?_⟩
  have h0 : f (AngleTorus.mk 1 1) = 0 := by simp [f, AngleTorus.mk]
  have h1 : f (AngleTorus.mk (Circle.exp (3 * π / 4)) (Circle.exp (3 * π / 4))) =
      3 * π / 4 + 3 * π / 4 := by
    simp only [f, AngleTorus.mk]
    rw [Circle.arg_exp (by linarith) (by linarith)]
  obtain ⟨q, hq, hqπ⟩ := isPreconnected_connectedComponentIn.intermediate_value h
    (mem_connectedComponentIn hp) (hf.mono (connectedComponentIn_subset _ _))
    (show π ∈ Icc _ _ from ⟨h0.trans_le hπ.le, by rw [h1]; linarith⟩)
  exact hne q (connectedComponentIn_subset _ _ hq) hqπ

/-! ### The antidiagonal run through twice -/

/-- The antidiagonal run through twice, a smooth circle that is not simple. -/
def doubled : Fin (1 + 1 - 1) → Circle → AngleTorus := fun _ u => TorusTriple.curve 2 (u * u)

/-- The doubled circle is smooth. -/
theorem contMDiff_doubled (i : Fin (1 + 1 - 1)) : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (doubled i) :=
  (TorusTriple.isSmoothEmbedding_curve 2).contMDiff.comp (contMDiff_id.mul contMDiff_id)

/-- The doubled circle has the points of the antidiagonal. -/
theorem range_doubled (i : Fin (1 + 1 - 1)) : range (doubled i) = range (circle i) := by
  refine Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨u * u, rfl⟩) ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨Circle.exp ((u : ℂ).arg / 2), ?_⟩
  show TorusTriple.curve 2 _ = TorusTriple.curve 2 u
  rw [← Circle.exp_add, add_halves, Circle.exp_arg]

/-- The doubled circle is not simple. -/
theorem not_injective_doubled (i : Fin (1 + 1 - 1)) : ¬ Function.Injective (doubled i) := fun h =>
  Circle.exp_pi_ne_one (h (show doubled i (Circle.exp π) = doubled i 1 by
    show TorusTriple.curve 2 _ = TorusTriple.curve 2 _
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi, mul_one]))

/-- The velocity of the doubled circle. -/
theorem velocity_doubled (i : Fin (1 + 1 - 1)) (s : Circle) :
    velocity (doubled i) s = 2 - 2 * Complex.I := by
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := doubled i) (s := s)
    (φ := fun θ : ℝ => (((2 * (s : ℂ).arg + 2 * θ : ℝ) : ℂ) +
      (((π - 2 * (s : ℂ).arg) + (-2) * θ : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      have e : s * Circle.exp θ * (s * Circle.exp θ) = Circle.exp (2 * (s : ℂ).arg + 2 * θ) := by
        rw [show 2 * (s : ℂ).arg + 2 * θ = ((s : ℂ).arg + θ) + ((s : ℂ).arg + θ) by ring,
          Circle.exp_add, Circle.exp_add, Circle.exp_arg]
      rw [AngleTorus.proj_ofReal_add, show π - 2 * (s : ℂ).arg + -2 * θ =
        π - (2 * (s : ℂ).arg + 2 * θ) by ring, Circle.exp_sub, ← e, div_eq_mul_inv]
      rfl)
    (AngleTorus.hasDerivAt_affine _ _ 2 (-2) 0)
  simpa [velocity, sub_eq_add_neg] using h

/-- The velocity of the doubled circle vanishes nowhere. -/
theorem velocity_doubled_ne_zero (i : Fin (1 + 1 - 1)) (s : Circle) :
    velocity (doubled i) s ≠ 0 := fun h => by
  rw [velocity_doubled] at h
  simpa using congrArg Complex.re h

/-- The doubled circle is transverse to the meridian. -/
theorem transverse_lower_doubled (i j : Fin (1 + 1 - 1)) (s t : Circle) :
    ((starRingEnd ℂ) (velocity (lowerCircle i) s) * velocity (doubled j) t).im ≠ 0 := by
  rw [show velocity (lowerCircle i) s = 1 from AngleTorus.deriv_chartAt_fst _ s, velocity_doubled]
  simp

/-- The doubled circle is transverse to the longitude. -/
theorem transverse_upper_doubled (i j : Fin (1 + 1 - 1)) (s t : Circle) :
    ((starRingEnd ℂ) (velocity (upperCircle i) s) * velocity (doubled j) t).im ≠ 0 := by
  rw [show velocity (upperCircle i) s = Complex.I from AngleTorus.deriv_chartAt_snd _ s,
    velocity_doubled]
  simp

/-- The complement of the doubled circle is connected and holds the point `(1, 1)`. -/
theorem mem_component_doubled {p : AngleTorus} (hp : p ∉ ⋃ i, range (doubled i)) :
    AngleTorus.mk 1 1 ∈ connectedComponentIn (⋃ i, range (doubled i))ᶜ p := by
  rw [iUnion_congr range_doubled] at hp ⊢
  exact mem_component hp

end FloerAnalysis.Antidiagonal

end

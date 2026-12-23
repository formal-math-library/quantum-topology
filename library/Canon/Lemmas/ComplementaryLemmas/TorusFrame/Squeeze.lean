/-
The plane as an open square of the torus.
-/
import Canon.Lemmas.Topology.TorusWinding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The plane as an open square of the torus

The increasing map `t ↦ 1/2 + arctan t / (2 π)` carries the line onto the interval `(1/4, 3/4)`.
Applied to both coordinates it carries the plane onto the open square `(1/4, 3/4)²` of the torus
`(ℝ/ℤ)²`.

## Main definitions

* `ComplementaryLemmas.TorusFrame.squeeze`: the map of the line.
* `ComplementaryLemmas.TorusFrame.plane`: the map of the plane into the torus.

## Main results

* `ComplementaryLemmas.TorusFrame.isOpenEmbedding_coe`: an open embedding in the line whose values differ
  by less than one is an open embedding in the circle.
* `ComplementaryLemmas.TorusFrame.isOpenEmbedding_plane`
-/

open Set Topology TorusWinding

noncomputable section

namespace ComplementaryLemmas.TorusFrame

/-- Two real numbers that differ by less than one are equal when they agree in the circle. -/
theorem eq_of_coe_eq {a b : ℝ} (h : (a : UnitAddCircle) = b) (h1 : a - b < 1) (h2 : b - a < 1) :
    a = b := by
  have h0 : ((a - b : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  rw [zsmul_eq_mul, mul_one] at hm
  have h3 : (m : ℝ) < 1 := hm ▸ h1
  have h4 : (-1 : ℝ) < m := by linarith
  have h5 : m = 0 := by
    have h6 : m < 1 := by exact_mod_cast h3
    have h7 : -1 < m := by exact_mod_cast h4
    omega
  rw [h5, Int.cast_zero] at hm
  linarith

/-- An open embedding in the line whose values differ by less than one is an open embedding in the
circle. -/
theorem isOpenEmbedding_coe {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : IsOpenEmbedding f)
    (h : ∀ x y, f x - f y < 1) : IsOpenEmbedding fun x => (f x : UnitAddCircle) :=
  .of_continuous_injective_isOpenMap ((AddCircle.continuous_mk' 1).comp hf.continuous)
    (fun x y e => hf.injective (eq_of_coe_eq e (h x y) (h y x)))
    (QuotientAddGroup.isOpenMap_coe.comp hf.isOpenMap)

/-- The increasing map `t ↦ 1/2 + arctan t / (2 π)` of the line onto the interval
`(1/4, 3/4)`. -/
def squeeze (t : ℝ) : ℝ := 1 / 2 + Real.arctan t / (2 * Real.pi)

/-- The map `squeeze` carries `0` to `1/2`. -/
theorem squeeze_zero : squeeze 0 = 1 / 2 := by simp [squeeze]

/-- The map `squeeze` is increasing. -/
theorem strictMono_squeeze : StrictMono squeeze := fun s t h => by
  have := Real.arctan_strictMono h
  have hp := Real.pi_pos
  unfold squeeze
  gcongr

/-- The values of `squeeze` lie in `(1/4, 3/4)`. -/
theorem squeeze_mem (t : ℝ) : squeeze t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have hp := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  constructor
  · have : -(1 / 4) < Real.arctan t / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    unfold squeeze
    linarith
  · have : Real.arctan t / (2 * Real.pi) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    unfold squeeze
    linarith

/-- Every point of the interval `(1/4, 3/4)` is a value of `squeeze`. -/
theorem exists_squeeze {y : ℝ} (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : ∃ t, squeeze t = y := by
  have hp := Real.pi_pos
  refine ⟨Real.tan (2 * Real.pi * (y - 1 / 2)), ?_⟩
  rw [squeeze, Real.arctan_tan]
  · field_simp
    ring
  · nlinarith [hy.1]
  · nlinarith [hy.2]

/-- The map `squeeze` is continuous. -/
theorem continuous_squeeze : Continuous squeeze := by
  unfold squeeze
  fun_prop

/-- The map `squeeze` carries the line onto `(1/4, 3/4)`. -/
theorem range_squeeze : range squeeze = Ioo (1 / 4 : ℝ) (3 / 4) :=
  Subset.antisymm (range_subset_iff.2 squeeze_mem) fun _ hy => exists_squeeze hy

/-- The map `squeeze` is an open embedding in the line. -/
theorem isOpenEmbedding_squeeze : IsOpenEmbedding squeeze :=
  ⟨strictMono_squeeze.isEmbedding_of_ordConnected (range_squeeze ▸ ordConnected_Ioo),
    range_squeeze ▸ isOpen_Ioo⟩

/-- The plane as the open square `(1/4, 3/4)²` of the torus. -/
def plane (z : ℂ) : T2 := ((squeeze z.re : UnitAddCircle), (squeeze z.im : UnitAddCircle))

/-- The map `squeeze` is an open embedding in the circle. -/
theorem isOpenEmbedding_coe_squeeze : IsOpenEmbedding fun t => (squeeze t : UnitAddCircle) :=
  isOpenEmbedding_coe isOpenEmbedding_squeeze fun x y => by
    linarith [(squeeze_mem x).2, (squeeze_mem y).1]

/-- The plane is an open part of the torus. -/
theorem isOpenEmbedding_plane : IsOpenEmbedding plane :=
  (isOpenEmbedding_coe_squeeze.prodMap isOpenEmbedding_coe_squeeze).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding

end ComplementaryLemmas.TorusFrame

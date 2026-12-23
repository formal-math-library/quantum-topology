/-
A circle-valued function on the level which jumps in bands beside the lower circles.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Bands
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The value of a dual map on the level

In every band about a lower circle a step from `0` to `1` is made over the parameters
`ε / 4 ≤ δ ≤ ε / 2` beside the circle.  Its multiple by an integer `a i`, exponentiated, is a map
of the level to the circle which is `1` off the slabs (`FloerAnalysis.SpinPairing.slabValue`).
-/

open scoped Manifold ContDiff Topology Real
open Set Function FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.SpinPairing

/-- The step from `0` to `1` over `ε / 4 ≤ δ ≤ ε / 2`. -/
def slabStep (ε δ : ℝ) : ℝ := Real.smoothTransition ((δ - ε / 4) / (ε / 4))

/-- The step is smooth. -/
theorem contDiff_slabStep (ε : ℝ) : ContDiff ℝ ∞ (slabStep ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- It is `0` up to `ε / 4`. -/
theorem slabStep_eq_zero {ε δ : ℝ} (hε : 0 < ε) (h : δ ≤ ε / 4) : slabStep ε δ = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

/-- It is `1` from `ε / 2`. -/
theorem slabStep_eq_one {ε δ : ℝ} (hε : 0 < ε) (h : ε / 2 ≤ δ) : slabStep ε δ = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).2 (by linarith))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- The value of the dual map on the level: on the band about the circle `i` the exponential of
`2 π i` times `a i` times the step, elsewhere `1`. -/
def slabValue (B : F.Bands L) (a : Fin g → ℤ) (q : M) : ℂ :=
  open scoped Classical in
  if h : ∃ i, q ∈ B.band i then
    Circle.exp (2 * π * (a h.choose * slabStep (B.ε h.choose) (B.descend h.choose Prod.fst q)))
  else 1

/-- The value on a band. -/
theorem slabValue_param (B : F.Bands L) (a : Fin g → ℤ) (i : Fin g) {p : ℝ × ℝ}
    (hp : p ∈ B.strip i) :
    slabValue B a (B.param i p) = Circle.exp (2 * π * (a i * slabStep (B.ε i) p.1)) := by
  have h : ∃ j, B.param i p ∈ B.band j := ⟨i, p, hp, rfl⟩
  rw [slabValue, dif_pos h]
  have hj : h.choose = i := by
    by_contra hne
    exact disjoint_left.1 (B.disjoint hne) h.choose_spec ⟨p, hp, rfl⟩
  rw [hj, B.descend_param i (G := Prod.fst) (fun δ θ => rfl) hp]

/-- Off the bands it is `1`. -/
theorem slabValue_of_notMem (B : F.Bands L) (a : Fin g → ℤ) {q : M}
    (hq : ∀ i, q ∉ B.band i) : slabValue B a q = 1 := by
  rw [slabValue, dif_neg fun ⟨i, hi⟩ => hq i hi]

end FloerAnalysis.SpinPairing

/-
The parity of the index of an operator over a class, and the sign that makes turning coherent.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends

/-!
# Levels of the crossings and the parity of the index

For framed subsets every crossing has the level `∑ k, ⌊θ k / π⌋` of its angles, and the numbers of
equations and of unknowns of a framing over a class from `x` to `y` differ by the difference of
the levels modulo two.  So the sign `-1` from odd to even levels, and `1` otherwise, is
multiplicative up to `(-1)` to the product of the two indices.

## Main results

* `FarFloer.Signs.even_index_add_levels`: the parity of the index.
* `FarFloer.Signs.turnSign_mul`: the law of the sign under gluing.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

/-- The sign `-1` from an odd to an even level, and `1` otherwise. -/
def turnSign (a b : ℤ) : ℤ :=
  if Odd a ∧ Even b then -1 else 1

/-- The sign is `1` or `-1`. -/
theorem turnSign_eq_one_or (a b : ℤ) : turnSign a b = 1 ∨ turnSign a b = -1 := by
  unfold turnSign
  split_ifs <;> simp

/-- **The sign under gluing**: it is multiplicative up to the product of the parities of the two
differences of levels. -/
theorem turnSign_mul {a b c : ℤ} {i j : ℕ} (hi : Even ((i : ℤ) + a + b))
    (hj : Even ((j : ℤ) + b + c)) :
    turnSign a c * (-1) ^ (i * j) = turnSign a b * turnSign b c := by
  simp only [turnSign, Int.even_add, Int.even_coe_nat, ← Int.not_even_iff_odd] at hi hj ⊢
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb <;>
    rcases Int.even_or_odd c with hc | hc <;>
    rcases Nat.even_or_odd i with hi' | hi' <;> rcases Nat.even_or_odd j with hj' | hj' <;>
    simp_all [← Int.not_even_iff_odd, ← Nat.not_even_iff_odd]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The level of a crossing: the sum of its rounded angles. -/
def levelSum (F : FramedTori (d := d) Tα Tβ) (x : X) : ℤ :=
  ∑ k, ⌊F.angle x k / Real.pi⌋

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {b : StripBorder d}

/-- **The parity of the index**: that of the sum of the levels of the two ends. -/
theorem even_index_add_levels (hF : F.ExtendsLocally) (hJ : IsTamedPath Tα Tβ J)
    (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    Even ((b.m + b.n : ℕ) + levelSum F x + levelSum F y) := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  have hI := hJ.complex
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have hi := (hG.isModelFraming hI hF hr hf).index_eq (F.isGeneric x hxI)
    (isGeneric_shiftEnd k (F.isGeneric y hyI)) (hG.isPotential hr)
  change (n : ℤ) - m = _ at hi
  obtain ⟨h, hc⟩ := realises_scaled_family (r := fun _ => r) (J := fun _ : ℝ => J) (c := fun t => t)
    (g := fun _ : ℝ => (0 : ℝ)) (K := Icc (0 : ℝ) 1) hF isCompact_Icc continuousOn_const
    (fun _ _ => hJ) continuousOn_id (mapsTo_id _) continuousOn_const
    (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr) (isContinuousFamily_const hr)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e := (realisation d).index_eq_of_continuousOn (D := scalingOperator r J)
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) hc h0 h1
  rw [(realisation d).index_eq_of_isFraming (h 0 h0).1 (h 0 h0).2 (f := ⟨m, n, ψ, Q, M⟩)
      (show Border.IsFraming ⟨m, n, ψ, Q, M⟩ (scalingOperator r J 0) _ _ _ by
        rw [scalingOperator_zero]; exact hf),
    (realisation d).index_eq_of_isFraming (h 1 h1).1 (h 1 h1).2 (f := b)
      (show b.IsFraming (scalingOperator r J 1) _ _ _ by
        rw [hJ.scalingOperator_one]; exact hb)] at e
  change (n : ℤ) - m = _ at e
  rcases d.eq_zero_or_pos with rfl | hd
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hi
    refine ⟨b.m, ?_⟩
    simp only [levelSum, Finset.univ_eq_empty, Finset.sum_empty]
    push_cast
    omega
  have := NeZero.mk hd.ne'
  rw [sum_floor_shiftEnd] at hi
  refine ⟨b.m + levelSum F y + k, ?_⟩
  simp only [levelSum]
  push_cast
  omega

end FarFloer.Signs

end

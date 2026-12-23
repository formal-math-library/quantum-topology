import Canon.FusionRules.ModularReducedTangleFunctor
import Canon.FusionRules.ReducedTangleFunctor.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for modular reduced tangle functors

* The conditions on the scalars: they hold for the scalars that the semion theory has when the
  cup and the cap of its nontrivial label, which is its own dual, serve for both zigzag moves,
  as in a reduced tangle functor: that label then has quantum dimension `-1` (the functor
  itself is not constructed here). They fail for a matrix `S` that is not invertible, for a
  quantum dimension `0`, for the quantum dimensions `1` and `i`, where `D² = 0`, and when `p_+`
  or `p_-` vanishes. For the quantum dimensions `1` and `2` they tell `p_+`, with the quantum
  dimensions as weights, from the sum of the scalars of the unknots with framing `+1` and from
  the sum with the squares as weights.
* The unknots with framing `±1`: each is the closure of the strand with a curl of the framed
  first move, a word of five simple tangles with one crossing.
-/

namespace FusionRules

namespace ModularReducedTangleFunctorSanity

open scoped DirectSum TensorProduct

open ReducedTangleFunctor ModularReducedTangleFunctor TangleWordSanity
  ReducedTangleFunctorSanity

universe u v w

variable {k : Type w} [Field k]

/-! ### The unknots with framing `±1` -/

section Words

variable {M : Type u} {dual : M → M}

/-- The unknot with a curl is the closure of the strand with a curl of the framed first move:
a cup, the curl on its left leg, and a cap. -/
theorem twistedUnknot_eq_kink (over : Bool) (a : M) :
    (twistedUnknot dual over a).1 =
      ([], TangleLetter.cup a, []) ::
        (kink dual over a).map (fun t => (t.1, t.2.1, t.2.2 ++ [dual a])) ++
          [([], TangleLetter.cap a, [])] := by
  cases over <;> rfl

/-- The unknot with a curl is a word of five simple tangles with one crossing, `X₊` for the
framing `+1` and `X₋` for the framing `-1`. -/
theorem shape_twistedUnknot (a : M) :
    shape (twistedUnknot dual true a) =
        [(0, 0, 2), (1, 0, 2), (0, 2, 2), (1, 2, 0), (0, 2, 0)] ∧
      writhe (twistedUnknot dual true a) = 1 ∧
        writhe (twistedUnknot dual false a) = -1 :=
  ⟨rfl, rfl, rfl⟩

/-- With labels in `ℤ/3` and `â = -a`, the sum of the products of the labels over the crossings
`X₊`, minus those over the crossings `X₋`, is `a²` for the unknot with framing `+1` and label
`a`, and `-a²` for the unknot with framing `-1`. -/
theorem linking_twistedUnknot :
    ∀ a : ZMod 3,
      ((twistedUnknot (fun x => -x) true a).1.map
          fun t => t.2.1.linking (· * ·)).sum = a * a ∧
        ((twistedUnknot (fun x => -x) false a).1.map
          fun t => t.2.1.linking (· * ·)).sum = -(a * a) := by
  decide

end Words

/-! ### The conditions on the scalars -/

section Data

/-- The matrix with rows `(1, 1)` and `(1, -1)` is invertible. -/
theorem isUnit_hadamard : IsUnit (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  norm_num

/-- The matrix with rows `(1, -1)` and `(-1, -1)` is invertible. -/
theorem isUnit_semion : IsUnit (!![1, -1; -1, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  norm_num

/-- Example: the quantum dimensions `1` and `-1`, the matrix `S` with rows `(1, -1)` and
`(-1, -1)`, and the scalars `1`, `i` and `1`, `-i` of the unknots with framing `+1` and `-1`
satisfy the conditions: `D² = 2` and `p_± = 1 ∓ i`. These are the scalars of the semion theory
when the cup and the cap of its nontrivial label, which is its own dual, serve for both zigzag
moves, as in a reduced tangle functor; that functor is not constructed here. -/
theorem isModularData_semion :
    IsModularData ![1, -1] !![1, -1; -1, -1] ![1, Complex.I] ![1, -Complex.I] := by
  refine ⟨fun a => by fin_cases a <;> simp, isUnit_semion, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two]
  · rw [Fin.sum_univ_two]
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
  · rw [Fin.sum_univ_two]
    intro h
    have h1 := congrArg Complex.re h
    simp at h1

/-- What fails: the matrix `S` with all entries `1`, of the vector spaces graded by `ℤ/2`, is
not invertible. -/
theorem not_isModularData_ones :
    ¬ IsModularData (k := ℂ) ![1, 1] !![1, 1; 1, 1] ![1, 1] ![1, 1] := by
  intro h
  have h1 := h.2.1
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of] at h1
  simp at h1

/-- What fails: a quantum dimension that vanishes. -/
theorem not_isModularData_zero :
    ¬ IsModularData (k := ℂ) ![1, 0] !![1, 1; 1, -1] ![1, 1] ![1, 1] :=
  fun h => h.1 1 rfl

/-- What fails: the quantum dimensions `1` and `i`, for which `D² = 1 + i² = 0`, although
their sum and the sum of their cubes do not vanish. -/
theorem not_isModularData_sq :
    ¬ IsModularData ![1, Complex.I] !![1, 1; 1, -1] ![1, 1] ![1, 1] := by
  intro h
  exact h.2.2.1 (by simp [Fin.sum_univ_two])

/-- What fails: the scalars `1` and `-1` of the unknots with framing `+1`, of the super vector
spaces, for which `p_+ = 0`. -/
theorem not_isModularData_pos :
    ¬ IsModularData (k := ℂ) ![1, 1] !![1, 1; 1, -1] ![1, -1] ![1, 1] := by
  intro h
  exact h.2.2.2.1 (by simp [Fin.sum_univ_two])

/-- What fails: the scalars `1` and `-1` of the unknots with framing `-1`, for which
`p_- = 0` although `p_+ = 2`. -/
theorem not_isModularData_neg :
    ¬ IsModularData (k := ℂ) ![1, 1] !![1, 1; 1, -1] ![1, 1] ![1, -1] := by
  intro h
  exact h.2.2.2.2 (by simp [Fin.sum_univ_two])

/-- Example: the quantum dimensions `1` and `2`, with `D² = 5`, and the scalars `1` and `-1` of
the unknots with framing `+1`, for which `p_+ = 1 - 2` does not vanish although the sum `1 - 1`
of the scalars does: the label `ω` carries the quantum dimensions as weights. -/
theorem isModularData_weight :
    IsModularData (k := ℂ) ![1, 2] !![1, 1; 1, -1] ![1, -1] ![1, 1] := by
  refine ⟨fun a => by fin_cases a <;> simp, isUnit_hadamard, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_two]

/-- What fails: the quantum dimensions `1` and `2` and the scalars `2` and `-1` of the unknots
with framing `+1`, for which `p_+ = 2 - 2` vanishes although the sum `2 - 1` of the scalars
does not. -/
theorem not_isModularData_weight :
    ¬ IsModularData (k := ℂ) ![1, 2] !![1, 1; 1, -1] ![2, -1] ![1, 1] := by
  intro h
  exact h.2.2.2.1 (by norm_num [Fin.sum_univ_two])

/-- Example: the quantum dimensions `1` and `2` and the scalars `4` and `-1` of the unknots
with framing `+1`, for which `p_+ = 4 - 2` does not vanish although the sum `4 - 4` with the
squares of the quantum dimensions as weights does. -/
theorem isModularData_weight_sq :
    IsModularData (k := ℂ) ![1, 2] !![1, 1; 1, -1] ![4, -1] ![1, 1] := by
  refine ⟨fun a => by fin_cases a <;> simp, isUnit_hadamard, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_two]

end Data

/-! ### The lines of a commutative group -/

section Group

variable {G : Type} [CommGroup G]

/-- The weights of the unknot, the Hopf link and the unknots with framing `±1` for a function
`β` of two labels: `1`, `β a b * β b a`, `β a a` and `(β a a)⁻¹`. -/
theorem weight_closed (β : G → G → k) (a b : G) :
    (TangleWord.unknot (fun a : G => a⁻¹) a).weight β = 1 ∧
      (TangleWord.hopfLink (fun a : G => a⁻¹) a b).weight β = β a b * β b a ∧
      (twistedUnknot (fun a : G => a⁻¹) true a).weight β = β a a ∧
      (twistedUnknot (fun a : G => a⁻¹) false a).weight β = (β a a)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : k) * (1 * 1) = 1
    ring
  · change 1 * (1 * (β a b * (β b a * (1 * (1 * 1))))) = _
    ring
  · change 1 * (1 * (β a a * (1 * (1 * 1)))) = _
    ring
  · change 1 * (1 * ((β a a)⁻¹ * (1 * (1 * 1)))) = _
    ring

end Group

/-! ### The group `ℤ/3` -/

section ZModThree

/-- A primitive cube root of unity `ζ` is not `0` or `1`, and `1 + 2ζ` and `1 + 2ζ⁻¹` do not
vanish. -/
theorem primitive_three_facts {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ζ ^ 3 = 1 ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ^ 2 + ζ + 1 = 0 ∧ 1 + 2 * ζ ≠ 0 ∧ 1 + 2 * ζ ^ 2 ≠ 0 := by
  have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have h0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have h1 : ζ ≠ 1 := hζ.ne_one (by norm_num)
  have hs : ζ ^ 2 + ζ + 1 = 0 := by
    have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  refine ⟨h3, h0, h1, hs, fun h => ?_, fun h => ?_⟩
  · have hz : ζ = -1 / 2 := by linear_combination h / 2
    rw [hz] at hs
    norm_num at hs
  · have hz : ζ = -1 / 2 := by linear_combination (-1 / 2 : ℂ) * h + hs
    rw [hz] at hs
    norm_num at hs

end ZModThree

end ModularReducedTangleFunctorSanity

end FusionRules

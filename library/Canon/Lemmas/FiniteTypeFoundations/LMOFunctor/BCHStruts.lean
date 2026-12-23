import Canon.FiniteTypeFoundations.LMOFunctor.BCH
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutPart

/-!
# The struts of the series `λ(x, y; r)`

The part without trivalent vertices of `λ(x, y; r)` is the exponential of the struts from `x` and
from `y` to `r`.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open Jacobi

/-- A chord from the colour `c` to the interval is a strut. -/
theorem strutPart_strandChord (c : Colour 3) :
    strutPart lineKinds (TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord c 2)) =
      DiagramSpace.strut ℚ c 2 := by
  rw [strutPart_of, strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))]
  refine (congrArg (DiagramSpace.of ℚ _) (funext fun l => ?_)).trans rfl
  refine (SmallDiagram.strandChord c 2).site_eq_of_mem ?_
  change l ∈ (if ![c, 2] l = c then [(0 : Fin 2)] else []) ++
    (if ![c, 2] l = 2 then [(1 : Fin 2)] else [])
  have key : ∀ m : Fin 2, m ∈ (if ![c, 2] m = c then [(0 : Fin 2)] else []) ++
      (if ![c, 2] m = 2 then [(1 : Fin 2)] else []) := by revert c; decide
  exact key l

/-- The empty diagram is the empty diagram. -/
theorem strutPart_empty (κ : Colour 3 → SiteKind) :
    strutPart κ (TangleSpace.of ℚ κ (TangleDiagram.empty _)) = 1 := by
  rw [strutPart_of, strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))]
  have : IsEmpty (TangleDiagram.empty (Colour 3)).L := inferInstanceAs (IsEmpty Empty)
  rw [DiagramSpace.one_def]
  refine (DiagramSpace.of_map _ (Equiv.equivOfIsEmpty Empty (Fin 0))
    (Equiv.equivOfIsEmpty _ (Fin 0)) _ Fin.elim0 fun l => isEmptyElim l).symm.trans
    (congrArg (fun D => DiagramSpace.of ℚ D _) (Jacobi.Diagram.ext fun a => ?_))
  rcases a with ⟨v, -⟩ | l
  · exact Fin.elim0 v
  · exact Fin.elim0 l

/-- A product of chords is a power of a strut. -/
theorem strutPart_chordPower (c : Colour 3) (n : ℕ) :
    strutPart lineKinds (chordPower c n) = DiagramSpace.strut ℚ c 2 ^ n := by
  induction n with
  | zero => exact (strutPart_empty _).trans (pow_zero _).symm
  | succ n ih =>
    rw [chordPower, Function.iterate_succ_apply', ← chordPower, strutPart_stack,
      strutPart_strandChord, ih, pow_succ']

/-- **The part of degree `n` without trivalent vertices is `(x–r + y–r) ^ n / n!`.** -/
theorem strutPart_component_bchSeries (n : ℕ) :
    strutPart (colourKinds 3) (GradedCompletion.component _ n bchSeries) =
      ((n.factorial : ℚ)⁻¹) •
        (DiagramSpace.strut ℚ (0 : Colour 3) 2 + DiagramSpace.strut ℚ 1 2) ^ n := by
  have h : strutPart (colourKinds 3) (GradedCompletion.component _ n bchSeries) =
      strutPart lineKinds (lineExponential n) := by
    rw [bchSeries, GradedCompletion.component_mk]
    conv_rhs => rw [← lineEquiv.apply_symm_apply (lineExponential n)]
    exact (strutPart_symmetrization [2] (colourKinds 3) lineKinds (List.nodup_singleton _)
      (fun s hs => by
        obtain rfl := List.mem_singleton.1 hs
        exact ⟨rfl, Function.update_self _ _ _⟩)
      (fun t ht => Function.update_of_ne (fun e => ht (by simp [e])) _ _)
      (lineEquiv.symm (lineExponential n))).symm
  rw [h, lineExponential, map_sum, add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_smul, strutPart_stack, strutPart_chordPower, strutPart_chordPower,
    ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  refine congrArg (· • _) ?_
  have h2 := Nat.choose_mul_factorial_mul_factorial hi'
  have h3 : ((n.choose i * i.factorial * (n - i).factorial : ℕ) : ℚ) = n.factorial := by rw [h2]
  push_cast at h3 ⊢
  have := Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero i)
  have := Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero (n - i))
  have := Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero n)
  field_simp
  rw [← h3]
  ring

end FiniteTypeFoundations.LMOExamples

end

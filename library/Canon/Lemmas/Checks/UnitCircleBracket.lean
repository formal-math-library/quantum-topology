import Canon.Diagram.TuraevGenus.Bracket
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.LinkPoly.BigonStateSum
import Canon.Lemmas.LinkPoly.SkeinStateSum
import Canon.Lemmas.LinkPoly.StateSumForm
import Canon.Lemmas.LinkPoly.TriangleStateSum

/-!
# The rules that determine the Kauffman bracket

Dasbach, Futer, Kalfagianni, Lin and Stoltzfus, *The Jones polynomial and graphs on surfaces*, p. 9,
define the bracket of a link projection by rules: it is an invariant of regular isotopy, it is `1`
on a circle, a disjoint circle multiplies it by `δ`, and a crossing is resolved by the skein rule.
`LinkPoly.unitCircleBracket` is the sum over states. It satisfies the rules, and no other function
on non-empty diagrams does.

## Main results

* `Checks.UnitCircleBracket.eq_of_isOmega2_or_isOmega3`: invariance under regular isotopy.
* `Checks.UnitCircleBracket.forall_eq_iff`: the rules determine the bracket.
-/

open Diagram LaurentPolynomial LinkPoly

namespace Checks.UnitCircleBracket

/-- The diagram is not empty. -/
def IsNonempty (D : PD) : Prop :=
  0 < D.numCrossings ∨ 0 < D.loops

/-- Every state of a non-empty diagram has a circle. -/
theorem IsNonempty.one_le_numCircles {D : PD} (h : IsNonempty D) (s : D.State) :
    1 ≤ D.numCircles s := by
  rcases h with h | h
  · exact D.one_le_numCircles_of_crossing s ⟨0, h⟩
  · show 1 ≤ Diagram.numCycles _ / 2 + D.loops
    omega

/-- The circles of a diagram without crossings are its components. -/
theorem numCircles_of_isEmpty (D : PD) [IsEmpty D.Dart] (s : D.State) :
    D.numCircles s = D.loops := by
  have key : ∀ (β : Type) (inst : Fintype β), IsEmpty β → @Fintype.card β inst = 0 :=
    fun β inst h => @Fintype.card_eq_zero β inst h
  have h0 (σ : Equiv.Perm D.Dart) : Diagram.numCycles σ = 0 :=
    key _ _ ⟨fun q => q.inductionOn fun a => isEmptyElim a⟩
  show Diagram.numCycles _ / 2 + D.loops = _
  rw [h0, Nat.zero_div, zero_add]

/-- Resolving a crossing does not give the empty diagram. -/
theorem isNonempty_resolve (D : PD) (c : D.Crossing) (b : Bool) : IsNonempty (D.resolve c b) := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  have hc := D.one_le_numCircles_of_crossing (fun _ => b) c
  rw [← PD.numCircles_resolve_of_eq D c b (fun _ => b) rfl] at hc
  have : IsEmpty (D.resolve c b).Dart := ⟨fun d => h1 d.1.pos⟩
  have := numCircles_of_isEmpty (D.resolve c b) fun _ => b
  omega

/-- The terms of the state sum as products of powers. -/
theorem unitCircleBracket_eq (D : PD) : unitCircleBracket D =
    ∑ s : D.State, T 1 ^ (Finset.univ.filter fun c => s c = false).card *
      T (-1) ^ (Finset.univ.filter fun c => s c = true).card *
        (-T 2 - T (-2)) ^ (D.numCircles s - 1) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [T_pow, T_pow, ← T_add]
  congr 2
  ring

/-- A circle without crossings has the bracket `1`. -/
theorem unitCircleBracket_circle {D : PD} (h0 : D.numCrossings = 0) (h1 : D.loops = 1) :
    unitCircleBracket D = 1 := by
  have : IsEmpty D.Crossing := ⟨fun c => by have := c.pos; omega⟩
  have : IsEmpty D.Dart := ⟨fun d => isEmptyElim d.1⟩
  have : Unique D.State := Pi.uniqueOfIsEmpty _
  rw [unitCircleBracket, Fintype.sum_unique, numCircles_of_isEmpty, h1, Finset.univ_eq_empty]
  simp

/-- A disjoint circle multiplies the bracket by `δ`. -/
theorem unitCircleBracket_addLoop {D : PD} (h : IsNonempty D) :
    unitCircleBracket D.addLoop = (-T 2 - T (-2)) * unitCircleBracket D := by
  rw [unitCircleBracket, unitCircleBracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : D.addLoop.numCircles s - 1 = D.numCircles s - 1 + 1 := by
    have := h.one_le_numCircles s
    show D.numCircles s + 1 - 1 = _
    omega
  rw [hc, pow_succ']
  exact mul_left_comm _ _ _

/-- The skein rule at a crossing. -/
theorem unitCircleBracket_resolve (D : PD) (c : D.Crossing) :
    unitCircleBracket D = T 1 * unitCircleBracket (D.resolve c false) +
      T (-1) * unitCircleBracket (D.resolve c true) := by
  simp only [unitCircleBracket_eq]
  exact StateSum.sum_bracket_expand (T 1) (T (-1)) (fun k => (-T 2 - T (-2)) ^ (k - 1))
    (PD.skip_injective c) (PD.skip_ne c) (fun i hi => ⟨PD.unskip c i hi, PD.skip_unskip c i hi⟩)
    D.numCircles (D.resolve c false).numCircles (D.resolve c true).numCircles
    (fun s hs => (PD.numCircles_resolve_of_eq D c _ s hs).symm)
    (fun s hs => (PD.numCircles_resolve_of_eq D c _ s hs).symm)

/-- The value `δ = -A² - A⁻²` is not zero. -/
theorem delta_ne_zero : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have := congrArg (eval₂ (Int.castRingHom ℤ) 1) h
  simp at this

/-- On a non-empty diagram `δ` times the bracket is the state sum in which every circle counts. -/
theorem delta_mul {D : PD} (h : IsNonempty D) :
    (-T 2 - T (-2)) * unitCircleBracket D =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  have hT : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  have hδ : (-T 1 ^ 2 - T (-1) ^ 2 : ℤ[T;T⁻¹]) = -T 2 - T (-2) := by
    rw [T_pow, T_pow]
    norm_num
  rw [← bracketSum_eq_stateSum, unitCircleBracket_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hT, IsUnit.unit_spec, hδ, mul_left_comm, ← pow_succ',
    Nat.sub_add_cancel (h.one_le_numCircles s)]

/-- The bracket is an invariant of regular isotopy: it is not changed by the second and the third
Reidemeister move. -/
theorem eq_of_isOmega2_or_isOmega3 {D D' : PD} (hD : IsNonempty D) (hD' : IsNonempty D')
    (h : D.IsOmega2 D' ∨ D.IsOmega3 D') : unitCircleBracket D = unitCircleBracket D' := by
  refine mul_left_cancel₀ delta_ne_zero ?_
  rw [delta_mul hD, delta_mul hD']
  exact h.elim (fun h => (stateSum_of_isOmega2 h).symm) fun h => (stateSum_of_isOmega3 h).symm

/-- **The rules determine the bracket.** A function on diagrams is the bracket on all non-empty
diagrams exactly when it is `1` on a circle, a disjoint circle multiplies it by `-A² - A⁻²`, and at
every crossing it is `A` times its value at the `A`-smoothing plus `A⁻¹` times its value at the
`B`-smoothing. -/
theorem forall_eq_iff (B : PD → ℤ[T;T⁻¹]) :
    (∀ D, IsNonempty D → B D = unitCircleBracket D) ↔
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → B D = 1) ∧
      (∀ D, IsNonempty D → B D.addLoop = (-T 2 - T (-2)) * B D) ∧
      ∀ (D : PD) (c : D.Crossing),
        B D = T 1 * B (D.resolve c false) + T (-1) * B (D.resolve c true) := by
  refine ⟨fun h => ⟨fun D h0 h1 => ?_, fun D hD => ?_, fun D c => ?_⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
  · rw [h D (Or.inr (by omega)), unitCircleBracket_circle h0 h1]
  · rw [h D hD, h D.addLoop (Or.inr (Nat.succ_pos _)), unitCircleBracket_addLoop hD]
  · rw [h D (Or.inl c.pos), h _ (isNonempty_resolve D c false), h _ (isNonempty_resolve D c true)]
    exact unitCircleBracket_resolve D c
  · suffices ∀ n (D : PD), D.numCrossings = n → IsNonempty D → B D = unitCircleBracket D from
      fun D hD => this _ D rfl hD
    intro n
    induction n with
    | zero =>
      intro D h0 hD
      obtain ⟨k, hk⟩ : ∃ k, D.loops = k + 1 := ⟨D.loops - 1, by unfold IsNonempty at hD; omega⟩
      induction k generalizing D with
      | zero => rw [h1 D h0 hk, unitCircleBracket_circle h0 hk]
      | succ k ih =>
        let D₀ : PD := { D with loops := k + 1 }
        have hD₀ : IsNonempty D₀ := Or.inr (Nat.succ_pos k)
        have e : D = D₀.addLoop := by
          cases D
          subst hk
          rfl
        rw [e, h2 D₀ hD₀, unitCircleBracket_addLoop hD₀, ih D₀ h0 hD₀ rfl]
    | succ n ih =>
      intro D hn _
      let c : D.Crossing := ⟨0, by omega⟩
      have hr (b) : (D.resolve c b).numCrossings = n := by
        show D.numCrossings - 1 = n
        omega
      rw [h3 D c, ih _ (hr false) (isNonempty_resolve D c false),
        ih _ (hr true) (isNonempty_resolve D c true)]
      exact (unitCircleBracket_resolve D c).symm

end Checks.UnitCircleBracket

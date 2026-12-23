import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.SkeinModels

/-!
# The Jones polynomial from the rules of the Kauffman bracket

The library defines the Jones polynomial by one state sum.  The sources define the Kauffman
bracket of an unoriented diagram by three rules, one for a crossing, one for an added circle and
one for the empty diagram, and the Jones polynomial as a multiple of the bracket.  This file
proves that the three rules have exactly one solution and that the library's polynomial is the
multiple of this solution that the sources prescribe.

* `existsUnique_bracket`: there is exactly one function with the three rules.
* `delta_mul_jones`: with `t ^ (1 / 2) = A ^ (-2)`, the Jones polynomial times `-A ^ 2 - A ^ (-2)`
  is `(-A ^ 3) ^ (-w)` times the bracket.
* `eq_jones_of_skein`: the skein relation and the value on the unknot determine the Jones
  polynomial among the functions invariant under the Reidemeister moves.
-/

open Diagram LaurentPolynomial LinkPoly

namespace Checks.LinkPoly

variable {R : Type*} [CommRing R]

/-- A function on diagrams that obeys the three rules of the Kauffman bracket at a unit `A` of a
commutative ring is the state sum of the library. -/
theorem eq_bracketAt_of_rules (A : Rˣ) (br : PD → R)
    (hres : ∀ (D : PD) (c : D.Crossing),
      br D = A * br (D.resolve c false) + ((A⁻¹ : Rˣ) : R) * br (D.resolve c true))
    (hloop : ∀ D : PD, br D.addLoop = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * br D)
    (hempty : ∀ D : PD, D.numCrossings = 0 → D.loops = 0 → br D = 1) (D : PD) :
    br D = bracketAt A D := by
  induction hn : D.numCrossings generalizing D with
  | zero =>
    have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
    have hU : Unique D.State := Pi.uniqueOfIsEmpty _
    have hb : bracketAt A D = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.loops := by
      unfold bracketAt
      rw [Fintype.sum_unique, numCircles_of_numCrossings_eq_zero D hn]
      simp
    rw [hb]
    clear hb
    induction hl : D.loops generalizing D with
    | zero => rw [hempty D hn hl, pow_zero]
    | succ l ih =>
      have hD : D = PD.addLoop { D with loops := l } := by
        unfold PD.addLoop
        rw [← hl]
      rw [hD, hloop, ih { D with loops := l } hn hE hU rfl]
      exact (pow_succ' _ l).symm
  | succ n ih =>
    have h0 : 0 < D.numCrossings := by omega
    have hr : ∀ b, (D.resolve ⟨0, h0⟩ b).numCrossings = n := fun b => by
      show D.numCrossings - 1 = n
      omega
    rw [hres D ⟨0, h0⟩, ih _ (hr false), ih _ (hr true)]
    exact (D.sum_state_resolve (A : R) ((A⁻¹ : Rˣ) : R)
      (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k) ⟨0, h0⟩).symm

/-- The state sum of the library obeys the three rules of the Kauffman bracket. -/
theorem bracketAt_rules (A : Rˣ) :
    (∀ (D : PD) (c : D.Crossing), bracketAt A D =
      A * bracketAt A (D.resolve c false) + ((A⁻¹ : Rˣ) : R) * bracketAt A (D.resolve c true)) ∧
    (∀ D : PD, bracketAt A D.addLoop = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * bracketAt A D) ∧
    ∀ D : PD, D.numCrossings = 0 → D.loops = 0 → bracketAt A D = 1 := by
  refine ⟨fun D c => D.sum_state_resolve (A : R) ((A⁻¹ : Rˣ) : R)
    (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k) c, fun D => ?_, fun D hn hl => ?_⟩
  · unfold PD.addLoop bracketAt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc : PD.numCircles { D with loops := D.loops + 1 } s = D.numCircles s + 1 := rfl
    rw [hc, pow_succ]
    ring
  · have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
    have hU : Unique D.State := Pi.uniqueOfIsEmpty _
    unfold bracketAt
    rw [Fintype.sum_unique, numCircles_of_numCrossings_eq_zero D hn, hl]
    simp

/-- **The Kauffman bracket.**  There is exactly one function on link diagrams with values in the
Laurent polynomials in `A` that is `1` on the empty diagram, is multiplied by `-A ^ 2 - A ^ (-2)`
when a disjoint circle is added, and at each crossing is `A` times its value on the diagram with
the `A`-smoothing plus `A ^ (-1)` times its value on the diagram with the `B`-smoothing. -/
theorem existsUnique_bracket :
    ∃! br : PD → ℤ[T;T⁻¹],
      (∀ (D : PD) (c : D.Crossing),
        br D = T 1 * br (D.resolve c false) + T (-1) * br (D.resolve c true)) ∧
      (∀ D : PD, br D.addLoop = (-T 2 - T (-2)) * br D) ∧
      ∀ D : PD, D.numCrossings = 0 → D.loops = 0 → br D = 1 := by
  have h1 : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have h2 : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [h1, ← T_add]
    simp
  have h3 : (-T 1 ^ 2 - T (-1) ^ 2 : ℤ[T;T⁻¹]) = -T 2 - T (-2) := by
    rw [T_pow, T_pow]
    norm_num
  have key := bracketAt_rules (isUnit_T (R := ℤ) 1).unit
  rw [h1, h2, h3] at key
  refine ⟨bracketAt (isUnit_T (R := ℤ) 1).unit, key, fun br h => funext fun D => ?_⟩
  refine eq_bracketAt_of_rules (isUnit_T (R := ℤ) 1).unit br ?_ ?_ h.2.2 D
  · rw [h1, h2]
    exact h.1
  · rw [h1, h2, h3]
    exact h.2.1

/-- **The Jones polynomial from the bracket.**  Let `br` obey the three rules of the Kauffman
bracket.  For an oriented diagram with writhe `w` and at least one component, the Jones polynomial
with `A ^ (-2)` put for its variable `t ^ (1 / 2)`, multiplied by `-A ^ 2 - A ^ (-2)`, is
`(-A ^ 3) ^ (-w)` times the bracket. -/
theorem delta_mul_jones (br : PD → ℤ[T;T⁻¹])
    (hres : ∀ (D : PD) (c : D.Crossing),
      br D = T 1 * br (D.resolve c false) + T (-1) * br (D.resolve c true))
    (hloop : ∀ D : PD, br D.addLoop = (-T 2 - T (-2)) * br D)
    (hempty : ∀ D : PD, D.numCrossings = 0 → D.loops = 0 → br D = 1)
    (D : PD) (o : D.Orientation) (hD : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
      (((-(isUnit_T (R := ℤ) 3).unit) ^ (-D.writhe o) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * br D := by
  set A : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit with hA
  have h1 : (A : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have h2 : ((A⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [h1, ← T_add]
    simp
  have h3 : (-T 1 ^ 2 - T (-1) ^ 2 : ℤ[T;T⁻¹]) = -T 2 - T (-2) := by
    rw [T_pow, T_pow]
    norm_num
  have hbr : br D = bracketAt A D := by
    refine eq_bracketAt_of_rules A br ?_ ?_ hempty D
    · rw [h1, h2]
      exact hres
    · rw [h1, h2, h3]
      exact hloop
  have hu : (isUnit_T (R := ℤ) 3).unit = A ^ 3 := by
    ext
    rw [IsUnit.unit_spec, Units.val_pow_eq_pow_val, h1, T_pow]
    norm_num
  have hj : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
      jonesAt (A⁻¹ ^ 2) D o := by
    rw [jones, map_jonesAt]
    congr 1
    ext
    simp [h2, T_pow]
  rw [hj, jonesAt_eq_zpow_mul_normBracket, hu, hbr, ← delta_mul_normBracket A D hD, h1, h2, h3]
  ring

/-- **The skein relation determines the Jones polynomial.**  Let `P` be a function on oriented
diagrams that does not change under relabellings and oriented Reidemeister moves, is `1` on the
round circle and satisfies `t⁻¹ P(L₊) - t P(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) P(L₀)`.  Then `P` is
the Jones polynomial on every diagram with at least one component. -/
theorem eq_jones_of_skein (P : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹])
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedReidemeisterMove τ D D') →
        P D = P D')
    (hone : ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → P D = 1)
    (hskein : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, PD.IsSkeinTriple Dp Dm D0 →
      T (-2) * P Dp - T 2 * P Dm = (T 1 - T (-1)) * P D0)
    (D : PD) (o : D.Orientation) (hD : 0 < D.numCrossings + D.loops) : P ⟨D, o⟩ = jones D o := by
  set x : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit with hx
  have h1 : (x : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have h2 : ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [h1, ← T_add]
    simp
  have hz : IsLeftRegular ((x : ℤ[T;T⁻¹]) - ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) := by
    rw [h1, h2]
    refine (IsRegular.of_ne_zero fun h => ?_).left
    have h3 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
    rw [map_sub, eval₂_T, eval₂_T, map_zero] at h3
    norm_num at h3
  refine IsHomflyPT.eq_of_isPlanar hz (a := (x ^ 2)⁻¹)
    ⟨fun X Y _ _ h => hinv X Y h, hone, fun Dp Dm D0 _ h => ?_⟩ (isHomflyPT_jonesAt x) D o
    D.isPlanar hD
  have h := hskein Dp Dm D0 h
  rw [inv_inv, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h1, h2, T_pow, T_pow]
  simpa using h

end Checks.LinkPoly

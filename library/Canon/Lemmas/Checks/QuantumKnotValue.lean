/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ColoredJones.JonesPolynomial
import Canon.Lemmas.FurtherNotions.ColouredJones.LinkValue
import Canon.Lemmas.QuantumInvariant.KnotValueUnique

/-!
# The quantum invariant of a knot for `sl₂` is its Jones polynomial

The page computes the quantum invariant of the left trefoil for the standard representation of
`sl₂`, divides by the value `q ^ (1 / 2) + q ^ (-1 / 2)` of the unknot and finds the Jones
polynomial after the substitution `q = t⁻¹`.  We prove this for every knot.

## Main results

* `Checks.QuantumKnotValue.isKnotValue_iff_eq_eval₂`: the quantum invariant of a knot for an
  irreducible representation of `sl₂` is its coloured Jones polynomial.
* `Checks.QuantumKnotValue.isKnotValue_iff_eq_jones`: for the standard representation it is
  `(v + v⁻¹) V(q⁻¹)`, where `V` is the Jones polynomial, `v = s ^ 2` and `q = v ^ 2`.

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §2.6
-/

open LaurentPolynomial QuantumGroup QuantumInvariant CartanDatum ColoredJones
open scoped Manifold

namespace Checks.QuantumKnotValue

variable {κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Type*} [Field F] {s : Fˣ}

/-- The quantum invariant of a knot for the irreducible representation of dimension `n + 1` of
`sl₂` is the value at `s` of the coloured Jones function of the knot at `n + 1`. -/
theorem isKnotValue_iff_eq_eval₂ {J : ℤ → ℤ[T;T⁻¹]} (hJ : IsJonesFunction κ.toSphere J)
    (hs : ¬ IsOfFinOrder s) (n : ℕ) (x : F) :
    IsKnotValue (typeA 1) s (fun _ => (n : ℤ)) κ x ↔
      x = eval₂ (Int.castRingHom F) s (J (n + 1)) := by
  have h : IsKnotValue (typeA 1) s (fun _ => (n : ℤ)) κ
      (eval₂ (Int.castRingHom F) s (J (n + 1))) :=
    ⟨⟨κ.toSphere, fun _ => 0⟩, _, Knot.Link.IsotopicB.refl _,
      (FurtherNotions.ColouredJones.isLinkValue_iff_eq_eval₂ hJ hs n _).2 rfl, by
        simp [IsKnotValue.deframe]⟩
  exact ⟨fun hx => IsKnotValue.unique _ _ _ hx h, fun hx => hx ▸ h⟩

/-- **The Jones polynomial.**  Let `P` be an oriented diagram of the knot `κ`.  The quantum
invariant of `κ` for the standard representation of `sl₂` is `v + v⁻¹` times the Jones polynomial
of `P` at `t = q⁻¹`; the variable `T` of the Jones polynomial stands for `t ^ (1 / 2)`. -/
theorem isKnotValue_iff_eq_jones {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o κ.toSphere) (hs : ¬ IsOfFinOrder s) (x : F) :
    IsKnotValue (typeA 1) s (fun _ => 1) κ x ↔
      x = ((s : F) ^ 2 + (s : F)⁻¹ ^ 2) *
        eval₂ (Int.castRingHom F) (s ^ 2)⁻¹ (LinkPoly.jones P o) := by
  obtain ⟨κ₁, h₁, hbr⟩ := κ.exists_isotopic_braided
  obtain ⟨m, β, w, L, -, hL, hiso⟩ := Braid.IsBraided.exists_isClosure (K := κ₁) hbr
  have hJ : IsJonesFunction κ.toSphere (wordFunction ℤ m w) :=
    ⟨L, m, w, (h₁.trans hiso.symm).toSphere, hL, rfl⟩
  have h₂ : ∀ p : ℤ[T;T⁻¹], eval₂ (Int.castRingHom F) s
      (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit p) =
      eval₂ (Int.castRingHom F) (s ^ 2)⁻¹ p := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [eval₂_C_mul_T, eval₂_C_mul_T, LinkPoly.val_unit_T_zpow, map_mul, eval₂_T, eq_intCast,
        map_intCast, eq_intCast, inv_zpow', zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      congr 3
      ring
  have h := isKnotValue_iff_eq_eval₂ hJ hs 1 x
  rw [show ((1 : ℕ) : ℤ) + 1 = 2 from rfl, hJ.apply_two hP, map_mul, map_add, eval₂_T, eval₂_T,
    h₂] at h
  exact h.trans (by simp)

end Checks.QuantumKnotValue

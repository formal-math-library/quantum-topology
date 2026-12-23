/-
The full complex of a knot complex, entry by entry.
-/
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.SURG.ColumnComplex

/-!
# The full complex of a knot complex, entry by entry

The full complex of a knot complex `C` has the properties that the lemmas on hooks ask of a
differential: it does not raise either level, commutes with the translation by `U` and lowers the
Maslov grading by one.  Its line `i = 0` is the complex at `U = 0`.

## Main results

* `FloerAnalysis.infinityDifferential_single_self`, `FloerAnalysis.columnDifferential_eq`.
-/

namespace FloerAnalysis

open HeegaardFloer KnotFloer Finsupp Module

variable {G : Type*} (C : KnotComplex G)

/-- The differential of the full complex raises neither level. -/
theorem infinityDifferential_le (p q : G × ℤ)
    (h : infinityDifferential C.differential (single p 1) q ≠ 0) :
    q.2 ≤ p.2 ∧ q.2 + C.alexander q.1 ≤ p.2 + C.alexander p.1 :=
  Prod.mk_le_mk.1 (C.mem_support_infinityDifferential (mem_support_iff.2 h)).1

/-- The differential of the full complex lowers the Maslov grading by one. -/
theorem infinityDifferential_grading (p q : G × ℤ)
    (h : infinityDifferential C.differential (single p 1) q ≠ 0) :
    C.maslov q.1 + 2 * q.2 = C.maslov p.1 + 2 * p.2 - 1 :=
  (C.mem_support_infinityDifferential (mem_support_iff.2 h)).2

/-- The differential of the full complex commutes with the translation of both levels by one. -/
theorem infinityDifferential_translate (x y : G) (a b : ℤ) :
    infinityDifferential C.differential (single (x, a + 1) 1) (y, b + 1) =
      infinityDifferential C.differential (single (x, a) 1) (y, b) := by
  have h := LinearMap.congr_fun (C.infinityShift_comp_infinityDifferential 1) (single (x, a + 1) 1)
  simp only [LinearMap.comp_apply, infinityShift, lmapDomain_apply, mapDomain_single,
    add_sub_cancel_right] at h
  rw [← h]
  conv_rhs => rw [show (y, b) = ((y, b + 1).1, (y, b + 1).2 - 1) by simp]
  exact (mapDomain_apply (fun p q hpq => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    exact Prod.ext h1 (sub_left_injective h2)) _ _).symm

/-- The entries at one place are those of the complex at `U = 0`. -/
theorem infinityDifferential_single_self (x y : G) (a : ℤ) :
    infinityDifferential C.differential (single (x, a) 1) (y, a) =
      constantPart C.differential (single x 1) y := by
  classical
  rw [infinityDifferential_single, constantPart_single]
  generalize C.differential (single (x, a).1 1) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [map_add, hu, hw]
  | single z f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [toInfinity_single_monomial]
      rcases em (m = 0) with rfl | h0
      · by_cases h : z = y <;> simp [constantTerms, h]
      · have h1 : (y, a) ≠ (z, a - (m 0 : ℤ)) := fun e => h0 <| Finsupp.ext fun i => by
          have := (Prod.ext_iff.1 e).2
          simp only at this
          rw [Subsingleton.elim i 0, Finsupp.zero_apply]
          omega
        simp [constantTerms, h1, h0, MvPolynomial.constantCoeff_monomial]
    | add f g hf hg => simp only [single_add, map_add, Finsupp.add_apply, hf, hg]

variable {G : Type} (C : KnotComplex G)

/-- The line `i = 0` of the full complex is the complex at `U = 0`. -/
theorem columnDifferential_eq :
    Surgery.columnDifferential (infinityDifferential C.differential) =
      constantPart C.differential :=
  Counts.ext_entries fun x y => by
    rw [Surgery.columnDifferential_single, infinityDifferential_single_self]

end FloerAnalysis

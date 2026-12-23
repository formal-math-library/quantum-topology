import Canon.GroupTheory.Coxeter.AffineWeyl
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace AffineWeyl.Widening.LongestCosetRep

open DihedralGroup

/-- The standard Coxeter system of the infinite dihedral group `U₂`.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).

Catalogue: rt-def-notation-wc-order-relation-w-w. -/
abbrev csU2 : CoxeterSystem CoxeterMatrix.infiniteDihedral CoxeterMatrix.infiniteDihedral.Group :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem

/-- `U₂` acting on the line: `sᵢ ↦ sr i` in `DihedralGroup 0`.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).

Catalogue: rt-def-notation-wc-order-relation-w-w. -/
def realisationU2 : CoxeterMatrix.infiniteDihedral.Group →* DihedralGroup 0 :=
  csU2.lift ⟨fun i => sr ((i : ℕ) : ZMod 0), by
    intro i i'
    fin_cases i <;> fin_cases i' <;>
      simp [CoxeterMatrix.infiniteDihedral, sr_mul_sr]⟩

/-- The realisation sends `sᵢ` to `sr i`.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).

Catalogue: rt-def-notation-wc-order-relation-w-w. -/
@[simp] theorem realisationU2_simple (i : Fin 2) :
    realisationU2 (csU2.simple i) = sr ((i : ℕ) : ZMod 0) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- `s₀ s₁` has infinite order in `U₂`.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).

Catalogue: rt-def-notation-wc-order-relation-w-w. -/
theorem orderOf_simple_mul_simple : orderOf (csU2.simple 0 * csU2.simple 1) = 0 := by
  have h := orderOf_map_dvd realisationU2 (csU2.simple 0 * csU2.simple 1)
  simp only [map_mul, realisationU2_simple, sr_mul_sr] at h
  simpa [orderOf_r_one] using h

/-- The source's assumption fails: `U₂` is not finite.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).
Catalogue: rt-def-notation-wc-order-relation-w-w. -/
theorem not_finite_U2 : ¬ Finite CoxeterMatrix.infiniteDihedral.Group := by
  intro h
  have hpos := orderOf_pos (csU2.simple 0 * csU2.simple 1)
  rw [orderOf_simple_mul_simple] at hpos
  exact lt_irrefl 0 hpos

/-- In `W_∅\W` two elements with the same coset are equal.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).

Catalogue: rt-def-notation-wc-order-relation-w-w. -/
theorem eq_of_mk_eq_mk_empty {u v : CoxeterMatrix.infiniteDihedral.Group}
    (h : (Quotient.mk _ u : Quotient (QuotientGroup.rightRel (csU2.parabolicSubgroup ∅))) =
      Quotient.mk _ v) : u = v := by
  have h' := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  have hbot : csU2.parabolicSubgroup ∅ = ⊥ := by
    rw [CoxeterSystem.parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]
  rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at h'
  exact h'.symm

/-- In `U₂` at `Θ = ∅`: `w_C = v` for `C = W_∅ v` (one-element cosets; longest not told from
shortest).
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).
Catalogue: rt-def-notation-wc-order-relation-w-w. -/
theorem longestCosetRep_empty (v : CoxeterMatrix.infiniteDihedral.Group) :
    csU2.longestCosetRep ∅ (Quotient.mk _ v) = v := by
  unfold CoxeterSystem.longestCosetRep
  split_ifs with h
  · exact eq_of_mk_eq_mk_empty h.choose_spec.1
  · exact (h ⟨v, rfl, fun u hu ↦ by rw [eq_of_mk_eq_mk_empty hu]⟩).elim

/-- The coset order evaluated in the infinite `U₂`: for `Θ = ∅` it is the Bruhat order.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).
Catalogue: rt-def-notation-wc-order-relation-w-w. -/
theorem cosetBruhatLE_empty (v w : CoxeterMatrix.infiniteDihedral.Group) :
    csU2.CosetBruhatLE ∅ (Quotient.mk _ v) (Quotient.mk _ w) ↔ csU2.BruhatLE v w := by
  rw [CoxeterSystem.CosetBruhatLE, longestCosetRep_empty, longestCosetRep_empty]

end AffineWeyl.Widening.LongestCosetRep

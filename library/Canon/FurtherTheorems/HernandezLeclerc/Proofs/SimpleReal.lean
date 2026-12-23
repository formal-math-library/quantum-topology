/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.HernandezLeclerc.Proofs.Isomorphism
import Canon.QuantumGroup.HernandezLeclerc.Proofs.SimpleClasses

/-!
# The simple objects of `C_1` are real

When the classes of the simple objects are the images of the cluster monomials, the square of a
simple object is simple, since the square of a cluster monomial is one.

## Main statements

* `FurtherTheorems.HernandezLeclerc.isRealSimple_of_image_clusterMonomials`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclerc

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine Cluster SkewSymmetrizableSeed
  Finset

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

/-- When the classes of the simple objects are the images of the cluster monomials, the simple
objects are real. -/
theorem isRealSimple_of_image_clusterMonomials (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {B : Matrix (Fin (n + n)) (mutableLabels n) ℤ} {p : TypeOneModule C q → Prop}
    {Φ : clusterSubring ((indeterminates (n := n)), B) →+ RepGroup C q}
    (hΦ : IsClassRingIso C q p Φ)
    (hmon : Φ '' {a | (a : DoubledField n) ∈ clusterMonomials ((indeterminates (n := n)), B)} =
      RepGroup.of C q '' {V | p V ∧ IsSimpleModule (QuantumGroup.QuantumAffine C q) V})
    {V : TypeOneModule C q} (hV : p V)
    (hs : IsSimpleModule (QuantumGroup.QuantumAffine C q) V) : IsRealSimple C q V := by
  classical
  obtain ⟨φ, hφ, -⟩ := exists_injective_addMonoidHom_qCharacter C q hfin hq
  obtain ⟨-, -, -, htens, hmul⟩ := hΦ
  refine ⟨hs, let ⟨U, hU, _⟩ := htens V V hV hV; ⟨U, hU⟩, fun U hU => ?_⟩
  obtain ⟨a, ⟨T, hT, c, hc⟩, ha⟩ := hmon.ge ⟨V, ⟨hV, hs⟩, rfl⟩
  obtain ⟨W, ⟨-, hW⟩, hWa⟩ := hmon.le ⟨a * a, ⟨T, hT, fun u => c u + c u, by
    rw [Subring.coe_mul, ← hc, ← prod_mul_distrib]
    exact prod_congr rfl fun u _ => pow_add _ _ _⟩, rfl⟩
  rw [hmul a a V V U hV hV hU ha ha] at hWa
  obtain ⟨e⟩ := nonempty_equiv_of_qCharacter_eq hfin hq U W (by rw [← hφ, ← hφ, hWa])
  exact IsSimpleModule.congr e

end FurtherTheorems.HernandezLeclerc

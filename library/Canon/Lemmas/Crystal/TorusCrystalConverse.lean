/-
From the crystal of `V(λ)` back to the crystal of its root lattice form.
-/
import Canon.Lemmas.Crystal.TorusCrystal

/-!
# From the crystal of `V(λ)` to the crystal of its root lattice form

The lattice and the crystal of `QuantumGroup.IntegrableModule W lam hlam` are those of the root
lattice form `QuantumGroup.IntegrableModule.RootForm C n` with `n i = ⟨h_i, lam⟩`
(`QuantumGroup.IntegrableModule.crystal_induction` carries a property from the root lattice form
to `V(lam)`).  Here is the other direction: a property of the lattice and the crystal of `V(lam)`
holds for those of the root lattice form.
-/

namespace QuantumGroup

namespace IntegrableModule

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- A property of a lattice and a set of classes modulo `q` that holds for the crystal lattice
and the crystal of `V(lam)` holds for those of the root lattice form. -/
theorem crystal_induction_rootForm
    {motive : ∀ L : Submodule Crystal.regularAtZero (IntegrableModule W lam hlam),
      Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) → Prop}
    (h : motive (crystalLattice W lam hlam) (crystal W lam hlam)) :
    motive (RootForm.crystalLattice C (labels W lam)) (RootForm.crystal C (labels W lam)) := by
  unfold crystal crystalLattice at h
  rw [kashiwaraF_eq] at h
  exact h

end IntegrableModule

end QuantumGroup

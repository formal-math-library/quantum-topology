/-
The crystal lattice and the crystal of `V(λ)`, compared with those of its root lattice form.
-/
import Canon.Crystal.HighestWeight
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.TorusKashiwara

/-!
# The crystal of `V(λ)` and the crystal of its root lattice form

The crystal lattice `QuantumGroup.IntegrableModule.crystalLattice W lam hlam` and the crystal
`QuantumGroup.IntegrableModule.crystal W lam hlam` of the module `V(lam)` over the quantum group
with the torus `q ^ h`, `h` in the dual of the weight lattice, are defined with Kashiwara's
operators of that module.  These are the operators of the root lattice form
(`QuantumGroup.IntegrableModule.kashiwaraF_eq`), so the lattice and the crystal are those of the
root lattice form, for which the lemmas of the library are proved.

## Main results

* `QuantumGroup.IntegrableModule.crystalLattice_eq`: the two lattices are equal.
* `QuantumGroup.IntegrableModule.crystal_induction`: a property of a lattice with a set of
  classes passes from the root lattice form to `V(lam)`.
* `QuantumGroup.IntegrableModule.mk_mem_crystal_iff`: membership in the crystal, read in the
  quotient of the whole space by `q L`.
-/

namespace QuantumGroup

namespace IntegrableModule

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The crystal lattice of `V(lam)` is the crystal lattice of its root lattice form. -/
theorem crystalLattice_eq :
    crystalLattice W lam hlam = RootForm.crystalLattice C (labels W lam) := by
  unfold crystalLattice
  rw [kashiwaraF_eq]
  rfl

/-- A property of a lattice and a set of classes modulo `q` that holds for the crystal lattice
and the crystal of the root lattice form holds for those of `V(lam)`. -/
theorem crystal_induction
    {motive : ∀ L : Submodule Crystal.regularAtZero (IntegrableModule W lam hlam),
      Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) → Prop}
    (h : motive (RootForm.crystalLattice C (labels W lam)) (RootForm.crystal C (labels W lam))) :
    motive (crystalLattice W lam hlam) (crystal W lam hlam) := by
  unfold crystal crystalLattice
  rw [kashiwaraF_eq]
  exact h

/-- The class in `L(lam) / q L(lam)` of a vector of `L(lam)` belongs to `B(lam)` exactly when its
class in the quotient of the whole space by `q L(lam)` belongs to the image of the crystal of the
root lattice form. -/
theorem mk_mem_crystal_iff (x : crystalLattice W lam hlam) :
    Submodule.Quotient.mk x ∈ crystal W lam hlam ↔
      (Submodule.Quotient.mk (x : IntegrableModule W lam hlam) :
        RootForm C (labels W lam) ⧸
          (RatFunc.X : RatFunc ℚ) • RootForm.crystalLattice C (labels W lam)) ∈
        RootForm.crystalImage C (labels W lam) :=
  crystal_induction W lam hlam
    (motive := fun L B => ∀ x : L, Submodule.Quotient.mk x ∈ B ↔
      (Submodule.Quotient.mk (x : IntegrableModule W lam hlam) :
        RootForm C (labels W lam) ⧸
          (RatFunc.X : RatFunc ℚ) • RootForm.crystalLattice C (labels W lam)) ∈
        RootForm.crystalImage C (labels W lam))
    (RootForm.mk_mem_crystal_iff C (labels W lam)) x

/-- Two vectors of `L(lam)` have the same class in `L(lam) / q L(lam)` exactly when they have
the same class in the quotient of the whole space by `q L` of the root lattice form. -/
theorem mk_eq_mk_iff (x y : crystalLattice W lam hlam) :
    (Submodule.Quotient.mk x : ↥(crystalLattice W lam hlam) ⧸
        Submodule.comap (crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) = Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk (x : IntegrableModule W lam hlam) :
        RootForm C (labels W lam) ⧸
          (RatFunc.X : RatFunc ℚ) • RootForm.crystalLattice C (labels W lam)) =
        Submodule.Quotient.mk (y : IntegrableModule W lam hlam) :=
  crystal_induction W lam hlam
    (motive := fun L _ => ∀ x y : L,
      (Submodule.Quotient.mk x : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
          Submodule.Quotient.mk y ↔
        (Submodule.Quotient.mk (x : IntegrableModule W lam hlam) :
          RootForm C (labels W lam) ⧸
            (RatFunc.X : RatFunc ℚ) • RootForm.crystalLattice C (labels W lam)) =
          Submodule.Quotient.mk (y : IntegrableModule W lam hlam))
    (fun x y => Crystal.mk_eq_mk_iff x y) x y

/-- A vector of `L(lam)` has the class zero in `L(lam) / q L(lam)` exactly when it has the class
zero in the quotient of the whole space by `q L` of the root lattice form. -/
theorem mk_eq_zero_iff (x : crystalLattice W lam hlam) :
    (Submodule.Quotient.mk x : ↥(crystalLattice W lam hlam) ⧸
        Submodule.comap (crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) = 0 ↔
      (Submodule.Quotient.mk (x : IntegrableModule W lam hlam) :
        RootForm C (labels W lam) ⧸
          (RatFunc.X : RatFunc ℚ) • RootForm.crystalLattice C (labels W lam)) = 0 :=
  crystal_induction W lam hlam
    (motive := fun L _ => ∀ x : L,
      (Submodule.Quotient.mk x : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
          0 ↔
        (Submodule.Quotient.mk (x : IntegrableModule W lam hlam) :
          RootForm C (labels W lam) ⧸
            (RatFunc.X : RatFunc ℚ) • RootForm.crystalLattice C (labels W lam)) = 0)
    (fun x => Crystal.mk_eq_zero_iff x) x

end IntegrableModule

end QuantumGroup

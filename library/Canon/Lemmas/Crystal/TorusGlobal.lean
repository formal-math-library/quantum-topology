/-
The global basis and the canonical basis of `V(λ)`, compared with those of its root lattice form.
-/
import Canon.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.RootFormGlobal
import Canon.Lemmas.Crystal.TorusCrystal

/-!
# The global basis of `V(λ)` and the global basis of its root lattice form

The lower global basis `QuantumGroup.IntegrableModule.globalBasis W lam hlam` of the module
`V(lam)` over the quantum group with the torus `q ^ h`, `h` in the dual of the weight lattice, is
defined with the crystal lattice and the crystal of that module.  These are the lattice and the
crystal of the root lattice form, and the bar involution and the form over `ℚ[q, q⁻¹]` are the
same by definition; so the global basis and the canonical basis are those of the root lattice
form, for which the lemmas of the library are proved.

## Main results

* `QuantumGroup.IntegrableModule.globalBasis_eq`: the two global bases are the same set.
* `QuantumGroup.IntegrableModule.canonicalBasis_eq`: the two canonical bases are the same set.
-/

namespace QuantumGroup

namespace IntegrableModule

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The lower global basis of `V(lam)` is the lower global basis of its root lattice form. -/
theorem globalBasis_eq :
    globalBasis W lam hlam = RootForm.globalBasis C (labels W lam) :=
  Set.ext fun G => crystal_induction W lam hlam
    (motive := fun L B => ∀ G : IntegrableModule W lam hlam,
      (G ∈ rationalForm W lam hlam ∧ G ∈ L ∧ bar W lam hlam G = G ∧
        ∃ x : L, (x : IntegrableModule W lam hlam) = G ∧ Submodule.Quotient.mk x ∈ B) ↔
      G ∈ RootForm.globalBasis C (labels W lam))
    (fun _ => Iff.rfl) G

/-- The canonical basis of `V(lam)` is the canonical basis of its root lattice form. -/
theorem canonicalBasis_eq :
    canonicalBasis W lam hlam = RootForm.canonicalBasis C (labels W lam) :=
  rfl

end IntegrableModule

end QuantumGroup

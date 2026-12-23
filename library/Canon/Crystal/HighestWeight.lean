/-
The crystal lattice and the crystal of an integrable highest weight module.
-/
import Canon.Crystal.Lattice
import Canon.Crystal.KashiwaraModule
import Canon.QuantumGroup.IntegrableModule
import Canon.Lemmas.Crystal.RootFormCrystal

/-!
# The crystal `B(λ)`

Let `C` be a Cartan datum, `W` a weight lattice for `C` on `P` and `lam` a dominant weight.  The
integrable highest weight module `V(lam) = QuantumGroup.IntegrableModule W lam hlam` over `ℚ(q)`,
a module over the quantum group with the torus `q ^ h`, `h` in `P*`, carries Kashiwara's
operators `ẽ_i`, `f̃_i` (`QuantumGroup.Uq.kashiwaraE`, `QuantumGroup.Uq.kashiwaraF`).

## Main definitions

* `QuantumGroup.IntegrableModule.crystalLattice W lam hlam`: the lattice `L(lam)`.
* `QuantumGroup.IntegrableModule.crystal W lam hlam`: the set `B(lam)` of classes in
  `L(lam) / q L(lam)`.
-/

namespace QuantumGroup

namespace IntegrableModule

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The crystal lattice `L(lam)` of the integrable highest weight module `V(lam)`: the submodule
over the ring `A₀` of rational functions regular at `q = 0` spanned by all the vectors
`f̃_{i₁} ⋯ f̃_{iᵣ} u_lam`, `r ≥ 0`, obtained from the highest weight vector by Kashiwara's
operators of `V(lam)`.

See more: kashiwara-saito-geometric-crystal p.4 -/
noncomputable def crystalLattice : Submodule Crystal.regularAtZero (IntegrableModule W lam hlam) :=
  Submodule.span Crystal.regularAtZero
    (Set.range fun l : List I =>
      (l.map (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam))).prod (vector W lam hlam))

/-- The crystal `B(lam)` of the integrable highest weight module `V(lam)`: the set of the nonzero
classes in `L(lam) / q L(lam)` of the vectors `f̃_{i₁} ⋯ f̃_{iᵣ} u_lam`, `r ≥ 0`.

See more: kashiwara-saito-geometric-crystal p.4 -/
def crystal : Set (↥(crystalLattice W lam hlam) ⧸
    Submodule.comap (crystalLattice W lam hlam).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) :=
  {b | b ≠ 0 ∧ ∃ l : List I, ∃ x : crystalLattice W lam hlam,
    (x : IntegrableModule W lam hlam) =
        (l.map (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (IntegrableModule W lam hlam))).prod (vector W lam hlam) ∧
      Submodule.Quotient.mk x = b}

end IntegrableModule

end QuantumGroup

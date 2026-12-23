import Canon.DerivedGeometry.DG.Homology

/-!
# Coherent dg modules

## Main definitions

* `DerivedGeometry.DGModule.HasFiniteHomology M n`: the homology of degree `n` is finitely
  generated over the cycles of degree zero of the algebra.
* `DerivedGeometry.DGModule.IsCoherent M`: homology in finitely many degrees, each finitely
  generated.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : DGModule A)

/-- The homology of `M` in degree `n` is finitely generated over the homology of degree zero of
the algebra: finitely many cycles generate all cycles of degree `n`, up to boundaries, under
multiplication by cycles of degree zero. -/
def HasFiniteHomology (n : ℤ) : Prop :=
  ∃ s : Finset M.carrier, (s : Set M.carrier) ⊆ M.cycles n ∧
    M.cycles n ≤ AddSubgroup.closure
      {y | ∃ a ∈ A.deg 0, A.d a = 0 ∧ ∃ x ∈ s, a • x = y} ⊔ M.boundaries n

/-- A dg module is *coherent* if its homology lives in finitely many degrees and in each degree
is finitely generated over the homology of degree zero of the algebra.

See more: gaitsgory-rozenblyum-vol1 p.217
See more: gaitsgory-recent-progress-bourbaki p.12
Convention: finitely generated stands for coherent; the two agree when the homology of degree zero of the algebra is Noetherian, as it is for algebras almost of finite type. This is the affine case, for any dg algebra in place of the functions on the scheme. -/
def IsCoherent : Prop :=
  (∃ a b : ℤ, ∀ n, n < a ∨ b < n → M.HomologyVanishes n) ∧ ∀ n, M.HasFiniteHomology n

end DerivedGeometry.DGModule

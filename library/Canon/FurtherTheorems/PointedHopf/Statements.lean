/-
Finite generation of the cohomology of the pointed Hopf algebras `u(D, λ, μ)`: statement.
-/
import Canon.FurtherTheorems.PointedHopf.ExtModule
import Canon.FurtherTheorems.PointedHopf
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# Finite generation of the cohomology of pointed Hopf algebras

The cohomology algebra of a finite-dimensional pointed Hopf algebra `u(D, λ, μ)` of Andruskiewitsch
and Schneider is finitely generated, and so is the cohomology of every finitely generated module
over it.
-/

namespace FurtherTheorems.PointedHopf

universe u

open Bialgebra

/-- **Finite generation of the cohomology of `u(D, λ, μ)`.** Let `k` be an algebraically closed
field of characteristic zero, `Γ` a finite abelian group and `D` a datum of finite Cartan type for
`Γ` in which the orders of the scalars `χ_i(g_i)` are odd, and prime to three on components of type
`G₂`. For all linking parameters `λ` and root vector parameters `μ` the algebra `H^•(u(D, λ, μ), k)`
is finitely generated.  For every finitely generated module `M` over `u(D, λ, μ)` the cohomology
`H^•(u(D, λ, μ), M) = Ext^•(k, M)` is a finitely generated module over this algebra.

Catalogue: qt-thm-w-part-etingof-ostrik-finite-generation-1
Convention: the order three at a double bond whose ends have a further neighbour (`B_n`, `C_n` with `n ≥ 3`, `F_4`) is excluded by `h3`: there the statement, read literally, fails: the relations as written define an infinite-dimensional algebra with a cyclic module whose cohomology is not finitely generated. For `B_3`, in the positive part of the quantum group at `q` of order three, let `x_1` send `e_0 ↦ e_1`, `e_5 ↦ e_6`, let `x_2` send `e_1 ↦ e_2`, `e_4 ↦ e_5`, let `x_3` send `e_2 ↦ e_3 ↦ e_4`, `e_5 ↦ e_0`, `e_6 ↦ e_1`, and everything else to zero: the Serre relations hold as `1 + q + q ^ 2 = 0`, all `x_β ^ 3` vanish by degree modulo `α_1 + 2 α_2 + 3 α_3`, but `x_3 x_2 x_3 x_3 x_2 x_1` fixes `e_0`. The additional relations needed are in Angiono, A presentation by generators and relations of Nichols algebras of diagonal type and convex orders on root systems. -/
theorem finiteType_cohomologyAlgebra {k Γ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup Γ] [Finite Γ] {θ : ℕ} (D : FiniteCartanDatum θ Γ k) [D.HasOddOrders]
    (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
      orderOf (D.χ i (D.g i)) ≠ 3)
    (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w)
    (μ : D.RootParameters hw) :
    Algebra.FiniteType k (CohomologyAlgebra k (PointedHopfAlgebra h3 lam μ)) ∧
      ∀ (M : ModuleCat.{u} (PointedHopfAlgebra h3 lam μ))
        [Module.Finite (PointedHopfAlgebra h3 lam μ) M],
        Module.Finite (CohomologyAlgebra k (PointedHopfAlgebra h3 lam μ))ᵐᵒᵖ
          (ExtModule (trivialModule k (PointedHopfAlgebra h3 lam μ)) M) :=
  sorry

end FurtherTheorems.PointedHopf

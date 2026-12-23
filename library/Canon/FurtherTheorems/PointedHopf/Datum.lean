/-
Data of finite Cartan type and their linking parameters.
-/
import Canon.QuantumGroup.Component
import Canon.RootSystem.Semisimple
import Mathlib.Algebra.Field.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# Data of finite Cartan type

A datum of finite Cartan type for an abelian group `Γ` consists of group elements `g_i` and
characters `χ_i` whose values `χ_j(g_i)` are tied to a Cartan matrix of finite type.  Linking
parameters for it are scalars between the components of the Dynkin diagram.  Andruskiewitsch and
Schneider build pointed Hopf algebras from them.

## Main definitions

* `FurtherTheorems.PointedHopf.FiniteCartanDatum`: data of finite Cartan type.
* `FurtherTheorems.PointedHopf.FiniteCartanDatum.LinkingParameters`: linking parameters.
* `FurtherTheorems.PointedHopf.FiniteCartanDatum.HasOddOrders`: the assumptions on the orders of the
  scalars `χ_i(g_i)`.
-/

namespace FurtherTheorems.PointedHopf

/-- A **datum of finite Cartan type** for the abelian group `Γ` over the field `k`: a Cartan matrix
`(a_ij)` of finite type with `θ` rows, group elements `g_i` and characters `χ_i` of `Γ` with
`χ_i(g_i) ≠ 1` and `χ_j(g_i) χ_i(g_j) = χ_i(g_i) ^ a_ij`.

See more: mpsw-cohomology-finite-dimensional p.5
Convention: for any abelian group and any field, where the source has a finite group and an algebraically closed field of characteristic zero; the Cartan matrix is that of a Cartan datum whose symmetrizers are the smallest ones on every component, so the matrix determines them; `θ = 0` is allowed. -/
structure FiniteCartanDatum (θ : ℕ) (Γ k : Type*) [CommGroup Γ] [Field k] extends
    QuantumGroup.CartanDatum (Fin θ) where
  /-- The Cartan matrix is of finite type, and the symmetrizers are the smallest ones. -/
  isSemisimple : toCartanDatum.IsSemisimple
  /-- The group elements `g_i`. -/
  g : Fin θ → Γ
  /-- The characters `χ_i`. -/
  χ : Fin θ → Γ →* kˣ
  /-- The scalar `χ_i(g_i)` is not one. -/
  ne_one : ∀ i, χ i (g i) ≠ 1
  /-- The Cartan condition. -/
  cartan_condition : ∀ i j, χ j (g i) * χ i (g j) = χ i (g i) ^ cartan i j

namespace FiniteCartanDatum

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] (D : FiniteCartanDatum θ Γ k)

/-- **Linking parameters** for a datum of finite Cartan type: a scalar `λ_ij` for every `i < j` in
different components of the Dynkin diagram, with `λ_ij = 0` if `g_i g_j = 1` or `χ_i χ_j ≠ 1`.  For
the other pairs `(i, j)` the scalar is zero.

See more: mpsw-cohomology-finite-dimensional p.6 -/
structure LinkingParameters where
  /-- The scalars `λ_ij`. -/
  scalar : Fin θ → Fin θ → k
  /-- The pairs with a nonzero scalar. -/
  of_ne_zero : ∀ i j, scalar i j ≠ 0 →
    i < j ∧ D.component i ≠ D.component j ∧ D.g i * D.g j ≠ 1 ∧ D.χ i * D.χ j = 1

/-- The **assumptions on the orders** of the scalars `χ_i(g_i)`: they are odd, and prime to three on
the components of type `G₂`.

See more: mpsw-cohomology-finite-dimensional p.6
Convention: the order three at a double bond whose ends have a further neighbour (types `B_n` and `C_n` with `n ≥ 3`, and `F_4`) is allowed here, as in the source; the root vectors exclude it by a hypothesis of their own. -/
class HasOddOrders : Prop where
  /-- The orders are odd. -/
  odd : ∀ i, Odd (orderOf (D.χ i (D.g i)))
  /-- They are prime to three at a triple bond. -/
  coprime_three : ∀ i j, D.cartan i j * D.cartan j i = 3 → (orderOf (D.χ i (D.g i))).Coprime 3

variable {D}

/-- The scalars of vertices in different components are inverse to each other. -/
theorem mul_eq_one {i j : Fin θ} (h : D.component i ≠ D.component j) :
    D.χ j (D.g i) * D.χ i (D.g j) = 1 := by
  rw [D.cartan_condition, D.cartan_eq_zero_of_component_ne h, zpow_zero]

end FiniteCartanDatum

end FurtherTheorems.PointedHopf

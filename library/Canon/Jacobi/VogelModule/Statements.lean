import Canon.Jacobi.VogelRing
import Canon.Jacobi.ConnectedSum

/-!
# `A(∅; ℚ)conn` is an algebra over Vogel's `Λ`
-/

namespace Jacobi

/-- The insertion of an element `u` of Vogel's `Λ` at a trivalent vertex of a connected trivalent
graph `D`, taken modulo AS and IHX, does not depend on the vertex: any two vertices `v`, `v'` of
`D` give the same element. The vertex action of `Λ`, in which `u` is inserted at a trivalent
vertex of a connected graph, is compatible with it: for every trivalent vertex `v` of a connected
graph `D` and every connected `w` on three points, acting by `u` on the graph `D` with `w`
inserted at `v` gives `D` with `u · w` inserted at `v`. The action maps the connected part
`A(∅; ℚ)conn` to itself and is the scalar multiplication of a structure of module over the
commutative ring `Λ` on `A(∅; ℚ)conn`, and the connected sum product of `A(∅; ℚ)conn` is bilinear
over `Λ` for this structure.

Catalogue: qt-prop-a-q-conn-is-a-algebra-a-module-algebra-over-vogel-s-algebra
First proved or stated (we believe): Vogel (1995), Algebraic structures on modules of diagrams; Duzhin, Kaishev, Chmutov (1998), The algebra of 3-graphs. -/
theorem connSubmodule_vogelAlgebra_moduleAlgebra :
    (∀ (u : Lambda) {V : Type} [Fintype V] [DecidableEq V] (D : Diagram V Empty),
      D.Connected → ∀ v v' : V,
        Diagram.insertAt ℚ D v (u : Space ℚ (Fin 3)) = Diagram.insertAt ℚ D v' u) ∧
    (∀ (u : Lambda) {V : Type} [Fintype V] [DecidableEq V] (D : Diagram V Empty),
      D.Connected → ∀ (v : V) (w : Space ℚ (Fin 3)), w ∈ connSubmodule ℚ (Fin 3) →
        Lambda.act Empty u (Diagram.insertAt ℚ D v w) =
          Diagram.insertAt ℚ D v (Lambda.act (Fin 3) u w)) ∧
    ∃ _ : Module Lambda ↥(connSubmodule ℚ Empty),
      (∀ (u : Lambda) (a : ↥(connSubmodule ℚ Empty)),
        ((u • a : ↥(connSubmodule ℚ Empty)) : Space ℚ Empty) = Lambda.act Empty u a) ∧
      ∃ μ : ↥(connSubmodule ℚ Empty) →ₗ[Lambda] ↥(connSubmodule ℚ Empty) →ₗ[Lambda]
          ↥(connSubmodule ℚ Empty),
        ∀ a b : ↥(connSubmodule ℚ Empty), μ a b = connMul ℚ a b := sorry

end Jacobi

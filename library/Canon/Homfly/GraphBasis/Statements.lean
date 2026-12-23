/-
Graph-colouring bases of the state spaces of Blanchet's field theory: statement.
-/
import Canon.DGGPR.SpineHandlebody
import Canon.Homfly.SUNSkein
import Canon.ReshetikhinTuraev.GraphTQFT
import Canon.Skein.Hecke.MarkovTrace
import Canon.TensorCat.AdditiveCompletion
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Graph bases of the theory of `H^{N,K}`

* `Homfly.sunSkein_graphBasis`: the colourings of a spine give a basis of the space of a surface.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open scoped DirectSum TensorProduct

noncomputable section

universe w

namespace Homfly

/-- **Graph-colouring bases of Blanchet's theory.**

Let `N ≥ 2`, `K ≥ 1`, let `k` be a field of characteristic `0`, `x` a primitive `2N(N+K)`-th root
of unity (the framing root of Blanchet, p. 14), so that `s = x⁻ᴺ` is a primitive `2(N+K)`-th
root, and let `H` be `H^{N,K}` with finite direct sums added.  `H` is modular with
simple objects the objects `V μ` of the diagrams of `Γ_{N,K}`.  For every square root `D` of its
dimension there is the Reshetikhin–Turaev graph theory of `H`, and in it, for every surface with
marked points coloured by the `V μ`,

* the space is finite-dimensional and some handlebody filling has a spine as graph;
* for every such handlebody (a spine comes with a colouring that extends that of the marks, and
  the handlebody may carry any Lagrangian, which rescales all vectors alike) and every choice
  of bases of the spaces at the vertices, the colourings of the spine by diagrams and basis
  vectors that extend the colours of the marked points give a basis of the space, so that it is
  `⊕_c ⊗_v Hom(1, λ₁^ε₁ ⊗ ⋯)`.  With the kernel Lagrangian and the weight `0` the handlebody is a
  standard one, `DGGPR.DecoratedCobordism.IsSpineHandlebody`.

Catalogue: qt-thm-w-graph-colouring-bases-for-the-state-spaces-of-bl
Convention: `x` is a primitive `2N(N+K)`-th root of 1 (Blanchet p. 14); with `xᴺ = s⁻¹` alone the claim fails as we read it (`N=3`, `K=1`, `x=s⁻³`: not modular). Coupons are invertible; vertices are coupons, ends on top; a spine's colouring extends the marks'; any Lagrangian (a common scalar).
First proved or stated (we believe): Turaev (1994), Quantum Invariants of Knots and 3-Manifolds [graph bases for general modular categories]; Blanchet (2000), Hecke algebras, modular categories and 3-manifolds quantum invariants [the category H^{N,K} and the torus case]. -/
theorem sunSkein_graphBasis {k : Type w} [Field k] [CharZero k] (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K)
    (x s : kˣ) (hx : IsPrimitiveRoot (x : k) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹) :
    let H := TensorCat.additiveCompletion (SUNSkeinCategory k N x s)
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (SUNSkeinCategory.twist x s)
    let Γ := YoungDiagram.admissible N K
    let V : Γ → H := fun μ =>
      (TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
        (SUNSkeinCategory.young x s μ.1)
    TensorCat.IsModular k θ ∧
    (∃ e : Γ ≃ TensorCat.SimpleClass H, ∀ μ, Nonempty ((e μ).out ≅ V μ)) ∧
    ∀ D : k, D ^ 2 = TensorCat.premodularDim k θ →
      ∃ (obj : DecoratedSurface H → ModuleCat.{w} k)
        (map : ∀ {S T : DecoratedSurface H}, DecoratedCobordism S T → (obj S ⟶ obj T))
        (μ : ∀ S T : DecoratedSurface H, obj S ⊗ obj T ≅ obj (S.sum T))
        (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ u ∧
      ∀ S : DecoratedSurface H, (∀ p ∈ S.marks, ∃ ν, p.colour = V ν) →
        Module.Finite k (obj S) ∧
        (∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine) ∧
        ∀ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine →
          let G := M.graph.diagram.graph
          let Col := M.edgeColourings V
          let Hom := fun (c : Col) (v : Fin G.coupons) =>
            G.baseColour (fun r => V (c.1 r)) v false ⟶ G.baseColour (fun r => V (c.1 r)) v true
          (∀ B : ∀ c v, Module.Basis (Fin (Module.finrank k (Hom c v))) k (Hom c v),
            ∃ b : Module.Basis (Σ c : Col, ∀ v, Fin (Module.finrank k (Hom c v))) k (obj S),
              ∀ j, b j = (u.hom ≫ map (M.recolour ⟨fun r => V (j.1.1 r), fun v => B j.1 v (j.2 v)⟩
                j.1.2)).hom (1 : k)) ∧
          Nonempty (obj S ≃ₗ[k] ⨁ c : Col, ⨂[k] v, Hom c v) :=
  sorry

end Homfly

end

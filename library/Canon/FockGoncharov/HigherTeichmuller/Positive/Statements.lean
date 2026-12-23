/-
Positive representations of closed surface groups form the Hitchin component: statement.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet
import Canon.Surface.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Positive representations and the Hitchin component

For a closed surface the conjugacy classes of positive representations are exactly the points of
the Hitchin component.
-/

open scoped MatrixGroups LinearAlgebra.Projectivization

namespace FockGoncharov

/-- **Positive representations form the Hitchin component.**  Let `S` be a closed connected
oriented surface of genus `g ≥ 2`, `m ≥ 2`, and let the discrete and faithful `ρ₀` be a hyperbolic
metric on `S`, giving the boundary at infinity and its cyclic order.  The endpoints `G_∞` are
countable and invariant, and their cyclic order does not depend on the metric: for any other
hyperbolic structure a bijection of the absolutes is equivariant, carries `G_∞` to `G_∞` and keeps
cyclically ordered tuples so, and it keeps the sense of the circle when the structure is in the
component of `ρ₀`, that is, when it gives `S` the same orientation.  In the space of all
homomorphisms to `PGL_m(ℝ)` up to conjugation the Hitchin component is one component, that of the
principal image of every hyperbolic structure, and the class of `ρ` lies in it exactly when `ρ` is
positive.  That `ρ` is positive means that it has a positive equivariant map on the `G_∞` of the
given metric and orientation, and its conjugates are then positive too.

Catalogue: qt-thm-w-positive-representations-of-closed-surface-group
Convention: a hyperbolic metric is given by its holonomy ρ₀ and the orientation of S is the one that ρ₀ pulls back, so that both orientations of S occur; the Hitchin component is that of the source's p.23, taken among the reductive classes, and is asserted to be one component of the space of all classes.
First proved or stated (we believe): Fock–Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory; Labourie (2006), Anosov flows, surface groups and curves in projective space; Guichard (2008), Composantes de Hitchin et représentations hyperconvexes de groupes de surface. -/
theorem mem_hitchinComponent_iff_isPositiveRep {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S) {m : ℕ} (hm : 2 ≤ m)
    (ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)) (h₀ : IsDiscreteFaithful ρ₀) :
    let H : Set (ConjClassSpace fun _ : FundamentalGroup S x₀ →* RealPGL m => True) :=
      hitchinComponent x₀ m
    let e := OnePoint.equivProjectivization ℝ
    (geodesicEndpoints ρ₀).Countable ∧
      (∀ (γ : FundamentalGroup S x₀) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ →
        ∀ x ∈ geodesicEndpoints ρ₀, M • x ∈ geodesicEndpoints ρ₀) ∧
      (∀ (ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)) (h₁ : IsDiscreteFaithful ρ₁),
        ∃ h : ℙ ℝ (Fin 2 → ℝ) ≃ ℙ ℝ (Fin 2 → ℝ),
          h '' geodesicEndpoints ρ₀ = geodesicEndpoints ρ₁ ∧
          (∀ (γ : FundamentalGroup S x₀) (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ →
            (N : PSL(2, ℝ)) = ρ₁ γ → ∀ x, h (M • x) = N • h x) ∧
          (∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsCyclicallyOrdered x →
            IsCyclicallyOrdered (h ∘ x)) ∧
          (conjClass ρ₁ h₁ ∈ connectedComponent (conjClass ρ₀ h₀) → ∀ a b c, sbtw a b c →
            sbtw (e.symm (h (e a))) (e.symm (h (e b))) (e.symm (h (e c))))) ∧
      IsConnected H ∧
      (∀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ₁ →
        connectedComponent (conjClass (fuchsianLift m (pslToPGL.comp ρ₁)) trivial) = H) ∧
      ∀ ρ : FundamentalGroup S x₀ →* RealPGL m,
        (conjClass ρ trivial ∈ H ↔ FockGoncharov.IsPositiveRep ρ) ∧
          (FockGoncharov.IsPositiveRep ρ ↔ ∃ Ψ, IsPositiveEquivariantMap ρ₀ ρ Ψ) ∧
          (FockGoncharov.IsPositiveRep ρ → ∀ a : RealPGL m,
            FockGoncharov.IsPositiveRep ((MulAut.conj a).toMonoidHom.comp ρ)) :=
  sorry

end FockGoncharov

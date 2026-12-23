/-
Modularity of Blanchet's category `H^{N,K}`: statement.
-/
import Canon.Homfly.SUNSkein
import Canon.Skein.Hecke.MarkovTrace
import Canon.TensorCat.Dominates
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `H^{N,K}` is a modular category

* `Homfly.sunSkeinCategory_modular`: the ribbon category `H^{N,K}` is modular in Turaev's sense,
  with simple objects indexed by `Γ_{N,K}`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Homfly

/-- **Modularity of Blanchet's `SU(N)` Hecke skein category.**

Let `N ≥ 2`, `K ≥ 1`, let `s` be a primitive `2(N+K)`-th root of unity and `x` a root with
`xᴺ = s⁻¹`, primitive of order `2N(N+K)`.  Let `H^{N,K}` be the purified skein category with
`N`-valent coupons for `v = s⁻ᴺ`, and for a diagram `μ` of `Γ_{N,K}` (fewer than `N` rows, first
row at most `K`) let `V_μ` be the object cut out by the Young idempotent.  Then `H^{N,K}` is a
ribbon category, every `V_μ` is simple, different diagrams give non-isomorphic objects, the
`V_μ` dominate with `V_∅` the unit object, the dual of `V_μ` is `V_{μ†}`, and the matrix of the
invariants of the Hopf link coloured by `μ`, `ν` is invertible.

Catalogue: qt-thm-w-modularity-of-blanchet-s-su-n-hecke-skein-catego
Convention: `x` is asked to be a primitive `2N(N+K)`-th root of unity, as in Blanchet (p. 14); with `xᴺ = s⁻¹` alone the statement fails, for instance at `N = 3`, `K = 1`, `x = s⁻³`, where a non-trivial object is transparent.
First proved or stated (we believe): Blanchet (2000), Hecke algebras, modular categories and 3-manifolds quantum invariants. -/
theorem sunSkeinCategory_modular (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (hs : IsPrimitiveRoot s (2 * (N + K))) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    let θ := SUNSkeinCategory.twist (k := ℂ) (N := N) x s
    let V := fun μ : YoungDiagram => SUNSkeinCategory.young (k := ℂ) (N := N) x s μ
    TensorCat.IsRibbon θ ∧
      (∀ μ ∈ YoungDiagram.admissible N K, IsSimpleObject ℂ (V μ)) ∧
      (∀ μ ∈ YoungDiagram.admissible N K, ∀ ν ∈ YoungDiagram.admissible N K,
        Nonempty (V μ ≅ V ν) → μ = ν) ∧
      (YoungDiagram.admissible N K).Finite ∧
      TensorCat.Dominates ℂ (fun μ : YoungDiagram.admissible N K => V μ) ∧
      Nonempty (V ⊥ ≅ 𝟙_ (SUNSkeinCategory ℂ N x s)) ∧
      (∀ μ ∈ YoungDiagram.admissible N K,
        YoungDiagram.sunDual N μ ∈ YoungDiagram.admissible N K ∧
          Nonempty (((V μ)ᘁ : SUNSkeinCategory ℂ N x s) ≅ V (YoungDiagram.sunDual N μ))) ∧
      ∀ (Γ : Finset YoungDiagram), (∀ μ, μ ∈ Γ ↔ μ ∈ YoungDiagram.admissible N K) →
        open scoped Classical in
        (Matrix.of fun μ ν : Γ =>
          SUNSkeinCategory.hopfInvariant (k := ℂ) (N := N) x s μ.1 ν.1).det ≠ 0 :=
  sorry

end Homfly

end

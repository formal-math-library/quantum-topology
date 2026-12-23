import Canon.Bordism.Unoriented.MappingRestriction
import Canon.Bordism.Unoriented.Monoidal
import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.Homotopy.HomotopyCardinality
import Canon.Topology.Homotopy.SerreFibration
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Quinn's finite total homotopy theory

Statement: for a π-finite CW complex `X`, push-pull along the restrictions of maps into `X` is a
symmetric monoidal functor on the bordism category in every dimension.
-/

open CategoryTheory Functor.LaxMonoidal
open scoped MonoidalCategory TensorProduct Topology

namespace Unoriented.BordismB

open Topology

/-- Existence of Quinn's finite total homotopy theory.  Let `X` be a π-finite CW complex; the
bordisms have dimension `n = m + 1`, so every `n ≥ 1` occurs.  The restrictions of maps into `X`
to the ends of a bordism are Serre fibrations with π-finite fibres over the outgoing end, the
maps into `X` from a closed `n`-manifold form a π-finite space, and some symmetric monoidal
functor to complex vector spaces has the functions on `π₀ C(Σ, X)` as values, with the product of
functions of the two summands as monoidal structure, sends a bordism to the sum over the
components of the fibre weighted by their homotopy cardinality, and so a closed manifold to the
homotopy cardinality of the maps into `X`.

Catalogue: qt-thm-w-existence-of-quinn-s-finite-total-homotopy-tqft
First proved or stated (we believe): Quinn (1995), Lectures on axiomatic topological quantum field theory [sketch]; Faria Martins, Porter (2023), A categorification of Quinn's finite total homotopy TQFT with application to TQFTs and once-extended TQFTs derived from strict omega-groupoids [detailed construction]. -/
theorem exists_finiteTotalHomotopyTQFT (m : ℕ) (X : Type) [TopologicalSpace X] [CWSpace X]
    (hX : HasFiniteTotalHomotopy X) :
    (∀ (Y : Type) [TopologicalSpace Y] [Nonempty Y], HasFiniteTotalHomotopy Y →
        0 < homotopyCardinality Y) ∧
      (∀ (M N : ClosedManifold m) (W : BordismB M N),
        (W.inRestriction X).IsSerreFibration ∧ (W.outRestriction X).IsSerreFibration ∧
          ∀ y : C(N.carrier, X),
            HasFiniteTotalHomotopy {Φ : C(W.carrier, X) // W.outRestriction X Φ = y}) ∧
      (∀ P : ClosedManifold (m + 1), HasFiniteTotalHomotopy C(P.carrier, X)) ∧
      ∃ (Z : ClosedManifold m ⥤ ModuleCat.{0} ℂ) (_ : Z.Braided)
        (e : ∀ M : ClosedManifold m,
          Z.obj M ≅ ModuleCat.of ℂ (ZerothHomotopy C(M.carrier, X) → ℂ)),
        (∀ φ : C((𝟙_ (ClosedManifold m)).carrier, X),
          (e _).hom (ε Z 1) (ZerothHomotopy.mk φ) = 1) ∧
        (∀ (M N : ClosedManifold m) (f : ZerothHomotopy C(M.carrier, X) → ℂ)
          (g : ZerothHomotopy C(N.carrier, X) → ℂ) (φ : C(M.carrier ⊕ N.carrier, X)),
          (e (M ⊗ N)).hom (μ Z M N ((e M).inv f ⊗ₜ[ℂ] (e N).inv g)) (ZerothHomotopy.mk φ) =
            f (ZerothHomotopy.mk (φ.comp ⟨Sum.inl, continuous_inl⟩)) *
              g (ZerothHomotopy.mk (φ.comp ⟨Sum.inr, continuous_inr⟩))) ∧
        (∀ (M N : ClosedManifold m) (W : BordismB M N)
          (f : ZerothHomotopy C(M.carrier, X) → ℂ) (y : C(N.carrier, X)),
          (e N).hom (Z.map (Hom.mk W) ((e M).inv f)) (ZerothHomotopy.mk y) =
            ∑ᶠ C : ZerothHomotopy {Φ : C(W.carrier, X) // W.outRestriction X Φ = y},
              (homotopyWeight _ C.out : ℂ) *
                f (ZerothHomotopy.mk (W.inRestriction X C.out.1))) ∧
        ∀ W : BordismB (𝟙_ (ClosedManifold m)) (𝟙_ (ClosedManifold m)),
          Z.map (Hom.mk W) = (homotopyCardinality C(W.carrier, X) : ℂ) • 𝟙 (Z.obj _) :=
  sorry

end Unoriented.BordismB

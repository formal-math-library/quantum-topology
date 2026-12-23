/-
The boundary conditions of a semisimple open-closed theory.
-/
import Canon.Frobenius.OpenClosed.BoundaryTheory
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple closed algebras force boundary conditions to be vector bundles

Moore and Segal's theorem: over a semisimple closed algebra, a maximal category of boundary
conditions is the category of vector bundles on the finite set of points of space-time.
-/

open CategoryTheory Limits Module

universe u v w

noncomputable section

namespace OpenClosed

/-- Let `T` be an open-closed theory over `ℂ` with semisimple closed algebra and maximal category
of boundary conditions `B`. Every point `x` supports an object with one-dimensional endomorphism
algebra; for any such choice `a`, the functor `b ↦ (a x ⟶ b)ₓ` is a linear equivalence of `B`
with families of finite-dimensional vector spaces, and a quasi-inverse sends a family to the sum
of copies of the `a x` indexed by bases.

Catalogue: qt-thm-w-mooresegal-semisimple-closed-algebra-forces-boun
First proved or stated (we believe): Moore–Segal (2006), D-branes and K-theory in 2D topological field theory. -/
theorem boundaryTheory_equivalence_vectorBundles {C : CommFrobeniusAlgebra.{0, w} ℂ}
    [IsSemisimpleRing C] {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    (T : BoundaryTheory C B) (hT : T.IsMaximal) :
    (∃ a : C.Points → B, ∀ x,
        T.toEnd (a x) x = 1 ∧ Nonempty (End (a x) ≃ₐ[ℂ] ℂ)) ∧
      ∀ a : C.Points → B,
        (∀ x, T.toEnd (a x) x = 1 ∧ Nonempty (End (a x) ≃ₐ[ℂ] ℂ)) →
          ∃ E : B ≌ (C.Points → FGModuleCat.{v} ℂ),
            E.functor = T.homFamilyFunctor a ∧
            (∀ x, (E.functor ⋙ Pi.eval _ x).Additive ∧ (E.functor ⋙ Pi.eval _ x).Linear ℂ) ∧
            (haveI := hT.hasFiniteBiproducts
            ∀ (W : C.Points → FGModuleCat.{v} ℂ) (n : C.Points → ℕ),
              (∀ x, Basis (Fin (n x)) ℂ (W x)) →
                Nonempty (E.inverse.obj W ≅ ⨁ fun p : Σ x, Fin (n x) => a p.1)) :=
  sorry

end OpenClosed

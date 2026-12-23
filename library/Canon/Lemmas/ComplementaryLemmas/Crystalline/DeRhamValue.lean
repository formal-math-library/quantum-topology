import Canon.AlgebraicGeometry.AbelianVariety.CrystallineSite
import Canon.Lemmas.ComplementaryLemmas.DeRham.Cech

/-!
# The de Rham value of a crystalline coboundary

The coboundary of functions `g_T` on the affine thickenings of `X` has the de Rham coboundary of the
functions `g_U` on the affine opens `U` as its value. So the de Rham value of a crystalline class is
a class.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential
open scoped TensorProduct

namespace ComplementaryLemmas

attribute [local instance] sectionsAlgebra

namespace Crystalline

open DeRham

variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {X : Over (Spec (.of k))}

/-- The de Rham value of the coboundary of functions `g_T` on the thickenings is the coboundary of
the functions `g_U` on the affine opens. -/
theorem isDeRhamValue_coboundary (g : (T : Thickening p X) → T.sections)
    (h : coboundary p X g ∈ cocycles p X) :
    IsDeRhamValue p ⟨coboundary p X g, h⟩ (differentialZero X _ fun U : X.left.affineOpens =>
      (g (trivialThickening p U) : Γ(X.left, U.1))) where
  form U := by
    let a : Γ(X.left, U.1) := g (trivialThickening p U)
    let b : Γ(X.left, U.1) ⊗[k] Γ(X.left, U.1) ⧸ KaehlerDifferential.ideal k Γ(X.left, U.1) ^ 2 :=
      g (diagonalThickening p U)
    have h : (KaehlerDifferential.ideal k Γ(X.left, U.1)).cotangentToQuotientSquare (D k _ a) =
        (Ideal.Quotient.mk _ (1 ⊗ₜ a) - b) - (Ideal.Quotient.mk _ (a ⊗ₜ 1) - b) := by
      rw [sub_sub_sub_cancel_right]
      rfl
    exact h
  function U V W hU hV := by
    let a : Γ(X.left, U.1) := g (trivialThickening p U)
    let b : Γ(X.left, V.1) := g (trivialThickening p V)
    let c : Γ(X.left, W.1) := g (trivialThickening p W)
    change restrictSections X _ (restrictSections X _ b - restrictSections X _ a) =
      (restrictSections X hV b - c) - (restrictSections X hU a - c)
    rw [map_sub, restrictSections_comp, restrictSections_comp, sub_sub_sub_cancel_right]

end Crystalline

end ComplementaryLemmas

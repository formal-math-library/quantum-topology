/-
The cusps of an oriented hyperbolic manifold of finite volume.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Centres
import Canon.Bridge.Proofs.Hyperbolic.CuspRegion
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.MargulisLemma

/-!
# The cusps of an oriented hyperbolic manifold of finite volume

An oriented complete structure of finite volume has coordinates of its cusps.

## Main results

* `Hyperbolic.CompleteStructure.exists_isCuspCoordinates`
-/

noncomputable section

open Set Matrix Topology
open scoped MatrixGroups OnePoint

namespace Hyperbolic

open UpperHalfSpace

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- An oriented structure lives on an orientable manifold. -/
theorem isOrientableManifold_of_isOriented (hΓ : S.IsOriented) :
    Canon.IsOrientableManifold 3 X :=
  S.isUniformizingGroup.isOrientableManifold_of_lift fun δ => by
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
    exact ⟨A, (isometryGroupEquiv_moebius A).symm.trans (congrArg isometryGroupEquiv hA)⟩

/-- An oriented structure of finite volume has coordinates of its cusps. -/
theorem exists_isCuspCoordinates (hΓ : S.IsOriented) (hS : S.volume < ⊤) :
    ∃ (k : ℕ) (m l : Fin k → S.Γ) (g : Fin k → SL(2, ℂ)) (a b : Fin k → ℂ),
      S.IsCuspCoordinates m l g a b := by
  obtain ⟨k, ⟨B⟩⟩ := S.exists_cuspBasis_of_le hΓ hS
  obtain ⟨g, a, b, h⟩ := B.isCuspBasis.exists_isCuspCoordinates
  exact ⟨k, _, _, g, a, b, h⟩

end CompleteStructure

end Hyperbolic

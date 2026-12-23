import Canon.Algebra.Vertex.WZW.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

open VertexOperator
open scoped TensorProduct

noncomputable section

namespace Submodule

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The relative determinant line `det(Λ₁|Λ₂) = det(L/Λ₁) ⊗ det(L/Λ₂)⁻¹` of two subspaces `Λ₁, Λ₂`
of a vector space `V`, where `det` is the top exterior power, `(-)⁻¹`
is the dual line, and `L = Λ₁ + Λ₂` (any `L ⊇ Λ₁ + Λ₂` with `L/Λᵢ` finite-dimensional gives a
canonically isomorphic line; `Λ₁ + Λ₂` is the least choice and needs no lattice to be fixed). The
determinant line bundle is `Λ ↦ det(Λ|Λ₀)` over the subspaces commensurable with a fixed `Λ₀`.
For a commensurable pair (`(Λ₁ + Λ₂)/Λᵢ` finite-dimensional) this is a line; otherwise `finrank`
is `0` and the value `⋀⁰ ⊗ (⋀⁰)* ≅ K` is junk, as with Mathlib's `Module.finrank`.
See more: GLC I (construction of the functor), §1.1.1, unnumbered.
See more: GLC II (Kac–Moody localization and the FLE), §9.1.1.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §1.5,
p. 18 (prose).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §3.1,
p. 41 (prose).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §1.5,
p. 19 (prose).
Catalogue: qt-con-determinant-line-bundle-pressley-segal. -/
abbrev relativeDeterminantLine (Λ₁ Λ₂ : Submodule K V) : Type _ :=
  ⋀[K]^(Module.finrank K (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₁.comap (Λ₁ ⊔ Λ₂).subtype))
      (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₁.comap (Λ₁ ⊔ Λ₂).subtype) ⊗[K]
    Module.Dual K (⋀[K]^(Module.finrank K (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₂.comap (Λ₁ ⊔ Λ₂).subtype))
      (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₂.comap (Λ₁ ⊔ Λ₂).subtype))

end Submodule

/-- A Koszul-compatible adjoint on a `ℤ/2`-graded complex algebra `A = 𝒜 0 ⊕ 𝒜 1`: a
conjugate-linear involution `a ↦ a*` preserving parity with `(ab)* = (-1)^{|a||b|} b* a*` for
homogeneous `a, b`, instead of the unsigned physics rule `(AB)* = B* A*`.
Catalogue: qt-def-koszul-compatible-adjoint-convention-for-odd-field-operators. -/
structure KoszulStarStructure {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A)
    [GradedAlgebra 𝒜] where
  /-- The adjoint `a ↦ a*`, conjugate-linear. -/
  adjoint : A →ₗ⋆[ℂ] A
  adjoint_adjoint : ∀ a : A, adjoint (adjoint a) = a
  adjoint_mem : ∀ (i : ZMod 2) (a : A), a ∈ 𝒜 i → adjoint a ∈ 𝒜 i
  /-- The Koszul sign rule `(ab)* = (-1)^{|a||b|} b* a*`. -/
  adjoint_mul : ∀ (i j : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 j →
    adjoint (a * b) = (-1 : ℂ) ^ (i.val * j.val) • (adjoint b * adjoint a)

namespace WZWModel

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {tr : LinearMap.BilinForm ℂ g} {htr : tr.lieInvariant g} {hs : tr.IsSymm} {k : ℤ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The central charge of the level-`k` Wess–Zumino–Witten conformal field theory: the Virasoro
central charge `c` of its chiral algebra `A(G) = L_k(g)`, fixed by `ω₍₃₎ω = (c/2)|0⟩` for the
Sugawara conformal vector `ω`; for simple `g` it equals `k · dim g / (k + h^∨)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.3, unnumbered, citing [55].
Catalogue: qt-def-central-charge-of-a-wzw-model. -/
def centralCharge (M : WZWModel g tr htr hs k V H) : ℂ :=
  M.chiralAlgebra.centralCharge

end WZWModel

namespace EulerTheory

/-- The constant `Eᵢ = χ(S^{i-1}) - 1 = (-1)^{i-1}` for a dimension `i`, where `χ(S^{i-1})` is the
Euler characteristic of the `(i-1)`-sphere and `χ(S⁻¹) = χ(∅) = 0`, so `E₀ = -1`. Written
`(-1)^{i+1}` since `i - 1` truncates at `i = 0` in `ℕ`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of n-dimensional defect TQFTs, Lemma 2.27
(unnumbered notation).
Catalogue: qt-not-the-constant-ei. -/
def sphereEulerConstant (i : ℕ) : ℤ :=
  (-1) ^ (i + 1)

end EulerTheory

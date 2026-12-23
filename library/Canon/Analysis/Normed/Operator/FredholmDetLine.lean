import Canon.LinearAlgebra.ExteriorPower.DetLine
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

open scoped TensorProduct

namespace ContinuousLinearMap

/-- The determinant line `det T = det (ker T) ⊗ (det (coker T))^*` of a bounded operator
`T : H₁ →L[𝕜] H₂` between `𝕜`-Hilbert spaces, where `det V = ⋀^{dim V} V` is the top exterior
power (`Module.detLine`) and `(…)^*` is the dual space (`Module.Dual`). In particular
`det {0} = 𝕜`.

What is ours, not the source's:
* `coker T` is the quotient `H₂ ⧸ range T`.
* The definition is made for every bounded `T`; the source's domain is the Fredholm operators
  (`ContinuousLinearMap.IsFredholm`). Off the Fredholm operators the value is junk outside the
  source's domain: an infinite-dimensional kernel or cokernel has `finrank` zero and contributes
  `⋀^0 = 𝕜`. For example the zero operator on `ℓ²` gets the line `𝕜 ⊗ 𝕜^*`.
* The source's separability of `H₁` and `H₂` is not assumed here.
* The dual sits on the cokernel factor, as printed. This is the dual of Quillen's convention
  `(det ker)^* ⊗ det coker` (`LinearMap.detLine`).

Not claimed here: any topology or line-bundle structure on the family of the `det T`.
See more: bohn-intro-sw-3-manifolds, Appendix B, Definition (B, 1.10), pdf p. 130 (printed p. 125).
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
noncomputable def fredholmDetLine {𝕜 : Type*} [RCLike 𝕜] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (T : H₁ →L[𝕜] H₂) : Type _ :=
  Module.detLine 𝕜 (LinearMap.ker (T : H₁ →ₗ[𝕜] H₂)) ⊗[𝕜]
    Module.Dual 𝕜 (Module.detLine 𝕜 (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂)))

variable {𝕜 : Type*} [RCLike 𝕜] {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The additive group of `det T`, that of `det (ker T) ⊗ (det (coker T))^*`.
See more: bohn-intro-sw-3-manifolds, Appendix B, Definition (B, 1.10), pdf p. 130 (printed p. 125).
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
noncomputable instance (T : H₁ →L[𝕜] H₂) : AddCommGroup (fredholmDetLine T) :=
  inferInstanceAs (AddCommGroup
    (Module.detLine 𝕜 (LinearMap.ker (T : H₁ →ₗ[𝕜] H₂)) ⊗[𝕜]
      Module.Dual 𝕜 (Module.detLine 𝕜 (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂)))))

/-- The `𝕜`-vector space structure of `det T`, that of `det (ker T) ⊗ (det (coker T))^*`.
See more: bohn-intro-sw-3-manifolds, Appendix B, Definition (B, 1.10), pdf p. 130 (printed p. 125).
Catalogue: qt-def-determinant-line-of-a-fredholm-operator. -/
noncomputable instance (T : H₁ →L[𝕜] H₂) : Module 𝕜 (fredholmDetLine T) :=
  inferInstanceAs (Module 𝕜
    (Module.detLine 𝕜 (LinearMap.ker (T : H₁ →ₗ[𝕜] H₂)) ⊗[𝕜]
      Module.Dual 𝕜 (Module.detLine 𝕜 (H₂ ⧸ LinearMap.range (T : H₁ →ₗ[𝕜] H₂)))))

end ContinuousLinearMap

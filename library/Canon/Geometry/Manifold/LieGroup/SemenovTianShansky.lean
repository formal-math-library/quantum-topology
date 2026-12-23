import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Geometry.Manifold.LieGroup.LeftRightAdjoint
import Mathlib.Algebra.Ring.Invertible
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The Semenov-Tian-Shansky bivector of a Lie group with a classical r-matrix

Let `G` be a Lie group with Lie algebra `𝔤`. Each `x ∈ 𝔤` has a left-invariant vector field `x^l`,
a right-invariant vector field `x^r` and the adjoint vector field `x^ad = x^r - x^l`. For labels
`p, q ∈ {l, r, ad}` and `a ⊗ b ∈ 𝔤 ⊗ 𝔤`, the bivector field `(a ⊗ b)^{p,q}` has the value
`a^p(h) ⊗ b^q(h)` at `h`, and this is extended linearly to `𝔤 ⊗ 𝔤`. Let `r ∈ 𝔤 ⊗ 𝔤` be a classical
r-matrix: a solution of the classical Yang–Baxter equation whose symmetric part
`t = ½ (r + r²¹)` is nondegenerate and invariant and whose antisymmetric part `ρ = ½ (r - r²¹)`
satisfies `½ [ρ, ρ] = -[t₁₂, t₁₃]`. The Semenov-Tian-Shansky bivector is
`π_STS = ρ^{ad,ad} + t^{r,l} - t^{l,r}`.

## Main definitions

* `LieGroup.rMatrixBivector`: the bivector field `ρ^{ad,ad} + t^{r,l} - t^{l,r}` of a tensor `r`.
* `LieGroup.semenovTianShanskyBivector`: the bivector field `π_STS` of a classical r-matrix.
-/

open scoped TensorProduct

namespace LieGroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The value `x ↦ x^l(h)` at the point `h` of the left-invariant vector fields of the Lie group
`G`, as a linear map from the Lie algebra to the tangent space at `h`. -/
noncomputable def leftInvariantAt (h : G) : GroupLieAlgebra I G →ₗ[𝕜] TangentSpace I h where
  toFun x := mulInvariantVectorField x h
  map_add' x y := map_add (mfderiv I I (fun a : G => h * a) 1) x y
  map_smul' c x := map_smul (mfderiv I I (fun a : G => h * a) 1) c x

/-- The value `x ↦ x^r(h)` at the point `h` of the right-invariant vector fields of the Lie group
`G`, as a linear map from the Lie algebra to the tangent space at `h`. -/
noncomputable def rightInvariantAt (h : G) : GroupLieAlgebra I G →ₗ[𝕜] TangentSpace I h where
  toFun x := leftRightAdjointVectorFields.right x h
  map_add' x y := map_add (mfderiv I I (fun a : G => a * h) 1) x y
  map_smul' c x := map_smul (mfderiv I I (fun a : G => a * h) 1) c x

/-- The value `x ↦ x^ad(h) = x^r(h) - x^l(h)` at the point `h` of the adjoint vector fields of the
Lie group `G`, as a linear map from the Lie algebra to the tangent space at `h`. -/
noncomputable def adjointAt (h : G) : GroupLieAlgebra I G →ₗ[𝕜] TangentSpace I h where
  toFun x := leftRightAdjointVectorFields.adjoint x h
  map_add' x y := (rightInvariantAt h - leftInvariantAt h).map_add x y
  map_smul' c x := (rightInvariantAt h - leftInvariantAt h).map_smul c x

/-- The bivector field `ρ^{ad,ad} + t^{r,l} - t^{l,r}` on the Lie group `G` attached to a tensor
`r ∈ 𝔤 ⊗ 𝔤`, where `ρ = ½ (r - r²¹)` is the antisymmetric and `t = ½ (r + r²¹)` the symmetric
part of `r`, and where for `a ⊗ b ∈ 𝔤 ⊗ 𝔤` and labels `p`, `q` among `l`, `r`, `ad` the field
`(a ⊗ b)^{p,q}` has the value `a^p(h) ⊗ b^q(h)` at `h`. Its value at `h` is a tensor in
`T_h G ⊗ T_h G`. -/
noncomputable def rMatrixBivector [Invertible (2 : 𝕜)]
    (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G) (h : G) :
    TangentSpace I h ⊗[𝕜] TangentSpace I h :=
  TensorProduct.map (adjointAt h) (adjointAt h)
      ((⅟2 : 𝕜) • (r - TensorProduct.comm 𝕜 _ _ r)) +
    (TensorProduct.map (rightInvariantAt h) (leftInvariantAt h)
        ((⅟2 : 𝕜) • (r + TensorProduct.comm 𝕜 _ _ r)) -
      TensorProduct.map (leftInvariantAt h) (rightInvariantAt h)
        ((⅟2 : 𝕜) • (r + TensorProduct.comm 𝕜 _ _ r)))

variable [CompleteSpace E] [LieGroup I (minSmoothness 𝕜 3) G]

/-- The Semenov-Tian-Shansky bivector field `π_STS = ρ^{ad,ad} + t^{r,l} - t^{l,r}` on the Lie
group `G` with Lie algebra `𝔤`, for a classical r-matrix `r ∈ 𝔤 ⊗ 𝔤`: a solution of the classical
Yang–Baxter equation whose symmetric part `t = ½ (r + r²¹)` is nondegenerate and invariant and
whose antisymmetric part `ρ = ½ (r - r²¹)` satisfies `½ [ρ, ρ] = -φ` with `φ = [t₁₂, t₁₃]`. Here
`(a ⊗ b)^{p,q}`, for labels `p`, `q` among `l`, `r`, `ad`, is the bivector field with the value
`a^p(h) ⊗ b^q(h)` at `h`, the fields `a^l`, `a^r` being the left- and the right-invariant vector
field of `a` and `a^ad = a^r - a^l`. The value of `π_STS` at `h` is a tensor in `T_h G ⊗ T_h G`.

See more: bzbj-integrating-quantum-groups p.51
See more: ganev-jordan-safronov p.12; bzbj-integrating-quantum-groups p.51
Convention: `G` is any Lie group over a nontrivially normed field in which `2` is invertible, not only a connected reductive group; `t` is invariant under `𝔤` (under `G` when `G` is connected); `r` is any tensor with the stated properties, not only a semiclassical limit of a quantum R-matrix. -/
noncomputable def semenovTianShanskyBivector [Invertible (2 : 𝕜)]
    (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (_hr : LieAlgebra.IsClassicalYangBaxter 𝕜 r)
    (_ht : LieAlgebra.IsClassicalTwist 𝕜 ((⅟2 : 𝕜) • (r + TensorProduct.comm 𝕜 _ _ r))
      ((⅟2 : 𝕜) • (r - TensorProduct.comm 𝕜 _ _ r))) (h : G) :
    TangentSpace I h ⊗[𝕜] TangentSpace I h :=
  rMatrixBivector r h

end LieGroup

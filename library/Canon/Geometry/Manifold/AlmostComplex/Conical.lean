import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic

open Bundle
open scoped ContDiff

namespace CotangentSpace
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The canonical symplectic form on `T_b ⊕ T_f ≃ V × V*`: `ω((a, α), (b, β)) = α b - β a`. This
sign makes `ω(U, J_Sas U) > 0`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-sasaki-almost-complex-structure. -/
def symplecticForm : LinearMap.BilinForm ℝ (V × (V →L[ℝ] ℝ)) :=
  LinearMap.mk₂ ℝ (fun U W ↦ U.2 W.1 - W.2 U.1) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- The Sasaki almost complex structure `J_Sas = [[0, j₀⁻¹], [-j₀, 0]]` on `T_b ⊕ T_f`, where
`j₀ : V ≃ V*` is the metric's musical isomorphism: `J_Sas (u, α) = (j₀⁻¹ α, -j₀ u)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-sasaki-almost-complex-structure. -/
def sasakiJ (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) : Module.End ℝ (V × (V →L[ℝ] ℝ)) :=
  LinearMap.prod (j₀.symm.toLinearMap ∘ₗ LinearMap.snd ℝ V (V →L[ℝ] ℝ))
    (-(j₀.toLinearMap ∘ₗ LinearMap.fst ℝ V (V →L[ℝ] ℝ)))

/-- The Sasaki metric `g_Sas(U, W) = ω(U, J_Sas W)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-sasaki-almost-complex-structure. -/
def sasakiMetric (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) : LinearMap.BilinForm ℝ (V × (V →L[ℝ] ℝ)) :=
  symplecticForm.compl₂ (sasakiJ j₀)

/-- The deformed almost complex structure `J_w = [[0, w⁻¹ j₀⁻¹], [-w j₀, 0]]` at a point where the
positive function `w` takes the value `w`: `J_w (u, α) = (w⁻¹ j₀⁻¹ α, -w j₀ u)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
noncomputable def deformedJ (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (w : ℝ) :
    Module.End ℝ (V × (V →L[ℝ] ℝ)) :=
  LinearMap.prod (w⁻¹ • (j₀.symm.toLinearMap ∘ₗ LinearMap.snd ℝ V (V →L[ℝ] ℝ)))
    (-(w • (j₀.toLinearMap ∘ₗ LinearMap.fst ℝ V (V →L[ℝ] ℝ))))

/-- The metric `g_w(U, W) = ω(U, J_w W)` of the deformed structure.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
noncomputable def deformedMetric (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (w : ℝ) :
    LinearMap.BilinForm ℝ (V × (V →L[ℝ] ℝ)) :=
  symplecticForm.compl₂ (deformedJ j₀ w)

/-- `J_w` as a complex structure (`J_w² = -1`) when `w ≠ 0`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
noncomputable def deformedComplexStructure (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (w : ℝ) (hw : w ≠ 0) :
    {J : Module.End ℝ (V × (V →L[ℝ] ℝ)) // J * J = -1} :=
  ⟨deformedJ j₀ w, LinearMap.ext fun U ↦ Prod.ext (by simp [deformedJ, smul_smul, hw])
    (by simp [deformedJ, smul_smul, hw])⟩

/-- The length `|ξ| = √(ξ (j₀⁻¹ ξ))` of a covector for the metric dual to `j₀`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
noncomputable def covectorNorm (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (ξ : V →L[ℝ] ℝ) : ℝ :=
  √(ξ (j₀.symm ξ))

end CotangentSpace

/-- The cutoff data of the conical structure: constants `0 < r₀ < r₁` and a smooth bump function
`b` with `b r = 0` for `r < r₀` and `b r = 1` for `r > r₁`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
structure ConicalCutoff where
  /-- Inner radius. -/
  r₀ : ℝ
  /-- Outer radius. -/
  r₁ : ℝ
  /-- The bump function `b`. -/
  bump : ℝ → ℝ
  r₀_pos : 0 < r₀
  r₀_lt_r₁ : r₀ < r₁
  bump_of_lt : ∀ r, r < r₀ → bump r = 0
  bump_of_gt : ∀ r, r₁ < r → bump r = 1
  contDiff_bump : ContDiff ℝ ∞ bump

namespace CotangentSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The weight `w(x, ξ) = |ξ|^(β · b(|ξ|))` (real power; `0 ^ 0 = 1` on the zero section).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
noncomputable def conicalWeight (c : ConicalCutoff) (β : ℝ) (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ))
    (ξ : V →L[ℝ] ℝ) : ℝ :=
  covectorNorm j₀ ξ ^ (β * c.bump (covectorNorm j₀ ξ))

/-- The conical almost complex structure `J_con = J_w` with `w = |ξ|^(b(|ξ|))` (`β = 1`) at
`(x, ξ)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
noncomputable def conicalJ (c : ConicalCutoff) (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (ξ : V →L[ℝ] ℝ) :
    Module.End ℝ (V × (V →L[ℝ] ℝ)) :=
  deformedJ j₀ (conicalWeight c 1 j₀ ξ)

/-- The conical metric `g_con = g_w` with `w = |ξ|^(b(|ξ|))` at `(x, ξ)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
noncomputable def conicalMetric (c : ConicalCutoff) (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ))
    (ξ : V →L[ℝ] ℝ) : LinearMap.BilinForm ℝ (V × (V →L[ℝ] ℝ)) :=
  deformedMetric j₀ (conicalWeight c 1 j₀ ξ)

@[simp] lemma symplecticForm_apply (U W : V × (V →L[ℝ] ℝ)) :
    symplecticForm U W = U.2 W.1 - W.2 U.1 := rfl

@[simp] lemma deformedJ_apply (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (w : ℝ) (U : V × (V →L[ℝ] ℝ)) :
    deformedJ j₀ w U = (w⁻¹ • j₀.symm U.2, -(w • j₀ U.1)) := rfl

@[simp] lemma sasakiJ_apply (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (U : V × (V →L[ℝ] ℝ)) :
    sasakiJ j₀ U = (j₀.symm U.2, -j₀ U.1) := rfl

end CotangentSpace

section WithComplexStructure

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A real vector space `W` with `J² = -1`, seen as a complex vector space in which `i` acts as `J`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.3.1, unnumbered.
Catalogue: rt-con-canonical-bundle-complex-manifold. -/
@[nolint unusedArguments]
def WithComplexStructure (_J : {J : Module.End ℝ W // J * J = -1}) : Type _ := W

variable (J : {J : Module.End ℝ W // J * J = -1})

instance : AddCommGroup (WithComplexStructure J) := inferInstanceAs (AddCommGroup W)

instance : Module ℂ (WithComplexStructure J) := Module.compHom W (Complex.lift J).toRingHom

/-- The canonical line `κ = (⋀^n_ℂ (W, J))*` with `n = dim_ℂ (W, J)`: the dual of the top exterior
power of `(W, J)` as a complex vector space. Here `n` is `Module.finrank ℂ`, and no finite
dimension is assumed: if `(W, J)` is infinite-dimensional then `n = 0`, and the type is the
fallback `(⋀^0_ℂ W)*`, a copy of `ℂ`, not the dual of a top exterior power.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.3.1, unnumbered.
Catalogue: rt-con-canonical-bundle-complex-manifold. -/
abbrev WithComplexStructure.canonicalLine : Type _ :=
  Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (WithComplexStructure J)) (WithComplexStructure J))

/-- The bicanonical line `κ^{⊗2} = κ ⊗_ℂ κ`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.3.1, unnumbered.
Catalogue: rt-con-canonical-bundle-complex-manifold. -/
abbrev WithComplexStructure.bicanonicalLine : Type _ :=
  TensorProduct ℂ (WithComplexStructure.canonicalLine J) (WithComplexStructure.canonicalLine J)

end WithComplexStructure

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The field `p ↦ J_w(p)` on `T*X`: at `p = (x, ξ)` it acts on `T_b ⊕ T_f ≃ T_xX × T*_xX`, for a
metric `g x : T_xX ≃ T*_xX` and a positive function `w` on `T*X`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
noncomputable def deformedJ (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))
    (w : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) → ℝ)
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    Module.End ℝ (TangentSpace I p.proj × (TangentSpace I p.proj →L[ℝ] ℝ)) :=
  CotangentSpace.deformedJ (g p.proj) (w p)

/-- The field `p ↦ J_con(p)` on `T*X`, at `p = (x, ξ)` the conical structure for the covector `ξ`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.3, unnumbered.
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
noncomputable def conicalJ (c : ConicalCutoff)
    (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    Module.End ℝ (TangentSpace I p.proj × (TangentSpace I p.proj →L[ℝ] ℝ)) :=
  CotangentSpace.conicalJ c (g p.proj) p.2

/-- The fibre at `p ∈ T*X` of the canonical bundle `κ` of `(T*X, J_w)`, `w > 0`. This is the dual
of a top exterior power only when `E` is finite-dimensional, which is not assumed here; otherwise
it is the `n = 0` fallback, a copy of `ℂ`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.3.1, unnumbered.
Catalogue: rt-con-canonical-bundle-complex-manifold. -/
abbrev canonicalLine (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))
    (w : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) → ℝ)
    (hw : ∀ p, 0 < w p)
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) : Type _ :=
  WithComplexStructure.canonicalLine
    (CotangentSpace.deformedComplexStructure (g p.proj) (w p) (hw p).ne')

end CotangentBundle

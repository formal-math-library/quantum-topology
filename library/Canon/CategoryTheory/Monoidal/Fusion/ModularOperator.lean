import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.CategoryTheory.Monoidal.Ribbon.Modular

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory TensorProduct

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The *left dimension* of `X` for a balancing `δ_X : X ≅ X**`: the loop with the dual strand on
the left, `𝟙 → X* ⊗ X** → X* ⊗ X → 𝟙` through `coev_{X*}`, `δ_X⁻¹` and `ev_X` (Barrett–Westbury's
left trace of `𝟙_X`, written with right duals).
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification of
sl₂ conformal field theories, §1, p. 14, unnumbered, prose.
Catalogue: qt-not-left-right-quantum-dimension-in-a-pivotal-category. -/
def leftDimOf {X : C} (δ : X ≅ (Xᘁ)ᘁ) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ δ.inv ≫ ε_ X Xᘁ

/-- The *right dimension* of `X` for a balancing `δ_X : X ≅ X**`: the loop with the dual strand on
the right, `𝟙 → X ⊗ X* → X** ⊗ X* → 𝟙` through `coev_X`, `δ_X` and `ev_{X*}` (EGNO's `Tr(δ_X)`).
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification of
sl₂ conformal field theories, §1, p. 14, unnumbered, prose.
Catalogue: qt-not-left-right-quantum-dimension-in-a-pivotal-category. -/
def rightDimOf {X : C} (δ : X ≅ (Xᘁ)ᘁ) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ δ.hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

end MonoidalCategory

/-- The *multiplicity pairing* `⟨X, Y⟩ = dim_k Hom(X, Y)`; for a simple `V_i`, `⟨V_i, X⟩` is the
multiplicity of `V_i` in `X`. It is `0` if `Hom(X, Y)` is not finite-dimensional.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification of
sl₂ conformal field theories, §1, p. 4, prose (standing notation before Definition 1.1).
Catalogue: qt-not-multiplicity-pairing-x-y. -/
def multiplicityPairing (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (X Y : C) : ℕ :=
  Module.finrank k (X ⟶ Y)

namespace RibbonCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The operator `s = D⁻¹ s̃` on `K(C) = ℂ ⊗_ℤ K₀(C)` of (4.2): the linear map with
`s[V] = D⁻¹ ∑_j s̃_{V,V_j} [V_j]` for every object `V`, `s̃_{V,W} = tr(c_{W,V*} c_{V*,W})`,
`j ∈ Π_C`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification of
sl₂ conformal field theories, equation (4.2).
Catalogue: qt-con-s-and-t-operators-of-a-modular-tensor-category. -/
def sOperator (D : ℂ) : Module.End ℂ (FusionAlgebra C) :=
  Classical.epsilon fun s : Module.End ℂ (FusionAlgebra C) => ∀ V : C,
    s ((1 : ℂ) ⊗ₜ GrothendieckRing.cls V) = D⁻¹ • ∑ᶠ j : SimpleClass C,
      qtrace ((β_ Vᘁ j.1.out).hom ≫ (β_ j.1.out Vᘁ).hom) •
        ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra C)

/-- The operator `t` on `K(C)` with matrix `t_ij = ζ⁻¹ δ_ij θ_i` of (4.1): the linear map with
`t[V] = ζ⁻¹ ∑_j ⟨V_j, V⟩ θ_j [V_j]` for every object `V` (so `t[V_i] = ζ⁻¹ θ_i [V_i]`).
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification of
sl₂ conformal field theories, equation (4.2).
Catalogue: qt-con-s-and-t-operators-of-a-modular-tensor-category. -/
def tOperator (ζ : ℂ) : Module.End ℂ (FusionAlgebra C) :=
  Classical.epsilon fun t : Module.End ℂ (FusionAlgebra C) => ∀ V : C,
    t ((1 : ℂ) ⊗ₜ GrothendieckRing.cls V) = ζ⁻¹ • ∑ᶠ j : SimpleClass C,
      ((multiplicityPairing ℂ j.1.out V : ℂ) * twistScalar j.1.out) •
        ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra C)

/-- `(D, ζ)` are the numbers of (4.1): the rank `D = (s₀₀)⁻¹`, a square root of `dim C = ∑ d_i²`,
and `ζ ≠ 0` such that `s = D⁻¹ S` and `t = ζ⁻¹ T` (`S` unnormalised, `T = diag(θ_i)`) satisfy the
relations `(st)³ = s²`, `s⁴ = 1` of `SL₂(ℤ)`. In CFT examples `ζ = e^{2πic/24}`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification of
sl₂ conformal field theories, §4, p. 18, prose (after eq. (4.1)-(4.2)).
Catalogue: qt-def-global-dimension-rank-of-a-modular-tensor-category-central-c. -/
structure IsModularNormalization [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (D ζ : ℂ) : Prop where
  /-- `D² = dim C`. -/
  sq_eq_globalDim : D ^ 2 = globalDim C
  /-- `ζ ≠ 0`. -/
  zeta_ne_zero : ζ ≠ 0
  /-- `(st)³ = s²`. -/
  st_cube : ((D⁻¹ • sMatrix C) *
      (ζ⁻¹ • Matrix.diagonal fun i : SimpleClass C => twistScalar i.1.out)) ^ 3 =
    (D⁻¹ • sMatrix C) ^ 2
  /-- `s⁴ = 1`. -/
  s_pow_four : (D⁻¹ • sMatrix C) ^ 4 = 1

end RibbonCategory

end CategoryTheory

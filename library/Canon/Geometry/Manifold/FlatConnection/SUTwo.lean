import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.AlgebraicGeometry.CharacterVariety.Goldman
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Geometry.Manifold.ChernSimons.Form
import Mathlib.Analysis.Quaternion

open MeasureTheory Set
open scoped Manifold ContDiff Real Quaternion

noncomputable section

namespace Quaternion

/-- The Lie algebra `G` of `SU(2) = unitary ℍ[ℝ]`: the pure imaginary quaternions, the real span
of `i, j, k`.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-not-su-2-as-unit-quaternions. -/
def pureImaginary : Submodule ℝ ℍ[ℝ] where
  carrier := {x | x.re = 0}
  add_mem' {x y} hx hy := by simp only [mem_ofPred_eq, re_add] at *; rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by simp only [mem_ofPred_eq, re_smul] at *; rw [hx, smul_zero]

/-- `(·,·)` on `G`: the standard scalar product `⟪x, y⟫ = Re(x ȳ)` of `ℍ`, for which `i, j, k` are
orthonormal.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-not-su-2-as-unit-quaternions. -/
def suTwoInner : LinearMap.BilinForm ℝ pureImaginary :=
  (innerₗ ℍ[ℝ]).compl₁₂ pureImaginary.subtype pureImaginary.subtype

/-- `⟨·,·⟩ = (2π²)⁻¹ (·,·)` on `G`.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-not-su-2-as-unit-quaternions. -/
def suTwoInnerNormalized : LinearMap.BilinForm ℝ pureImaginary :=
  (2 * π ^ 2)⁻¹ • suTwoInner

/-- `(x, y) = ⟪x, y⟫_ℝ`.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-not-su-2-as-unit-quaternions. -/
@[simp] theorem suTwoInner_apply (x y : pureImaginary) :
    suTwoInner x y = inner ℝ (x : ℍ[ℝ]) (y : ℍ[ℝ]) := rfl

end Quaternion

namespace FlatConnection

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] [ChartedSpace H S]

/-- The gauge group `Γ_SU(2)` of `Σ × SU(2) → Σ`: the smooth maps `Σ → SU(2)` (smooth as maps to
`ℍ`), with the pointwise product.
Here `Σ` is any manifold over any model with corners (no surface hypotheses), and
differentiable is read as `C^∞`. `SU(2)` is the unit quaternions `unitary ℍ[ℝ]`, and the maps
`Σ → SU(2)` are encoded in the unitary group `unitary (S → ℍ[ℝ])` of the pi-algebra.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-def-gauge-group-of-a-trivial-su-2-principal-bundle. -/
def suTwoGaugeGroup : Subgroup (unitary (S → ℍ[ℝ])) where
  carrier := {g | ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (g : S → ℍ[ℝ])}
  one_mem' := contMDiff_const
  mul_mem' {g h} hg hh := contDiff_mul.comp_contMDiff (hg.prodMk_space hh)
  inv_mem' {g} hg := by
    show ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((g⁻¹ : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ])
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
    exact (LinearMap.toContinuousLinearMap (LinearMap.mk (R := ℝ) ⟨(star : ℍ[ℝ] → ℍ[ℝ]), star_add⟩
      fun c x ↦ by simp only [Quaternion.star_smul, RingHom.id_apply])).contMDiff.comp hg

/-- `Ω¹(Σ, G)`, the connections on `Σ × SU(2) → Σ`: smooth 1-forms with values in `G`.
Here `Σ` is any smooth manifold over any model with corners, and smoothness is tested on the
evaluation map `TΣ → ℍ`, `v ↦ a v.1 v.2`, over the tangent bundle.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-def-gauge-group-of-a-trivial-su-2-principal-bundle. -/
def suTwoForms [IsManifold I ∞ S] : Submodule ℝ (∀ x : S, TangentSpace I x →L[ℝ] ℍ[ℝ]) where
  carrier := {a | ContMDiff I.tangent 𝓘(ℝ, ℍ[ℝ]) ∞ (fun v : TangentBundle I S ↦ a v.1 v.2) ∧
    ∀ x v, (a x v).re = 0}
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, fun x v ↦ by
    simp only [Pi.add_apply, add_apply, Quaternion.re_add, ha.2 x v, hb.2 x v,
      add_zero]⟩
  zero_mem' := ⟨contMDiff_const, fun _ _ ↦ rfl⟩
  smul_mem' c a ha := ⟨(contDiff_const_smul c).contMDiff.comp ha.1, fun x v ↦ by
    simp only [Pi.smul_apply, smul_apply, Quaternion.re_smul, ha.2 x v,
      smul_eq_mul, mul_zero]⟩

/-- The gauge action `a^g = g⁻¹ a g + g⁻¹ dg` of `Γ_SU(2)` on `ℍ`-valued 1-forms (a right action;
it preserves `Ω¹(Σ, G)`).
The formula is defined on all raw `ℍ`-valued families `a`, not only on `suTwoForms`, and
for any manifold `Σ` over any model with corners.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-def-gauge-group-of-a-trivial-su-2-principal-bundle. -/
def suTwoGaugeAct (g : suTwoGaugeGroup I S) (a : ∀ x : S, TangentSpace I x →L[ℝ] ℍ[ℝ]) (x : S) :
    TangentSpace I x →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x)) ∘L
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x) ∘L a x +
      @id (TangentSpace I x →L[ℝ] ℍ[ℝ])
        (mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((g : unitary (S → ℍ[ℝ])) : S → ℍ[ℝ]) x))

end Gauge

section Moduli

variable (S : Type*) [TopologicalSpace S] (x₀ : S)

/-- `M(Σ, SU(2)) = Hom(π₁(Σ, x₀), SU(2))/SU(2)`, the library's `Skein.HomConjQuotient`.
In the source `Σ` is a connected, compact, oriented surface without boundary (§4.1, first
sentence). Here `S` is any pointed topological space, so the type is wider than the source's.
The product of `π₁(Σ, x₀)` is that of Mathlib's `FundamentalGroup`.
See more: marche-sqrt-minus-one, §4.1, unnumbered.
Catalogue: qt-def-moduli-space-of-flat-su-2-connections. -/
abbrev ModuliSpaceSU2 : Type _ :=
  Skein.HomConjQuotient (FundamentalGroup S x₀) (unitary ℍ[ℝ])

/-- `M(Σ, SO(3)) = Ω¹_flat(Σ, G)/Γ_SO(3)`: the classes in `Hom(π₁(Σ, x₀), SO(3))/SO(3)`,
`SO(3) = SU(2)/{±1}`, of holonomies of flat connections on the trivial bundle, i.e. those lifting to
`SU(2)`.
See more: marche-sqrt-minus-one, §4.2, unnumbered.
Catalogue: qt-def-moduli-space-of-flat-so-3-connections. -/
def moduliSpaceSO3 : Set (Skein.HomConjQuotient (FundamentalGroup S x₀)
    (unitary ℍ[ℝ] ⧸ Subgroup.center (unitary ℍ[ℝ]))) :=
  range (Quotient.map (sa := Skein.homConjSetoid (FundamentalGroup S x₀) (unitary ℍ[ℝ]))
    (sb := Skein.homConjSetoid _ _) (fun ρ ↦ (QuotientGroup.mk' _).comp ρ) fun _ _ ⟨g, h⟩ ↦
    ⟨QuotientGroup.mk' _ g, fun γ ↦ by simp only [MonoidHom.comp_apply, h, map_mul, map_inv]⟩)

/-- `λ.ρ`, `(λ.ρ)(x) = λ(x) ρ(x)`, for `λ : Γ → {±1} = ℤˣ` (a class in `H¹(Σ; ℤ₂)` for
`Γ = π₁(Σ)`) and `ρ : Γ → SU(2)`.
See more: marche-sqrt-minus-one, §4.2, unnumbered.
Catalogue: qt-def-action-of-h-z2-on-su-2-representations. -/
def signTwist {Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ) (ρ : Γ →* unitary ℍ[ℝ]) :
    Γ →* unitary ℍ[ℝ] where
  toFun x := if χ x = 1 then ρ x else -ρ x
  map_one' := by simp only [map_one, if_true]
  map_mul' x y := by
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (χ x) with hx | hx <;>
      rcases Int.units_eq_one_or (χ y) with hy | hy <;>
      simp only [map_mul, hx, hy, mul_one, mul_neg, neg_mul, neg_neg, hne, ↓reduceIte]

end Moduli

end FlatConnection

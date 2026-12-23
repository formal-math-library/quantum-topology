/-
The line bundle on the square of the Lie algebra of a torus given by a bilinear form on its
integral lattice, with the lifted action of the lattice.
-/
import Canon.Lemmas.Geometry.Torus.CartanFormA2
import Mathlib.Data.Bundle
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The line bundle on `t × t` determined by a bilinear form on the integral lattice

Let `T` be a torus with Lie algebra `t` and integral lattice `Λ`, the kernel of the exponential
map, so that `t = ℝ ⊗ Λ` and `T = t / Λ`.  Let `⟨·,·⟩` be a symmetric bilinear form on `Λ` with
integer values and `B` a bilinear form on `Λ` with integer values, not necessarily symmetric,
with `B(π₁, π₂) + B(π₂, π₁) = ⟨π₁, π₂⟩`.  The trivial hermitian complex line bundle `K` over
`t × t` carries a lift of the action of `Λ × Λ` on `t × t` by translations: the element
`(π, π')` sends the fibre at `(ξ, ξ')` to the fibre at `(ξ + π, ξ' + π')` by multiplication by
`e((B(π, ξ') - B(ξ, π') + B(π, π')) / 2)`, where `e(x) = exp(2πi x)` and `B` is extended
`ℝ`-bilinearly to `t`.

## Main definitions

* `LatticeLineBundle.IsRefinement`: the relation `B(π₁, π₂) + B(π₂, π₁) = ⟨π₁, π₂⟩`.
* `LatticeLineBundle.multiplier`: the scalar `e((B(π, ξ') - B(ξ, π') + B(π, π')) / 2)`.
* `LatticeLineBundle.liftedAction`: the action of `Λ × Λ` on the total space of `K`.

## Main statements

* `LatticeLineBundle.multiplier_add`: the scalars form a cocycle for the translations, since
  the values of `B` on `Λ` are integers; this is why they lift the action.
-/

namespace LatticeLineBundle

open scoped TensorProduct

variable {Λ : Type*} [AddCommGroup Λ]

/-- The bilinear form `B` on the lattice `Λ` refines the bilinear form `form`:
`B(π₁, π₂) + B(π₂, π₁) = ⟨π₁, π₂⟩` for all `π₁`, `π₂` in `Λ`. -/
def IsRefinement (form B : LinearMap.BilinForm ℤ Λ) : Prop :=
  ∀ π₁ π₂ : Λ, B π₁ π₂ + B π₂ π₁ = form π₁ π₂

/-- The scalar `e((B(π, ξ') - B(ξ, π') + B(π, π')) / 2)` of the unit circle by which the element
`g = (π, π')` of `Λ × Λ` acts on the fibre at the point `p = (ξ, ξ')` of `t × t`, where
`t = ℝ ⊗ Λ`, the form `B` is extended `ℝ`-bilinearly to `t`, the element `π` of `Λ` is the
point `1 ⊗ π` of `t`, and `e(x) = exp(2πi x)`. -/
noncomputable def multiplier (B : LinearMap.BilinForm ℤ Λ) (g : Λ × Λ)
    (p : (ℝ ⊗[ℤ] Λ) × (ℝ ⊗[ℤ] Λ)) : Circle :=
  Real.fourierChar ((B.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℤ] g.1) p.2 -
    B.baseChange ℝ p.1 ((1 : ℝ) ⊗ₜ[ℤ] g.2) + (B g.1 g.2 : ℝ)) / 2)

/-- The multiplier of the zero element is `1`. -/
theorem multiplier_zero (B : LinearMap.BilinForm ℤ Λ) (p : (ℝ ⊗[ℤ] Λ) × (ℝ ⊗[ℤ] Λ)) :
    multiplier B 0 p = 1 := by
  simp [multiplier]

/-- The multiplier is a cocycle for the action of `Λ × Λ` on `t × t` by translations: the two
sides differ by `e(B(π₂, π₁'))` for `g = (π₁, π₁')` and `h = (π₂, π₂')`, which is `1` since the
values of `B` on `Λ` are integers. -/
theorem multiplier_add (B : LinearMap.BilinForm ℤ Λ) (g h : Λ × Λ)
    (p : (ℝ ⊗[ℤ] Λ) × (ℝ ⊗[ℤ] Λ)) :
    multiplier B (g + h) p =
      multiplier B g (p + ((1 : ℝ) ⊗ₜ[ℤ] h.1, (1 : ℝ) ⊗ₜ[ℤ] h.2)) * multiplier B h p := by
  simp only [multiplier, ← AddChar.map_add_eq_mul]
  conv_rhs => rw [← CartanFormA2.fourierChar_add_intCast _ (B h.1 g.2)]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, map_add, LinearMap.add_apply,
    LinearMap.BilinForm.baseChange_tmul, mul_one, zsmul_eq_mul]
  push_cast
  ring

/-- The line bundle on `t × t` determined by the bilinear form `B`, for a torus with Lie algebra
`t = ℝ ⊗ Λ` and integral lattice `Λ`, a symmetric bilinear form `form` on `Λ` and a bilinear
form `B` on `Λ` with `B(π₁, π₂) + B(π₂, π₁) = ⟨π₁, π₂⟩`: the trivial hermitian complex line
bundle `K` over `t × t` with the lift of the action of `Λ × Λ` on `t × t` by translations,
given as an action of `Λ × Λ` on the total space of `K`.  The element `g = (π, π')` sends the
point `z` of the fibre at `(ξ, ξ')` to the point `e((B(π, ξ') - B(ξ, π') + B(π, π')) / 2) z` of
the fibre at `(ξ + π, ξ' + π')`; the zero element acts as the identity by `multiplier_zero`, and
a sum acts as the composite by the cocycle relation `multiplier_add`.

See more: fhlt-tqft-compact-lie-groups p.19
See more: fhlt-tqft-compact-lie-groups p.19
Convention: the torus is given by its integral lattice `Λ`, free of finite rank: `t = ℝ ⊗ Λ`, `T = t / Λ`; the class in `H⁴(BT)` enters only through its symmetric form on `Λ`; `K` is Mathlib's trivial bundle with fibre `ℂ` and its norm; the action is an `AddAction` on the total space. -/
@[instance_reducible] noncomputable def liftedAction [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (form : LinearMap.BilinForm ℤ Λ) (_hform : form.IsSymm) (B : LinearMap.BilinForm ℤ Λ)
    (_hB : IsRefinement form B) :
    AddAction (Λ × Λ) (Bundle.TotalSpace ℂ (Bundle.Trivial ((ℝ ⊗[ℤ] Λ) × (ℝ ⊗[ℤ] Λ)) ℂ)) where
  vadd g x :=
    ⟨x.proj + ((1 : ℝ) ⊗ₜ[ℤ] g.1, (1 : ℝ) ⊗ₜ[ℤ] g.2), (multiplier B g x.proj : ℂ) * x.snd⟩
  zero_vadd x := by
    apply (Bundle.TotalSpace.toProd _ _).injective
    refine Prod.ext ?_ ?_
    · show x.proj + ((1 : ℝ) ⊗ₜ[ℤ] (0 : Λ), (1 : ℝ) ⊗ₜ[ℤ] (0 : Λ)) = x.proj
      simp
    · show (multiplier B 0 x.proj : ℂ) * x.snd = x.snd
      rw [multiplier_zero, Circle.coe_one, one_mul]
  add_vadd g h x := by
    apply (Bundle.TotalSpace.toProd _ _).injective
    refine Prod.ext ?_ ?_
    · show x.proj + ((1 : ℝ) ⊗ₜ[ℤ] (g + h).1, (1 : ℝ) ⊗ₜ[ℤ] (g + h).2) =
        x.proj + ((1 : ℝ) ⊗ₜ[ℤ] h.1, (1 : ℝ) ⊗ₜ[ℤ] h.2) +
          ((1 : ℝ) ⊗ₜ[ℤ] g.1, (1 : ℝ) ⊗ₜ[ℤ] g.2)
      simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, add_assoc, Prod.mk_add_mk]
      congr 1
      rw [add_comm ((1 : ℝ) ⊗ₜ[ℤ] g.1), add_comm ((1 : ℝ) ⊗ₜ[ℤ] g.2)]
    · show (multiplier B (g + h) x.proj : ℂ) * x.snd =
        (multiplier B g (x.proj + ((1 : ℝ) ⊗ₜ[ℤ] h.1, (1 : ℝ) ⊗ₜ[ℤ] h.2)) : ℂ) *
          ((multiplier B h x.proj : ℂ) * x.snd)
      rw [multiplier_add, Circle.coe_mul, mul_assoc]

end LatticeLineBundle

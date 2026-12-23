import Canon.AlgebraicTopology.SteenrodAlgebra.AOneModule
import Canon.AlgebraicTopology.SteenrodAlgebra.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

open CategoryTheory MonoidalCategory Opposite MvPolynomial

universe u v w

namespace SteenrodAlgebra

/-- The *Wu formula* for a Thom class `U` with Stiefel–Whitney classes `w = (wₙ)`: `Sqⁿ(U) = wₙ · U`
for every `n ≥ 0`. Here `U` lies in a module `T` (the cohomology of the Thom spectrum of a possibly
virtual bundle over `B`) over the mod 2 Steenrod algebra and over `H` (`= H^*(B; 𝔽₂)`, acting by
cup product through the Thom isomorphism). At `n = 0` it forces `w₀ · U = U`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 123, prose.
Catalogue: qt-def-wu-formula. -/
def SatisfiesWuFormula {H : Type u} {T : Type v} [CommRing H] [AddCommGroup T] [Module H T]
    [Module (SteenrodAlgebra 2) T] (U : T) (w : ℕ → H) : Prop :=
  ∀ n : ℕ, power 2 n • U = w n • U

/-- The grading of `𝔽₂ᵏ` in which the `j`-th standard basis vector (a cell) has degree
`deg j`. The degree-`n` part consists of the vectors supported on cells of degree `n`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 125, prose.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 128-129, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mso-3-splitting,
qt-con-the-a1-modules-m-and-n-used-in-the-mo-2-splitting. -/
def cellGrading {k : ℕ} (deg : Fin k → ℤ) (n : ℤ) : AddSubgroup (Fin k → ZMod 2) where
  carrier := {v | ∀ j, deg j ≠ n → v j = 0}
  add_mem' := fun ha hb j hj => by simp only [Pi.add_apply, ha j hj, hb j hj, add_zero]
  zero_mem' := fun _ _ => rfl
  neg_mem' := fun ha j hj => by simp only [Pi.neg_apply, ha j hj, neg_zero]

namespace MOTwo

variable {M : Type u} [AddCommGroup M] [Module (ZMod 2) M]
  [Module (MvPolynomial (Fin 2) (ZMod 2)) M]

/-- The filtration `Fₙ ⊂ H^*(MO(2))`: the `𝔽₂`-span of `U w₁ⁱ w₂ʲ` for `i ≥ 0` and `j ≤ n`. Here
`H^*(BO(2)) = 𝔽₂[w₁, w₂]` is `MvPolynomial (Fin 2) (ZMod 2)` with `X 0 = w₁`, `X 1 = w₂`, acting on
`H^*(MO(2))` by cup product, and `U` is the Thom class. By the Thom isomorphism these elements form
a basis. `Fₙ = 0` for `n < 0`; in particular `F₋₁ = 0`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 128, prose.
Catalogue: qt-con-the-filtration-f-n-of-h-mo-2. -/
def filtration (U : M) (n : ℤ) : Submodule (ZMod 2) M :=
  Submodule.span (ZMod 2)
    {x | ∃ i j : ℕ, (j : ℤ) ≤ n ∧ (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) (ZMod 2)) • U = x}

/-- The subquotient `F̄ₙ ⊂ H^*(MO(2))`: the `𝔽₂`-span of `U w₁ⁱ w₂ⁿ` for `i ≥ 0`, so that
`Fₙ ≅ ⊕_{j ≤ n} F̄ⱼ` and `Fₙ / Fₙ₋₁ ≅ F̄ₙ`. `F̄ₙ = 0` for `n < 0`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 128, prose.
Catalogue: qt-con-the-filtration-f-n-of-h-mo-2. -/
def filtrationBar (U : M) (n : ℤ) : Submodule (ZMod 2) M :=
  Submodule.span (ZMod 2)
    {x | ∃ i j : ℕ, (j : ℤ) = n ∧ (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) (ZMod 2)) • U = x}

/-- The underlying space `𝔽₂` of the `A(1)`-module `N` of the `MO(2)` splitting
`H^*(MO(2)) ≅ 𝔽₂[w₂⁴] ⊗ (M ⊕ N) ⊕ free`: one cell, the class `U w₂³`. The module `M` is the Joker
`SteenrodAlgebra.Joker`, spanned by `U, U w₁, U w₂, U (w₁w₂ + w₁³), U w₁²w₂`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 128-129, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mo-2-splitting. -/
abbrev N : Type := Fin 1 → ZMod 2

/-- The `A(1)`-action on `N`: `Sq¹` and `Sq²` act by zero (`Sq¹(U w₂³) = Sq²(U w₂³) = 0`).
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 128-129, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mo-2-splitting. -/
def N.action : AOneGenerators (Module.End (ZMod 2) N) where
  sq1 := 0
  sq2 := 0
  sq1_mul_sq1 := mul_zero _
  sq2_mul_sq2 := mul_zero _
  sq1_sq2_sq1_sq2 := rfl

/-- The grading of `N`: its cell `U w₂³` lies in degree `6` (with `U` in degree `0`).
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 128-129, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mo-2-splitting. -/
def N.grading : ℤ → AddSubgroup N := cellGrading ![6]

end MOTwo

namespace MSOThree

/-- The underlying space `𝔽₂³` of the `A(1)`-module `M` of the map (D.4)
`(M ⊕ N) ⊗ 𝔽₂[w₂⁴] → H^*(MSO(3))`, with cells `U, U w₂, U w₃`. It is `A(1)·U`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 125, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mso-3-splitting. -/
abbrev M : Type := Fin 3 → ZMod 2

/-- The `A(1)`-action on `M`: `Sq² U = U w₂` and `Sq¹(U w₂) = U w₃`; every other operation is zero.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 125, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mso-3-splitting. -/
def M.action : AOneGenerators (Module.End (ZMod 2) M) where
  sq1 := LinearMap.pi (![0, 0, LinearMap.proj 1] : Fin 3 → M →ₗ[ZMod 2] ZMod 2)
  sq2 := LinearMap.pi (![0, LinearMap.proj 0, 0] : Fin 3 → M →ₗ[ZMod 2] ZMod 2)
  sq1_mul_sq1 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Module.End.mul_apply,
        LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        LinearMap.coe_proj, Function.eval, LinearMap.zero_apply, Pi.zero_apply]
  sq2_mul_sq2 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Module.End.mul_apply,
        LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        LinearMap.coe_proj, Function.eval, LinearMap.zero_apply]
  sq1_sq2_sq1_sq2 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Module.End.mul_apply,
        LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        LinearMap.coe_proj, Function.eval, LinearMap.zero_apply]

/-- The grading of `M`: the cells `U, U w₂, U w₃` lie in degrees `0, 2, 3`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 125, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mso-3-splitting. -/
def M.grading : ℤ → AddSubgroup M := cellGrading ![0, 2, 3]

/-- The underlying space `𝔽₂⁷` of the `A(1)`-module `N` of (D.4). Its cells are `U w₂²`, `U w₂w₃`,
`U (w₂³ + w₃²)`, `U w₃²`, `U w₂²w₃`, `U w₂w₃²`, `U w₃³`: all of `H^*(MSO(3))` in degrees `4` to `7`,
and one class in each of degrees `8` and `9`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 125, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mso-3-splitting. -/
abbrev N : Type := Fin 7 → ZMod 2

/-- The `A(1)`-action on `N` (cells `e₀, …, e₆` as listed for `N`). `Sq¹` sends `e₁ ↦ e₃`,
`e₂ ↦ e₄`, `e₅ ↦ e₆`, and `Sq²` sends `e₀ ↦ e₂`, `e₁ ↦ e₄`, `e₃ ↦ e₅`, `e₄ ↦ e₆`. For instance
`Sq²(U w₂²) = U (w₂³ + w₃²)` and `Sq¹(U w₂w₃) = U w₃²`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 125, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mso-3-splitting. -/
def N.action : AOneGenerators (Module.End (ZMod 2) N) where
  sq1 := LinearMap.pi (![0, 0, 0, LinearMap.proj 1, LinearMap.proj 2, 0, LinearMap.proj 5] :
    Fin 7 → N →ₗ[ZMod 2] ZMod 2)
  sq2 := LinearMap.pi (![0, 0, LinearMap.proj 0, 0, LinearMap.proj 1, LinearMap.proj 3,
    LinearMap.proj 4] : Fin 7 → N →ₗ[ZMod 2] ZMod 2)
  sq1_mul_sq1 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Module.End.mul_apply,
        LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        LinearMap.coe_proj, Function.eval, LinearMap.zero_apply, Pi.zero_apply]
  sq2_mul_sq2 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Module.End.mul_apply,
        LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        LinearMap.coe_proj, Function.eval, LinearMap.zero_apply]
  sq1_sq2_sq1_sq2 := LinearMap.ext fun v => funext fun j => by
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Module.End.mul_apply,
        LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        LinearMap.coe_proj, Function.eval, LinearMap.zero_apply]

/-- The grading of `N`: its cells lie in degrees `4, 5, 6, 6, 7, 8, 9`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 125, prose.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mso-3-splitting. -/
def N.grading : ℤ → AddSubgroup N := cellGrading ![4, 5, 6, 6, 7, 8, 9]

end MSOThree

namespace KoSetting

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Type w} [Ring A]
  [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g)

/-- A *`ko`-factorisation of the connective cover* of a spectrum `E`. It is a spectrum `W` with
finite mod 2 cohomology and a map `ko ∧ W → E` that exhibits `ko ∧ W` as the `(-1)`-connected
cover of `E`: `πₙ(ko ∧ W) = 0` for `n < 0`, and the map is an isomorphism on `πₙ` for `n ≥ 0`.
The finite spectrum `W` of the source is such a factorisation for `E = S⁻³ ∧ KO`, the case
`s = 3`. Its cell diagram is drawn in the source. `W` is data: `ko ∧ W` does not determine `W`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 123, prose.
Catalogue: qt-con-the-finite-spectrum-w. -/
structure ConnectiveCoverFactor (E : C) where
  /-- The finite spectrum `W`. -/
  obj : C
  /-- The map `ko ∧ W → E`. -/
  toCover : S.ko ⊗ obj ⟶ E
  /-- `ko ∧ W` is `(-1)`-connected. -/
  isZero_homotopy (n : ℤ) : n < 0 → Limits.IsZero ((S.homotopy n).obj (S.ko ⊗ obj))
  /-- `ko ∧ W → E` is an isomorphism on `πₙ` for `n ≥ 0`. -/
  isIso_homotopy (n : ℤ) : 0 ≤ n → IsIso ((S.homotopy n).map toCover)
  /-- `W` is finite: `H^*(W; 𝔽₂)` is a finite set. -/
  finite_cohomology : Finite (S.cohomology.obj (op obj))

end KoSetting

end SteenrodAlgebra

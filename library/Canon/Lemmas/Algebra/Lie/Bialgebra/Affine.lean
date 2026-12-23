import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Tactic.Module

/-!
The non-abelian two-dimensional Lie algebra over `ℚ` with two Lie bialgebra structures on it.
It does not depend on the deformation theory, so that the examples about
`Canon.Algebra.Lie.Bialgebra.Deformation` can import it.
-/

noncomputable section

namespace AffineDerivationExample

open TensorProduct

/-- The two-dimensional rational vector space that carries the non-abelian Lie algebra with
basis `x`, `y` and bracket `⁅x, y⁆ = y`. -/
def AffineLie : Type := ℚ × ℚ

namespace AffineLie

/-- The additive group structure of `AffineLie`, that of `ℚ × ℚ`. -/
instance : AddCommGroup AffineLie := inferInstanceAs (AddCommGroup (ℚ × ℚ))

/-- The rational vector space structure of `AffineLie`, that of `ℚ × ℚ`. -/
instance : Module ℚ AffineLie := inferInstanceAs (Module ℚ (ℚ × ℚ))

/-- The coordinate of `a` along `x`. -/
def fst (a : AffineLie) : ℚ := @Prod.fst ℚ ℚ a

/-- The coordinate of `a` along `y`. -/
def snd (a : AffineLie) : ℚ := @Prod.snd ℚ ℚ a

/-- Two elements with the same coordinates are equal. -/
theorem ext {a b : AffineLie} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b :=
  Prod.ext h₁ h₂

/-- The coordinate along `x` of a sum is the sum of the coordinates along `x`. -/
@[simp] theorem fst_add (a b : AffineLie) : (a + b).fst = a.fst + b.fst := rfl

/-- The coordinate along `y` of a sum is the sum of the coordinates along `y`. -/
@[simp] theorem snd_add (a b : AffineLie) : (a + b).snd = a.snd + b.snd := rfl

/-- The coordinate along `x` of the multiple `t • a` is `t` times that of `a`. -/
@[simp] theorem fst_smul (t : ℚ) (a : AffineLie) : (t • a).fst = t * a.fst := rfl

/-- The coordinate along `y` of the multiple `t • a` is `t` times that of `a`. -/
@[simp] theorem snd_smul (t : ℚ) (a : AffineLie) : (t • a).snd = t * a.snd := rfl

/-- The coordinate of `0` along `x` is `0`. -/
@[simp] theorem fst_zero : (0 : AffineLie).fst = 0 := rfl

/-- The coordinate of `0` along `y` is `0`. -/
@[simp] theorem snd_zero : (0 : AffineLie).snd = 0 := rfl

/-- The coordinate of `-a` along `x` is minus that of `a`. -/
@[simp] theorem fst_neg (a : AffineLie) : (-a).fst = -a.fst := rfl

/-- The coordinate of `-a` along `y` is minus that of `a`. -/
@[simp] theorem snd_neg (a : AffineLie) : (-a).snd = -a.snd := rfl

/-- The coordinate along `x` of a difference is the difference of the coordinates along `x`. -/
@[simp] theorem fst_sub (a b : AffineLie) : (a - b).fst = a.fst - b.fst := rfl

/-- The coordinate along `y` of a difference is the difference of the coordinates along `y`. -/
@[simp] theorem snd_sub (a b : AffineLie) : (a - b).snd = a.snd - b.snd := rfl

/-- The bracket of `AffineLie`: `⁅a, b⁆` has the coordinates `0` and `a.fst * b.snd - a.snd *
b.fst`. -/
instance : Bracket AffineLie AffineLie :=
  ⟨fun a b => ((0, a.fst * b.snd - a.snd * b.fst) : ℚ × ℚ)⟩

/-- The coordinate of a bracket along `x` is `0`. -/
@[simp] theorem fst_lie (a b : AffineLie) : (⁅a, b⁆ : AffineLie).fst = 0 := rfl

/-- The coordinate of the bracket `⁅a, b⁆` along `y` is `a.fst * b.snd - a.snd * b.fst`. -/
@[simp] theorem snd_lie (a b : AffineLie) :
    (⁅a, b⁆ : AffineLie).snd = a.fst * b.snd - a.snd * b.fst := rfl

/-- With this bracket `AffineLie` is a Lie ring. -/
instance : LieRing AffineLie :=
  { (inferInstance : AddCommGroup AffineLie), (inferInstance : Bracket AffineLie AffineLie) with
    add_lie := fun _ _ _ => ext (by simp) (by simp; ring)
    lie_add := fun _ _ _ => ext (by simp) (by simp; ring)
    lie_self := fun _ => ext (by simp) (by simp; ring)
    leibniz_lie := fun _ _ _ => ext (by simp) (by simp; ring) }

/-- With this bracket `AffineLie` is a Lie algebra over `ℚ`. -/
instance : LieAlgebra ℚ AffineLie :=
  { (inferInstance : Module ℚ AffineLie) with
    lie_smul := fun _ _ _ => ext (by simp) (by simp; ring) }

/-- The basis vector `x = (1, 0)`. -/
def x : AffineLie := ((1, 0) : ℚ × ℚ)

/-- The basis vector `y = (0, 1)`. -/
def y : AffineLie := ((0, 1) : ℚ × ℚ)

/-- The coordinate of `x` along `x` is `1`. -/
@[simp] theorem fst_x : x.fst = 1 := rfl

/-- The coordinate of `x` along `y` is `0`. -/
@[simp] theorem snd_x : x.snd = 0 := rfl

/-- The coordinate of `y` along `x` is `0`. -/
@[simp] theorem fst_y : y.fst = 0 := rfl

/-- The coordinate of `y` along `y` is `1`. -/
@[simp] theorem snd_y : y.snd = 1 := rfl

/-- The defining bracket `⁅x, y⁆ = y`. -/
theorem lie_x_y : ⁅x, y⁆ = y := ext (by simp) (by simp)

/-- The bracket in the other order: `⁅y, x⁆ = -y`. -/
theorem lie_y_x : ⁅y, x⁆ = -y := ext (by simp) (by simp)

/-- The basis vector `y` is not zero. -/
theorem y_ne_zero : y ≠ 0 := fun h => by
  have := congrArg snd h
  simp at this

/-- The two basis vectors differ. -/
theorem x_ne_y : x ≠ y := fun h => by
  have := congrArg fst h
  simp at this

/-- The first coordinate as a linear form. -/
def fstL : AffineLie →ₗ[ℚ] ℚ where
  toFun := fst
  map_add' := fst_add
  map_smul' t a := by simp

/-- The linear form `fstL` takes `a` to its coordinate along `x`. -/
@[simp] theorem fstL_apply (a : AffineLie) : fstL a = a.fst := rfl

/-- The second coordinate as a linear form. -/
def sndL : AffineLie →ₗ[ℚ] ℚ where
  toFun := snd
  map_add' := snd_add
  map_smul' t a := by simp

/-- The linear form `sndL` takes `a` to its coordinate along `y`. -/
@[simp] theorem sndL_apply (a : AffineLie) : sndL a = a.snd := rfl

/-- The skew tensor `x ∧ y = x ⊗ y - y ⊗ x`. -/
def wedge : AffineLie ⊗[ℚ] AffineLie := x ⊗ₜ y - y ⊗ₜ x

/-- The adjoint action on `x ∧ y` is multiplication by the first coordinate. -/
theorem lie_wedge (a : AffineLie) : ⁅a, wedge⁆ = a.fst • wedge := by
  have hx : ⁅a, x⁆ = (-a.snd) • y := ext (by simp) (by simp)
  have hy : ⁅a, y⁆ = a.fst • y := ext (by simp) (by simp)
  simp only [wedge, lie_sub, LieModule.lie_tmul_right, hx, hy, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_sub]
  abel

/-- The Lie bialgebra structure with cocommutator `δ a = a.snd • x ∧ y`, so `δ x = 0` and
`δ y = x ∧ y`. -/
def standard : LieBialgebra ℚ AffineLie where
  cobracket := sndL.smulRight wedge
  cobracket_mem_span a := by
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, y, rfl⟩)
  coJacobi := LinearMap.ext fun a => by
    simp [wedge, TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    module
  cocycle := Subtype.ext <| LinearMap.ext fun a => LinearMap.ext fun b => by
    simp [lie_wedge]
    module

/-- The cocommutator of `standard` on an element. -/
theorem standard_cobracket_apply (a : AffineLie) : standard.cobracket a = a.snd • wedge := rfl

/-- The coboundary Lie bialgebra structure with cocommutator `δ a = ⁅a, x ∧ y⁆ = a.fst • x ∧ y`. -/
def jordanian : LieBialgebra ℚ AffineLie where
  cobracket := fstL.smulRight wedge
  cobracket_mem_span a := by
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, y, rfl⟩)
  coJacobi := LinearMap.ext fun a => by
    simp [wedge, TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    module
  cocycle := Subtype.ext <| LinearMap.ext fun a => LinearMap.ext fun b => by
    simp [lie_wedge]
    module

/-- The cocommutator of `jordanian` on an element. -/
theorem jordanian_cobracket_apply (a : AffineLie) : jordanian.cobracket a = a.fst • wedge := rfl

/-- `jordanian` is the coboundary structure of `r = x ∧ y`. -/
theorem jordanian_isCoboundary : jordanian.IsCoboundary wedge :=
  ⟨Submodule.subset_span ⟨x, y, rfl⟩, LinearMap.ext fun a => (lie_wedge a).symm⟩

/-- The bracket map sends `x ∧ y` to `2 • y`. -/
theorem toModuleHom_wedge :
    (LieModule.toModuleHom ℚ AffineLie AffineLie : AffineLie ⊗[ℚ] AffineLie →ₗ[ℚ] AffineLie)
      wedge = (2 : ℚ) • y := by
  simp only [wedge, map_sub, LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply,
    lie_x_y, lie_y_x, sub_neg_eq_add, two_smul]

end AffineLie

end AffineDerivationExample

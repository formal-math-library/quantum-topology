import Canon.FrobeniusSchur.Indicator
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Generalized Frobenius–Schur indicators

Let `C` be a `k`-linear pivotal monoidal category, `V` an object of `C` and `X` an object of the
Drinfeld centre of `C`, that is an object of `C` with a half-braiding `X ⊗ U ≅ U ⊗ X`.  For
integers `m` and `l`, Ng and Schauenburg attach to these data a scalar `ν^X_{m,l}(V)`: the trace
of the operator on `Hom(X, V^{⊗m})` that turns `l` tensor factors of `V` once around `X`.  For
the unit object of the centre, `m ≥ 1` and `l = 1` it is the Frobenius–Schur indicator `ν_m(V)`.

Duals are Mathlib's right duals `Vᘁ`, with `η_ V Vᘁ : 𝟙 ⟶ V ⊗ Vᘁ` and `ε_ V Vᘁ : Vᘁ ⊗ V ⟶ 𝟙`;
the centre is Mathlib's `CategoryTheory.Center C`; tensor powers are `BraidRep.tensorPow`, with
`V^{⊗(m+1)} = V ⊗ V^{⊗m}`.

## Main definitions

* `FrobeniusSchur.genIndicator.rotate X V m`: the map on `Hom(X, V^{⊗m})` that moves the first
  tensor factor to the last place, around `X`.
* `FrobeniusSchur.genIndicator.rotateInv X V m`: the map that moves the last tensor factor to
  the first place, around `X` in the other direction.
* `FrobeniusSchur.genIndicator.rotationPow k X V m l`: the `l`-fold rotation, for an integer `l`.
* `FrobeniusSchur.genIndicator k X V m l`: the generalized indicator `ν^X_{m,l}(V)`.
-/

universe w v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory BraidRep

namespace genIndicator

section Rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The rotation `E_{X,V}^{(m)}` of a morphism `f : X ⟶ V^{⊗m}`, for an object `X` of the centre.
It is the composite
`X ⟶ (Vᘁ ⊗ V) ⊗ X ⟶ Vᘁ ⊗ (X ⊗ V) ⟶ Vᘁ ⊗ (V^{⊗m} ⊗ V) ⟶ Vᘁ ⊗ (V ⊗ V^{⊗m}) ⟶ V^{⊗m}`
of: the coevaluation `𝟙 ⟶ Vᘁ ⊗ V` that the pivotal structure gives; the inverse of the
half-braiding `X ⊗ V ≅ V ⊗ X`, which carries `V` to the right of `X`; the morphism `f`; the
reassociation `V^{⊗m} ⊗ V ≅ V ⊗ V^{⊗m}`; and the evaluation `Vᘁ ⊗ V ⟶ 𝟙`.  For `m ≥ 1` the first
tensor factor of `V^{⊗m}` is moved to the last place; for `m = 0` a closed loop labelled `V` is
put around `X`. -/
def rotate (X : Center C) (V : C) (m : ℕ) (f : X.1 ⟶ tensorPow V m) : X.1 ⟶ tensorPow V m :=
  (λ_ X.1).inv ≫
    (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv) ▷ X.1 ≫
    (α_ (Vᘁ : C) V X.1).hom ≫
    (Vᘁ : C) ◁ ((X.2.β V).inv ≫ f ▷ V ≫ (tensorPowShift V m).hom) ≫
    (α_ (Vᘁ : C) V (tensorPow V m)).inv ≫ ε_ V (Vᘁ : C) ▷ tensorPow V m ≫
    (λ_ (tensorPow V m)).hom

/-- The reverse rotation of a morphism `f : X ⟶ V^{⊗m}`.  It is the composite
`X ⟶ X ⊗ (V ⊗ Vᘁ) ⟶ (V ⊗ X) ⊗ Vᘁ ⟶ (V ⊗ V^{⊗m}) ⊗ Vᘁ ⟶ (V^{⊗m} ⊗ V) ⊗ Vᘁ ⟶ V^{⊗m}`
of: the coevaluation `𝟙 ⟶ V ⊗ Vᘁ`; the half-braiding `X ⊗ V ≅ V ⊗ X`, which carries `V` to the
left of `X`; the morphism `f`; the reassociation `V ⊗ V^{⊗m} ≅ V^{⊗m} ⊗ V`; and the evaluation
`V ⊗ Vᘁ ⟶ 𝟙` that the pivotal structure gives.  For `m ≥ 1` the last tensor factor of `V^{⊗m}`
is moved to the first place, which undoes `rotate`; for `m = 0` a closed loop labelled `V` is
put around `X` in the direction opposite to that of `rotate`. -/
def rotateInv (X : Center C) (V : C) (m : ℕ) (f : X.1 ⟶ tensorPow V m) :
    X.1 ⟶ tensorPow V m :=
  (ρ_ X.1).inv ≫ X.1 ◁ η_ V (Vᘁ : C) ≫ (α_ X.1 V (Vᘁ : C)).inv ≫
    ((X.2.β V).hom ≫ V ◁ f ≫ (tensorPowShift V m).inv) ▷ (Vᘁ : C) ≫
    (α_ (tensorPow V m) V (Vᘁ : C)).hom ≫
    tensorPow V m ◁
      ((PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫
    (ρ_ (tensorPow V m)).hom

end Rotate

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- `rotate` is additive. -/
theorem rotate_add (X : Center C) (V : C) (m : ℕ) (f g : X.1 ⟶ tensorPow V m) :
    rotate X V m (f + g) = rotate X V m f + rotate X V m g := by
  simp [rotate]

/-- `rotate` commutes with multiplication by scalars. -/
theorem rotate_smul (X : Center C) (V : C) (m : ℕ) (a : k) (f : X.1 ⟶ tensorPow V m) :
    rotate X V m (a • f) = a • rotate X V m f := by
  simp [rotate]

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- `rotateInv` is additive. -/
theorem rotateInv_add (X : Center C) (V : C) (m : ℕ) (f g : X.1 ⟶ tensorPow V m) :
    rotateInv X V m (f + g) = rotateInv X V m f + rotateInv X V m g := by
  simp [rotateInv]

/-- `rotateInv` commutes with multiplication by scalars. -/
theorem rotateInv_smul (X : Center C) (V : C) (m : ℕ) (a : k) (f : X.1 ⟶ tensorPow V m) :
    rotateInv X V m (a • f) = a • rotateInv X V m f := by
  simp [rotateInv]

/-- The rotation operator `E_{X,V}^{(m)}` on the `k`-module `Hom(X, V^{⊗m})`: the map
`rotate X V m`. -/
def rotation (X : Center C) (V : C) (m : ℕ) : Module.End k (X.1 ⟶ tensorPow V m) where
  toFun := rotate X V m
  map_add' := rotate_add X V m
  map_smul' := rotate_smul k X V m

/-- The reverse rotation operator on the `k`-module `Hom(X, V^{⊗m})`: the map
`rotateInv X V m`. -/
def rotationInv (X : Center C) (V : C) (m : ℕ) : Module.End k (X.1 ⟶ tensorPow V m) where
  toFun := rotateInv X V m
  map_add' := rotateInv_add X V m
  map_smul' := rotateInv_smul k X V m

/-- The operator `E_{X,V}^{(m,l)}` on `Hom(X, V^{⊗m})` for a natural number `m` and an integer
`l`: the `l`-th power of the rotation `rotation` when `l ≥ 0`, and the `(-l)`-th power of the
reverse rotation `rotationInv` when `l < 0`. -/
def rotationPow (X : Center C) (V : C) (m : ℕ) (l : ℤ) :
    Module.End k (X.1 ⟶ tensorPow V m) :=
  if 0 ≤ l then rotation k X V m ^ l.toNat else rotationInv k X V m ^ (-l).toNat

/-- The tensor power `V^m` for an integer `m`: the `m`-th tensor power of `V` when `m ≥ 0`, and
the `(-m)`-th tensor power of the dual `Vᘁ` when `m < 0`. -/
def signedTensorPow (V : C) : ℤ → C
  | Int.ofNat m => tensorPow V m
  | Int.negSucc m => tensorPow (Vᘁ : C) (m + 1)

/-- The operator `E_{X,V}^{(m,l)}` on `Hom(X, V^m)` for integers `m` and `l`: for `m ≥ 0` it is
`rotationPow k X V m l`, and for `m < 0` it is the operator `rotationPow k X Vᘁ (-m) (-l)` of
the dual object. -/
def rotationZPow (X : Center C) (V : C) :
    (m : ℤ) → ℤ → Module.End k (X.1 ⟶ signedTensorPow V m)
  | Int.ofNat m, l => rotationPow k X V m l
  | Int.negSucc _, l => rotationPow k X (Vᘁ : C) _ (-l)

end genIndicator

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The generalized Frobenius–Schur indicator `ν^X_{m,l}(V)` of an object `V` of a `k`-linear
pivotal category `C`, for an object `X` of the Drinfeld centre of `C` and integers `m`, `l`: the
trace of the operator `E_{X,V}^{(m,l)}` on the `k`-module `Hom(X, V^m)`, where `V^m` is the
`m`-th tensor power of `V` for `m ≥ 0` and the `(-m)`-th tensor power of `Vᘁ` for `m < 0`, and
`E_{X,V}^{(m,l)}` turns `l` tensor factors of `V` around `X` through its half-braiding.

See more: Ng, Schauenburg, Congruence subgroups and generalized Frobenius-Schur indicators (Comm. Math. Phys. 300, 2010), Section 2
Convention: any pivotal k-linear category; l = 1 carries the first factor of V^m to the last place, past X by the inverse half-braiding; l < 0 runs backwards; m = 0: the loop of V around X on Hom(X, 𝟙), same crossing; m < 0: (-m, -l) at the dual of V; trace 0 if Hom(X, V^m) is not finite-dimensional. -/
noncomputable def genIndicator (X : Center C) (V : C) (m l : ℤ) : k :=
  LinearMap.trace k (X.1 ⟶ genIndicator.signedTensorPow V m)
    (genIndicator.rotationZPow k X V m l)

end FrobeniusSchur

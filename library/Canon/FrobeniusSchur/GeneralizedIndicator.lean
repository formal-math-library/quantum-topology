import Canon.FrobeniusSchur.Indicator
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The generalized Frobenius–Schur indicator of an object of a pivotal category

Let `C` be a pivotal monoidal category, linear over a field `k`, let `X` be an object of its
Drinfeld centre and `V` an object of `C`.  For a pair of integers `(m, l)` the morphisms
`X ⟶ V^m` carry the linear operator `E^{(m,l)}_{X,V}` that turns `l` tensor factors of `V` once
around `X`, through the half-braiding of `X`; here `V^m` is the `m`-th tensor power of `V`, or
the `(-m)`-th tensor power of the dual of `V` when `m` is negative.  The trace of this operator
is the generalized Frobenius–Schur indicator `ν^X_{m,l}(V)`.

The operator `E^{(m,1)}` sends `f : X ⟶ V^m` to `J ∘ (id ⊗ (f ⊗ id)) ∘ D`, where
`D : X ⟶ Vᘁ ⊗ (X ⊗ V)` puts a coevaluation `𝟙 ⟶ Vᘁ ⊗ V` on the right of `X` and carries the
dual `Vᘁ` to the left of `X` by the half-braiding, and `J : Vᘁ ⊗ (V^m ⊗ V) ⟶ V^m` brings the
last factor `V` to the first place and evaluates `Vᘁ ⊗ V ⟶ 𝟙`.  The operator `E^{(m,-1)}` is
made in the same way from `V ⊗ (X ⊗ Vᘁ)`.  The operator `E^{(m,l)}` is the `l`-th power of
`E^{(m,1)}` for `l ≥ 0` and the `(-l)`-th power of `E^{(m,-1)}` for `l < 0`.

The centre is Mathlib's `CategoryTheory.Center C`; the tensor power `V^{⊗m}` of a natural
number is `BraidRep.tensorPow V m`, bracketed to the right and ending in the unit object, and
`FrobeniusSchur.tensorPowShift V m` is the reassociation `V^{⊗m} ⊗ V ≅ V ⊗ V^{⊗m}`.

## Main definitions

* `FrobeniusSchur.generalizedIndicator.around`: the morphism `D` followed by `id ⊗ (f ⊗ id)`.
* `FrobeniusSchur.generalizedIndicator.turn`, `FrobeniusSchur.generalizedIndicator.turnBack`:
  the operators `E^{(m,1)}` and `E^{(m,-1)}` on `Hom(X, V^{⊗m})`, for a natural number `m`.
* `FrobeniusSchur.generalizedIndicator.power V m`: the object `V^m`, for an integer `m`.
* `FrobeniusSchur.generalizedIndicator.operator k X V m l`: the operator `E^{(m,l)}_{X,V}`.
* `FrobeniusSchur.generalizedIndicator k X V m l`: the scalar `ν^X_{m,l}(V)`.
-/

universe w v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory BraidRep

namespace generalizedIndicator

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For an object `X` of the centre, a morphism `db : 𝟙 ⟶ A ⊗ B` and a morphism `f : X ⟶ T`,
the composite `X ≅ X ⊗ 𝟙 ⟶ X ⊗ (A ⊗ B) ≅ (X ⊗ A) ⊗ B ⟶ (A ⊗ X) ⊗ B ≅ A ⊗ (X ⊗ B) ⟶ A ⊗ (T ⊗ B)`
of `db` on the right of `X`, the half-braiding of `X` with `A`, which carries `A` to the left
of `X`, and `f` between `A` and `B`. -/
def around (X : Center C) {A B : C} (db : 𝟙_ C ⟶ A ⊗ B) {T : C} (f : X.1 ⟶ T) :
    X.1 ⟶ A ⊗ (T ⊗ B) :=
  (ρ_ X.1).inv ≫ X.1 ◁ db ≫ (α_ X.1 A B).inv ≫ (X.2.β A).hom ▷ B ≫ (α_ A X.1 B).hom ≫
    A ◁ (f ▷ B)

/-- The object `V^m` for an integer `m`: the `m`-th tensor power of `V` when `m ≥ 0`, and the
`(-m)`-th tensor power of the dual `Vᘁ` when `m < 0`. -/
def power [RightRigidCategory C] (V : C) : ℤ → C
  | Int.ofNat m => tensorPow V m
  | Int.negSucc m => tensorPow (Vᘁ : C) (m + 1)

end Turn

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The operator `E^{(m,1)}_{X,V}` on the `k`-module `Hom(X, V^{⊗m})`: `around` for the
coevaluation `𝟙 ⟶ Vᘁ ⊗ Vᘁᘁ ≅ Vᘁ ⊗ V` of the dual of `V`, with the inverse of the pivotal
isomorphism, followed by the reassociation `Vᘁ ⊗ (V^{⊗m} ⊗ V) ≅ (Vᘁ ⊗ V) ⊗ V^{⊗m}` and the
evaluation `Vᘁ ⊗ V ⟶ 𝟙`.  For `m ≥ 1` the first tensor factor of `V^{⊗m}` is moved to the last
place, around `X`; for `m = 0` a closed loop labelled `V` is put around `X`. -/
def turn (X : Center C) (V : C) (m : ℕ) : Module.End k (X.1 ⟶ tensorPow V m) where
  toFun f :=
    around X (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv) f ≫
      (Vᘁ : C) ◁ (tensorPowShift V m).hom ≫ (α_ (Vᘁ : C) V (tensorPow V m)).inv ≫
      ε_ V (Vᘁ : C) ▷ tensorPow V m ≫ (λ_ (tensorPow V m)).hom
  map_add' f g := by simp [around]
  map_smul' a f := by simp [around]

/-- The operator `E^{(m,-1)}_{X,V}` on the `k`-module `Hom(X, V^{⊗m})`: `around` for the
coevaluation `𝟙 ⟶ V ⊗ Vᘁ` of `V`, followed by the reassociation
`V ⊗ (V^{⊗m} ⊗ Vᘁ) ≅ V^{⊗m} ⊗ (V ⊗ Vᘁ)` and the evaluation `V ⊗ Vᘁ ≅ Vᘁᘁ ⊗ Vᘁ ⟶ 𝟙` of the
dual of `V`, with the pivotal isomorphism.  For `m ≥ 1` the last tensor factor of `V^{⊗m}` is
moved to the first place, around `X`; for `m = 0` a closed loop labelled `V` is put around `X`
in the direction opposite to that of `turn`. -/
def turnBack (X : Center C) (V : C) (m : ℕ) : Module.End k (X.1 ⟶ tensorPow V m) where
  toFun f :=
    around X (η_ V (Vᘁ : C)) f ≫
      (α_ V (tensorPow V m) (Vᘁ : C)).inv ≫ (tensorPowShift V m).inv ▷ (Vᘁ : C) ≫
      (α_ (tensorPow V m) V (Vᘁ : C)).hom ≫
      tensorPow V m ◁
        ((PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫
      (ρ_ (tensorPow V m)).hom
  map_add' f g := by simp [around]
  map_smul' a f := by simp [around]

/-- The operator `E^{(m,l)}_{X,V}` on `Hom(X, V^{⊗m})` for a natural number `m` and an integer
`l`: the `l`-th power of `turn k X V m` when `l ≥ 0`, and the `(-l)`-th power of
`turnBack k X V m` when `l < 0`. -/
def operatorNat (X : Center C) (V : C) (m : ℕ) (l : ℤ) : Module.End k (X.1 ⟶ tensorPow V m) :=
  if 0 ≤ l then turn k X V m ^ l.toNat else turnBack k X V m ^ (-l).toNat

/-- The operator `E^{(m,l)}_{X,V}` on `Hom(X, V^m)` for integers `m` and `l`: for `m ≥ 0` it is
`operatorNat k X V m l`, and for `m < 0` it is the operator `operatorNat k X Vᘁ (-m) (-l)` of
the dual object. -/
def operator (X : Center C) (V : C) : (m : ℤ) → ℤ → Module.End k (X.1 ⟶ power V m)
  | Int.ofNat m, l => operatorNat k X V m l
  | Int.negSucc m, l => operatorNat k X (Vᘁ : C) (m + 1) (-l)

end generalizedIndicator

/-- The generalized Frobenius–Schur indicator `ν^X_{m,l}(V)`: for a field `k`, a `k`-linear
pivotal monoidal category `C`, an object `X` of the Drinfeld centre of `C`, an object `V` of `C`
and integers `m` and `l`, the trace of the `k`-linear operator `E^{(m,l)}_{X,V}` on the space of
morphisms from `X` to `V^m`.  The operator composes a morphism with `l` tensor factors of `V`
led once around `X` through its half-braiding, closed by an evaluation and a coevaluation of
`V`.

See more: standard textbooks
Convention: right duals, the other evaluation and coevaluation from the pivotal structure; V^m is bracketed to the right; l = 1 moves the first factor of V^m to the last place, l < 0 runs backwards; m = 0: loop of V around X; m < 0: (-m, -l) at the dual of V; trace 0 if Hom(X, V^m) is not finite-dimensional. -/
noncomputable def generalizedIndicator (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    (X : Center C) (V : C) (m l : ℤ) : k :=
  LinearMap.trace k (X.1 ⟶ generalizedIndicator.power V m)
    (generalizedIndicator.operator k X V m l)

end FrobeniusSchur

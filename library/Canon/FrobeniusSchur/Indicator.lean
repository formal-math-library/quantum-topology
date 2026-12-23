import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Trace
import Canon.BraidRep.Basic
import Canon.TensorCat.Pivotal

/-!
# Frobenius–Schur indicators and the Frobenius–Schur exponent

For an object `V` of a `k`-linear pivotal monoidal category and `n ≥ 1`, the morphisms
`𝟙 ⟶ V^{⊗n}` carry a linear operator that moves the first tensor factor to the last place, around
the bottom of the morphism, using the evaluation of `V` and the coevaluation that the pivotal
structure gives.  Its trace is the `n`-th Frobenius–Schur indicator `ν_n(V)` of Ng and
Schauenburg.  The Frobenius–Schur exponent of the category is the least `N ≥ 1` such that
`ν_N(V)` is the dimension of `V` for every simple object `V`.

Duals are Mathlib's right duals `Vᘁ`, with `η_ V Vᘁ : 𝟙 ⟶ V ⊗ Vᘁ` and `ε_ V Vᘁ : Vᘁ ⊗ V ⟶ 𝟙`.
The tensor power `V^{⊗n}` is `BraidRep.tensorPow V n`, bracketed to the right and ending in the
unit object.

## Main definitions

* `FrobeniusSchur.rotate`: the map `Hom(𝟙, V ⊗ W) → Hom(𝟙, W ⊗ V)`.
* `FrobeniusSchur.rotation k V n`: the rotation operator on `Hom(𝟙, V^{⊗n})`.
* `FrobeniusSchur.indicator k n V`: the indicator `ν_n(V)`, an element of `k`.
* `FrobeniusSchur.exponent k C`: the Frobenius–Schur exponent.
-/

universe w v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory BraidRep

section Rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `V^{⊗n} ⊗ V ≅ V ⊗ V^{⊗n}` made of associators and unitors only. -/
def tensorPowShift (V : C) : (n : ℕ) → (tensorPow V n ⊗ V ≅ V ⊗ tensorPow V n)
  | 0 => λ_ V ≪≫ (ρ_ V).symm
  | n + 1 => α_ V (tensorPow V n) V ≪≫ whiskerLeftIso V (tensorPowShift V n)

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Moving the first tensor factor of a morphism `f : 𝟙 ⟶ V ⊗ W` to the last place.  The result
is the composite
`𝟙 ⟶ Vᘁ ⊗ Vᘁᘁ ⟶ Vᘁ ⊗ V ⟶ W ⊗ V`
of the coevaluation of `Vᘁ`, the inverse of the pivotal isomorphism on the second factor, and, on
the first factor, the morphism `Vᘁ ⟶ W` that corresponds to `f` under duality:
`Vᘁ ≅ Vᘁ ⊗ 𝟙 ⟶ Vᘁ ⊗ (V ⊗ W) ≅ (Vᘁ ⊗ V) ⊗ W ⟶ 𝟙 ⊗ W ≅ W`, made of `f` and the evaluation
of `V`. -/
def rotate {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) : 𝟙_ C ⟶ W ⊗ V :=
  η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv ≫
    ((ρ_ (Vᘁ : C)).inv ≫ (Vᘁ : C) ◁ f ≫ (α_ (Vᘁ : C) V W).inv ≫ ε_ V (Vᘁ : C) ▷ W ≫
      (λ_ W).hom) ▷ V

end Rotate

section Indicator

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- `rotate` is additive. -/
theorem rotate_add {V W : C} (f g : 𝟙_ C ⟶ V ⊗ W) : rotate (f + g) = rotate f + rotate g := by
  simp [rotate]

/-- `rotate` commutes with multiplication by scalars. -/
theorem rotate_smul {V W : C} (a : k) (f : 𝟙_ C ⟶ V ⊗ W) : rotate (a • f) = a • rotate f := by
  simp [rotate]

/-- The rotation operator on `Hom(𝟙, V^{⊗n})`.  For `n + 1` it sends `f : 𝟙 ⟶ V ⊗ V^{⊗n}` to
`rotate f : 𝟙 ⟶ V^{⊗n} ⊗ V` followed by the reassociation `V^{⊗n} ⊗ V ≅ V ⊗ V^{⊗n}`; for `n = 0`
it is the identity of `Hom(𝟙, 𝟙)`. -/
def rotation (V : C) : (n : ℕ) → Module.End k (𝟙_ C ⟶ tensorPow V n)
  | 0 => LinearMap.id
  | n + 1 =>
    { toFun := fun f => rotate f ≫ (tensorPowShift V n).hom
      map_add' := fun (f g : 𝟙_ C ⟶ V ⊗ tensorPow V n) =>
        (congrArg (fun h => h ≫ (tensorPowShift V n).hom) (rotate_add f g)).trans
          (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun a (f : 𝟙_ C ⟶ V ⊗ tensorPow V n) =>
        (congrArg (fun h => h ≫ (tensorPowShift V n).hom) (rotate_smul k a f)).trans
          (Linear.smul_comp _ _ _ _ _ _) }

/-- The `n`-th Frobenius–Schur indicator `ν_n(V)` of an object `V` of a `k`-linear pivotal
category: the trace of the rotation operator on the `k`-module `Hom(𝟙, V^{⊗n})`.

See more: rowell-wang-math-tqc p.39
Convention: Ng and Schauenburg's definition for pivotal categories, which gives Rowell and Wang's formula on a modular category over `ℂ`; the first tensor factor moves to the last place, `ν_0(V)` is the trace of the identity of `Hom(𝟙, 𝟙)`, and a trace on a space of infinite dimension is `0`. -/
noncomputable def indicator (n : ℕ) (V : C) : k :=
  LinearMap.trace k (𝟙_ C ⟶ tensorPow V n) (rotation k V n)

variable (C) in
/-- The Frobenius–Schur exponent of a `k`-linear pivotal category: the least positive integer
`N` such that `ν_N(V)` equals the dimension of `V`, as endomorphisms of the unit object, for
every simple object `V`.

See more: rowell-wang-math-tqc p.39
Convention: defined for every `k`-linear pivotal category, with the equation `ν_N(V) = dim V` read among the endomorphisms of the unit object, as `ν_N(V) • 𝟙 = dim V`, and asked of all simple objects `V`; the exponent is `0` when no positive integer has this property. -/
noncomputable def exponent : ℕ :=
  sInf {N : ℕ | 0 < N ∧
    ∀ V : C, Simple V → indicator k N V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V}

end Indicator

end FrobeniusSchur

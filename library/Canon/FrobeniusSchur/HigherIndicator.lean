import Canon.FrobeniusSchur.Indicator

/-!
# Higher Frobenius–Schur indicators

Let `X` be an object of a pivotal monoidal category, linear over a field `k`, and `n ≥ 1`.  The
morphisms `𝟙 ⟶ X^{⊗n}` carry the linear operator `E_X^{(n)}` that moves the first tensor factor
to the last place: a morphism `f` goes to the composite of the coevaluation `𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ` of
the dual `Xᘁ`, the morphism `f` between the two factors, and the tensor product of the
evaluation `Xᘁ ⊗ X ⟶ 𝟙` on the first factor of `X^{⊗n}` with the inverse of the pivotal
isomorphism `X ≅ Xᘁᘁ` on the last factor.  The `n`-th higher Frobenius–Schur indicator `ν_n(X)`
is the trace of this operator.

The tensor power `X^{⊗n}` is `BraidRep.tensorPow X n`, bracketed to the right and ending in the
unit object, and `FrobeniusSchur.tensorPowShift X n` is the reassociation
`X^{⊗n} ⊗ X ≅ X ⊗ X^{⊗n}`.

## Main definitions

* `FrobeniusSchur.higherIndicator.firstToLast`: the map `Hom(𝟙, X ⊗ W) → Hom(𝟙, W ⊗ X)` given by
  the composite above.
* `FrobeniusSchur.higherIndicator.operator k X n`: the operator `E_X^{(n)}` on `Hom(𝟙, X^{⊗n})`.
* `FrobeniusSchur.higherIndicator k n X`: the scalar `ν_n(X)`, the trace of `E_X^{(n)}`.
-/

universe w v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory BraidRep

namespace higherIndicator

section FirstToLast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The first tensor factor of a morphism `f : 𝟙 ⟶ X ⊗ W` carried to the last place: the
composite `𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ (Xᘁ ⊗ X ⊗ W) ⊗ Xᘁᘁ ⟶ W ⊗ X` of the coevaluation of the dual `Xᘁ`,
the morphism `f` put between the two factors, and the tensor product of the evaluation of `X`,
which takes `Xᘁ ⊗ X ⊗ W` to `W`, with the inverse `Xᘁᘁ ⟶ X` of the pivotal isomorphism. -/
def firstToLast {X W : C} (f : 𝟙_ C ⟶ X ⊗ W) : 𝟙_ C ⟶ W ⊗ X :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
    ((ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ f ≫ (α_ (Xᘁ : C) X W).inv) ▷ ((Xᘁ : C)ᘁ : C) ≫
    ((ε_ X (Xᘁ : C) ▷ W ≫ (λ_ W).hom) ⊗ₘ (PivotalCategoryB.pivotalIso X).inv)

end FirstToLast

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- `firstToLast` is additive. -/
theorem firstToLast_add {X W : C} (f g : 𝟙_ C ⟶ X ⊗ W) :
    firstToLast (f + g) = firstToLast f + firstToLast g := by
  simp [firstToLast]

/-- `firstToLast` commutes with multiplication by scalars. -/
theorem firstToLast_smul {X W : C} (a : k) (f : 𝟙_ C ⟶ X ⊗ W) :
    firstToLast (a • f) = a • firstToLast f := by
  simp [firstToLast]

/-- The operator `E_X^{(n)}` on the `k`-module `Hom(𝟙, X^{⊗n})`.  For `n + 1` it sends
`f : 𝟙 ⟶ X ⊗ X^{⊗n}` to `firstToLast f : 𝟙 ⟶ X^{⊗n} ⊗ X`, in which the first tensor factor has
gone to the last place, followed by the reassociation `X^{⊗n} ⊗ X ≅ X ⊗ X^{⊗n}`; for `n = 0` it
is the identity of `Hom(𝟙, 𝟙)`. -/
def operator (X : C) : (n : ℕ) → Module.End k (𝟙_ C ⟶ tensorPow X n)
  | 0 => LinearMap.id
  | n + 1 =>
    { toFun := fun (f : 𝟙_ C ⟶ X ⊗ tensorPow X n) => firstToLast f ≫ (tensorPowShift X n).hom
      map_add' := fun (f g : 𝟙_ C ⟶ X ⊗ tensorPow X n) =>
        (congrArg (· ≫ (tensorPowShift X n).hom) (firstToLast_add f g)).trans
          (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun a (f : 𝟙_ C ⟶ X ⊗ tensorPow X n) =>
        (congrArg (· ≫ (tensorPowShift X n).hom) (firstToLast_smul k a f)).trans
          (Linear.smul_comp _ _ _ _ _ _) }

end higherIndicator

/-- The `n`-th higher Frobenius–Schur indicator `ν_n(X)` of an object `X` of a `k`-linear
pivotal monoidal category: the trace of the linear operator `E_X^{(n)}` on the space of
morphisms from the unit object to the `n`-fold tensor power of `X` that moves the first tensor
factor to the last place, by the evaluation of `X`, the coevaluation of the dual of `X` and the
inverse of the pivotal isomorphism of `X`.

See more: standard textbooks
Convention: any object of any pivotal category linear over a field (source: a simple object of a spherical fusion category over ℂ); right duals, with Xᘁ ⊗ X ⟶ 𝟙; X^{⊗n} is bracketed to the right, ending in the unit; ν_0(X) is the trace of the identity of Hom(𝟙, 𝟙); a trace on an infinite-dimensional space is 0. -/
noncomputable def higherIndicator (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] (n : ℕ) (X : C) : k :=
  LinearMap.trace k (𝟙_ C ⟶ tensorPow X n) (higherIndicator.operator k X n)

end FrobeniusSchur

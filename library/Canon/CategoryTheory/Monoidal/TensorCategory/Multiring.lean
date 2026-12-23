import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory

universe w v u v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory Limits

variable (k : Type w) [Field k]

section Categories

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]

/-- A *multiring category* over `k`: a locally finite `k`-linear abelian monoidal category whose
tensor product is exact in each variable (`X ⊗ -` and `- ⊗ X` preserve finite limits and finite
colimits). Duals are not required to exist.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.2.3.
Catalogue: qt-def-multiring-category. -/
class IsMultiringCategory [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsLocallyFiniteAbelian k C where
  /-- `X ⊗ -` is left exact. -/
  preservesFiniteLimits_tensorLeft (X : C) : PreservesFiniteLimits (tensorLeft X)
  /-- `X ⊗ -` is right exact. -/
  preservesFiniteColimits_tensorLeft (X : C) : PreservesFiniteColimits (tensorLeft X)
  /-- `- ⊗ X` is left exact. -/
  preservesFiniteLimits_tensorRight (X : C) : PreservesFiniteLimits (tensorRight X)
  /-- `- ⊗ X` is right exact. -/
  preservesFiniteColimits_tensorRight (X : C) : PreservesFiniteColimits (tensorRight X)

/-- A *ring category* over `k`: a multiring category with `End(𝟙) = k`, i.e. the `k`-algebra map
`k → End(𝟙)`, `c ↦ c • 𝟙`, is bijective.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.2.3.
Catalogue: qt-def-ring-category. -/
class IsRingCategory [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsMultiringCategory k C where
  /-- `End(𝟙) = k`. -/
  bijective_smul_id_tensorUnit : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)

/-- A *multitensor category* over `k`: a locally finite `k`-linear abelian rigid monoidal category
with bilinear tensor product; rigid means every object has a left dual `ᘁX` and a right dual
`Xᘁ`. Exactness of `⊗` is not a field: it follows from rigidity (EGNO Proposition 4.2.1).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.1.1.
Catalogue: qt-def-multitensor-category. -/
class IsMultitensorCategory [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsLocallyFiniteAbelian k C where
  /-- Every object has a left dual. -/
  nonempty_hasLeftDual (X : C) : Nonempty (HasLeftDual X)
  /-- Every object has a right dual. -/
  nonempty_hasRightDual (X : C) : Nonempty (HasRightDual X)

/-- A *tensor category* over `k`: a multitensor category with `End(𝟙) = k`, i.e. the `k`-algebra
map `k → End(𝟙)`, `c ↦ c • 𝟙`, is bijective.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.1.1.
Catalogue: qt-def-tensor-category-2. -/
class IsTensorCategory [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsMultitensorCategory k C where
  /-- `End(𝟙) = k`. -/
  bijective_smul_id_tensorUnit : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)

/-- An *indecomposable* multitensor category: a multitensor category which is nonzero and not
monoidally equivalent to a direct sum (product category with componentwise tensor product)
`C₁ × C₂` of two nonzero monoidal categories; a decomposition into more summands regroups into
two. The factors of such an equivalence inherit the multitensor structure of `C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.1.1.
Catalogue: qt-def-indecomposable-category. -/
class IsIndecomposableMultitensorCategory [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsMultitensorCategory k C where
  /-- `C` is nonzero and admits no nontrivial monoidal decomposition. -/
  isIndecomposable : MonoidalCategory.IsIndecomposable C

end Categories

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A *quasi-tensor functor* `(F, J) : C → D`: an exact, faithful, `k`-linear functor `F` with a
natural isomorphism `J_{X,Y} : F X ⊗ F Y ≅ F (X ⊗ Y)` (natural in both variables, as functors
`C × C ⥤ D`) and an isomorphism `𝟙 ≅ F 𝟙`. No coherence of `J` with the associativity and unit
constraints is imposed (that is a tensor functor, nt-def-tensor-functor). The source states it
between multiring categories; the structure makes sense for any `k`-linear monoidal categories.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.2.5(i).
Catalogue: qt-def-quasi-tensor-functor. -/
structure QuasiTensorFunctor where
  /-- The underlying functor `F`. -/
  toFunctor : C ⥤ D
  /-- Additivity (part of `k`-linearity). -/
  [additive : toFunctor.Additive]
  /-- Compatibility with `k`-scalars. -/
  [linear : toFunctor.Linear k]
  /-- Faithfulness. -/
  [faithful : toFunctor.Faithful]
  /-- Left exactness. -/
  [preservesFiniteLimits : PreservesFiniteLimits toFunctor]
  /-- Right exactness. -/
  [preservesFiniteColimits : PreservesFiniteColimits toFunctor]
  /-- The functorial isomorphism `J : F(-) ⊗ F(-) ≅ F(- ⊗ -)`. -/
  tensorIso : toFunctor.prod toFunctor ⋙ tensor D ≅ tensor C ⋙ toFunctor
  /-- The isomorphism `𝟙 ≅ F(𝟙)`. -/
  unitIso : 𝟙_ D ≅ toFunctor.obj (𝟙_ C)

attribute [instance] QuasiTensorFunctor.additive QuasiTensorFunctor.linear
  QuasiTensorFunctor.faithful QuasiTensorFunctor.preservesFiniteLimits
  QuasiTensorFunctor.preservesFiniteColimits

end CategoryTheory

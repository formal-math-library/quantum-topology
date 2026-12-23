import Canon.CategoryTheory.Bicategory.Monoidal.Spherical
import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.Presemisimple.EndSimple
import Canon.Lemmas.Bicategory.Presemisimple.Unfold

/-!
# Prefusion 2-categories and the dimensions of a spherical prefusion 2-category

A prefusion 2-category is a finite presemisimple linear monoidal 2-category with duals for
objects and a simple unit object.  Over an algebraically closed field the 2-endomorphisms of
the identity 1-morphism of its unit object are the scalars, so that the 2-spherical trace of a
pivotal structure takes values in the field.  This gives the dimensions of 1-morphisms and of
objects and the trace pairing of the spaces of 2-morphisms.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.IsRightDual`: right duals of objects.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion`: prefusion 2-categories.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.endUnitEquiv`: the identification
  of the 2-endomorphisms of the identity of the unit object with the field.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.dim`, `.objDim`, `.simpleDim`: the
  dimension of a 1-morphism and of an object, and the abbreviated dimension `d(X)`.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.tracePairing`: the trace pairing.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The object `A'` is a *right dual* of the object `A` of a semistrict monoidal 2-category,
or equivalently `A` is a *left dual* of `A'`: there are a counit 1-morphism `e : A ⊗ A' ⟶ I`,
a unit 1-morphism `i : I ⟶ A' ⊗ A`, an invertible 2-morphism from the composite
`(e ⊗ A) ∘ (A ⊗ i)` to the identity of `A`, and an invertible 2-morphism from the identity of
`A'` to the composite `(A' ⊗ e) ∘ (i ⊗ A')`.  The composites are formed along the equalities
`A ⊗ I = A = I ⊗ A` and `(A ⊗ A') ⊗ A = A ⊗ (A' ⊗ A)` of objects.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.37
See more: bdsv-modular-categories-bordism p.61 -/
def IsRightDual (M : SemistrictMonoidal B) (A A' : B) : Prop :=
  ∃ (e : M.tensorObj A A' ⟶ M.tensorUnit) (i : M.tensorUnit ⟶ M.tensorObj A' A),
    Nonempty (eqToHom (M.tensorObj_unit_right A).symm ≫ (M.tensorLeft A).obj i ≫
        eqToHom (M.tensorObj_assoc A A' A).symm ≫ (M.tensorRight A).obj e ≫
        eqToHom (M.tensorObj_unit_left A) ≅ 𝟙 A) ∧
      Nonempty (𝟙 A' ≅ eqToHom (M.tensorObj_unit_left A').symm ≫ (M.tensorRight A').obj i ≫
        eqToHom (M.tensorObj_assoc A' A A') ≫ (M.tensorLeft A').obj e ≫
        eqToHom (M.tensorObj_unit_right A'))

variable (k : Type w') [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]

/-- A *prefusion 2-category* over a field `k`: a semistrict monoidal 2-category `M` on a linear
2-category over `k` (its spaces of 2-morphisms are finite-dimensional and composition with a
1-morphism is linear on them) which is finite presemisimple, with linear tensor products
`A ⊗ -` and `- ⊗ A`, in which every object has a right dual and a left dual and the unit object
is simple.  Finite presemisimple means: presemisimple, every category of 1-morphisms is finite
semisimple, and the simple objects fall into finitely many classes under equivalence.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.37 -/
structure IsPrefusion (M : SemistrictMonoidal B) : Prop where
  locallyLinear : LocallyLinear k B
  isPresemisimple : Presemisimple k B
  isFiniteSemisimpleCategory (A X : B) : IsFiniteSemisimpleCategory (A ⟶ X) k
  finite_simple :
    Finite (Quot fun X Y : {X : B // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1))
  tensorLeft_map_add (A : B) {X Y : B} {f g : X ⟶ Y} (α β : f ⟶ g) :
    (M.tensorLeft A).map (α + β) = (M.tensorLeft A).map α + (M.tensorLeft A).map β
  tensorLeft_map_smul (A : B) {X Y : B} {f g : X ⟶ Y} (r : k) (α : f ⟶ g) :
    (M.tensorLeft A).map (r • α) = r • (M.tensorLeft A).map α
  tensorRight_map_add (A : B) {X Y : B} {f g : X ⟶ Y} (α β : f ⟶ g) :
    (M.tensorRight A).map (α + β) = (M.tensorRight A).map α + (M.tensorRight A).map β
  tensorRight_map_smul (A : B) {X Y : B} {f g : X ⟶ Y} (r : k) (α : f ⟶ g) :
    (M.tensorRight A).map (r • α) = r • (M.tensorRight A).map α
  exists_isRightDual (A : B) : ∃ A' : B, M.IsRightDual A A'
  exists_isLeftDual (A : B) : ∃ A' : B, M.IsRightDual A' A
  isSimple_tensorUnit : IsSimple M.tensorUnit

namespace IsPrefusion

variable {k} {M : SemistrictMonoidal B} (h : M.IsPrefusion k)

include h in
/-- Every 2-endomorphism of the identity 1-morphism of the unit object of a prefusion
2-category over an algebraically closed field is a scalar multiple of the identity 2-morphism,
for a unique scalar. -/
theorem bijective_algebraMap [IsAlgClosed k] :
    Function.Bijective (algebraMap k (End (𝟙 M.tensorUnit))) :=
  haveI := h.locallyLinear
  haveI : Simple (𝟙 M.tensorUnit) :=
    h.isPresemisimple.simple_id_of_isSimple h.isSimple_tensorUnit
  haveI := (h.isFiniteSemisimpleCategory M.tensorUnit M.tensorUnit).toIsSemisimpleCategory
  haveI : Module.Finite k (End (𝟙 M.tensorUnit)) :=
    (h.isFiniteSemisimpleCategory M.tensorUnit M.tensorUnit).finiteDimensional_hom _ _
  bijective_algebraMap_end_of_simple k (𝟙 M.tensorUnit)

/-- The identification of the 2-endomorphisms of the identity 1-morphism `𝟙 I` of the unit
object `I` of a prefusion 2-category over an algebraically closed field `k` with the scalars:
the isomorphism of `k`-algebras from `End (𝟙 I)` to `k` whose inverse sends a scalar `λ` to
the 2-morphism `λ • 𝟙`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.56
Convention: the field `k` is algebraically closed, as the base field of the source is; over a field that is not, the 2-endomorphisms of `𝟙 I` can form a larger field than `k`. -/
noncomputable def endUnitEquiv [IsAlgClosed k] : End (𝟙 M.tensorUnit) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙 M.tensorUnit))) h.bijective_algebraMap).symm

variable {P : M.PlanarPivotal} (V : Pivotal P)

include h in
/-- The back 2-spherical trace of a prefusion 2-category is additive. -/
theorem backTrace_add {A X : B} {f : A ⟶ X} (α β : f ⟶ f) :
    V.backTrace (α + β) = V.backTrace α + V.backTrace β := by
  have := h.locallyLinear
  simp only [Pivotal.backTrace, PlanarPivotal.rightTrace, h.tensorRight_map_add,
    LocallyLinear.add_whiskerRight (k := k), LocallyLinear.whiskerLeft_add (k := k),
    Preadditive.add_comp, Preadditive.comp_add]

include h in
/-- The back 2-spherical trace of a prefusion 2-category commutes with scalars. -/
theorem backTrace_smul {A X : B} {f : A ⟶ X} (r : k) (α : f ⟶ f) :
    V.backTrace (r • α) = r • V.backTrace α := by
  have := h.locallyLinear
  simp only [Pivotal.backTrace, PlanarPivotal.rightTrace, h.tensorRight_map_smul,
    LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]

variable [IsAlgClosed k]

/-- The *dimension* `dim f = Tr(1_f)` of a 1-morphism `f` of a spherical prefusion 2-category
over `k`: the 2-spherical trace of the identity 2-morphism of `f`, as a scalar.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.56
Convention: the field `k` is algebraically closed, as the base field of the source is; the trace is the back 2-spherical trace, equal to the front one in a spherical 2-category; for a pivotal structure that is not spherical this is the back dimension. -/
noncomputable def dim {A X : B} (f : A ⟶ X) : k :=
  h.endUnitEquiv (V.backTrace (𝟙 f))

/-- The *dimension* `dim A = dim 1_A = Tr(1_{1_A})` of an object `A` of a spherical prefusion
2-category over `k`: the dimension of its identity 1-morphism.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.56
Convention: the field `k` is algebraically closed, as the base field of the source is; the trace is the back 2-spherical trace, equal to the front one in a spherical 2-category. -/
noncomputable def objDim (A : B) : k :=
  h.dim V (𝟙 A)

/-- The *abbreviated dimension* `d(X) = dim(X) · dim(End(X)) · n(X)` of a simple object `X` of a
spherical prefusion 2-category: the product of three scalars, namely the dimension of the object
`X`, the dimension of the fusion category of 1-endomorphisms of `X`, and `n(X)`, which counts
the classes of simples that lie in its component.  The weight of an edge in the
state sum is the reciprocal of `d`, and in characteristic zero the quotients `dim(X) / d(X)`,
over one simple object of each class, add up to the dimension of the 2-category
(`IsPrefusion.sum_objDim_div_simpleDim`).

See more: douglas-reutter-fusion-2-categories-4-manifolds p.84
See more: douglas-reutter-fusion-2-categories-4-manifolds p.105
See more: douglas-reutter-fusion-2-categories-4-manifolds p.105
See more: douglas-reutter-fusion-2-categories-4-manifolds p.106
Convention: `d(X)` is the product of three factors, no quotient: the last display of p. 106 divides by `dim(C)·dim(End C)·n(C)` where p. 105 has `d(C)`, and p. 107 turns `dim(C)/d(C)` into `1/(dim(End C)·n(C))`; `k` is algebraically closed, as there; a pivotal structure suffices, `dim(X)` by the back trace. -/
noncomputable def simpleDim (X : {X : B // IsSimple X}) : k :=
  h.objDim V X.1 * homDim k X.1 X.1 * (numSimpleClassesInComponent X : k)

/-- The *trace pairing* `⟨α, β⟩ = Tr(α · β)` of the spaces of 2-morphisms `f ⟹ g` and
`g ⟹ f` between two 1-morphisms `f` and `g` of a spherical prefusion 2-category over `k`,
where `α · β`, the composite of `β` followed by `α`, is a 2-endomorphism of `g`: a bilinear
map with values in `k`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.58
Convention: the field `k` is algebraically closed, as the base field of the source is; the trace is the back 2-spherical trace, equal to the front one in a spherical 2-category. -/
noncomputable def tracePairing {A X : B} (f g : A ⟶ X) :
    (f ⟶ g) →ₗ[k] (g ⟶ f) →ₗ[k] k :=
  LinearMap.mk₂ k (fun α β => h.endUnitEquiv (V.backTrace (β ≫ α)))
    (fun α α' β => by
      rw [Preadditive.comp_add, h.backTrace_add]
      exact map_add h.endUnitEquiv _ _)
    (fun r α β => by
      rw [Linear.comp_smul, h.backTrace_smul]
      exact map_smul h.endUnitEquiv _ _)
    (fun α β β' => by
      rw [Preadditive.add_comp, h.backTrace_add]
      exact map_add h.endUnitEquiv _ _)
    (fun r α β => by
      rw [Linear.smul_comp, h.backTrace_smul]
      exact map_smul h.endUnitEquiv _ _)

end IsPrefusion

end CategoryTheory.Bicategory.SemistrictMonoidal

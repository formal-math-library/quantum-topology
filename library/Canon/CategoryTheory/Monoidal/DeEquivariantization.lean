import Canon.Lemmas.CategoryTheory.DeEquivariantization.Reverse
import Canon.RepresentationTheory.RegularAlgebra
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# The de-equivariantization of a tensor category over `Rep(G)`

Let `G` be a finite group, `Rep(G)` the category of its finite-dimensional representations over
a field `k`, and `D` a monoidal category over `Rep(G)`: a monoidal category with a central
functor `T` from `Rep(G)`.  The regular algebra of `G`, the functions on `G` with `G` acting by
left translation, goes under `T` to an algebra `A` of `D` that comes with a half-braiding.  The
de-equivariantization of `D` is the category of `A`-modules in `D` with the tensor product over
`A`.

The tensor product over `A` of two modules is a quotient of their tensor product in `D`; it
exists when `D` is idempotent complete, because the multiplication of `A` splits.  The predicate
`IsRelativeTensor` says which monoidal structures on the category of `A`-modules have these
quotients as products and `A` as unit, `exists_isRelativeTensor` proves that there is one, and
`deEquivariantization` is the one chosen.

## Main definitions

* `CategoryTheory.BraidedCategory.CentralFunctor.regularAlgebra`: the algebra `A` of `D`.
* `CategoryTheory.BraidedCategory.CentralFunctor.deEquivariantization`: the tensor category of
  `A`-modules in `D`, as a monoidal structure on Mathlib's category `Mod D A`.
-/

universe v₁ u₁ u

open CategoryTheory MonoidalCategory MonObj Limits

namespace Rep.FinDim

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- The regular algebra of a finite group `G` as a finite-dimensional representation: the
functions on `G` with `G` acting by left translation. -/
noncomputable abbrev regularAlgebra : Rep.FinDim k G :=
  ⟨(Rep.regularAlgebra k G).X, inferInstanceAs (Module.Finite k (G → k))⟩

/-- The regular algebra is an algebra of the category of finite-dimensional representations,
with the pointwise product and the constant function `1` as unit. -/
noncomputable instance regularAlgebraMonObj : MonObj (regularAlgebra k G) :=
  letI : MonObj ((Rep.finiteDimensional k G).ι.obj (regularAlgebra k G)) :=
    (Rep.regularAlgebra k G).mon
  (Rep.finiteDimensional k G).fullyFaithfulι.monObj _

end Rep.FinDim

namespace CategoryTheory.BraidedCategory.CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- The image `A` in `D` of the regular algebra of `G` under a central functor `T` from the
finite-dimensional representations of `G` to `D`, the half-braiding forgotten. -/
noncomputable abbrev regularAlgebra : D :=
  (T.toCenter ⋙ Center.forget D).obj (Rep.FinDim.regularAlgebra k G)

/-- The image of the regular algebra is an algebra of `D`: the central functor followed by
the functor that forgets the half-braidings is monoidal. -/
noncomputable instance regularAlgebraMonObj : MonObj T.regularAlgebra :=
  letI := T.braided.toMonoidal
  Functor.monObjObj (F := T.toCenter ⋙ Center.forget D) (Rep.FinDim.regularAlgebra k G)

/-- The functor that forgets the action of `A`, with the lax monoidal structure `L` from a
monoidal structure `m` on the `A`-modules to the tensor product of `D`, and an isomorphism `u`
from the `A`-module `A` to the unit object of `m`, exhibit the tensor product of `m` as the
tensor product over `A` and its unit as `A`:

* the unit map of `L`, from the unit of `D` to the unit object of `m`, is the unit of the
  algebra `A` followed by `u`;
* for all `A`-modules `M₁` and `M₂` the map of `L` from `M₁ ⊗ M₂`, the tensor product in `D`,
  to the product of `M₁` and `M₂` in `m` is a coequalizer of the two maps from `(M₁ ⊗ A) ⊗ M₂`
  to `M₁ ⊗ M₂` that let `A` act on `M₁` from the right and on `M₂` from the left, and it is a
  map of `A`-modules when `A` acts on `M₁ ⊗ M₂` through `M₁`.

Here `A` acts on `M₁` from the right through its half-braiding: `M₁ ⊗ A` goes to `A ⊗ M₁` by
the inverse of the half-braiding of `A` at `M₁`, and then to `M₁` by the action. -/
def IsRelativeTensorData (m : MonoidalCategory (Mod D T.regularAlgebra))
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal)
    (u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)) : Prop :=
  η[T.regularAlgebra] ≫ u.hom.hom =
      Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra) ∧
    ∀ M₁ M₂ : Mod D T.regularAlgebra,
      (∃ w : (((T.toCenter.obj (Rep.FinDim.regularAlgebra k G)).2.β M₁.X).inv ≫
              ModObj.smul (M := T.regularAlgebra) (X := M₁.X)) ▷ M₂.X ≫
            Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ =
          ((α_ M₁.X T.regularAlgebra M₂.X).hom ≫
              M₁.X ◁ ModObj.smul (M := T.regularAlgebra) (X := M₂.X)) ≫
            Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂,
        Nonempty (IsColimit (Cofork.ofπ
          (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂) w))) ∧
      T.regularAlgebra ◁ Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ≫
          ModObj.smul (M := T.regularAlgebra) (X := (M₁ ⊗ M₂).X) =
        (α_ T.regularAlgebra M₁.X M₂.X).inv ≫
          ModObj.smul (M := T.regularAlgebra) (X := M₁.X) ▷ M₂.X ≫
            Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂

/-- The tensor product of a monoidal structure `m` on the category of `A`-modules in `D` is the
tensor product over `A`, and its unit is `A`: the functor that forgets the action of `A` has a
lax monoidal structure, and `A` an isomorphism to the unit object, that exhibit this
(`IsRelativeTensorData`). -/
def IsRelativeTensor (m : MonoidalCategory (Mod D T.regularAlgebra)) : Prop :=
  ∃ (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal)
    (u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)),
    T.IsRelativeTensorData m L u

/-- **The tensor product over the regular algebra exists.**  When `D` is idempotent complete,
the category of `A`-modules in `D` has a monoidal structure whose tensor product is the tensor
product over `A` and whose unit is `A`: the one that the library builds from the idempotent
completion of the free `A`-modules. -/
theorem exists_isRelativeTensor [IsIdempotentComplete D] :
    ∃ m : MonoidalCategory (Mod D T.regularAlgebra), T.IsRelativeTensor m :=
  let t := CentralFunctor.deEquivTargetData T.reverse
  ⟨CentralFunctor.deEquivMonoidal T.reverse, t.laxMonoidal, t.unitIso, t.one_unitIso,
    fun M₁ M₂ => ⟨⟨t.condition M₁ M₂, ⟨t.isColimit M₁ M₂⟩⟩, t.smul_μ M₁ M₂⟩⟩

/-- The *de-equivariantization* `D_G` of `D`, also called the fiber category of `D`: the
category of `A`-modules in `D` with the tensor product over `A`.  Here `D` is an idempotent
complete monoidal category with a central functor `T` from the finite-dimensional
representations of a finite group `G`, and `A` is the image in `D` of the regular algebra of
`G`, the functions on `G` with `G` acting by left translation.

It is given as a monoidal structure on Mathlib's category `Mod D A` of `A`-modules in `D`: the
product of two modules `M₁` and `M₂` is the quotient `M₁ ⊗_A M₂` of `M₁ ⊗ M₂` that identifies
the action of `A` on `M₁` from the right, through the half-braiding of `A`, with its action on
`M₂` from the left, with `A` acting through `M₁`, and the unit is `A`
(`IsRelativeTensor`).  These quotients exist because `D` is idempotent complete and the
multiplication of `A` splits, and they form a monoidal structure (`exists_isRelativeTensor`),
from which this one is chosen.  The choice is harmless: the quotients with their maps from
`M₁ ⊗ M₂`, the products of maps and the associator are determined by the universal property of
the quotients.

The source takes `k` algebraically closed of characteristic `0` and `D` a tensor category over
`k`; here `k` is any field and `D` any idempotent complete monoidal category.

Convention: the product `M₁ ⊗_A M₂` is given as the coequalizer of the two actions of `A` on `M₁ ⊗ M₂`, from the right on `M₁` and from the left on `M₂`; the printed `(M₁ ⊗ M₂) ⊗_{A ⊗ A} A` is the same object.

See more: dgno-braided-fusion-i p.40
See more: dgno-braided-fusion-i p.41 -/
@[reducible]
noncomputable def deEquivariantization [IsIdempotentComplete D] :
    MonoidalCategory (Mod D T.regularAlgebra) :=
  Classical.choose T.exists_isRelativeTensor

end CategoryTheory.BraidedCategory.CentralFunctor

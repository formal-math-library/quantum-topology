import Canon.InfinityCat.DeltaMonoidal
import Canon.InfinityCat.ExteriorProduct
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.StableRelativeTensor

/-!
# The enveloping algebra and the relative centre of a commutative algebra

For a commutative algebra `C` over `A` in presentable stable infinity-categories the enveloping
algebra is `C ⊗_A C`, and `C` is a module over it by multiplication; as `C` is commutative, it is
also `C ⊗_A C^rev`, and this module is `C` as a bimodule over itself.  The centre of `C` relative
to `A` consists of its colimit-preserving linear endofunctors over the enveloping algebra.

## Main definitions

* `InfinityCat.IsEnvelopingAlgebra`: a monoidal infinity-category is `C ⊗_A C`, with its
  multiplication.
* `InfinityCat.relativeCentre`: the linear endofunctors over it.
-/

universe w u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {A C T : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1)
  (qT : T ⟶ NDelta.{u} 1) (f : A ⟶ C) (hL hR : C ⟶ T) (m : T ⟶ C)

/-- Let `f : A ⟶ C` be a monoidal functor, which makes `C` an algebra over `A`.  The monoidal
infinity-category `qT : T ⟶ N(Δᵒᵖ)` with `hL, hR : C ⟶ T` and `m : T ⟶ C` is an *enveloping
algebra* of `C` over `A` if `m` is a monoidal functor that retracts both `hL` and `hR`, and the
exterior product `(b, c) ↦ hL b ⊗ hR c` exhibits `T` as the tensor product `C ⊗_A C` of
presentable stable infinity-categories; then `m` is the multiplication.

See more: ben-zvi-francis-nadler-integral-transforms p.5 ; lurie-ha p.734
Convention: for a commutative C, so that C ⊗_A C is C ⊗_A C^rev; small means w-small; the algebra structure of the tensor product is carried by qT and pinned by the two monoidal functors into it and the retraction. -/
def IsEnvelopingAlgebra : Prop :=
  IsDeltaMonoidal 1 qT ∧ IsMonoidalFunctor qT qC m ∧ hL ≫ m = 𝟙 C ∧ hR ≫ m = 𝟙 C ∧
    ∃ P : functorBar qC qC f f ⟶ (deltaUnderlying 1 qT : SSet.{u}),
      IsExteriorProduct qC qC qT f f hL hR p P ∧
        IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qC f)
          (leftModuleOfFunctor.toAlgebra qC f) P

/-- The *centre* of `C` relative to `A`, for an enveloping algebra `T` with multiplication `m`:
the colimit-preserving endofunctors of `C` that are linear over `T`, acting through `m`, that is
`Fun_{C ⊗_A C^rev}(C, C)`.

See more: ben-zvi-francis-nadler-integral-transforms p.5
Convention: A stands for the base over which tensor products are taken and enters through the enveloping algebra; C is commutative; small means w-small; defined for any monoidal functor m. -/
noncomputable def relativeCentre :
    ((ihom (leftModuleOfFunctor qC m)).obj
      (leftModuleOfFunctor qC m)).Subcomplex :=
  cocontinuousLinearFunctors.{w} qT (leftModuleOfFunctor.toAlgebra qC m)
    (leftModuleOfFunctor.toAlgebra qC m)

end InfinityCat

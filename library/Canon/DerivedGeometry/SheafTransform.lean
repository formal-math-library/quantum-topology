import Canon.DerivedGeometry.PrestackProduct
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.UnitAndTensor

/-!
# Transforms of sheaves with a kernel

A sheaf `K` on a product `Y × W` of prestacks, with projections `q` and `p`, is the kernel of the
functor `M ↦ p_* (q^* M ⊗ K)` from sheaves on `Y` to sheaves on `W`.

## Main definitions

* `FurtherTheory.IsTransformWithKernel K F`: the functor `F` is the transform with kernel `K`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y W : Prestack k}

/-- A functor `F` from the quasi-coherent sheaves on `Y` to those on `W` is the *transform with
kernel* `K`, a sheaf on `Y × W` with projections `q` and `p`, if it is `M ↦ p_* (q^* M ⊗ K)`, where
`p_*` is a right adjoint of `p^*`.

See more: ben-zvi-francis-nadler-integral-transforms p.34 ; lurie-ec1 p.75
Convention: the functor is determined up to natural equivalence by its kernel; it exists whenever `p^*` has a right adjoint. -/
def IsTransformWithKernel (K : (QCoh (prod Y W) : SSet.{u + 1}) _⦋0⦌)
    (F : (QCoh Y : SSet.{u + 1}) ⟶ QCoh W) : Prop :=
  ∃ (h : IsSymmetricMonoidal (qcohProj (prod Y W)))
    (T : (QCoh (prod Y W) : SSet.{u + 1}) ⊗ (QCoh (prod Y W) : SSet.{u + 1}) ⟶ QCoh (prod Y W))
    (hW : Quasicategory (QCoh W : SSet.{u + 1}))
    (hYW : Quasicategory (QCoh (prod Y W) : SSet.{u + 1}))
    (p : (⟨_, hYW⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hW⟩),
    SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, qcohProj (prod Y W), h⟩ T ∧
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback (prod.snd Y W)))
        p) ∧
      AreNaturallyEquivalent F
        (underlyingPullback (prod.fst Y W) ≫ lift (𝟙 _) (SSet.const K) ≫ T ≫ p.hom)

end FurtherTheory

end

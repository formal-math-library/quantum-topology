import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.InfinityCat.PathFibreProduct.StrictCones

/-!
# Integral kernels and their dependence on both factors and on the base

A kernel on a fibre product of prestacks over `V` acts by a linear functor between the sheaves on
the factors.  A map of diagrams `X ⟶ V ⟵ U` induces a map of fibre products, along which kernels
are pushed forward, and restricts the action of sheaves on the base.

## Main definitions

* `IntegralKernel.fibreProductMap u v w hu hv`: the induced map of fibre products.
* `IntegralKernel.linearQC f g`: the linear functors between sheaves on two prestacks.
* `IntegralKernel.IsKernelTransform f g Φ`: `Φ` sends kernels to their integral transforms.
* `IntegralKernel.kernelPullback d`: pullback of kernels along `d`.
* `IntegralKernel.IsPushforward d G`: `G` is pushforward along `d`.
* `IntegralKernel.qcRestriction f w`: restriction of the action along pullback by `w`.
* `IntegralKernel.IsRestrictedFamily S R Φ Ψ`: `Ψ` is `Φ` restricted along `S` and `R`.
-/

universe u

open CategoryTheory Limits SSet DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace IntegralKernel

section FibreProduct

variable {k : Type u} [CommRing k] {X X' U U' V V' : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {f' : X' ⟶ V'} {g' : U' ⟶ V'}

/-- Maps `u : X ⟶ X'`, `v : U ⟶ U'` and `w : V ⟶ V'` that commute with the maps to the bases
send a point of `X`, a point of `U` and a path between their images in `V` to the images of the
two points and of the path.

See more: standard textbooks
Convention: the squares commute strictly, and the path is carried along `w`. -/
def fibreProductMap (u : X ⟶ X') (v : U ⟶ U') (w : V ⟶ V') (hu : u ≫ f' = f ≫ w)
    (hv : v ≫ g' = g ≫ w) : fibreProduct f g ⟶ fibreProduct f' g' :=
  ObjectProperty.homMk (Over.homMk
    (pullback.map (InfinityCat.imagesOfPair f.hom g.hom) (VerticalPath.ends V.obj.hom)
      (InfinityCat.imagesOfPair f'.hom g'.hom) (VerticalPath.ends V'.obj.hom)
      (pullback.map X.obj.hom U.obj.hom X'.obj.hom U'.obj.hom u.hom.left v.hom.left (𝟙 _)
        (by simp) (by simp))
      (VerticalPath.map w.hom.left (Over.w w.hom))
      (pullback.map V.obj.hom V.obj.hom V'.obj.hom V'.obj.hom w.hom.left w.hom.left (𝟙 _)
        (by simp) (by simp))
      (by
        apply pullback.hom_ext
        · simp only [InfinityCat.imagesOfPair, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc]
          exact congrArg (pullback.fst _ _ ≫ ·) (congrArg (fun m => m.hom.left) hu.symm)
        · simp only [InfinityCat.imagesOfPair, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc]
          exact congrArg (pullback.snd _ _ ≫ ·) (congrArg (fun m => m.hom.left) hv.symm))
      (by
        apply pullback.hom_ext
        · simp only [Category.assoc, VerticalPath.ends_fst, VerticalPath.map_source]
          erw [pullback.lift_fst]
          rw [← Category.assoc, VerticalPath.ends_fst]
        · simp only [Category.assoc, VerticalPath.ends_snd, VerticalPath.map_target]
          erw [pullback.lift_snd]
          rw [← Category.assoc, VerticalPath.ends_snd]))
    (by
      change _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ X'.obj.hom =
        pullback.fst _ _ ≫ pullback.fst _ _ ≫ X.obj.hom
      erw [pullback.lift_fst_assoc]
      rw [Category.assoc]
      congr 1
      erw [pullback.lift_fst_assoc]
      simp))

end FibreProduct

open Simplicial MonoidalCategory InfinityCat

section Kernels

variable {k : Type u} [CommRing k] {X X' U U' V V' W W' : Prestack k}

/-- The infinity-category `Fun_V(QC(X), QC(U))` of functors from sheaves on `X` to sheaves on `U`
that preserve small colimits and are linear over sheaves on `V`, which act through pullback along
`f : X ⟶ V` and `g : U ⟶ V`.

See more: ben-zvi-francis-nadler-integral-transforms p.32
Convention: modules over sheaves on the base are taken in the model of maps to the monoidal infinity-category over `N(Δᵒᵖ)`; small means u-small; any prestacks are allowed. -/
def linearQC (f : X ⟶ V) (g : U ⟶ V) :
    ((ihom (leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))).obj
      (leftModuleOfFunctor (associativeMonoidal (qcProj U))
        (qcMonoidalPullback g))).Subcomplex :=
  cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj V))
    (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
    (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj U)) (qcMonoidalPullback g))

/-- For `f : X ⟶ V` and `g : U ⟶ V`, the map `Φ` sends a sheaf `K` on the fibre product to the
linear functor `F ↦ q_* (p^* F ⊗ K)`, where `p` is the projection to `X` and `q` the one to the
path replacement of `g`, which stands for `U`: restriction to constant paths is an equivalence from
its sheaves to those on `U`, linear over sheaves on `V`, and takes `q_*` to pushforward to `U`.

See more: ben-zvi-francis-nadler-integral-transforms p.34
Convention: the direct image and its linearity are those given by the universal property of a right adjoint of pullback; U enters through the path replacement of g, whose sheaves are those of U by constant paths, linearly over V; this takes the direct image to that on U. -/
def IsKernelTransform (f : X ⟶ V) (g : U ⟶ V)
    (Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (linearQC f (pathReplacement.proj g) : SSet.{u + 1})) : Prop :=
  IsIntegralTransform.{u} (associativeMonoidal (qcProj V)) (associativeMonoidal (qcProj X))
    (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))
    (qcMonoidalPullback (fibreProduct.fst f g))
    (qcMonoidalPullback (fibreProduct.toPathReplacement f g)) (qcMonoidalPullback_proj _) Φ

/-- Pullback of sheaves along `d : W ⟶ W'` on the infinity-categories underlying the monoidal
ones, the fibres over the corolla.

See more: ben-zvi-francis-nadler-integral-transforms p.4 ; ben-zvi-francis-nadler-integral-transforms p.17
Convention: the underlying infinity-category is the fibre of the monoidal one over `[1]`. -/
def kernelPullback (d : W ⟶ W') :
    (deltaUnderlying 1 (associativeMonoidal (qcProj W')) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) :=
  fibreMap (qcMonoidalPullback d) (qcMonoidalPullback_proj _) (NDelta.corolla 1)

/-- A functor `G` from sheaves on `W` to sheaves on `W'` is *pushforward* along `d : W ⟶ W'` if
it is a right adjoint of pullback along `d` on the underlying infinity-categories.

See more: standard textbooks
Convention: any right adjoint is allowed, which fixes it up to natural equivalence; that both categories of sheaves are infinity-categories is part of the predicate. -/
def IsPushforward (d : W ⟶ W')
    (G : (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj W')) : SSet.{u + 1})) : Prop :=
  ∃ (h : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}))
    (h' : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj W')) : SSet.{u + 1})),
    Nonempty (InfinityCat.Adjunction (C := ⟨_, h'⟩) (D := ⟨_, h⟩)
      (ObjectProperty.homMk (kernelPullback d))
      (ObjectProperty.homMk G))

/-- Sheaves on `X`, as a module over sheaves on `V'` through `f ≫ w`, are the restriction along
pullback by `w` of sheaves on `X` as a module over sheaves on `V` through `f`; this is the
projection to the latter, which keeps the marked sheaf and pulls a family on `V'` back to `V`.

See more: standard textbooks
Convention: restriction of an action is the pullback along the map of acting infinity-categories. -/
def qcRestriction (f : X ⟶ V) (w : V ⟶ V') :
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (f ≫ w)) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) :=
  pullback.map _ _ _ _ (qcMonoidalPullback w) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (qcMonoidalPullback_comp f w))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end Kernels

variable {M M' N N' T : SSet.{u}}

/-- For families `Φ` of functors from `M` to `N` and `Ψ` of functors from `M'` to `N'` with the
same parameters, and maps `S : M' ⟶ M` and `R : N' ⟶ N`, the family `Ψ` is *restricted from* `Φ`
if each functor of `Ψ` followed by `R` is that of `Φ` after `S`.  For `R` the identity this is
precomposition with `S`; for the two projections of restricted actions it is restriction of
scalars of linear functors.

See more: standard textbooks
Convention: the equality is one of maps; defined for any simplicial sets and any subcomplexes of the simplicial sets of maps. -/
def IsRestrictedFamily {L : ((ihom M).obj N).Subcomplex} {L' : ((ihom M').obj N').Subcomplex}
    (S : M' ⟶ M) (R : N' ⟶ N) (Φ : T ⟶ (L : SSet.{u})) (Ψ : T ⟶ (L' : SSet.{u})) : Prop :=
  Ψ ≫ L'.ι ≫ (ihom M').map R = Φ ≫ L.ι ≫ (MonoidalClosed.pre S).app N

end IntegralKernel

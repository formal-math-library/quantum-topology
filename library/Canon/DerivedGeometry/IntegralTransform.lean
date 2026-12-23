import Canon.DerivedGeometry.IntegralTransform.PathReplacement
import Canon.InfinityCat.AssociativeFunctor
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal

/-!
# The maps of an integral transform

Pullback of quasi-coherent sheaves along a map of prestacks is a symmetric monoidal functor: over
pointed finite sets it carries coCartesian edges to coCartesian edges.  Restricted along the cut
functor to `N(Δᵒᵖ)` it is a monoidal functor, through which the sheaves on the target act on those
on the source.

For a map `g : U ⟶ V` with its path replacement, the fibre product along any `f : X ⟶ V` maps to
the replacement so that the square over `V` commutes strictly; this is the square along which
integral transforms are formed.

## Main definitions

* `InfinityCat.underlyingMonoidalFunctor F f`: the monoidal functor underlying the symmetric
  monoidal functor of a map `f`.
* `DerivedGeometry.Prestack.monoidalPullback`: pullback as a functor to symmetric monoidal
  infinity-categories.
* `DerivedGeometry.Prestack.fibreProduct.toPathReplacement f g`: the second projection of the
  fibre product, to the path replacement.
-/

universe u

open CategoryTheory Simplicial Limits SSet

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- The map of the fibre product of `f` and `g` to that of the identity and `g`, along `f`. -/
noncomputable def mapFirst : pathFibreProduct f g ⟶ pathFibreProduct (𝟙 V) g :=
  Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
        (by rw [Category.assoc, Over.w f, pullback.condition])) (pullback.snd _ _) (by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ pullback.condition)
      congr 1
      unfold imagesOfPair
      apply pullback.hom_ext <;>
        simp only [Category.assoc, Over.id_left, Category.comp_id, pullback.lift_fst,
          pullback.lift_snd, pullback.lift_snd_assoc]))
    (by
      change _ ≫ pullback.fst _ _ ≫ pullback.fst V.hom U.hom ≫ V.hom =
        pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (pullback.fst _ _ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) (Over.w f)))))

/-- The map lies over `f` on the first projections. -/
theorem mapFirst_fst : mapFirst f g ≫ fst (𝟙 V) g = fst f g ≫ f := by
  ext1
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst V.hom U.hom =
    (pullback.fst _ _ ≫ pullback.fst X.hom U.hom) ≫ f.left
  refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_fst _ _ _)).trans
    (Category.assoc _ _ _).symm

end InfinityCat.pathFibreProduct

namespace InfinityCat

variable {C : Type*} [Category C] {T : C → SSet.{u}} (q : ∀ Y, T Y ⟶ NFin.{u})

/-- The functors from `Cᵒᵖ` to symmetric monoidal infinity-categories with the value `q Y` at `Y`:
a symmetric monoidal functor for every map, strictly compatible with identities and composition. -/
def SymMonPresheaf : Type _ :=
  {F : ∀ {X Y : C}, (X ⟶ Y) → (T Y ⟶ T X) //
    (∀ {X Y : C} (f : X ⟶ Y), IsSymMonFunctor (q Y) (q X) (F f)) ∧
      (∀ Y : C, F (𝟙 Y) = 𝟙 _) ∧ ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f}

variable {q}

/-- The monoidal functor underlying the symmetric monoidal functor that `F` gives for a map `f`:
its restriction along the cut functor from `N(Δᵒᵖ)` to `N(Fin_*)`.

See more: standard notion (monoidal functor underlying a symmetric monoidal functor)
Convention: monoidal infinity-categories are taken over `N(Δᵒᵖ)`; the `q Y` may be any maps to `N(Fin_*)`. -/
noncomputable def underlyingMonoidalFunctor (F : SymMonPresheaf q) {X Y : C} (f : X ⟶ Y) :
    associativeMonoidalTotal (q Y) ⟶ associativeMonoidalTotal (q X) :=
  FurtherTheory.associativeFunctor (F.1 f) (F.2.1 f).1

noncomputable instance : CoeFun (SymMonPresheaf q) fun _ => ∀ {X Y : C} (_ : X ⟶ Y),
    associativeMonoidalTotal (q Y) ⟶ associativeMonoidalTotal (q X) :=
  ⟨underlyingMonoidalFunctor⟩

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Quasi-coherent sheaves with pullback as a functor from prestacks to symmetric monoidal
infinity-categories: for a map `f : X ⟶ Y` the symmetric monoidal functor `monoidalPullback.1 f`,
over `N(Fin_*)`, is `f^*` from `QCoh(Y)` to `QCoh(X)`.  It is extended from affines: `QCoh(Y)` is
the limit of the modules over the affines `Spec R` over `Y`, with the pullbacks to them as
projections (`DerivedGeometry.Prestack.exists_isEquivalence_limit_monoidalPullback`).  Here `k` is
any commutative ring that contains the rationals; the source has a field of characteristic zero, and
its functor has values in DG categories.  The action of complexes, external products and homotopies
between maps of prestacks are no part of this one.

See more: gaitsgory-rozenblyum-vol1 p.180
Convention: `monoidalPullback f` stands for the monoidal functor over `N(Δᵒᵖ)` underlying `f^*`, by restriction along the cut functor, through which `QCoh(Y)` acts on `QCoh(X)`; it forgets the symmetry, which `monoidalPullback.1 f` keeps. -/
noncomputable def monoidalPullback [Algebra ℚ k] :
    InfinityCat.SymMonPresheaf fun Y : Prestack k => qcohProj Y :=
  ⟨Prestack.pullback, fun f =>
    have := quasicategory_dgAlgebra k
    isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f, pullback_id, pullback_comp⟩

/-- On the symmetric monoidal infinity-categories monoidal pullback is pullback. -/
theorem monoidalPullback_fst [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    monoidalPullback f ≫ Limits.pullback.fst (qcohProj X) (InfinityCat.NDelta.cut 1) =
      Limits.pullback.fst (qcohProj Y) (InfinityCat.NDelta.cut 1) ≫ Prestack.pullback f :=
  pullback.lift_fst _ _ _

/-- Monoidal pullback lies over `N(Δᵒᵖ)`. -/
theorem monoidalPullback_proj [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    monoidalPullback f ≫ InfinityCat.associativeMonoidal (qcohProj X) =
      InfinityCat.associativeMonoidal (qcohProj Y) :=
  pullback.lift_snd _ _ _

variable {X U V : Prestack k}

/-- The map of the fibre product of `f` and `g` to the path replacement of `g` that keeps the
point of `U` and the path, the point of `X` going to its image. It is the only map that keeps the
point of `U` and the path (`DerivedGeometry.Prestack.fibreProduct.eq_toPathReplacement_iff`). With
the first projection of the fibre product, `f` and the projection of the path replacement it makes a
pullback square (`DerivedGeometry.Prestack.isPullback_points_toPathReplacement`).

See more: standard notion (Lurie, Higher Topos Theory, A.2.4; base change of a path replacement) -/
noncomputable def fibreProduct.toPathReplacement (f : X ⟶ V) (g : U ⟶ V) :
    fibreProduct f g ⟶ pathReplacement g :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.mapFirst f.hom g.hom)

/-- The square of the two projections commutes strictly over `V`. -/
theorem fibreProduct.toPathReplacement_proj (f : X ⟶ V) (g : U ⟶ V) :
    fibreProduct.toPathReplacement f g ≫ pathReplacement.proj g = fibreProduct.fst f g ≫ f :=
  ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.mapFirst_fst f.hom g.hom)

end DerivedGeometry.Prestack

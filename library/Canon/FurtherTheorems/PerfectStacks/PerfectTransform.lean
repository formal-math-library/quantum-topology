import Canon.DerivedGeometry.IntegralTransforms
import Canon.InfinityCat.InducedModuleMap
import Canon.FurtherTheorems.PerfectStacks.Kernels
import Canon.FurtherTheorems.PerfectStacks.PerfectComplexes

/-!
# Integral transforms between perfect complexes

For a map `f : X ⟶ Y` of prestacks the perfect complexes on `Y` act on those on `X` through
pullback.  If the direct images involved are perfect, a perfect complex on the fibre product of `X`
and `X'` over `Y` gives an exact functor from perfect complexes on `X` to perfect complexes on `X'`
that is linear over those on `Y`.

## Main definitions

* `FurtherTheorems.PerfectStacks.perfFunctors f g`: the infinity-category of exact linear functors from
  perfect complexes on the source of `f` to perfect complexes on the source of `g`.
* `FurtherTheorems.PerfectStacks.IsPerfectTransform f g Φ Ψ`: the map `Φ` sends a sheaf on the fibre
  product to its integral transform, and `Ψ` is its restriction to perfect complexes.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' Y : Prestack k}

/-- The perfect complexes on `X` as a module over those on `Y`, which act through pullback along
`f : X ⟶ Y`. -/
abbrev perfModule (f : X ⟶ Y) : SSet.{u + 1} :=
  leftModuleOfFunctor (associativeMonoidal (perfProj X)) (perfMonoidalPullback f)

/-- The infinity-category `Fun_Y(Perf(X), Perf(X'))` of exact linear functors from perfect complexes
on `X` to perfect complexes on `X'`, for maps `f : X ⟶ Y` and `g : X' ⟶ Y`: the functors that are
linear over the perfect complexes on `Y` and preserve finite colimits.  For the maps to `Spec k`
they are the exact `k`-linear functors.

See more: ben-zvi-francis-nadler-integral-transforms p.4 ; ben-zvi-francis-nadler-integral-transforms p.29 ; lurie-ha p.623
Convention: linear infinity-categories, for Y = Spec k the k-linear ones, are taken as modules over the perfect complexes on Y, in the model of maps to the monoidal infinity-category over `N(Δᵒᵖ)`; X, X' and Y may be any prestacks. -/
def perfFunctors (f : X ⟶ Y) (g : X' ⟶ Y) : ((ihom
    (leftModuleOfFunctor (associativeMonoidal (perfProj X)) (perfMonoidalPullback f))).obj
      (leftModuleOfFunctor (associativeMonoidal (perfProj X'))
        (perfMonoidalPullback g))).Subcomplex :=
  FurtherTheory.linearFunctorsPreserving (associativeMonoidal (perfProj Y))
    (leftModuleOfFunctor.toAlgebra _ (perfMonoidalPullback f))
    (leftModuleOfFunctor.toAlgebra _ (perfMonoidalPullback g)) {K | K.Finite}

/-- The inclusion of the perfect complexes in the quasi-coherent sheaves on a prestack, on the
monoidal infinity-categories over `N(Δᵒᵖ)`. -/
def perfInclusion (Y : Prestack k) :
    associativeMonoidalTotal (perfProj Y) ⟶ associativeMonoidalTotal (qcProj Y) :=
  pullback.map _ _ _ _ (perfTensor Y).ι (𝟙 _) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The inclusion lies over `N(Δᵒᵖ)`. -/
theorem perfInclusion_proj (Y : Prestack k) :
    perfInclusion Y ≫ associativeMonoidal (qcProj Y) = associativeMonoidal (perfProj Y) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The map `S` is the inclusion of the perfect complexes on `X`, with the action of those on `Y`
through `f : X ⟶ Y`, in the quasi-coherent sheaves on `X` with the action of those on `Y`. -/
def IsModuleInclusion (f : X ⟶ Y) (S : perfModule f ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)) : Prop :=
  S ≫ leftModuleOfFunctor.toAlgebra _ _ = leftModuleOfFunctor.toAlgebra _ _ ≫ perfInclusion Y ∧
    S ≫ leftModuleOfFunctor.arrow _ _ =
      leftModuleOfFunctor.arrow _ _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (perfInclusion X)

/-- For maps `f : X ⟶ Y` and `g : X' ⟶ Y`, and the projections `p` and `q` of the fibre product, the
map `Φ` sends a sheaf `K` on `X ×_Y X'` to the linear functor `F ↦ q_* (p^* F ⊗ K)` from sheaves on
`X` to sheaves on `X'`, and `Ψ` is its restriction to perfect complexes: it sends a perfect complex
`K` to the exact functor `F ↦ q_* (p^* F ⊗ K)` from perfect complexes on `X` to perfect complexes on
`X'`.

See more: ben-zvi-francis-nadler-integral-transforms p.5 ; ben-zvi-francis-nadler-integral-transforms p.34
Convention: Φ is the functor of p.34 and Ψ, for Y = Spec k, the map of p.5; direct image and its linearity are those given by the universal property of a right adjoint of pullback, on all sheaves; it is taken to the path replacement of g and restricted to constant paths; X, X' and Y may be any prestacks. -/
def IsPerfectTransform (f : X ⟶ Y) (g : X' ⟶ Y)
    (Φ : integralKernels f g ⟶ (IntegralKernel.linearQC f g : SSet.{u + 1}))
    (Ψ : (deltaUnderlying 1 (associativeMonoidal (perfProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (perfFunctors f g : SSet.{u + 1})) : Prop :=
  (∃ (Φ₀ : integralKernels f g ⟶ _) (T : _), IntegralKernel.IsKernelTransform f g Φ₀ ∧
      IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) T ∧
      CommutesWithPostcomposition T (𝟙 _) Φ₀ Φ) ∧
    ∃ S R, IsModuleInclusion f S ∧ IsModuleInclusion g R ∧ IntegralKernel.IsRestrictedFamily S R
      (fibreMap (perfInclusion _) (perfInclusion_proj _) (NDelta.corolla 1) ≫ Φ) Ψ

end FurtherTheorems.PerfectStacks

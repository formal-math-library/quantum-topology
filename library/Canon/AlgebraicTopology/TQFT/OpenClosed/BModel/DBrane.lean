import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic
import Canon.Geometry.Manifold.StructuredManifold.Site
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.RingTheory.Support

open CategoryTheory Opposite Bundle
open scoped Manifold ContDiff

universe u v w

namespace OpenClosedTransition

variable {K : Type w} [Field K] {B₀ : Type v} {C : ClosedStringAlgebra.{u} K}
  {A : OpenSectorAlgebra.{u} K B₀} (T : OpenClosedTransition C A)

/-- The boundary algebra `O_aa` regarded as a `C`-module through `ι_a` (`φ · ψ = ι_a(φ) ψ`): in
the semisimple case the sheaf `⊕_x End(W_x)` on the finite space-time `X = Spec C`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Remark 1, eq. (3.12),
p. 27.
Catalogue: qt-def-support-of-a-sheaf-vector-bundle. -/
@[nolint unusedArguments]
def BoundaryModule (_T : OpenClosedTransition C A) (a : B₀) : Type u := A.O a a

/-- The additive group of `O_aa`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Remark 1, eq. (3.12),
p. 27.
Catalogue: qt-def-support-of-a-sheaf-vector-bundle. -/
instance (a : B₀) : AddCommGroup (T.BoundaryModule a) := A.addCommGroup a a

/-- The `C`-module structure `φ · ψ = ι_a(φ) ψ` on `O_aa`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Remark 1, eq. (3.12),
p. 27.
Catalogue: qt-def-support-of-a-sheaf-vector-bundle. -/
instance (a : B₀) : Module C.carrier (T.BoundaryModule a) where
  smul φ ψ := A.mul a a a (T.closedToOpen a φ) ψ
  one_smul ψ := ((congrArg (A.mul a a a · ψ) (T.map_one a)).trans (A.one_mul a a ψ) :)
  mul_smul φ₁ φ₂ ψ := ((congrArg (A.mul a a a · ψ) (T.map_mul a φ₁ φ₂)).trans
    (A.mul_assoc a a a a _ _ ψ) :)
  smul_zero φ := (A.mul a a a (T.closedToOpen a φ)).map_zero
  smul_add φ ψ₁ ψ₂ := (A.mul a a a (T.closedToOpen a φ)).map_add ψ₁ ψ₂
  add_smul φ₁ φ₂ ψ := ((congrArg (A.mul a a a · ψ) ((T.closedToOpen a).map_add φ₁ φ₂)).trans
    (LinearMap.map_add₂ (A.mul a a a) _ _ (ψ : A.O a a)) :)
  zero_smul ψ := ((congrArg (A.mul a a a · ψ) (T.closedToOpen a).map_zero).trans
    (LinearMap.map_zero₂ (A.mul a a a) (ψ : A.O a a)) :)

/-- The support `supp(a) = {x ∈ X : W_x ≠ 0} ⊆ X = Spec C` of the boundary condition `a`: the
points of `Spec C` at which the localisation of `O_aa` (through `ι_a`) is nonzero.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Remark 1, eq. (3.12),
p. 27.
Catalogue: qt-def-support-of-a-sheaf-vector-bundle. -/
def support (a : B₀) : Set (PrimeSpectrum C.carrier) :=
  Module.support C.carrier (T.BoundaryModule a)

end OpenClosedTransition

namespace Bundle

/-- An object of `Vect`: a smooth real vector bundle of finite rank over a Cartesian space
`U ⊆ ℝⁿ` (an object of the site `CartesianSpace`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, p. 61, prose (after Theorem 6.1.5).
Catalogue: qt-con-stack-of-vector-bundles. -/
structure SmoothVect where
  /-- The base Cartesian space `U`. -/
  base : CartesianSpace
  /-- The model fibre. -/
  model : Type
  [normedAddCommGroup : NormedAddCommGroup model] [normedSpace : NormedSpace ℝ model]
  [finiteDimensional : FiniteDimensional ℝ model]
  /-- The fibres. -/
  fiber : base.carrier → Type
  [addCommGroup : ∀ x, AddCommGroup (fiber x)] [module : ∀ x, Module ℝ (fiber x)]
  [topologicalSpace : ∀ x, TopologicalSpace (fiber x)]
  [totalSpaceTopology : TopologicalSpace (TotalSpace model fiber)]
  [fiberBundle : FiberBundle model fiber] [vectorBundle : VectorBundle ℝ model fiber]
  [contMDiffVectorBundle : ContMDiffVectorBundle ∞ model fiber (𝓡 base.dim)]

attribute [instance] SmoothVect.normedAddCommGroup SmoothVect.normedSpace SmoothVect.module
  SmoothVect.finiteDimensional SmoothVect.addCommGroup SmoothVect.topologicalSpace
  SmoothVect.totalSpaceTopology SmoothVect.fiberBundle SmoothVect.vectorBundle
  SmoothVect.contMDiffVectorBundle

/-- A morphism of `Vect` over a morphism `f : U ⟶ V` of `CartesianSpace`: fibrewise-linear maps
`E_x → E'_{f x}` whose map of total spaces is smooth.
See more: Grady–Pavlov, The geometric cobordism hypothesis, p. 61, prose (after Theorem 6.1.5).
Catalogue: qt-con-stack-of-vector-bundles. -/
structure SmoothVect.Hom (V W : SmoothVect) where
  /-- The map of bases, a morphism of the site. -/
  base : V.base ⟶ W.base
  /-- The fibrewise linear maps. -/
  fiberMap : ∀ x, V.fiber x →ₗ[ℝ] W.fiber (base x)
  contMDiff_totalSpace : ContMDiff ((𝓡 V.base.dim).prod 𝓘(ℝ, V.model))
    ((𝓡 W.base.dim).prod 𝓘(ℝ, W.model)) ∞
    fun p : TotalSpace V.model V.fiber =>
      (⟨base p.proj, fiberMap p.proj p.2⟩ : TotalSpace W.model W.fiber)

/-- `Vect`: smooth vector bundles on Cartesian spaces and smooth bundle maps.
See more: Grady–Pavlov, The geometric cobordism hypothesis, p. 61, prose (after Theorem 6.1.5).
Catalogue: qt-con-stack-of-vector-bundles. -/
noncomputable instance : Category SmoothVect where
  Hom := SmoothVect.Hom
  id V := ⟨𝟙 V.base, fun _ => LinearMap.id, contMDiff_id⟩
  comp f g := ⟨f.base ≫ g.base, fun x => (g.fiberMap (f.base x)).comp (f.fiberMap x),
    g.contMDiff_totalSpace.comp f.contMDiff_totalSpace⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The projection `Vect → CartesianSpace` to the base, exhibiting `Vect` as a category over the
site of Cartesian spaces.
See more: Grady–Pavlov, The geometric cobordism hypothesis, p. 61, prose (after Theorem 6.1.5).
Catalogue: qt-con-stack-of-vector-bundles. -/
def SmoothVect.proj : SmoothVect ⥤ CartesianSpace where
  obj V := V.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibrewise isomorphisms: every `E_x → E'_{f x}` is a linear isomorphism.
See more: Grady–Pavlov, The geometric cobordism hypothesis, p. 61, prose (after Theorem 6.1.5).
Catalogue: qt-con-stack-of-vector-bundles. -/
def SmoothVect.fiberwiseIso : MorphismProperty SmoothVect := fun _ _ f =>
  ∀ x, Function.Bijective (f.fiberMap x)

/-- Fibrewise isomorphisms contain the identities and are closed under composition.
See more: Grady–Pavlov, The geometric cobordism hypothesis, p. 61, prose (after Theorem 6.1.5).
Catalogue: qt-con-stack-of-vector-bundles. -/
instance : SmoothVect.fiberwiseIso.IsMultiplicative where
  id_mem _ _ := Function.bijective_id
  comp_mem f _ hf hg x := (hg (f.base x)).comp (hf x)

/-- `Vect×`: smooth vector bundles on Cartesian spaces with the fibrewise isomorphisms.
See more: Grady–Pavlov, The geometric cobordism hypothesis, p. 61, prose (after Theorem 6.1.5).
Catalogue: qt-con-stack-of-vector-bundles. -/
abbrev SmoothVectIso : Type 1 := WideSubcategory SmoothVect.fiberwiseIso

end Bundle

namespace CategoryTheory

variable (R : Type w) [CommRing R] (T : Type u) [Category.{v} T] [Preadditive T] [Linear R T]

/-- The linearly opposite category `T°`: an object `a°` for each `a ∈ T`, realised as the
co-represented functor `x ↦ Hom_T(a, x)`, with natural transformations as morphisms.
See more: Teleman, Five lectures on topological field theory, §5.11.
Catalogue: qt-def-linearly-opposite-category-t. -/
abbrev LinearlyOpposite : Type u :=
  InducedCategory (T ⥤ ModuleCat.{v} R) fun a : T => (linearCoyoneda R T).obj (op a)

variable {T} in
/-- The object `a° ∈ T°`.
See more: Teleman, Five lectures on topological field theory, §5.11.
Catalogue: qt-def-linearly-opposite-category-t. -/
abbrev LinearlyOpposite.mk (a : T) : LinearlyOpposite R T := a

/-- `a° ↦ Hom_T(a, -)`, the inclusion of `T°` into `T`-modules.
See more: Teleman, Five lectures on topological field theory, §5.11.
Catalogue: qt-def-linearly-opposite-category-t. -/
abbrev LinearlyOpposite.toFunctor : LinearlyOpposite R T ⥤ T ⥤ ModuleCat.{v} R :=
  inducedFunctor _

end CategoryTheory

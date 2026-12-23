import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.AlgebraicGeometry.Perverse.SpaceDiagram
import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.MicrolocalSheaf.MicroSupport
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Topology.Category.TopCat.ULift

/-!
# Betti sheaves on prestacks

The affine schemes `S → 𝒴` over a prestack `𝒴` over `ℂ` have spaces of complex points `S(ℂ)`, with
the classical topology. A Betti sheaf on `𝒴` is a complex of sheaves on all these spaces at once,
whose cohomology sheaves are compatible with inverse images.

## Main definitions

* `ComplementaryLemmas.complexPointDiagram 𝒴`: the diagram of the spaces `S(ℂ)`.
* `ComplementaryLemmas.BettiSheaf 𝒴 e`: the category of Betti sheaves of `e`-vector spaces on `𝒴`.
* `ComplementaryLemmas.constructibleBettiSheaves 𝒴 e`: the constructible Betti sheaves.
-/

universe w w' u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite

noncomputable section

namespace ComplementaryLemmas

/-- The space of rational points, with the analytic topology, as a functor of the scheme. -/
def analyticPointsFunctor (K : Type u) [Field K] [TopologicalSpace K] :
    Over (Spec (.of K)) ⥤ TopCat.{u} where
  obj X := analyticPoints X
  map f := TopCat.ofHom ⟨FurtherTheory.AnalyticPoints.map f,
    FurtherTheory.AnalyticPoints.continuous_map f⟩
  map_id X := by
    ext p
    exact Subtype.ext (Category.comp_id _)
  map_comp f g := by
    ext p
    exact Subtype.ext (Category.assoc _ _ _).symm

variable (𝒴 : ClassicalPrestack ℂ)

/-- The diagram of the spaces `S(ℂ)` of complex points of all affine schemes `S → 𝒴` over a prestack
over `ℂ`. -/
def complexPointDiagram : (AsSmall.{0} 𝒴.obj)ᵒᵖ ⥤ TopCat.{1} :=
  (AsSmall.down ⋙ 𝒴.p).op ⋙ algSpec (.of ℂ) ⋙ analyticPointsFunctor ℂ ⋙ TopCat.uliftFunctor.{1}

section InverseImage

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {𝒴} (k : Type 1) [Ring k] [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram 𝒴) k)]
  {M : Type 1} [TopologicalSpace M]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{1} k) (TopCat.of M))]

/-- The inverse image of complexes of sheaves along a continuous map from a space `M` to the complex
points of an affine scheme over the prestack. -/
def inverseImageOnPoints (a : 𝒴.obj)
    (j : C(M, analyticPoints ((algSpec (.of ℂ)).obj (op (𝒴.p.obj a))))) :
    DerivedCategory (DiagramSheaf (complexPointDiagram 𝒴) k) ⥤
      DerivedCategory (TopCat.Sheaf (ModuleCat.{1} k) (TopCat.of M)) :=
  (DiagramSheaf.restrict _ k (op (AsSmall.up.obj a)) ⋙
    TopCat.Sheaf.pullback _ (TopCat.ofHom
      ⟨fun x => ULift.up (j x), continuous_uliftUp.comp j.continuous⟩)).mapDerivedCategory

end InverseImage

variable (e : Type) [Field e]
  [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram 𝒴) (ULift.{1} e))]

/-- The complexes `F` of sheaves on the complex points of all affine schemes `S → 𝒴` such that for
`S' → S → 𝒴` the cohomology sheaves of `F` on `S'(ℂ)` are the inverse images of those on `S(ℂ)`. -/
def cartesianComplexes :
    ObjectProperty (DerivedCategory (DiagramSheaf (complexPointDiagram 𝒴) (ULift.{1} e))) :=
  fun F => ∀ n : ℤ, ((DerivedCategory.homologyFunctor _ n).obj F).IsCartesian

/-- The category `Shv(𝒴)` of Betti sheaves of `e`-vector spaces on a prestack `𝒴` over `ℂ`. Its
objects are complexes of sheaves on the complex points of all affine schemes `S → 𝒴`, whose
cohomology sheaves are compatible with inverse images. -/
abbrev BettiSheaf : Type _ := (cartesianComplexes 𝒴 e).FullSubcategory

variable {𝒴 e}

/-- The `n`-th cohomology sheaf of a Betti sheaf on the complex points of an affine scheme over the
prestack. -/
def BettiSheaf.cohomology (F : BettiSheaf 𝒴 e) (n : ℤ) (a : 𝒴.obj) :
    ((complexPointDiagram 𝒴).obj (op (AsSmall.up.obj a))).Sheaf (ModuleCat.{1} (ULift.{1} e)) :=
  (DiagramSheaf.restrict _ _ _).obj ((DerivedCategory.homologyFunctor _ n).obj F.1)

variable (𝒴 e)

/-- The constructible Betti sheaves on a prestack over `ℂ`: only finitely many cohomology sheaves
are not zero; on each affine scheme over the prestack they are local systems of finite rank along
finitely many constructible subsets, which cover it; and they vanish at the complex points that do
not factor through one affine scheme over the prestack. -/
def constructibleBettiSheaves : ObjectProperty (BettiSheaf 𝒴 e) := fun F =>
  {n : ℤ | ∃ a, ¬ IsZero (F.cohomology n a)}.Finite ∧
    (∀ a : 𝒴.obj, ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set (PrimeSpectrum (𝒴.p.obj a))),
      (∀ i, Topology.IsConstructible (Z i)) ∧ ⋃ i, Z i = Set.univ ∧ ∀ n i,
        (F.cohomology n a).IsLocalSystemOn {x | ∀ y, x.down.1 y ∈ Z i}) ∧
    ∃ a : 𝒴.obj, ∀ b : 𝒴.obj, Nonempty (𝒴.p.obj b ≅ .of ℂ ℂ) →
      (∃ n, ¬ IsZero (F.cohomology n b)) → Nonempty (a ⟶ b)

end ComplementaryLemmas

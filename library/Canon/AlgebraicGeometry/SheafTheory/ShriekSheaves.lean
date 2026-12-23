import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.DerivedGeometry.DGCategory.Continuous
import Canon.InfinityCat.AdjointableSquare
import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Sheaves on schemes and prestacks of infinite type

A sheaf theory gives every scheme `U` of finite type over a field a DG category `SHV(U)`, and every
map of these schemes a pullback that preserves colimits.  It is extended to all schemes by colimits
of DG categories: `SHV(S)` is the colimit of the `SHV(U)` over the maps from `S` to schemes `U` of
finite type.  Then it is extended to prestacks by limits.

## Main definitions

The names are in the namespace `ComplementaryLemmas.SheafTheory`.

* `ShriekSheafTheory F k`: the sheaf theories on all schemes over `F` that are extended from the
  schemes of finite type.
* `ShriekSheafTheory.sheaves T Z`: the sheaves on a prestack `Z`.
* `ShriekSheafTheory.pullback T f`: the `!`-pullback along a map `f` of prestacks.
* `ShriekSheafTheory.IsFinite T fin Z M`: the finite sheaves `M` on a prestack `Z`.
* `ShriekSheafTheory.HasProperPushforward T proper`: the `!`-pullbacks along proper maps have left
  adjoints that satisfy base change.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open AlgebraicGeometry InfinityCat

noncomputable section

namespace ComplementaryLemmas.SheafTheory

variable (F k : Type u) [Field F] [Field k]

/-- The schemes over a field `F`, with the maps reversed. -/
abbrev SchemesOp : Type (u + 1) := (Over (Spec (CommRingCat.of F)))ᵒᵖ

/-- The schemes of finite type over `F`. -/
def finiteTypeSchemes : ObjectProperty (SchemesOp F) := fun U =>
  LocallyOfFiniteType U.unop.hom ∧ QuasiCompact U.unop.hom

variable {F} in
/-- The maps from a scheme `S` to the schemes of finite type over `F`. -/
@[simps]
def finiteTypeQuotients (S : SchemesOp F) :
    Cocone (CostructuredArrow.proj (finiteTypeSchemes F).ι S ⋙ (finiteTypeSchemes F).ι) where
  pt := S
  ι :=
    { app U := U.hom
      naturality _ _ f := (CostructuredArrow.w f).trans (Category.comp_id _).symm }

/-- A *theory of `!`-sheaves* on the schemes over a field `F`, with coefficients in `k`: every
scheme `S` has a DG category `SHV(S)` and every map of schemes a pullback, a functor of DG
categories, so that `SHV(S)` is the colimit of the `SHV(U)` over the maps from `S` to schemes `U` of
finite type.  The colimit is taken among the DG categories with all colimits and the functors that
preserve them.

So a sheaf on `S` is a colimit of pullbacks from schemes of finite type, in general not itself such
a pullback.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.7 and §7.2.3.
Catalogue: rt-con-sheaf-theory-z-shv-prestacks-infinite-type. -/
structure ShriekSheafTheory where
  /-- `S ↦ SHV(S)`, with `!`-pullback. -/
  functor : SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve (SchemesOp F)) ⟶
    DerivedGeometry.DGCatCont k
  /-- The category of sheaves on `S` is the colimit of the categories of sheaves on the schemes of
  finite type under `S`. -/
  isColimitCocone (S : SchemesOp F) : IsColimitCocone
    (CatTransfer.uliftTransformation.{u + 2} (nerveCocone (finiteTypeQuotients S)) ≫ functor)
    (functor.app _ ⟨nerveEquiv.symm S⟩)

/-- The affine schemes over `F`. -/
abbrev affineSchemes : ObjectProperty (Over (Spec (CommRingCat.of F))) := fun S => IsAffine S.left

/-- The prestacks over `F`: the functors from affine schemes to spaces, given by their left
fibrations. -/
abbrev Prestack : Type (u + 2) :=
  LFib (nerve (affineSchemes F).FullSubcategoryᵒᵖ)

variable {F k}

/-- The points of a prestack, sent to the affine schemes on which they live. -/
def Prestack.toSchemes (Z : Prestack F) : Z.obj.left ⟶ nerve (SchemesOp F) :=
  Z.obj.hom ≫ nerveMap (affineSchemes F).ι.op

@[reassoc]
theorem Prestack.left_comp_toSchemes {Z Z' : Prestack F} (f : Z' ⟶ Z) :
    f.hom.left ≫ Z.toSchemes = Z'.toSchemes :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w f.hom))

namespace ShriekSheafTheory

variable (T : ShriekSheafTheory F k)

/-- The ∞-categories of sheaves on schemes, without the action of the complexes. -/
def underlying : SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve (SchemesOp F)) ⟶ CatInfty.{u + 1} :=
  T.functor ≫ DerivedGeometry.DGCatCont.underlying k

/-- The scheme on which a sheaf lives, for the sheaves on all schemes and the maps between them over
maps of schemes. -/
abbrev proj : catElements T.underlying ⟶ nerve (SchemesOp F) :=
  catElements.proj T.underlying

/-- The sheaves `SHV(Z)` on a prestack `Z`: the limit of the `SHV(S)` over the affine schemes `S`
over `Z`, along `!`-pullback. -/
def sheaves (Z : Prestack F) : SSet.QCat.{u + 1} where
  obj := coCartesianSections T.proj (fst _ (Δ[0] : SSet.{u + 1}) ≫ Z.toSchemes)
  property :=
    have := (isCoCartesianFibration_catElementsProj T.underlying).1
    quasicategory_coCartesianSections_point _ _

/-- The `!`-pullback `f^!` of sheaves along a map `f` of prestacks. -/
def pullback {Z Z' : Prestack F} (f : Z' ⟶ Z) : T.sheaves Z ⟶ T.sheaves Z' :=
  ObjectProperty.homMk (coCartesianSectionsRestrict _ _ f.hom.left ≫
    Subcomplex.homOfLE (le_of_eq (by
      rw [whiskerRight_fst_assoc, Prestack.left_comp_toSchemes])))

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem pullback_comp {Z Z' Z'' : Prestack F} (g : Z'' ⟶ Z') (f : Z' ⟶ Z) :
    T.pullback (g ≫ f) = T.pullback f ≫ T.pullback g := by
  apply ObjectProperty.hom_ext
  rfl

/-- Let `fin` be the finite sheaves on the schemes of finite type, for example the constructible
ones.  A sheaf on a prestack `Z` is *finite* if on every affine scheme over `Z` it is the
`!`-pullback of a finite sheaf on a scheme of finite type. -/
def IsFinite (fin : Set ((catElements T.underlying) _⦋0⦌)) (Z : Prestack F)
    (M : (T.sheaves Z).obj _⦋0⦌) : Prop :=
  ∀ z : Z.obj.left _⦋0⦌, ∃ N ∈ fin, finiteTypeSchemes F (nerveEquiv (T.proj.app _ N)) ∧
    ∃ e : Edge N ((coCartesianSectionsEval _ _ z).app _ M), IsCoCartesianEdge T.proj e.edge

/-- The maps of prestacks in a class `proper` *have pushforwards*: the `!`-pullback `f^!` along such
a map has a left adjoint `f_*`, and these satisfy base change. -/
def HasProperPushforward (proper : MorphismProperty (Prestack F)) : Prop :=
  ∀ ⦃X Y X' Y' : Prestack F⦄ ⦃g' : X' ⟶ X⦄ ⦃f' : X' ⟶ Y'⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y' ⟶ Y⦄
    (sq : IsPullback g' f' f g), proper f → leftFibrations g.hom.left →
      IsLeftAdjointable (eqToIso (by
        rw [← T.pullback_comp, ← T.pullback_comp, sq.w]) :
          T.pullback f ≫ T.pullback g' ≅ T.pullback g ≫ T.pullback f')

end ShriekSheafTheory

end ComplementaryLemmas.SheafTheory

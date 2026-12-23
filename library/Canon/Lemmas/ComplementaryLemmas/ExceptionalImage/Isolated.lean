import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Proper
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Restriction
import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The exceptional inverse image at isolated points

Let `a` be the map from `X` to the point. At an isolated point `x` of `X` the complex `a^! K` has
the cohomology of `K`. So the stalk at `x` of the dualizing complex `a^! k` is `k`, in degree `0`,
whatever the dimension of `X` is at other points.

## Main results

* `ComplementaryLemmas.exceptionalInverseImageId`: the exceptional inverse image along the identity.
* `ComplementaryLemmas.nonempty_pullback_functor_iso`: the case of an open and closed section.
* `ComplementaryLemmas.nonempty_homology_stalk_iso`: the cohomology at an isolated point.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} {f : X ⟶ Y}
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

/-- The direct image with proper supports along the identity. -/
def properPushforwardIdIso : properPushforwardModule R (𝟙 Y) ≅ 𝟭 (Y.Sheaf (ModuleCat.{u} R)) :=
  properPushforwardIsoPushforward (f := 𝟙 Y) fun _ hK ↦ hK

variable (R Y) in
/-- The exceptional inverse image along the identity is the identity. -/
def exceptionalInverseImageId : ExceptionalInverseImage R (𝟙 Y) :=
  have := preservesFiniteLimits_of_natIso (properPushforwardIdIso (R := R) (Y := Y)).symm
  exceptionalInverseImageOfExact (Adjunction.id.ofNatIsoLeft properPushforwardIdIso.symm)

/-- Along a section of `f` whose image is open and closed, the exceptional inverse image restricts
to the identity. -/
theorem nonempty_pullback_functor_iso (E : ExceptionalInverseImage R f) {i : Y ⟶ X}
    (hi : IsClosedEmbedding i) (hi' : IsOpenEmbedding i) (h : i ≫ f = 𝟙 Y) :
    Nonempty (E.functor ⋙ (pullback (ModuleCat.{u} R) i).mapDerivedCategory ≅ 𝟭 _) := by
  have key {g : Y ⟶ Y} (hg : g = 𝟙 Y) (E' : ExceptionalInverseImage R g) :
      Nonempty (E'.functor ≅ 𝟭 _) := by
    subst hg
    obtain ⟨e⟩ := nonempty_exceptionalInverseImage_iso E' (exceptionalInverseImageId R Y)
    exact ⟨e ≪≫ Functor.mapDerivedId⟩
  exact key h (exceptionalInverseImageRestrict hi E hi')

/-- At a point of an open and closed section of `f` the cohomology of `f^! K` is that of `K`. -/
theorem nonempty_homology_stalk_iso_of_section (E : ExceptionalInverseImage R f) {i : Y ⟶ X}
    (hi : IsClosedEmbedding i) (hi' : IsOpenEmbedding i) (h : i ≫ f = 𝟙 Y)
    (K : DerivedCategory (Y.Sheaf (ModuleCat.{u} R))) (n : ℤ) (y : Y) :
    Nonempty (((DerivedCategory.homologyFunctor _ n).obj (E.functor.obj K)).presheaf.stalk (i y) ≅
      ((DerivedCategory.homologyFunctor _ n).obj K).presheaf.stalk y) := by
  obtain ⟨e⟩ := nonempty_pullback_functor_iso E hi hi' h
  let a := (pullbackStalkIso (R := R) i y).app
    ((DerivedCategory.homologyFunctor _ n).obj (E.functor.obj K))
  let b := (moduleStalk R y).mapIso (((pullback (ModuleCat.{u} R) i).mapDerivedHomologyIso n).app
    (E.functor.obj K))
  let c := (moduleStalk R y).mapIso ((DerivedCategory.homologyFunctor _ n).mapIso (e.app K))
  exact ⟨a.symm ≪≫ b.symm ≪≫ c⟩

/-- Let `a` be the map from `X` to the point. At an isolated point of `X` the cohomology of `a^! K`
is that of `K`. -/
theorem nonempty_homology_stalk_iso {a : X ⟶ TopCat.of PUnit.{u + 1}}
    [HasDerivedCategory.{w} ((TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} R))]
    (E : ExceptionalInverseImage R a) {x : X} (hx : IsClopen {x})
    (K : DerivedCategory ((TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} R))) (n : ℤ) :
    Nonempty (((DerivedCategory.homologyFunctor _ n).obj (E.functor.obj K)).presheaf.stalk x ≅
      ((DerivedCategory.homologyFunctor _ n).obj K).presheaf.stalk PUnit.unit) := by
  let i : TopCat.of PUnit.{u + 1} ⟶ X := TopCat.ofHom ⟨fun _ ↦ x, continuous_const⟩
  have hr : Set.range i = {x} := Set.range_const
  have he : IsEmbedding i := .of_subsingleton i
  exact nonempty_homology_stalk_iso_of_section E ⟨he, hr ▸ hx.1⟩ ⟨he, hr ▸ hx.2⟩ rfl K n PUnit.unit

/-- Let `a` be the map from `X` to the point. At an isolated point of `X` the complex `a^! M` has
the cohomology `M` in degree `0`. -/
theorem nonempty_homology_zero_stalk_iso {a : X ⟶ TopCat.of PUnit.{u + 1}}
    [HasDerivedCategory.{w} ((TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} R))]
    (E : ExceptionalInverseImage R a) {x : X} (hx : IsClopen {x}) (M : ModuleCat.{u} R) :
    Nonempty (((DerivedCategory.homologyFunctor _ 0).obj (E.functor.obj
      ((DerivedCategory.singleFunctor _ 0).obj ((constantSheaf _ _).obj M)))).presheaf.stalk x ≅
        M) := by
  let F : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} R) := (constantSheaf _ _).obj M
  obtain ⟨e⟩ := nonempty_homology_stalk_iso E hx ((DerivedCategory.singleFunctor _ 0).obj F) 0
  let e' : (DerivedCategory.homologyFunctor _ 0).obj
      ((DerivedCategory.singleFunctor _ 0).obj F) ≅ F :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app F
  exact ⟨e ≪≫ (moduleStalk R (X := TopCat.of PUnit.{u + 1}) PUnit.unit).mapIso e' ≪≫
    TopCat.constantSheafStalkIso (TopCat.of PUnit.{u + 1}) M PUnit.unit⟩

/-- Let `a` be the map from `X` to the point. At an isolated point of `X` the complex `a^! F` has no
cohomology in the degrees other than `0`, for a sheaf `F`. -/
theorem isZero_homology_stalk {a : X ⟶ TopCat.of PUnit.{u + 1}}
    [HasDerivedCategory.{w} ((TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} R))]
    (E : ExceptionalInverseImage R a) {x : X} (hx : IsClopen {x})
    (F : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} R)) {n : ℤ} (hn : n ≠ 0) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj (E.functor.obj
      ((DerivedCategory.singleFunctor _ 0).obj F))).presheaf.stalk x) := by
  obtain ⟨e⟩ := nonempty_homology_stalk_iso E hx ((DerivedCategory.singleFunctor _ 0).obj F) n
  refine ((moduleStalk R _).map_isZero ?_).of_iso e
  obtain hn | hn := lt_or_gt_of_ne hn
  · exact DerivedCategory.isZero_of_isGE _ 0 n hn
  · exact DerivedCategory.isZero_of_isLE _ 0 n hn

end ComplementaryLemmas

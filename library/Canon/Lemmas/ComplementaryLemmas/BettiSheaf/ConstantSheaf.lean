import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Lemmas.ComplementaryLemmas.DiagramSheaf.Constant
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ConstantSheafCriterion
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheaf
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf

/-!
# Constant sheaves as local systems and as complexes

Constant sheaves of finite rank are local systems of finite rank on every subset, and every sheaf on
a space with one point is constant. The constant sheaf on a diagram of spaces, as a complex in degree
`0`, has cartesian cohomology.

## Main results

* `ComplementaryLemmas.isLocalSystemOn_constant`
* `ComplementaryLemmas.nonempty_iso_constant_of_unique`
* `ComplementaryLemmas.isCartesian_homology_constant`
-/

universe w u

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace ComplementaryLemmas

section Space

variable {X : TopCat.{u}}

/-- A sheaf on a space with one point is constant. -/
theorem nonempty_iso_constant_of_unique [Unique X] {k : Type u} [Ring k]
    (F : X.Sheaf (ModuleCat.{u} k)) :
    Nonempty (MicrolocalSheaf.constantSheafObj k X (F.presheaf.obj (op ⊤)) ≅ F) :=
  FarTopology.SkeinFloer.nonempty_iso_constantSheaf_of_forall_germ_bijective F (𝟙 _) fun x => by
    rw [Category.id_comp]
    refine ⟨fun s t h => ?_, fun g => ?_⟩
    · refine TopCat.Presheaf.section_ext F _ _ _ fun y _ => ?_
      rw [Subsingleton.elim y x]
      exact h
    · obtain ⟨U, hU, s, rfl⟩ := F.presheaf.exists_germ_eq g
      obtain rfl : U = ⊤ := Opens.ext (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hU)
      exact ⟨s, rfl⟩

variable {k : Type u} [Field k] {A : ModuleCat.{u} k} {F : X.Sheaf (ModuleCat.{u} k)}
  (i : MicrolocalSheaf.constantSheafObj k X A ≅ F)

/-- The restriction of a constant sheaf to a subset. -/
def restrictSubsetConstantIso (S : Set X) :
    MicrolocalSheaf.constantSheafObj k (TopCat.of S) A ≅ F.restrictSubset S :=
  ((MicrolocalSheaf.pullbackConstantIso k _).app A).symm ≪≫ (TopCat.Sheaf.pullback _ _).mapIso i

/-- The stalks of a constant sheaf on a subset. -/
def constantStalkOnSubsetIso {S : Set X} (x : S) : A ≅ (F.restrictSubset S).presheaf.stalk x :=
  (TopCat.constantSheafStalkIso (TopCat.of S) A x).symm ≪≫ (TopCat.Presheaf.stalkFunctor
    (X := TopCat.of S) _ x).mapIso ((sheafToPresheaf _ _).mapIso (restrictSubsetConstantIso i S))

include i in
/-- A constant sheaf is locally constant on every subset. -/
theorem isLocallyConstant_constant (S : Set X) :
    (F.restrictSubset S).IsLocallyConstant := fun _ => ⟨⊤, trivial,
  have := TopCat.isConstant_sheafRestrict_constantSheaf (⊤ : Opens (TopCat.of S)) A
  Sheaf.isConstant_congr _ ((⊤ : Opens (TopCat.of S)).sheafRestrict.mapIso
    (restrictSubsetConstantIso i S))⟩

include i in
/-- A constant sheaf of finite rank is a local system of finite rank on every subset. -/
theorem isLocalSystemOn_constant [Module.Finite k A] (S : Set X) : F.IsLocalSystemOn S :=
  ⟨isLocallyConstant_constant i S,
    fun x => Module.Finite.equiv (constantStalkOnSubsetIso i x).toLinearEquiv⟩

/-- The zero sheaf is constant. -/
def constantIsoOfIsZero (h : IsZero F) :
    MicrolocalSheaf.constantSheafObj k X (ModuleCat.of k PUnit.{u + 1}) ≅ F :=
  have h₀ : IsZero (ModuleCat.of k PUnit.{u + 1}) := ModuleCat.isZero_of_subsingleton _
  (Functor.map_isZero (presheafToSheaf _ _)
    (Functor.isZero ((Functor.const _).obj _) fun _ => h₀)).iso h

/-- A constant sheaf with a value that is not zero is not zero. -/
theorem not_isZero_constant (A : ModuleCat.{u} k) [Nontrivial A] (x : X) :
    ¬ IsZero (MicrolocalSheaf.constantSheafObj k X A) := fun h => by
  obtain ⟨s, hs⟩ := TopCat.exists_ne_zero_constantSheaf_stalk X A x
  obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ s
  have ht : t = 0 := ConcreteCategory.congr_hom
    (congrArg (fun f => f.hom.app (op U)) (h.eq_of_src (𝟙 _) 0)) t
  exact hs (ht ▸ map_zero _)

end Space

section Diagram

variable {D : Type u} [SmallCategory D] (X : D ⥤ TopCat.{u}) {k : Type u} [Ring k]
  (A : ModuleCat.{u} k)

/-- The restriction of a constant sheaf on a diagram of spaces to one of the spaces is constant. -/
def DiagramSheaf.restrictConstantIso (d : D) :
    MicrolocalSheaf.constantSheafObj k (X.obj d) A ≅ (restrict X k d).obj (constant X A) :=
  ((DiagramOpen.inclusion X d).pushforwardContinuousSheafificationCompatibility _ _ _).app
    ((Functor.const _).obj A)

variable {X} [HasDerivedCategory.{w} (DiagramSheaf X k)]

/-- The constant complex has no cohomology in degrees other than `0`. -/
theorem isZero_homology_constant {n : ℤ} (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.singleFunctor _ 0).obj
      (DiagramSheaf.constant X A))) :=
  hn.lt_or_gt.elim (fun h => DerivedCategory.isZero_of_isGE _ 0 n h)
    fun h => DerivedCategory.isZero_of_isLE _ 0 n h

/-- The cohomology sheaves of the constant complex are cartesian. -/
theorem isCartesian_homology_constant (n : ℤ) : ((DerivedCategory.homologyFunctor _ n).obj
    ((DerivedCategory.singleFunctor _ 0).obj (DiagramSheaf.constant X A))).IsCartesian := by
  obtain rfl | hn := eq_or_ne n 0
  · exact (DiagramSheaf.isCartesian_constant _ A).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm.app _)
  · exact DiagramSheaf.isCartesian_of_isZero (isZero_homology_constant A hn)

end Diagram

end ComplementaryLemmas

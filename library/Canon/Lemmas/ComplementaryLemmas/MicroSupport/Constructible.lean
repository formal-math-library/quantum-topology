import Canon.AlgebraicGeometry.IndCoh.SingularSupport
import Canon.Lemmas.ComplementaryLemmas.MicroSupport.Support
import Canon.Lemmas.MicrolocalSheaf.Strata.ClosedSupport
import Canon.Lemmas.MicrolocalSheaf.Strata.Cohomology
import Canon.Lemmas.MicrolocalSheaf.Strata.InverseImages
import Canon.Lemmas.MicrolocalSheaf.Strata.NoCovectors
import Canon.Lemmas.MicrolocalSheaf.Strata.Stalks
import Canon.Lemmas.MicrolocalSheaf.Strata.ZeroSection
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf

/-!
# Constructible complexes and closed embeddings

## Main results

* `ComplementaryLemmas.isAnalyticConstructible_constantSheafObj`: constant sheaves are constructible.
* `ComplementaryLemmas.IsAnalyticConstructible.derivedClosedPushforward`: so are direct images of
  constructible complexes along closed embeddings.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology MicrolocalSheaf DerivedCategory
open TopCat.Sheaf TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type u} [Field k] {X Y : TopCat.{u}}

/-- A sheaf is locally constant along the image of a subset if its inverse image is locally constant
along the subset. -/
theorem isLocallyConstantOn_image {i : X ⟶ Y} (hi : IsEmbedding i) {S : Set X}
    {G : TopCat.Sheaf (ModuleCat.{u} k) Y}
    (h : IsLocallyConstantOn S ((pullback (ModuleCat.{u} k) i).obj G)) :
    IsLocallyConstantOn (i '' S) G := by
  let f : TopCat.of S ⟶ TopCat.of (i '' S) :=
    TopCat.ofHom ⟨hi.homeomorphImage S, (hi.homeomorphImage S).continuous⟩
  refine isLocallyConstant_of_forall_exists fun ⟨_, x, hx, rfl⟩ =>
    ⟨_, f, (hi.homeomorphImage S).isOpenEmbedding, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  exact (locallyConstant _ k).prop_of_iso ((pullbackCompIso k (subspaceInclusion S) i).app G ≪≫
    (pullbackCompIso k f (subspaceInclusion (i '' S))).symm.app G) h

/-- A sheaf is locally constant along the subsets of a subset along which it is locally constant. -/
theorem IsLocallyConstantOn.mono {S T : Set X} {G : TopCat.Sheaf (ModuleCat.{u} k) X}
    (h : IsLocallyConstantOn S G) (hT : T ⊆ S) : IsLocallyConstantOn T G :=
  (locallyConstant _ k).prop_of_iso ((pullbackCompIso k
    (TopCat.ofHom ⟨Set.inclusion hT, continuous_inclusion hT⟩) (subspaceInclusion S)).app G)
      (isLocallyConstant_pullback _ h)

/-- Along a subset where its stalks vanish a sheaf is locally constant. -/
theorem isLocallyConstantOn_of_forall_isZero {S : Set X} {G : TopCat.Sheaf (ModuleCat.{u} k) X}
    (h : ∀ x ∈ S, IsZero ((moduleStalk k x).obj G)) : IsLocallyConstantOn S G :=
  isLocallyConstant_of_isZero (isZero_of_isSupportedIn_empty fun x _ =>
    (h x x.2).of_iso ((pullbackStalkIso (subspaceInclusion S) x).app G))

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- A complex of sheaves is constructible if its stalks are finite and its cohomology is bounded and
locally constant along each member of a finite partition. -/
theorem isAnalyticConstructible_iff {alg : Set (Set X)} {F : SheafDerived k X} :
    IsAnalyticConstructible alg F ↔ HasBoundedStalks F ∧
      (∀ n x, Module.Finite k ((moduleStalk k x).obj ((homologyFunctor _ n).obj F))) ∧
        ∃ P : Set (Set X), P.Finite ∧ P ⊆ alg ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
          ∀ n, ∀ S ∈ P, IsLocallyConstantOn S ((homologyFunctor _ n).obj F) := by
  have hs (S : Set X) (x : S) (G : TopCat.Sheaf (ModuleCat.{u} k) X) :
      Module.Finite k
          (((pullback (ModuleCat.{u} k) (subspaceInclusion S)).obj G).presheaf.stalk x) ↔
        Module.Finite k ((moduleStalk k x.1).obj G) :=
    Module.Finite.equiv_iff ((pullbackStalkIso (subspaceInclusion S) x).app G).toLinearEquiv
  rw [hasBoundedStalks_iff]
  refine and_congr_right fun _ => ⟨fun ⟨P, hP, hPa, hPd, hPu, h⟩ => ⟨fun n x => ?_,
    P, hP, hPa, hPd, hPu, fun n S hS => (h n S hS).1⟩, fun ⟨h, P, hP, hPa, hPd, hPu, h'⟩ =>
      ⟨P, hP, hPa, hPd, hPu, fun n S hS => ⟨h' n S hS, fun x => (hs S x _).2 (h n x)⟩⟩⟩
  obtain ⟨S, hS, hx⟩ := (hPu.symm ▸ Set.mem_univ x : x ∈ ⋃₀ P)
  exact (hs S ⟨x, hx⟩ _).1 ((h n S hS).2 ⟨x, hx⟩)

/-- The cohomology of a single sheaf is the sheaf or zero. -/
theorem homology_single (G : TopCat.Sheaf (ModuleCat.{u} k) X) (n : ℤ) :
    IsZero ((homologyFunctor _ n).obj ((singleFunctor _ 0).obj G)) ∨
      Nonempty ((homologyFunctor _ n).obj ((singleFunctor _ 0).obj G) ≅ G) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · exact .inl (isZero_of_isGE _ 0 n hn)
  · exact .inr ⟨(singleFunctorCompHomologyFunctorIso _ 0).app G⟩
  · exact .inl (isZero_of_isLE _ 0 n hn)

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- A constant sheaf is locally constant along every subset. -/
theorem isLocallyConstantOn_constantSheafObj (S : Set X) (A : ModuleCat.{u} k) :
    IsLocallyConstantOn S (constantSheafObj k X A) :=
  isLocallyConstant_iff.2 fun _ => ⟨⊤, trivial, Sheaf.isConstant_of_iso _
    ((pullback (ModuleCat.{u} k) _).mapIso ((pullbackConstantIso k _).app A) ≪≫
      (pullbackConstantIso k _).app A)⟩

/-- The cohomology of a constant sheaf is locally constant along every subset. -/
theorem isLocallyConstantOn_homology_constantSheafObj (S : Set X) (A : ModuleCat.{u} k) (n : ℤ) :
    IsLocallyConstantOn S
      ((homologyFunctor _ n).obj ((singleFunctor _ 0).obj (constantSheafObj k X A))) := by
  obtain h | ⟨⟨i⟩⟩ := homology_single (constantSheafObj k X A) n
  · exact isLocallyConstantOn_of_forall_isZero fun x _ => (moduleStalk k x).map_isZero h
  · exact (locallyConstant _ k).prop_of_iso ((pullback (ModuleCat.{u} k) _).mapIso i.symm)
      (isLocallyConstantOn_constantSheafObj S A)

/-- A constant sheaf with finite stalks is constructible. -/
theorem isAnalyticConstructible_constantSheafObj {alg : Set (Set X)} (h : Set.univ ∈ alg)
    (A : ModuleCat.{u} k) [Module.Finite k A] :
    IsAnalyticConstructible alg ((singleFunctor _ 0).obj (constantSheafObj k X A)) := by
  refine isAnalyticConstructible_iff.2 ⟨⟨0, 0, fun x n hn => (moduleStalk k x).map_isZero ?_⟩,
    fun n x => ?_, {Set.univ}, Set.finite_singleton _, Set.singleton_subset_iff.2 h,
    Set.pairwiseDisjoint_singleton _ _, Set.sUnion_singleton _, fun n S _ =>
      isLocallyConstantOn_homology_constantSheafObj S A n⟩
  · exact hn.elim (fun h => isZero_of_isGE _ 0 n h) fun h => isZero_of_isLE _ 0 n h
  · obtain h | ⟨⟨i⟩⟩ := homology_single (constantSheafObj k X A) n
    · have := ModuleCat.subsingleton_of_isZero ((moduleStalk k x).map_isZero h)
      infer_instance
    · exact (Module.Finite.equiv_iff ((moduleStalk k x).mapIso i ≪≫
        TopCat.constantSheafStalkIso X A x).toLinearEquiv).2 inferInstance

/-- The stalks of a constant sheaf. -/
theorem not_isZero_stalk_constantSheafObj (A : ModuleCat.{u} k) [Nontrivial A] (x : X) :
    ¬ IsZero ((moduleStalk k x).obj
      ((homologyFunctor _ 0).obj ((singleFunctor _ 0).obj (constantSheafObj k X A)))) :=
  fun h => not_subsingleton A (ModuleCat.subsingleton_of_isZero (h.of_iso ((moduleStalk k x).mapIso
    ((singleFunctorCompHomologyFunctorIso _ 0).app _) ≪≫ TopCat.constantSheafStalkIso X A x).symm))

variable {i : X ⟶ Y} (hi : IsClosedEmbedding i) (F : SheafDerived k X)

/-- The cohomology of a direct image restricts to the cohomology. -/
def pullbackHomologyPushforwardIso (n : ℤ) :
    (pullback (ModuleCat.{u} k) i).obj
      ((homologyFunctor _ n).obj ((derivedClosedPushforward k hi).obj F)) ≅
        (homologyFunctor _ n).obj F :=
  have := isIso_derivedClosedCounit (R := k) hi
  (derivedPullbackHomologyIso i n _).symm ≪≫
    (homologyFunctor _ n).mapIso ((asIso (derivedClosedAdjunction k hi).counit).app F)

/-- The stalks of the cohomology of a direct image. -/
def homologyPushforwardStalkIso (n : ℤ) (x : X) :
    (moduleStalk k (i x)).obj ((homologyFunctor _ n).obj ((derivedClosedPushforward k hi).obj F)) ≅
      (moduleStalk k x).obj ((homologyFunctor _ n).obj F) :=
  ((pullbackStalkIso i x).symm.app _) ≪≫
    (moduleStalk k x).mapIso (pullbackHomologyPushforwardIso hi F n)

/-- The stalks of the cohomology of a direct image outside of the image. -/
theorem isZero_homologyPushforward_stalk (n : ℤ) {y : Y} (hy : y ∉ Set.range i) :
    IsZero ((moduleStalk k y).obj
      ((homologyFunctor _ n).obj ((derivedClosedPushforward k hi).obj F))) := by
  have := pushforward_preservesFiniteColimits (R := k) hi
  have : PreservesFiniteLimits (pushforward (ModuleCat.{u} k) i) :=
    have := (pullbackPushforwardAdjunction (ModuleCat.{u} k) i).isRightAdjoint
    inferInstance
  have : (pushforward (ModuleCat.{u} k) i).Additive :=
    (pullbackPushforwardAdjunction (ModuleCat.{u} k) i).right_adjoint_additive
  exact (isZero_pushforward_stalk hi hy ((homologyFunctor _ n).obj F)).of_iso
    ((moduleStalk k y).mapIso (((pushforward (ModuleCat.{u} k) i).mapDerivedHomologyIso n).app F))

variable {F} in
/-- The direct image of a bounded object is bounded. -/
theorem HasBoundedStalks.derivedClosedPushforward (h : HasBoundedStalks F) :
    HasBoundedStalks ((derivedClosedPushforward k hi).obj F) := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨a, b, fun y n hn => ?_⟩
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    exact (h x n hn).of_iso (homologyPushforwardStalkIso hi F n x)
  · exact isZero_homologyPushforward_stalk hi F n hy

variable {F} in
/-- The direct image of a constructible complex along a closed embedding is constructible. -/
theorem IsAnalyticConstructible.derivedClosedPushforward {alg : Set (Set X)} {alg' : Set (Set Y)}
    (h : IsAnalyticConstructible alg F) (himage : ∀ S ∈ alg, i '' S ∈ alg')
    (hcompl : (Set.range i)ᶜ ∈ alg') :
    IsAnalyticConstructible alg' ((derivedClosedPushforward k hi).obj F) := by
  rw [isAnalyticConstructible_iff] at h ⊢
  obtain ⟨hb, hf, P, hP, hPa, hPd, hPu, hl⟩ := h
  refine ⟨HasBoundedStalks.derivedClosedPushforward hi hb, fun n y => ?_,
    insert (Set.range i)ᶜ ((i '' ·) '' P), (hP.image _).insert _, ?_, ?_, ?_, ?_⟩
  · by_cases hy : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hy
      exact (Module.Finite.equiv_iff
        (homologyPushforwardStalkIso hi F n x).toLinearEquiv).2 (hf n x)
    · have := ModuleCat.subsingleton_of_isZero (isZero_homologyPushforward_stalk hi F n hy)
      infer_instance
  · rintro _ (rfl | ⟨S, hS, rfl⟩)
    exacts [hcompl, himage S (hPa hS)]
  · refine (Set.pairwiseDisjoint_insert).2 ⟨?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hST
      exact (Set.disjoint_image_iff hi.injective).2 (hPd hS hT fun h => hST (h ▸ rfl))
    · rintro _ ⟨S, hS, rfl⟩ -
      exact disjoint_compl_left.mono_right (Set.image_subset_range i S)
  · refine Set.eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨S, hS, hx⟩ := (hPu.symm ▸ Set.mem_univ x : x ∈ ⋃₀ P)
      exact ⟨i '' S, .inr ⟨S, hS, rfl⟩, x, hx, rfl⟩
    · exact ⟨_, .inl rfl, hy⟩
  · rintro n _ (rfl | ⟨S, hS, rfl⟩)
    · exact isLocallyConstantOn_of_forall_isZero fun y hy =>
        isZero_homologyPushforward_stalk hi F n hy
    · exact isLocallyConstantOn_image hi.isEmbedding ((locallyConstant _ k).prop_of_iso
        ((pullback (ModuleCat.{u} k) (subspaceInclusion S)).mapIso
          (pullbackHomologyPushforwardIso hi F n).symm) (hl n S hS))

end ComplementaryLemmas

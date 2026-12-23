import Canon.AlgebraicGeometry.Perverse.Perversity
import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Canon.Lemmas.ComplementaryLemmas.StrataGluing.Basic
import Canon.Lemmas.ComplementaryLemmas.StratifiedSpace.Support

/-!
# The functors of a stratification

The functors `i_S^*`, `i_{S!}`, `i_S^!` of the strata of a stratified space exist.
-/

universe w w' u

open CategoryTheory Limits Topology TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas.StratifiedSpace

variable {X : TopCat.{u}} (𝒮 : X.Stratification)

/-- The inclusion of a stratum. -/
abbrev incl (i : 𝒮.ι) : TopCat.of (𝒮.stratum i) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- A stratum is closed in its neighbourhood `S ∪ (closure S)ᶜ`. -/
abbrev toNhd (i : 𝒮.ι) : TopCat.of (𝒮.stratum i) ⟶ TopCat.of (coborder (𝒮.stratum i)) :=
  TopCat.ofHom ⟨Set.inclusion subset_coborder, continuous_inclusion subset_coborder⟩

/-- The inclusion of the neighbourhood `S ∪ (closure S)ᶜ` of a stratum. -/
abbrev nhd (i : 𝒮.ι) : TopCat.of (coborder (𝒮.stratum i)) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

theorem isClosedEmbedding_toNhd (i : 𝒮.ι) : IsClosedEmbedding (toNhd 𝒮 i) :=
  .inclusion subset_coborder isClosed_preimage_val_coborder

theorem isOpenEmbedding_nhd (i : 𝒮.ι) : IsOpenEmbedding (nhd 𝒮 i) :=
  (𝒮.isLocallyClosed i).isOpen_coborder.isOpenEmbedding_subtypeVal

variable (R : Type u) [Ring R]

/-- Presheaves of modules on a space have associated sheaves. -/
local instance (T : Type u) [TopologicalSpace T] :
    HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} R) :=
  inferInstance

/-- Extension by zero `i_{S!}` from a stratum. -/
abbrev extend (i : 𝒮.ι) :
    TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of (𝒮.stratum i)) ⥤ TopCat.Sheaf (ModuleCat.{u} R) X :=
  shriek (isOpenEmbedding_nhd 𝒮 i) (isClosedEmbedding_toNhd 𝒮 i)

variable {R}

/-- The range of the inclusion of a stratum. -/
theorem range_nhd_toNhd (i : 𝒮.ι) : Set.range (nhd 𝒮 i ∘ toNhd 𝒮 i) = 𝒮.stratum i :=
  Subtype.range_coe

/-- Extension by zero from one stratum vanishes on the others. -/
theorem isZero_pullback_extend {i j : 𝒮.ι} (h : i ≠ j)
    (G : TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of (𝒮.stratum i))) :
    IsZero ((pullback (ModuleCat.{u} R) (incl 𝒮 j)).obj ((extend 𝒮 R i).obj G)) :=
  isZero_of_isSupportedIn_empty fun x _ ↦
    (isZero_shriek_stalk (isClosedEmbedding_toNhd 𝒮 i) (isOpenEmbedding_nhd 𝒮 i) (x := incl 𝒮 j x)
      (fun hx ↦ Set.disjoint_left.1 (𝒮.pairwise_disjoint h)
        (range_nhd_toNhd 𝒮 i ▸ hx) x.2) G).of_iso ((pullbackStalkIso (incl 𝒮 j) x).app _)

/-- If a sheaf restricts to zero on a stratum, then its stalks vanish there. -/
theorem isZero_stalk {i : 𝒮.ι} {G : X.Sheaf (ModuleCat.{u} R)}
    (h : IsZero (G.restrictSubset (𝒮.stratum i))) {x : X} (hx : x ∈ 𝒮.stratum i) :
    IsZero ((moduleStalk R x).obj G) :=
  let y : TopCat.of (𝒮.stratum i) := ⟨x, hx⟩
  (Functor.map_isZero (moduleStalk R y) h).of_iso ((pullbackStalkIso (incl 𝒮 i) y).app G).symm

/-- A sheaf that restricts to zero on every stratum is zero. -/
theorem isZero_of_forall_restrictSubset {G : X.Sheaf (ModuleCat.{u} R)}
    (h : ∀ i, IsZero (G.restrictSubset (𝒮.stratum i))) : IsZero G :=
  isZero_of_isSupportedIn_empty fun x _ ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (𝒮.iUnion_eq.symm ▸ Set.mem_univ x)
    exact isZero_stalk 𝒮 (h i) hi

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ i, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))]

/-- If a complex restricts to zero on a stratum, then so do its cohomology sheaves. -/
theorem isZero_restrictSubset_homology {i : 𝒮.ι} {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (h : IsZero ((pullback (ModuleCat.{u} R) (incl 𝒮 i)).mapDerivedCategory.obj K)) (n : ℤ) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj K).restrictSubset (𝒮.stratum i)) :=
  (Functor.map_isZero (DerivedCategory.homologyFunctor _ n) h).of_iso
    (((pullback (ModuleCat.{u} R) (incl 𝒮 i)).mapDerivedHomologyIso n).app K).symm

/-- A complex that restricts to zero on every stratum is zero. -/
theorem isZero_of_forall_stratum {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (h : ∀ i, IsZero ((pullback (ModuleCat.{u} R) (incl 𝒮 i)).mapDerivedCategory.obj K)) :
    IsZero K := by
  have hK (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ n).obj K) :=
    isZero_of_forall_restrictSubset 𝒮 fun i ↦ isZero_restrictSubset_homology 𝒮 (h i) n
  have : K.IsLE 0 := (K.isLE_iff 0).2 fun n _ ↦ hK n
  have : K.IsGE 1 := (K.isGE_iff 1).2 fun n _ ↦ hK n
  exact DerivedCategory.TStructure.t.isZero K 0 1

variable (R) in
/-- The functors `i_S^*`, `i_{S!}`, `i_S^!` of the strata. -/
def strataFunctors : 𝒮.StrataFunctors R where
  iUpperStar i := (pullback (ModuleCat.{u} R) (incl 𝒮 i)).mapDerivedCategory
  homologyIso i n K := ((pullback (ModuleCat.{u} R) (incl 𝒮 i)).mapDerivedHomologyIso n).app K
  iLowerShriek i := (extend 𝒮 R i).mapDerivedCategory
  iUpperShriek i :=
    have := shriek_mapDerivedCategory_isLeftAdjoint (R := R) (isClosedEmbedding_toNhd 𝒮 i)
      (isOpenEmbedding_nhd 𝒮 i)
    (extend 𝒮 R i).mapDerivedCategory.rightAdjoint
  adjShriek i :=
    have := shriek_mapDerivedCategory_isLeftAdjoint (R := R) (isClosedEmbedding_toNhd 𝒮 i)
      (isOpenEmbedding_nhd 𝒮 i)
    Adjunction.ofIsLeftAdjoint _
  iLowerShriekCompIso i := mapDerivedCompIdIso _ _ (shriekPullbackIso _ _)
  isZero_iUpperStar_iLowerShriek h G := isZero_mapDerived_obj _ (isZero_pullback_extend 𝒮 h) G
  exists_iLowerShriek_iso i K hK :=
    ⟨_, nonempty_shriek_iso (isClosedEmbedding_toNhd 𝒮 i) (isOpenEmbedding_nhd 𝒮 i) K
      fun n x hx ↦ by
        rw [range_nhd_toNhd] at hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (𝒮.iUnion_eq.symm ▸ Set.mem_univ x)
        exact isZero_stalk 𝒮
          (isZero_restrictSubset_homology 𝒮 (hK j fun h ↦ hx (h ▸ hj)) n) hj⟩

end ComplementaryLemmas.StratifiedSpace

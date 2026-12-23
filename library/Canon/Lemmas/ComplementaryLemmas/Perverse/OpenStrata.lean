import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.ClosedEmbedding
import Canon.Lemmas.ComplementaryLemmas.Perverse.Strata
import Canon.Lemmas.ComplementaryLemmas.StrataGluing.Basic
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmallFamily

/-!
# Stratifications with open strata

If all strata of a space `X` are open, then `X` is their disjoint union. So restriction to a stratum
has the extension by zero as a left and as a right adjoint, and this gives the functors `i_S^*`,
`i_{S!}` and `i_S^!` of the strata on derived categories. If there are finitely many strata, then
every perversity has its t-structure.

## Main definitions and results

* `ComplementaryLemmas.openStrataFunctors`
* `ComplementaryLemmas.exists_tStructure_of_isOpen`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
  Triangulated

noncomputable section

namespace ComplementaryLemmas

variable {X : TopCat.{u}} {𝒮 : X.Stratification}

/-- The inclusion of a stratum. -/
abbrev stratumInclusion (𝒮 : X.Stratification) (S : 𝒮.ι) : TopCat.of (𝒮.stratum S) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Strata are closed if all strata are open. -/
theorem isClosed_stratum (h𝒮 : ∀ S, IsOpen (𝒮.stratum S)) (S : 𝒮.ι) :
    IsClosed (𝒮.stratum S) := by
  have : (𝒮.stratum S)ᶜ = ⋃ T ∈ ({S}ᶜ : Set 𝒮.ι), 𝒮.stratum T := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨T, hT, hx⟩ hS ↦ (𝒮.pairwise_disjoint hT).le_bot ⟨hx, hS⟩⟩
    obtain ⟨T, hT⟩ := Set.mem_iUnion.1 (𝒮.iUnion_eq ▸ Set.mem_univ x)
    exact ⟨T, fun h ↦ hx (h ▸ hT), hT⟩
  rw [← isOpen_compl_iff, this]
  exact isOpen_biUnion fun T _ ↦ h𝒮 T

variable (R : Type u) [Ring R] (h𝒮 : ∀ S, IsOpen (𝒮.stratum S)) (S : 𝒮.ι)

/-- The extension by zero of sheaves of modules from an open stratum. -/
abbrev stratumExtension :
    (TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R) ⥤ X.Sheaf (ModuleCat.{u} R) :=
  extendByZero (j := stratumInclusion 𝒮 S) (h𝒮 S).isOpenEmbedding_subtypeVal

/-- Restriction to a stratum is left adjoint to the extension by zero. -/
def restrictExtendAdjunction :
    pullback (ModuleCat.{u} R) (stratumInclusion 𝒮 S) ⊣ stratumExtension R h𝒮 S :=
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) (stratumInclusion 𝒮 S)).ofNatIsoRight
    (extendByZeroIsoPushforward (i := stratumInclusion 𝒮 S)
      (isClosed_stratum h𝒮 S).isClosedEmbedding_subtypeVal _).symm

/-- A sheaf on a stratum is the restriction of its extension by zero. -/
theorem isIso_restrictExtendAdjunction_counit : IsIso (restrictExtendAdjunction R h𝒮 S).counit :=
  have := isIso_extendByZeroUnit (R := R) (j := stratumInclusion 𝒮 S)
    (h𝒮 S).isOpenEmbedding_subtypeVal
  (restrictExtendAdjunction R h𝒮 S).isIso_counit_of_iso
    (asIso (extendByZeroAdjunction (R := R) (j := stratumInclusion 𝒮 S)
      (h𝒮 S).isOpenEmbedding_subtypeVal).unit).symm

variable {S} in
/-- The extension by zero from a stratum is zero along the other strata. -/
theorem isZero_restrict_extend {T : 𝒮.ι} (h : S ≠ T)
    (G : (TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R)) :
    IsZero ((pullback (ModuleCat.{u} R) (stratumInclusion 𝒮 T)).obj
      ((stratumExtension R h𝒮 S).obj G)) :=
  isZero_of_isSupportedIn_empty fun x _ ↦ by
    refine (isZero_extendByZero_stalk (j := stratumInclusion 𝒮 S)
      (h𝒮 S).isOpenEmbedding_subtypeVal ?_ G).of_iso
        ((pullbackStalkIso (stratumInclusion 𝒮 T) x).app _)
    rintro ⟨y, hy⟩
    exact (𝒮.pairwise_disjoint h).le_bot ⟨y.2, (congrArg (· ∈ 𝒮.stratum T) hy).mpr x.2⟩

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ S, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R))]

/-- An exact functor takes a complex to zero if it takes the cohomology to zero. -/
theorem isZero_mapDerivedCategory_obj {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (G : A ⥤ B) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {K : DerivedCategory A}
    (h : ∀ n, IsZero (G.obj ((DerivedCategory.homologyFunctor A n).obj K))) :
    IsZero (G.mapDerivedCategory.obj K) :=
  (DerivedCategory.isZero_iff_homology _).2 fun n ↦ (h n).of_iso ((G.mapDerivedHomologyIso n).app K)

/-- The restriction of complexes to a stratum. -/
abbrev derivedRestrict (𝒮 : X.Stratification)
    [∀ S, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R))] (S : 𝒮.ι) :
    DerivedCategory (X.Sheaf (ModuleCat.{u} R)) ⥤
      DerivedCategory ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R)) :=
  (pullback (ModuleCat.{u} R) (stratumInclusion 𝒮 S)).mapDerivedCategory

/-- The extension by zero of complexes from an open stratum. -/
abbrev derivedExtend : DerivedCategory ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R)) ⥤
    DerivedCategory (X.Sheaf (ModuleCat.{u} R)) :=
  (stratumExtension R h𝒮 S).mapDerivedCategory

/-- A complex on a stratum is the restriction of its extension by zero. -/
def derivedExtendRestrictIso : derivedExtend R h𝒮 S ⋙ derivedRestrict R 𝒮 S ≅ 𝟭 _ :=
  have := isIso_restrictExtendAdjunction_counit R h𝒮 S
  have := SatakeTheory.isIso_mapDerived_counit (restrictExtendAdjunction R h𝒮 S)
  asIso (restrictExtendAdjunction R h𝒮 S).mapDerived.counit

variable {S} in
/-- The extension by zero of a complex from a stratum is zero along the other strata. -/
theorem isZero_derivedRestrict_derivedExtend {T : 𝒮.ι} (h : S ≠ T)
    (G : DerivedCategory ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R))) :
    IsZero ((derivedRestrict R 𝒮 T).obj ((derivedExtend R h𝒮 S).obj G)) :=
  isZero_mapDerivedCategory_obj _ fun n ↦ (isZero_restrict_extend R h𝒮 h _).of_iso
    ((pullback (ModuleCat.{u} R) (stratumInclusion 𝒮 T)).mapIso
      (((stratumExtension R h𝒮 S).mapDerivedHomologyIso n).app G))

/-- A complex that is zero along every stratum is zero. -/
theorem isZero_of_isZero_derivedRestrict {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (h : ∀ S, IsZero ((derivedRestrict R 𝒮 S).obj K)) : IsZero K :=
  (DerivedCategory.isZero_iff_homology K).2 fun n ↦ isZero_of_isZero_restrictSubset fun S ↦
    ((DerivedCategory.homologyFunctor _ n).map_isZero (h S)).of_iso
      (((pullback (ModuleCat.{u} R) (stratumInclusion 𝒮 S)).mapDerivedHomologyIso n).symm.app K)

/-- Restriction to finitely many open strata, and extension by zero, as data for the gluing of
t-structures. -/
def openStrataGluing [PartialOrder 𝒮.ι] [Finite 𝒮.ι] :
    StrataGluing (DerivedCategory (X.Sheaf (ModuleCat.{u} R)))
      fun S : 𝒮.ι ↦ DerivedCategory ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R)) where
  iStar := derivedRestrict R 𝒮
  iShriek := derivedRestrict R 𝒮
  jShriek S := derivedExtend R h𝒮 S
  jStar S := derivedExtend R h𝒮 S
  adjStar S := (restrictExtendAdjunction R h𝒮 S).mapDerived
  adjShriek S := (extendByZeroAdjunction (j := stratumInclusion 𝒮 S) _).mapDerived
  isIso_counit S := Adjunction.isIso_counit_of_iso _ (derivedExtendRestrictIso R h𝒮 S)
  isIso_unit S := Adjunction.isIso_unit_of_iso _ (derivedExtendRestrictIso R h𝒮 S)
  nonempty_iso_iStar S G := ⟨(derivedExtendRestrictIso R h𝒮 S).app G⟩
  nonempty_iso_iShriek S G := ⟨(derivedExtendRestrictIso R h𝒮 S).app G⟩
  isZero_iStar_jShriek h := isZero_derivedRestrict_derivedExtend R h𝒮 h.symm
  isZero_iStar_jStar h := isZero_derivedRestrict_derivedExtend R h𝒮 fun e ↦ h e.ge
  isZero_of_forall _ := isZero_of_isZero_derivedRestrict R
  finite_support _ := Set.toFinite _
  finite_Iic _ := Set.toFinite _

/-- A complex that is zero along all strata but `S` is the extension by zero of its restriction to
`S`. -/
theorem isIso_derivedExtend_counit {K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (h : ∀ T, T ≠ S → IsZero ((derivedRestrict R 𝒮 T).obj K)) :
    IsIso ((extendByZeroAdjunction (R := R) (j := stratumInclusion 𝒮 S)
      (h𝒮 S).isOpenEmbedding_subtypeVal).mapDerived.counit.app K) := by
  let adj := (extendByZeroAdjunction (R := R) (j := stratumInclusion 𝒮 S)
    (h𝒮 S).isOpenEmbedding_subtypeVal).mapDerived
  obtain ⟨C, g, k, hT⟩ := Pretriangulated.distinguished_cocone_triangle (adj.counit.app K)
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_isZero_derivedRestrict (𝒮 := 𝒮) R fun T ↦ ?_)
  have hT' := (derivedRestrict R 𝒮 T).map_distinguished _ hT
  by_cases e : T = S
  · subst e
    have := adj.isIso_unit_of_iso (derivedExtendRestrictIso R h𝒮 T)
    have : IsIso (adj.unit.app ((derivedRestrict R 𝒮 T).obj K) ≫
        (derivedRestrict R 𝒮 T).map (adj.counit.app K)) := by
      rw [adj.right_triangle_components]
      exact IsIso.id _
    have : IsIso ((derivedRestrict R 𝒮 T).map (adj.counit.app K)) :=
      IsIso.of_isIso_comp_left (adj.unit.app ((derivedRestrict R 𝒮 T).obj K)) _
    exact Pretriangulated.Triangle.isZero₃_of_isIso₁ _ hT' this
  · exact Pretriangulated.Triangle.isZero₃_of_isZero₁₂ _ hT'
      (isZero_derivedRestrict_derivedExtend R h𝒮 (Ne.symm e) _) (h T e)

/-- The functors `i_S^*`, `i_{S!}` and `i_S^!` if all strata are open: restriction, extension by
zero and restriction. -/
def openStrataFunctors : 𝒮.StrataFunctors R where
  iUpperStar := derivedRestrict R 𝒮
  homologyIso S n K :=
    ((pullback (ModuleCat.{u} R) (stratumInclusion 𝒮 S)).mapDerivedHomologyIso n).app K
  iLowerShriek S := derivedExtend R h𝒮 S
  iUpperShriek := derivedRestrict R 𝒮
  adjShriek S := (extendByZeroAdjunction (j := stratumInclusion 𝒮 S) _).mapDerived
  iLowerShriekCompIso S := derivedExtendRestrictIso R h𝒮 S
  isZero_iUpperStar_iLowerShriek h := isZero_derivedRestrict_derivedExtend R h𝒮 h
  exists_iLowerShriek_iso S K hK :=
    have := isIso_derivedExtend_counit R h𝒮 S hK
    ⟨(derivedRestrict R 𝒮 S).obj K, ⟨asIso ((extendByZeroAdjunction (R := R)
      (j := stratumInclusion 𝒮 S) (h𝒮 S).isOpenEmbedding_subtypeVal).mapDerived.counit.app K)⟩⟩

include h𝒮 in
/-- Every perversity of finitely many open strata has a t-structure. -/
theorem exists_tStructure_of_isOpen [Finite 𝒮.ι] (F : 𝒮.StrataFunctors R) (p : 𝒮.ι → ℤ) :
    ∃ t : TStructure (DerivedCategory (X.Sheaf (ModuleCat.{u} R))),
      t.le 0 = F.perverseLE p ∧ t.ge 0 = F.perverseGE p := by
  let : PartialOrder 𝒮.ι :=
    { le := Eq, le_refl := .refl, le_trans := fun _ _ _ ↦ .trans, le_antisymm := fun _ _ h _ ↦ h }
  refine ⟨(openStrataGluing R h𝒮).tStructure fun S ↦
    DerivedCategory.TStructure.t.shift (p S), ?_, ?_⟩
  · funext K
    refine propext (Iff.trans ?_
      ((perverseLE_iff (openStrataFunctors R h𝒮) p K).trans (perverseLE_iff F p K).symm))
    exact forall_congr' fun S ↦ iff_of_eq
      (congrFun (congrArg DerivedCategory.TStructure.t.le (zero_add (p S))) _)
  · funext K
    refine propext (Iff.trans ?_
      ((perverseGE_iff (openStrataFunctors R h𝒮) p K).trans (perverseGE_iff F p K).symm))
    refine (forall_congr' fun S ↦ iff_of_eq (congrFun
      (congrArg DerivedCategory.TStructure.t.ge (zero_add (p S))) _)).trans
        (and_iff_right_of_imp fun h ↦ ?_).symm
    obtain ⟨n, hn⟩ := (Set.finite_range p).bddBelow
    refine ⟨n, ((DerivedCategory.isGE_iff _ _).2 fun m hm ↦
      isZero_of_isZero_restrictSubset (𝒮 := 𝒮) fun S ↦ ?_).ge⟩
    have : (((openStrataFunctors R h𝒮).iUpperStar S).obj K).IsGE (p S) := ⟨h S⟩
    exact (DerivedCategory.isZero_of_isGE _ (p S) m (hm.trans_le (hn ⟨S, rfl⟩))).of_iso
      (((openStrataFunctors R h𝒮).homologyIso S m K).symm)

end ComplementaryLemmas

import Canon.LanglandsSatake.SupportedSections
import Canon.Lemmas.LanglandsSatake.Convolution.DerivedSupportedSections
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Tests of the sections supported in a closed subset
-/

noncomputable section

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Opposite ClassicalLanglands
  AlgebraicGeometry

namespace LanglandsSatake.SupportedSectionsSanity

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

lemma openAway_top (U : Opens T) : openAway (⊤ : Closeds T) U = ⊥ :=
  eq_bot_iff.2 fun _ hx => (hx.2 trivial).elim

lemma openAway_bot (U : Opens T) : openAway (⊥ : Closeds T) U = U :=
  le_antisymm inf_le_left fun _ hx => ⟨hx, id⟩

lemma subsingleton_sections_bot (M : SheafOfModules.{u} R) :
    Subsingleton (M.val.presheaf.obj (op (⊥ : Opens T))) :=
  subsingleton_of_forall_eq 0 fun x =>
    ConcreteCategory.congr_hom
      (((TopCat.Sheaf.isTerminalOfEqEmpty (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} T)
        rfl).isZero).eq_of_src (𝟙 _) 0) x

/-- A map of sheaves of modules that is bijective on every open subset is an isomorphism. -/
lemma isIso_of_bijective {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ U, Function.Bijective (f.val.app U)) : IsIso f := by
  have (U : (Opens T)ᵒᵖ) : IsIso (f.val.app U) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact h U
  have : IsIso ((SheafOfModules.forget _).map f) :=
    (PresheafOfModules.isoMk (fun W => asIso (f.val.app W))
      fun {_ _} i => f.val.naturality i).isIso_hom
  exact isIso_of_reflects_iso f (SheafOfModules.forget _)

/-- A module equals its sections supported in `Z` exactly when it vanishes outside `Z`. -/
theorem isIso_supportedSectionsι_iff (Z : Closeds T) (M : SheafOfModules.{u} R) :
    IsIso ((supportedSectionsι Z).app M) ↔
      ∀ U : Opens T, U ≤ Z.compl → Subsingleton (M.val.presheaf.obj (op U)) := by
  constructor
  · intro h U hU
    refine subsingleton_of_forall_eq 0 fun s => ?_
    have : IsIso (((supportedSectionsι Z).app M).val.app (op U)) :=
      (SheafOfModules.evaluation R (op U)).map_isIso ((supportedSectionsι Z).app M)
    obtain ⟨⟨t, ht⟩, rfl⟩ :=
      ((ConcreteCategory.isIso_iff_bijective
        (((supportedSectionsι Z).app M).val.app (op U))).1 this).2 s
    have hU' : openAway Z U = U := inf_eq_left.2 hU
    have hi : Function.Injective (M.val.presheaf.map (homOfLE (openAway_le Z U)).op) := by
      have : IsIso (homOfLE (openAway_le Z U)) :=
        ⟨homOfLE hU'.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      exact (ConcreteCategory.bijective_of_isIso _).1
    exact hi ((mem_supportedSubmodule.1 ht).trans (map_zero _).symm)
  · intro h
    refine isIso_of_bijective _ fun U => ⟨fun a b e => Subtype.ext e, fun s => ⟨⟨s, ?_⟩, rfl⟩⟩
    exact mem_supportedSubmodule.2 ((h _ inf_le_right).elim _ _)

/-- Everything is supported in the whole space. -/
theorem isIso_supportedSectionsι_top (M : SheafOfModules.{u} R) :
    IsIso ((supportedSectionsι (⊤ : Closeds T)).app M) :=
  (isIso_supportedSectionsι_iff _ M).2 fun U hU => by
    obtain rfl : U = ⊥ := eq_bot_iff.2 fun x hx => (hU hx trivial).elim
    exact subsingleton_sections_bot M

/-- Only zero is supported in the empty set. -/
theorem subsingleton_supportedSections_bot (M : SheafOfModules.{u} R) (U : Opens T) :
    Subsingleton (((supportedSections (⊥ : Closeds T) R).obj M).val.obj (op U)) :=
  subsingleton_of_forall_eq 0 fun ⟨s, hs⟩ => Subtype.ext <| by
    have : IsIso (homOfLE (openAway_le (⊥ : Closeds T) U)) :=
      ⟨homOfLE (openAway_bot U).ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact (ConcreteCategory.bijective_of_isIso
      (M.val.presheaf.map (homOfLE (openAway_le (⊥ : Closeds T) U)).op)).1
      ((mem_supportedSubmodule.1 hs).trans (map_zero _).symm)

/-- Sections supported in `Z` are supported in every larger closed subset. -/
theorem supportedSubmodule_mono {Z Z' : Closeds T} (h : Z ≤ Z') (M : SheafOfModules.{u} R)
    (U : (Opens T)ᵒᵖ) :
    (supportedSubmodule Z M).obj U ≤ (supportedSubmodule Z' M).obj U := fun s hs => by
  have h' : openAway Z' U.unop ≤ openAway Z U.unop := fun x hx => ⟨hx.1, fun hxZ => hx.2 (h hxZ)⟩
  refine mem_supportedSubmodule.2 ?_
  have e : ∀ x : M.val.presheaf.obj U,
      M.val.presheaf.map (homOfLE (openAway_le Z' U.unop)).op x =
        M.val.presheaf.map (homOfLE h').op
          (M.val.presheaf.map (homOfLE (openAway_le Z U.unop)).op x) := fun x => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congrFun (congrArg (fun f => ⇑(M.val.presheaf.map f)) (Subsingleton.elim _ _)) x
  exact (e s).trans ((congrArg _ (mem_supportedSubmodule.1 hs)).trans (map_zero _))

/-- On an integral scheme no non-zero function is supported in a proper closed subset. -/
theorem subsingleton_supportedSections_unit (X : Scheme.{u}) [IsIntegral X]
    (Z : Closeds X.carrier) (hZ : Z ≠ ⊤) (U : X.Opens) :
    Subsingleton (((supportedSections Z X.ringCatSheaf).obj
      (SheafOfModules.unit X.ringCatSheaf)).val.obj (op U)) := by
  refine subsingleton_of_forall_eq 0 fun ⟨s, hs⟩ => Subtype.ext ?_
  change s = 0
  obtain rfl | hU := eq_or_ne U ⊥
  · exact (subsingleton_sections_bot (SheafOfModules.unit X.ringCatSheaf)).elim _ _
  have hne : (openAway Z U : Set X.carrier).Nonempty := by
    have h1 : (U : Set X.carrier).Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hU (Opens.ext h)
    have h2 : (Z.compl : Set X.carrier).Nonempty :=
      Set.nonempty_compl.2 fun h => hZ (Closeds.ext h)
    exact nonempty_preirreducible_inter U.2 Z.compl.2 h1 h2
  have : Nonempty (openAway Z U) := hne.to_subtype
  exact map_injective_of_isIntegral X (homOfLE (openAway_le Z U))
    ((mem_supportedSubmodule.1 hs).trans (map_zero _).symm)

/-- The sections supported in `Z` are the kernel of `M ⟶ j_* j^* M`, `j` the inclusion of the
complement. -/
theorem nonempty_isLimit_supportedSections (Z : Closeds T) (M : SheafOfModules.{u} R) :
    Nonempty (IsLimit (KernelFork.ofι ((supportedSectionsι Z).app M)
      (supportedSectionsι_comp_unit M))) :=
  ⟨supportedSectionsIsKernelUnit M⟩

/-- On an affine scheme a function is supported in the zero locus of `f` exactly when a power of
`f` kills it. -/
theorem mem_range_supportedSectionsι_zeroLocus_iff (X : Scheme.{u}) [IsAffine X]
    (f s : Γ(X, ⊤)) :
    s ∈ Set.range (((supportedSectionsι (R := X.ringCatSheaf) (X.basicOpen f).compl).app
        (SheafOfModules.unit X.ringCatSheaf)).val.app (op ⊤)) ↔
      ∃ n : ℕ, f ^ n * s = 0 := by
  have := (isAffineOpen_top X).isLocalization_basicOpen f
  have hU : openAway (X.basicOpen f).compl (⊤ : X.Opens) = X.basicOpen f :=
    Opens.ext (by simp [openAway])
  refine (show _ ↔ s ∈ (supportedSubmodule (X.basicOpen f).compl
      (SheafOfModules.unit X.ringCatSheaf)).obj (op ⊤) from
    ⟨fun ⟨⟨t, ht⟩, h⟩ => h ▸ ht, fun h => ⟨⟨s, h⟩, rfl⟩⟩).trans
    (mem_supportedSubmodule.trans (Iff.trans ?_
    ((IsLocalization.map_eq_zero_iff (Submonoid.powers f) Γ(X, X.basicOpen f) s).trans
      ⟨fun ⟨⟨_, n, rfl⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨⟨_, n, rfl⟩, h⟩⟩)))
  change X.presheaf.map (homOfLE (openAway_le (X.basicOpen f).compl ⊤)).op s = 0 ↔
    X.presheaf.map (homOfLE le_top).op s = 0
  constructor <;> intro h
  · exact (ConcreteCategory.congr_hom (congrArg X.presheaf.map (Subsingleton.elim _
      ((homOfLE (openAway_le (X.basicOpen f).compl ⊤)).op ≫ (homOfLE hU.ge).op))) s).trans
        (by simp [h])
  · exact (ConcreteCategory.congr_hom (congrArg X.presheaf.map (Subsingleton.elim _
      ((homOfLE (le_top : X.basicOpen f ≤ ⊤)).op ≫ (homOfLE hU.le).op))) s).trans (by simp [h])

/-- On two points exactly the functions vanishing at the first are supported in the second. -/
theorem exists_supported_and_not_supported (k : Type u) [Field k] :
    ∃ (X : Scheme.{u}) (Z : Closeds X.carrier) (s t : Γ(X, ⊤)),
      s ∈ Set.range (((supportedSectionsι (R := X.ringCatSheaf) Z).app
          (SheafOfModules.unit X.ringCatSheaf)).val.app (op ⊤)) ∧ s ≠ 0 ∧
        t ∉ Set.range (((supportedSectionsι (R := X.ringCatSheaf) Z).app
          (SheafOfModules.unit X.ringCatSheaf)).val.app (op ⊤)) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of (k × k))).commRingCatIsoToRingEquiv.symm
  refine ⟨Spec (CommRingCat.of (k × k)), ((Spec (CommRingCat.of (k × k))).basicOpen (e (1, 0))).compl,
    e (0, 1), 1, (mem_range_supportedSectionsι_zeroLocus_iff _ _ _).2 ⟨1, ?_⟩, ?_, ?_⟩
  · rw [pow_one, ← map_mul]
    exact (congrArg e (by simp)).trans (map_zero e)
  · exact (map_ne_zero_iff e e.injective).2 (by simp)
  · rw [mem_range_supportedSectionsι_zeroLocus_iff]
    rintro ⟨n, h⟩
    rw [mul_one, ← map_pow, map_eq_zero_iff e e.injective] at h
    exact one_ne_zero ((one_pow n).symm.trans (congrArg Prod.fst h))

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- `RΓ_Z` is computed on a K-injective complex by the sections supported in `Z`. -/
theorem nonempty_iso_derivedSupportedSections (Z : Closeds T)
    {A : DerivedCategory (SheafOfModules.{u} R)} {I : CochainComplex (SheafOfModules.{u} R) ℤ}
    [I.IsKInjective] (e : A ≅ DerivedCategory.Q.obj I) :
    Nonempty ((derivedSupportedSections Z R).obj A ≅
      DerivedCategory.Q.obj (((supportedSections Z R).mapHomologicalComplex (.up ℤ)).obj I)) :=
  haveI := isLeftAdjoint_Qh_sheafOfModules R
  DerivedCategory.nonempty_iso_rightAdjointComp_obj _ e

/-- Every complex is supported in the whole space. -/
theorem nonempty_iso_derivedSupportedSections_top (A : DerivedCategory (SheafOfModules.{u} R)) :
    Nonempty ((derivedSupportedSections (⊤ : Closeds T) R).obj A ≅ A) := by
  have := SheafOfModules.isGrothendieckAbelian R
  obtain ⟨J, η, h⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R)
  let K := DerivedCategory.Q.objPreimage A
  have := (h K).2.2.1
  have := (h K).2.1
  obtain ⟨e⟩ := nonempty_iso_derivedSupportedSections (⊤ : Closeds T)
    ((DerivedCategory.Q.objObjPreimageIso A).symm ≪≫ asIso (DerivedCategory.Q.map (η.app K)))
  refine ⟨e ≪≫ DerivedCategory.Q.mapIso (HomologicalComplex.Hom.isoOfComponents (fun i =>
      @asIso _ _ _ _ ((supportedSectionsι (⊤ : Closeds T)).app ((J.obj K).X i))
        (isIso_supportedSectionsι_top _)) ?_) ≪≫
    (asIso (DerivedCategory.Q.map (η.app K))).symm ≪≫ DerivedCategory.Q.objObjPreimageIso A⟩
  intro i j _
  exact ((supportedSectionsι (⊤ : Closeds T)).naturality ((J.obj K).d i j)).symm

/-- No complex but zero is supported in the empty set. -/
theorem isZero_derivedSupportedSections_bot (A : DerivedCategory (SheafOfModules.{u} R)) :
    IsZero ((derivedSupportedSections (⊥ : Closeds T) R).obj A) := by
  have := isLeftAdjoint_Qh_sheafOfModules R
  let K := DerivedCategory.Qh.rightAdjoint.obj A
  refine Functor.map_isZero DerivedCategory.Qh ?_
  obtain ⟨K', ⟨e⟩⟩ : ∃ K', Nonempty ((HomotopyCategory.quotient _ (.up ℤ)).obj K' ≅ K) :=
    ⟨_, ⟨(HomotopyCategory.quotient (SheafOfModules.{u} R) (.up ℤ)).objObjPreimageIso K⟩⟩
  refine IsZero.of_iso ?_ ((((supportedSections (⊥ : Closeds T) R).mapHomotopyCategory
    (.up ℤ)).mapIso e).symm ≪≫
      ((supportedSections (⊥ : Closeds T) R).mapHomotopyCategoryFactors (.up ℤ)).app K')
  refine Functor.map_isZero (HomotopyCategory.quotient _ (.up ℤ)) ?_
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  ext s
  exact (subsingleton_supportedSections_bot (K'.X i) U.unop).elim _ _

/-- Maps to `RΓ_Z A` are the maps to `A` from the complexes that vanish outside `Z`. -/
theorem bijective_comp_derivedSupportedSectionsι_test (Z : Closeds T)
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing Z.compl R))]
    {A B : DerivedCategory (SheafOfModules.{u} R)}
    (hB : IsZero ((restrictModules Z.compl R).mapDerivedCategory.obj B)) :
    Function.Bijective fun a : B ⟶ (derivedSupportedSections Z R).obj A =>
      a ≫ (derivedSupportedSectionsι Z R).app A :=
  bijective_comp_derivedSupportedSectionsι hB A

/-- The distinguished triangle `RΓ_Z A ⟶ A ⟶ Rj_* j^* A`. -/
theorem exists_distTriang_derivedSupportedSections_test (Z : Closeds T)
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing Z.compl R))]
    (A : DerivedCategory (SheafOfModules.{u} R)) :
    ∃ (J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing Z.compl R)) ⥤
        DerivedCategory (SheafOfModules.{u} R))
      (adj : (restrictModules Z.compl R).mapDerivedCategory ⊣ J)
      (δ : J.obj ((restrictModules Z.compl R).mapDerivedCategory.obj A) ⟶
        ((derivedSupportedSections Z R).obj A)⟦(1 : ℤ)⟧),
      Triangle.mk ((derivedSupportedSectionsι Z R).app A) (adj.unit.app A) δ ∈
        distTriang (DerivedCategory (SheafOfModules.{u} R)) := by
  obtain ⟨J, adj, hc, -⟩ := exists_derived_restrictModules_adjunction Z.compl R
  obtain ⟨δ, hδ⟩ := exists_distTriang_derivedSupportedSections adj A
  exact ⟨J, adj, δ, hδ⟩

end Derived

end LanglandsSatake.SupportedSectionsSanity

end

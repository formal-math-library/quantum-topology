import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.ClassicalLanglands.RightDerivedComposition
import Mathlib.Algebra.Homology.Double

/-!
# The first derived functor and two-term resolutions

A short exact sequence `0 → X₁ → X₂ → X₃ → 0` whose last two terms are acyclic for a left exact
functor `F` presents the first derived functor of `F` at `X₁` as the cokernel of `F X₂ → F X₃`,
naturally in the sequence.

## Main definitions

* `CategoryTheory.ShortComplex.twoTerm`: the complex `X₂ → X₃` in degrees `0` and `1`.
* `CategoryTheory.Functor.twoTermConnecting`: the map `F X₃ ⟶ R¹F X₁`.

## Main results

* `CategoryTheory.Functor.twoTermConnecting_naturality`,
  `CategoryTheory.Functor.exact_twoTermConnecting`, `CategoryTheory.Functor.epi_twoTermConnecting`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- The first term in degree zero, as a bounded below complex. -/
abbrev singlePlus (X : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩

namespace ShortComplex

/-- Degree one follows degree zero. -/
theorem twoTerm_rel : (ComplexShape.up ℤ).Rel 0 1 := zero_add 1

/-- The complex `X₂ → X₃` of a short complex, in degrees `0` and `1`. -/
abbrev twoTermComplex (S : ShortComplex C) : CochainComplex C ℤ :=
  double S.g twoTerm_rel

/-- The two-term complex, as a bounded below complex. -/
abbrev twoTerm (S : ShortComplex C) : CochainComplex.Plus C :=
  ⟨S.twoTermComplex, 0, by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ isZero_double_X _ _ i (by lia) (by lia)⟩

/-- The degree zero term of the two-term complex. -/
abbrev twoTermXIso₀ (S : ShortComplex C) : S.twoTermComplex.X 0 ≅ S.X₂ :=
  doubleXIso₀ S.g twoTerm_rel

/-- The degree one term of the two-term complex. -/
abbrev twoTermXIso₁ (S : ShortComplex C) : S.twoTermComplex.X 1 ≅ S.X₃ :=
  doubleXIso₁ S.g twoTerm_rel zero_ne_one

/-- The differential of the two-term complex. -/
theorem twoTermComplex_d (S : ShortComplex C) :
    S.twoTermComplex.d 0 1 = S.twoTermXIso₀.hom ≫ S.g ≫ S.twoTermXIso₁.inv :=
  double_d _ _ zero_ne_one

/-- The map of two-term complexes of a map of short complexes. -/
def twoTermMap {S T : ShortComplex C} (φ : S ⟶ T) : S.twoTermComplex ⟶ T.twoTermComplex :=
  mkHomFromDouble twoTerm_rel zero_ne_one (φ.τ₂ ≫ T.twoTermXIso₀.inv)
    (φ.τ₃ ≫ T.twoTermXIso₁.inv)
    (by rw [twoTermComplex_d, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% φ.comm₂₃])
    (fun k _ ↦ by rw [double_d_eq_zero₀ _ _ _ _ one_ne_zero, comp_zero])

/-- The map of the first term of a short complex to its two-term complex. -/
def toTwoTerm (S : ShortComplex C) :
    (CochainComplex.singleFunctor C 0).obj S.X₁ ⟶ S.twoTermComplex :=
  mkHomFromSingle (S.f ≫ S.twoTermXIso₀.inv) (fun k hk ↦ by
    obtain rfl : (0 : ℤ) + 1 = k := hk
    rw [zero_add, twoTermComplex_d, Category.assoc, Iso.inv_hom_id_assoc, S.zero_assoc,
      zero_comp])

/-- The map to the two-term complex is natural in the short complex. -/
theorem toTwoTerm_naturality {S T : ShortComplex C} (φ : S ⟶ T) :
    (CochainComplex.singleFunctor C 0).map φ.τ₁ ≫ T.toTwoTerm =
      S.toTwoTerm ≫ twoTermMap φ := by
  apply from_single_hom_ext
  simp [toTwoTerm, twoTermMap, CochainComplex.singleFunctor, CochainComplex.singleFunctors,
    single_map_f_self, reassoc_of% φ.comm₁₂]

/-- A short exact sequence resolves its first term by its two-term complex. -/
theorem quasiIso_toTwoTerm {S : ShortComplex C} (hS : S.ShortExact) :
    _root_.QuasiIso S.toTwoTerm := by
  have hL : ∀ i : ℤ, i ≠ 0 → IsZero (((CochainComplex.singleFunctor C 0).obj S.X₁).X i) :=
    fun i hi ↦ isZero_single_obj_X _ _ _ _ hi
  refine ⟨fun i ↦ ?_⟩
  by_cases h0 : i = 0
  · subst h0
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros _
      ((hL (-1) (by simp)).eq_of_src _ _) ((hL 1 one_ne_zero).eq_of_tgt _ _)
      (double_d_eq_zero₀ S.g twoTerm_rel _ _ (by simp))]
    have := hS.mono_f
    refine ⟨exact_of_iso (isoMk (singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁).symm
      S.twoTermXIso₀.symm S.twoTermXIso₁.symm ?_ ?_) hS.exact, ?_⟩
    · simp only [toTwoTerm, shortComplexFunctor', Iso.symm_hom]
      exact (congrArg (_ ≫ ·) (mkHomFromSingle_f _ _)).trans (Iso.inv_hom_id_assoc _ _)
    · simp [shortComplexFunctor', twoTermComplex_d]
    · change Mono (S.toTwoTerm.f 0)
      rw [toTwoTerm, mkHomFromSingle_f]
      exact mono_comp' ⟨fun g h e ↦ (singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁).cancel_iso_hom_right g h |>.mp e⟩ (mono_comp S.f S.twoTermXIso₀.inv)
  · rw [quasiIsoAt_iff_exactAt _ i (ExactAt.of_isZero (hL i h0))]
    by_cases h1 : i = 1
    · subst h1
      have := hS.epi_g
      rw [exactAt_iff' _ 0 1 2 (by simp) (by simp), exact_iff_epi _
        (double_d_eq_zero₀ S.g twoTerm_rel _ _ one_ne_zero)]
      change Epi (S.twoTermComplex.d 0 1)
      rw [twoTermComplex_d]
      infer_instance
    · exact ExactAt.of_isZero (isZero_double_X _ _ i h0 h1)

end ShortComplex

namespace Functor

variable {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The image of the two-term complex. -/
abbrev mapTwoTerm (S : ShortComplex C) : CochainComplex D ℤ :=
  (F.mapHomologicalComplex _).obj S.twoTermComplex

/-- The image of the degree zero term. -/
abbrev mapTwoTermXIso₀ (S : ShortComplex C) : (F.mapTwoTerm S).X 0 ≅ F.obj S.X₂ :=
  F.mapIso S.twoTermXIso₀

/-- The image of the degree one term. -/
abbrev mapTwoTermXIso₁ (S : ShortComplex C) : (F.mapTwoTerm S).X 1 ≅ F.obj S.X₃ :=
  F.mapIso S.twoTermXIso₁

/-- The differential of the image of the two-term complex. -/
theorem mapTwoTerm_d (S : ShortComplex C) :
    (F.mapTwoTerm S).d 0 1 =
      (F.mapTwoTermXIso₀ S).hom ≫ F.map S.g ≫ (F.mapTwoTermXIso₁ S).inv := by
  change F.map (S.twoTermComplex.d 0 1) = _
  simp only [ShortComplex.twoTermComplex_d, mapTwoTermXIso₀, mapTwoTermXIso₁, F.map_comp,
    mapIso_hom, mapIso_inv]
  rfl

/-- Degree one is the last degree of the image of the two-term complex. -/
theorem mapTwoTerm_d_one (S : ShortComplex C) (k : ℤ) : (F.mapTwoTerm S).d 1 k = 0 := by
  change F.map (S.twoTermComplex.d 1 k) = 0
  rw [double_d_eq_zero₀ _ _ _ _ one_ne_zero, F.map_zero]

/-- The last term of a short complex as the cycles of degree one. -/
def twoTermCyclesIso (S : ShortComplex C) : F.obj S.X₃ ≅ (F.mapTwoTerm S).cycles 1 where
  hom := (F.mapTwoTerm S).liftCycles (F.mapTwoTermXIso₁ S).inv 2 (by simp)
    (by rw [mapTwoTerm_d_one, comp_zero])
  inv := (F.mapTwoTerm S).iCycles 1 ≫ (F.mapTwoTermXIso₁ S).hom
  hom_inv_id := by rw [HomologicalComplex.liftCycles_i_assoc, Iso.inv_hom_id]
  inv_hom_id := by
    rw [← cancel_mono ((F.mapTwoTerm S).iCycles 1), Category.assoc, HomologicalComplex.liftCycles_i, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]

/-- The last term of a short complex maps to the first homology of the image of its two-term
complex. -/
def twoTermClass (S : ShortComplex C) : F.obj S.X₃ ⟶ (F.mapTwoTerm S).homology 1 :=
  (F.twoTermCyclesIso S).hom ≫ (F.mapTwoTerm S).homologyπ 1

instance (S : ShortComplex C) : Epi (F.twoTermClass S) := by
  unfold twoTermClass; infer_instance

/-- The class map of a two-term complex is natural. -/
theorem twoTermClass_naturality {S T : ShortComplex C} (φ : S ⟶ T) :
    F.twoTermClass S ≫ HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map (ShortComplex.twoTermMap φ)) 1 =
      F.map φ.τ₃ ≫ F.twoTermClass T := by
  rw [twoTermClass, twoTermClass, Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [← cancel_mono ((F.mapTwoTerm T).iCycles 1)]
  simp only [twoTermCyclesIso, Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i_assoc]
  change F.map S.twoTermXIso₁.inv ≫ F.map ((ShortComplex.twoTermMap φ).f 1) =
    F.map φ.τ₃ ≫ F.map T.twoTermXIso₁.inv
  rw [← F.map_comp, ← F.map_comp, ShortComplex.twoTermMap, mkHomFromDouble_f₁]
  exact congrArg F.map (Iso.inv_hom_id_assoc _ _)

/-- The image of the second map comes before the class map. -/
theorem map_comp_twoTermCyclesIso (S : ShortComplex C) :
    F.map S.g ≫ (F.twoTermCyclesIso S).hom =
      (F.mapTwoTermXIso₀ S).inv ≫ (F.mapTwoTerm S).toCycles 0 1 := by
  rw [← cancel_mono ((F.mapTwoTerm S).iCycles 1), Category.assoc, Category.assoc, HomologicalComplex.toCycles_i,
    mapTwoTerm_d, Iso.inv_hom_id_assoc]
  exact congrArg (F.map S.g ≫ ·) ((F.mapTwoTerm S).liftCycles_i (F.mapTwoTermXIso₁ S).inv 2 (by simp)
    (by rw [mapTwoTerm_d_one, comp_zero]))

/-- Before the class map comes the image of the second map. -/
theorem map_comp_twoTermClass (S : ShortComplex C) : F.map S.g ≫ F.twoTermClass S = 0 := by
  rw [twoTermClass, reassoc_of% F.map_comp_twoTermCyclesIso, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

/-- The class map is exact after the image of the second map. -/
theorem exact_twoTermClass (S : ShortComplex C) :
    (ShortComplex.mk (F.map S.g) (F.twoTermClass S) (F.map_comp_twoTermClass S)).Exact := by
  refine ShortComplex.exact_of_iso (S₁ := ShortComplex.mk ((F.mapTwoTerm S).toCycles 0 1)
    ((F.mapTwoTerm S).homologyπ 1) (HomologicalComplex.toCycles_comp_homologyπ _ _ _))
    (ShortComplex.isoMk (F.mapTwoTermXIso₀ S) (F.twoTermCyclesIso S).symm (Iso.refl _) ?_ ?_)
    (ShortComplex.exact_of_g_is_cokernel _ ((F.mapTwoTerm S).homologyIsCokernel 0 1 (by simp)))
  · change (F.mapTwoTermXIso₀ S).hom ≫ F.map S.g = _ ≫ (F.twoTermCyclesIso S).inv
    rw [Iso.eq_comp_inv, Category.assoc, map_comp_twoTermCyclesIso, Iso.hom_inv_id_assoc]
  · simp [twoTermClass]

variable [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [EnoughInjectives C]

/-- The first derived functor. -/
abbrev firstDerived : C ⥤ D :=
  DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D 1

/-- The natural map from the homology of the image of a bounded below complex to the homology of
the right derived functor. -/
def homologyToRightDerived :
    CochainComplex.Plus.ι C ⋙ F.mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor D _ 1 ⟶
      HomotopyCategory.Plus.quotient C ⋙ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 1 :=
  whiskerLeft (CochainComplex.Plus.ι C ⋙ F.mapHomologicalComplex _)
      (isoWhiskerRight (DerivedCategory.quotientCompQhIso D)
          (DerivedCategory.homologyFunctor D 1) ≪≫
        DerivedCategory.homologyFunctorFactors D 1).inv ≫
    whiskerLeft (HomotopyCategory.Plus.quotient C)
      (whiskerRight F.rightDerivedFunctorPlusUnit (DerivedCategory.Plus.homologyFunctor D 1))

/-- The homology of the image of the two-term complex maps to the derived functor at it. -/
def twoTermToRightDerived (S : ShortComplex C) : (F.mapTwoTerm S).homology 1 ⟶
    (HomotopyCategory.Plus.quotient C ⋙ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D 1).obj S.twoTerm :=
  F.homologyToRightDerived.app S.twoTerm

/-- The map from the homology of the image of the two-term complex is natural. -/
theorem twoTermToRightDerived_naturality {S T : ShortComplex C} (φ : S ⟶ T) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex _).map (ShortComplex.twoTermMap φ)) 1 ≫
        F.twoTermToRightDerived T =
      F.twoTermToRightDerived S ≫ (HomotopyCategory.Plus.quotient C ⋙ DerivedCategory.Plus.Qh ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 1).map
          (ObjectProperty.homMk (ShortComplex.twoTermMap φ) : S.twoTerm ⟶ T.twoTerm) :=
  F.homologyToRightDerived.naturality
    (ObjectProperty.homMk (ShortComplex.twoTermMap φ) : S.twoTerm ⟶ T.twoTerm)

variable [PreservesFiniteLimits F] {F} {P : ObjectProperty C} (hP : IsAcyclicClass F P)

include hP in
/-- The unit is an isomorphism at a two-term complex of acyclic objects. -/
theorem isIso_twoTermToRightDerived {S : ShortComplex C} (h₂ : P S.X₂) (h₃ : P S.X₃) :
    IsIso (F.twoTermToRightDerived S) := by
  have := hP.isIso_rightDerivedFunctorPlusUnit_app S.twoTerm fun n ↦ by
    by_cases h0 : n = 0
    · subst h0
      exact hP.of_iso S.twoTermXIso₀.symm h₂
    by_cases h1 : n = 1
    · subst h1
      exact hP.of_iso S.twoTermXIso₁.symm h₃
    exact hP.of_isZero (isZero_double_X S.g ShortComplex.twoTerm_rel n h0 h1)
  change IsIso ((isoWhiskerRight (DerivedCategory.quotientCompQhIso D)
      (DerivedCategory.homologyFunctor D 1) ≪≫
        DerivedCategory.homologyFunctorFactors D 1).inv.app (F.mapTwoTerm S) ≫
    (DerivedCategory.Plus.homologyFunctor D 1).map
      (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj S.twoTerm)))
  exact IsIso.comp_isIso' inferInstance (Functor.map_isIso _ _)

omit [PreservesFiniteLimits F] [EnoughInjectives C] [HasDerivedCategory.{w₂} D] in
/-- The two-term resolution becomes an isomorphism in the derived category. -/
theorem isIso_Qh_map_toTwoTerm {S : ShortComplex C} (hS : S.ShortExact) :
    IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map
      (ObjectProperty.homMk S.toTwoTerm : singlePlus S.X₁ ⟶ S.twoTerm))) := by
  apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
  rw [HomotopyCategory.Plus.quasiIso_iff]
  have := ShortComplex.quasiIso_toTwoTerm hS
  intro i
  exact (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors C
    (ComplexShape.up ℤ) i) S.toTwoTerm).2
      ((quasiIsoAt_iff_isIso_homologyMap S.toTwoTerm i).1 inferInstance)

variable (F)

omit [PreservesFiniteLimits F] in
/-- The map of the first term into the derived two-term complex. -/
def toRightDerivedTwoTerm (S : ShortComplex C) : F.firstDerived.obj S.X₁ ⟶
    (HomotopyCategory.Plus.quotient C ⋙ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D 1).obj S.twoTerm :=
  (HomotopyCategory.Plus.quotient C ⋙ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D 1).map
      (ObjectProperty.homMk S.toTwoTerm : singlePlus S.X₁ ⟶ S.twoTerm)

variable {F}

omit [PreservesFiniteLimits F] in
/-- The map of the first term into the derived two-term complex is an isomorphism. -/
theorem isIso_toRightDerivedTwoTerm {S : ShortComplex C} (hS : S.ShortExact) :
    IsIso (F.toRightDerivedTwoTerm S) := by
  have := isIso_Qh_map_toTwoTerm (C := C) hS
  exact Functor.map_isIso (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 1)
    (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map
      (ObjectProperty.homMk S.toTwoTerm : singlePlus S.X₁ ⟶ S.twoTerm)))

omit [PreservesFiniteLimits F] in
/-- The map from the last term of a short exact sequence to the first derived functor at the
first. -/
def twoTermConnecting {S : ShortComplex C} (hS : S.ShortExact) :
    F.obj S.X₃ ⟶ F.firstDerived.obj S.X₁ :=
  haveI := isIso_toRightDerivedTwoTerm (F := F) hS
  F.twoTermClass S ≫ F.twoTermToRightDerived S ≫ CategoryTheory.inv (F.toRightDerivedTwoTerm S)

omit [PreservesFiniteLimits F] in
/-- Before the connecting map comes the image of the second map. -/
theorem map_comp_twoTermConnecting {S : ShortComplex C} (hS : S.ShortExact) :
    F.map S.g ≫ twoTermConnecting (F := F) hS = 0 := by
  rw [twoTermConnecting, reassoc_of% F.map_comp_twoTermClass S, zero_comp]

omit [PreservesFiniteLimits F] in
/-- The connecting map is natural. -/
theorem twoTermConnecting_naturality {S T : ShortComplex C} (φ : S ⟶ T) (hS : S.ShortExact)
    (hT : T.ShortExact) :
    twoTermConnecting (F := F) hS ≫ F.firstDerived.map φ.τ₁ =
      F.map φ.τ₃ ≫ twoTermConnecting hT := by
  have := isIso_toRightDerivedTwoTerm (F := F) hS
  have := isIso_toRightDerivedTwoTerm (F := F) hT
  let G := HomotopyCategory.Plus.quotient C ⋙ DerivedCategory.Plus.Qh ⋙
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 1
  let ψ : S.twoTerm ⟶ T.twoTerm := ObjectProperty.homMk (ShortComplex.twoTermMap φ)
  have h1 : F.firstDerived.map φ.τ₁ ≫ F.toRightDerivedTwoTerm T =
      F.toRightDerivedTwoTerm S ≫ G.map ψ := by
    change G.map (ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map φ.τ₁) :
      singlePlus S.X₁ ⟶ singlePlus T.X₁) ≫ G.map _ = G.map _ ≫ G.map ψ
    rw [← G.map_comp, ← G.map_comp]
    congr 1
    ext : 1
    exact ShortComplex.toTwoTerm_naturality φ
  have h2 : F.twoTermToRightDerived S ≫ G.map ψ = _ :=
    (F.twoTermToRightDerived_naturality φ).symm
  have h4 : CategoryTheory.inv (F.toRightDerivedTwoTerm S) ≫ F.firstDerived.map φ.τ₁ =
      G.map ψ ≫ CategoryTheory.inv (F.toRightDerivedTwoTerm T) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h1, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [twoTermConnecting, twoTermConnecting, Category.assoc, Category.assoc, h4,
    ← Category.assoc (F.twoTermToRightDerived S), h2, Category.assoc,
    ← Category.assoc (F.twoTermClass S), F.twoTermClass_naturality φ, Category.assoc]

include hP in
/-- The connecting map is exact after the image of the second map. -/
theorem exact_twoTermConnecting {S : ShortComplex C} (hS : S.ShortExact) (h₂ : P S.X₂)
    (h₃ : P S.X₃) : (ShortComplex.mk (F.map S.g) (twoTermConnecting hS)
      (map_comp_twoTermConnecting hS)).Exact := by
  have := isIso_toRightDerivedTwoTerm (F := F) hS
  have := isIso_twoTermToRightDerived hP h₂ h₃
  let e' : (ShortComplex.mk (F.map S.g) (F.twoTermClass S) (F.map_comp_twoTermClass S)) ≅
      ShortComplex.mk (F.map S.g) (twoTermConnecting hS) (map_comp_twoTermConnecting hS) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (asIso (F.twoTermToRightDerived S) ≪≫ (asIso (F.toRightDerivedTwoTerm S)).symm)
      (by simp) (by simp [twoTermConnecting])
  exact ShortComplex.exact_of_iso e' (F.exact_twoTermClass S)

include hP in
/-- The connecting map is an epimorphism. -/
theorem epi_twoTermConnecting {S : ShortComplex C} (hS : S.ShortExact) (h₂ : P S.X₂)
    (h₃ : P S.X₃) : Epi (twoTermConnecting (F := F) hS) := by
  have := isIso_toRightDerivedTwoTerm (F := F) hS
  have := isIso_twoTermToRightDerived hP h₂ h₃
  exact CategoryTheory.epi_comp' inferInstance
    (CategoryTheory.epi_comp' inferInstance inferInstance)

end Functor

end CategoryTheory

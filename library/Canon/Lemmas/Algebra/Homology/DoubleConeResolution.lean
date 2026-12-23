import Canon.Lemmas.ClassicalLanglands.CurveBridge.TwoTermResolution
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Resolutions of a two-term complex

For short exact sequences `E → A → B` and `E' → A' → B'` and a map `φ` between them, the complex
`E → E'` is quasi-isomorphic to the total complex `A → B ⊞ A' → B'`, a shift of the cone of
`φ`. Over modules the last cohomology of the image of this cone under an additive functor is the
cokernel of the two maps into the image of `B'`.

## Main results

* `CategoryTheory.ShortComplex.exists_quasiIso_double_shiftCone`: the quasi-isomorphism.
* `CategoryTheory.Functor.exists_cone_twoTermMap_equiv`: the last cohomology.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex CochainComplex

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

namespace ShortComplex

/-- The cone of a map of objects in degree zero, shifted once to the right. -/
abbrev shiftSingleCone {E E' : C} (f : E ⟶ E') : CochainComplex C ℤ :=
  (mappingCone ((CochainComplex.singleFunctor C 0).map f))⟦(-1 : ℤ)⟧

/-- A map of objects, as a complex in degrees `0` and `1`, is a shifted cone. -/
theorem exists_iso_double_shiftSingleCone {E E' : C} (f : E ⟶ E') :
    Nonempty (double f twoTerm_rel ≅ shiftSingleCone f) := by
  let ψ := (CochainComplex.singleFunctor C 0).map f
  let s : ((CochainComplex.singleFunctor C 0).obj E).X 0 ≅ E :=
    singleObjXSelf (ComplexShape.up ℤ) 0 E
  let s' : ((CochainComplex.singleFunctor C 0).obj E').X 0 ≅ E' :=
    singleObjXSelf (ComplexShape.up ℤ) 0 E'
  let x₀ : E ⟶ (mappingCone ψ).X (-1) := s.inv ≫ (mappingCone.inl ψ).v 0 (-1) (by simp)
  let x₁ : E' ⟶ (mappingCone ψ).X 0 := -(s'.inv ≫ (mappingCone.inr ψ).f 0)
  have hψ : ψ.f 0 = s.hom ≫ f ≫ s'.inv := single_map_f_self _ _ _
  have hcomm : x₀ ≫ ((-1 : ℤ).negOnePow • (mappingCone ψ).d (-1) 0) = f ≫ x₁ := by
    simp only [x₀, x₁]
    rw [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg,
      Preadditive.comp_neg, neg_inj, Category.assoc,
      mappingCone.inl_v_d ψ 0 (-1) 1 (by simp) (by simp),
      show ((CochainComplex.singleFunctor C 0).obj E).d 0 1 = 0 from
        single_obj_d (ComplexShape.up ℤ) 0 E 0 1,
      zero_comp, sub_zero, hψ]
    simp
  let h : double f twoTerm_rel ⟶ shiftSingleCone f := mkHomFromDouble twoTerm_rel zero_ne_one
    x₀ x₁ hcomm fun j hj => by
      obtain rfl : (1 : ℤ) + 1 = j := hj
      exact IsZero.eq_of_tgt ((mappingCone.isZero_X_iff ψ _).2
        ⟨isZero_single_obj_X _ _ _ _ (by simp), isZero_single_obj_X _ _ _ _ (by simp)⟩) _ _
  have hl : IsIso ((mappingCone.inl ψ).v 0 (-1) (by simp)) :=
    ⟨(mappingCone.fst ψ).1.v (-1) 0 (by simp), mappingCone.inl_v_fst_v _ _ _ _, by
      rw [mappingCone.ext_from_iff _ 0 (-1) (by simp)]
      exact ⟨by simp, IsZero.eq_of_src (isZero_single_obj_X _ _ _ _ (by simp)) _ _⟩⟩
  have hr : IsIso ((mappingCone.inr ψ).f 0) :=
    ⟨(mappingCone.snd ψ).v 0 0 (add_zero _), mappingCone.inr_f_snd_v _ _, by
      rw [mappingCone.ext_from_iff _ 1 0 (by simp)]
      exact ⟨IsZero.eq_of_src (isZero_single_obj_X _ _ _ _ (by simp)) _ _, by simp⟩⟩
  have hx₀ : IsIso x₀ := IsIso.comp_isIso' inferInstance hl
  have hx₁ : IsIso x₁ := by
    refine ⟨-inv (s'.inv ≫ (mappingCone.inr ψ).f 0), ?_, ?_⟩ <;> simp [x₁]
  have : ∀ i, IsIso (h.f i) := fun i => by
    by_cases h0 : i = 0
    · subst h0
      exact (mkHomFromDouble_f₀ (K := shiftSingleCone f) twoTerm_rel
        zero_ne_one x₀ x₁ hcomm _).symm ▸
        IsIso.comp_isIso' inferInstance hx₀
    by_cases h1 : i = 1
    · subst h1
      exact (mkHomFromDouble_f₁ (K := shiftSingleCone f) twoTerm_rel
        zero_ne_one x₀ x₁ hcomm _).symm ▸
        IsIso.comp_isIso' inferInstance hx₁
    exact ⟨0, IsZero.eq_of_src (isZero_double_X _ _ i h0 h1) _ _,
      IsZero.eq_of_src ((mappingCone.isZero_X_iff ψ _).2
        ⟨isZero_single_obj_X _ _ _ _ (show i + -1 + 1 ≠ 0 by omega),
          isZero_single_obj_X _ _ _ _ (show i + -1 ≠ 0 by omega)⟩) _ _⟩
  exact ⟨HomologicalComplex.Hom.isoOfComponents (fun i => asIso (h.f i))
    fun i j _ => h.comm i j⟩

/-- **A map of objects with short exact resolutions is quasi-isomorphic to the shifted cone of
the map of resolutions.** -/
theorem exists_quasiIso_double_shiftCone {S T : ShortComplex C} (φ : S ⟶ T) (hS : S.ShortExact)
    (hT : T.ShortExact) :
    ∃ a : double φ.τ₁ twoTerm_rel ⟶ (mappingCone (twoTermMap φ))⟦(-1 : ℤ)⟧,
      _root_.QuasiIso a := by
  obtain ⟨e⟩ := exists_iso_double_shiftSingleCone φ.τ₁
  have hnat := toTwoTerm_naturality φ
  let H := _root_.Homotopy.ofEq hnat
  have := quasiIso_toTwoTerm hS
  have := quasiIso_toTwoTerm hT
  have hc : _root_.QuasiIso (mappingCone.mapOfHomotopy H) := by
    rw [← mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff]
    let := HasDerivedCategory.standard C
    rw [← DerivedCategory.isIso_Qh_map_iff]
    exact Pretriangulated.isIso₃_of_isIso₁₂
      (DerivedCategory.Qh.mapTriangle.map (mappingCone.trianglehMapOfHomotopy H))
      (DerivedCategory.Qh.map_distinguished _
        (HomotopyCategory.mappingCone_triangleh_distinguished _))
      (DerivedCategory.Qh.map_distinguished _
        (HomotopyCategory.mappingCone_triangleh_distinguished _))
      (by
        change IsIso (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient C (.up ℤ)).map S.toTwoTerm))
        rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
          mem_quasiIso_iff]
        infer_instance)
      (by
        change IsIso (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient C (.up ℤ)).map T.toTwoTerm))
        rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
          mem_quasiIso_iff]
        infer_instance)
  refine ⟨e.hom ≫ (shiftFunctor _ (-1 : ℤ)).map (mappingCone.mapOfHomotopy H), ?_⟩
  have : _root_.QuasiIso ((shiftFunctor _ (-1 : ℤ)).map (mappingCone.mapOfHomotopy H)) :=
    (quasiIso_shift_iff _ _).2 hc
  infer_instance

end ShortComplex

namespace Functor

variable {R : Type*} [Ring R] (F : C ⥤ ModuleCat R) [F.Additive]

/-- **The last cohomology of the cone of a map of two-term complexes.** -/
theorem exists_cone_twoTermMap_equiv {S T : ShortComplex C} (φ : S ⟶ T) :
    Nonempty (((mappingCone ((F.mapHomologicalComplex _).map
        (ShortComplex.twoTermMap φ))).homology 1 : Type _) ≃ₗ[R]
      (F.obj T.X₃) ⧸ (LinearMap.range (F.map T.g).hom ⊔ LinearMap.range (F.map φ.τ₃).hom)) := by
  let ψ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (ShortComplex.twoTermMap φ)
  let M := mappingCone ψ
  let x : F.obj T.X₃ ⟶ M.X 1 := (F.mapTwoTermXIso₁ T).inv ≫ (mappingCone.inr ψ).f 1
  have hz : ∀ j, (1 : ℤ) < j → IsZero (M.X j) := fun j hj => (mappingCone.isZero_X_iff ψ j).2
    ⟨F.map_isZero (isZero_double_X _ _ _ (by omega) (by omega)),
      F.map_isZero (isZero_double_X _ _ _ (by omega) (by omega))⟩
  have hd : M.d 1 2 = 0 := (hz 2 (by omega)).eq_of_tgt _ _
  have hxiso : IsIso x := IsIso.comp_isIso' inferInstance
    ⟨(mappingCone.snd ψ).v 1 1 (add_zero _), mappingCone.inr_f_snd_v _ _, by
      rw [mappingCone.ext_from_iff _ 2 1 (by simp)]
      refine ⟨IsZero.eq_of_src (F.map_isZero (isZero_double_X _ _ _ (by omega) (by omega))) _ _, ?_⟩
      rw [← Category.assoc, mappingCone.inr_f_snd_v, Category.id_comp]
      exact (Category.comp_id _).symm⟩
  have hx : Function.Surjective x.hom := (ConcreteCategory.bijective_of_isIso x).2
  let p : F.obj T.X₃ ⟶ M.homology 1 := M.liftCycles x 2 (by simp) (by rw [hd, comp_zero]) ≫
    M.homologyπ 1
  have hp : Function.Surjective p.hom := fun z => by
    obtain ⟨c, rfl⟩ := ((ModuleCat.epi_iff_surjective (M.homologyπ 1)).1 inferInstance) z
    obtain ⟨t, ht⟩ := hx (M.iCycles 1 c)
    refine ⟨t, congrArg (M.homologyπ 1) ((ModuleCat.mono_iff_injective (M.iCycles 1)).1
      inferInstance ?_)⟩
    exact (ConcreteCategory.congr_hom
      (M.liftCycles_i x 2 (by simp) (by rw [hd, comp_zero])) t).trans
      ht
  have hker : LinearMap.ker p.hom =
      LinearMap.range (F.map T.g).hom ⊔ LinearMap.range (F.map φ.τ₃).hom := by
    have hxinj : Function.Injective x.hom := (ConcreteCategory.bijective_of_isIso x).1
    have h₁ : (mappingCone.inl ψ).v 1 0 (by simp) ≫ M.d 0 1 = (F.mapTwoTermXIso₁ S).hom ≫
        F.map φ.τ₃ ≫ x := by
      rw [mappingCone.inl_v_d ψ 1 0 2 (by simp) (by simp),
        F.mapTwoTerm_d_one, zero_comp, sub_zero]
      have hf : ψ.f 1 = (F.mapTwoTermXIso₁ S).hom ≫ F.map φ.τ₃ ≫ (F.mapTwoTermXIso₁ T).inv := by
        change F.map ((ShortComplex.twoTermMap φ).f 1) = _
        rw [ShortComplex.twoTermMap, mkHomFromDouble_f₁, F.map_comp, F.map_comp]
        rfl
      rw [hf, Category.assoc, Category.assoc]
    have h₂ : (mappingCone.inr ψ).f 0 ≫ M.d 0 1 = (F.mapTwoTermXIso₀ T).hom ≫ F.map T.g ≫ x := by
      rw [mappingCone.inr_f_d, F.mapTwoTerm_d, Category.assoc, Category.assoc]
    ext t
    rw [LinearMap.mem_ker, Submodule.mem_sup]
    constructor
    · intro h
      obtain ⟨m, hm⟩ : ∃ m, M.d 0 1 m = x t := by
        have hex := ShortComplex.exact_of_g_is_cokernel
          (ShortComplex.mk (M.toCycles 0 1) (M.homologyπ 1) (M.toCycles_comp_homologyπ 0 1))
          (M.homologyIsCokernel 0 1 (by simp))
        obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex
          (M.liftCycles x 2 (by simp) (by rw [hd, comp_zero]) t) h
        refine ⟨m, ?_⟩
        rw [← M.toCycles_i 0 1]
        exact (congrArg (M.iCycles 1) hm).trans
          (ConcreteCategory.congr_hom (M.liftCycles_i x 2 (by simp) (by rw [hd, comp_zero])) t)
      refine ⟨_, ⟨(F.mapTwoTermXIso₀ T).hom ((mappingCone.snd ψ).v 0 0 (add_zero _) m), rfl⟩, _,
        ⟨(F.mapTwoTermXIso₁ S).hom ((mappingCone.fst ψ).1.v 0 1 (by simp) m), rfl⟩, hxinj ?_⟩
      refine (x.hom.map_add _ _).trans ?_
      refine Eq.trans ?_ hm
      have hid := ConcreteCategory.congr_hom (mappingCone.id_X ψ 0 1 (by simp)) m
      have h₁' := ConcreteCategory.congr_hom h₁ ((mappingCone.fst ψ).1.v 0 1 (by simp) m)
      have h₂' := ConcreteCategory.congr_hom h₂ ((mappingCone.snd ψ).v 0 0 (add_zero _) m)
      simp only [ModuleCat.comp_apply] at h₁' h₂'
      simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_id, LinearMap.id_apply] at hid
      refine Eq.trans ?_ ((congrArg _ hid.symm).trans ((M.d 0 1).hom.map_add _ _)).symm
      exact (add_comm _ _).trans (congrArg₂ (· + ·) h₁'.symm h₂'.symm)
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have key : ∀ (A : ModuleCat R) (g : A ⟶ F.obj T.X₃) (g' : A ⟶ M.X 0),
          g' ≫ M.d 0 1 = g ≫ x → g ≫ p = 0 := fun A g g' h => by
        have hl : g ≫ M.liftCycles x 2 (by simp) (by rw [hd, comp_zero]) =
            g' ≫ M.toCycles 0 1 := by
          rw [← cancel_mono (M.iCycles 1)]
          simpa using h.symm
        simp only [p]
        rw [← Category.assoc, hl, Category.assoc, M.toCycles_comp_homologyπ, comp_zero]
      refine (p.hom.map_add _ _).trans ?_
      exact (congrArg₂ (· + ·)
        (ConcreteCategory.congr_hom (key _ _ ((F.mapTwoTermXIso₀ T).inv ≫
          (mappingCone.inr ψ).f 0) (by rw [Category.assoc, h₂, Iso.inv_hom_id_assoc])) a)
        (ConcreteCategory.congr_hom (key _ _ ((F.mapTwoTermXIso₁ S).inv ≫
          (mappingCone.inl ψ).v 1 0 (by simp))
            (by rw [Category.assoc, h₁, Iso.inv_hom_id_assoc])) b)).trans
        (add_zero 0)
  exact ⟨(LinearMap.quotKerEquivOfSurjective p.hom hp).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)⟩

end Functor

end CategoryTheory

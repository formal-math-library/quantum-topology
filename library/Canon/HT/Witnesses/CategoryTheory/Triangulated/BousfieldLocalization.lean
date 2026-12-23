import Canon.CategoryTheory.Triangulated.BousfieldLocalization
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.Injective.Extend

open CategoryTheory Limits

namespace HT.Witnesses.CategoryTheory.Triangulated.BousfieldLocalization

section General

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]

/-- An injective resolution `R` of `X`, viewed in the homotopy category as the quasi-isomorphism
`X[0] ⟶ R.cochainComplex`, is a Bousfield localization with respect to the acyclic complexes:
its cone is acyclic and its target, a bounded below complex of injectives, is K-injective. -/
theorem isBousfieldLocalization_injectiveResolution {X : 𝒜} (R : InjectiveResolution X) :
    (HomotopyCategory.subcategoryAcyclic 𝒜).IsBousfieldLocalization
      ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).map R.ι') where
  mem_trW := by
    rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
      HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  rightOrthogonal_target := by
    have := CochainComplex.isKInjective_of_injective R.cochainComplex 0
    exact CochainComplex.IsKInjective.rightOrthogonal _

end General

noncomputable section Integers

/-- The group `ℚ/ℤ`. -/
abbrev RatModInt : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

noncomputable instance : DivisibleBy ℚ ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℚ

noncomputable instance : DivisibleBy RatModInt ℤ := AddGroup.divisibleByIntOfDivisibleByNat _

/-- The objects of the resolution `ℚ ⟶ ℚ/ℤ ⟶ 0 ⟶ ⋯` of `ℤ`. -/
def ratResolutionX : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of ℚ
  | 1 => AddCommGrpCat.of RatModInt
  | _ + 2 => AddCommGrpCat.of PUnit

/-- The differentials of the resolution `ℚ ⟶ ℚ/ℤ ⟶ 0 ⟶ ⋯` of `ℤ`. -/
def ratResolutionD : ∀ n : ℕ, ratResolutionX n ⟶ ratResolutionX (n + 1)
  | 0 => AddCommGrpCat.ofHom (QuotientAddGroup.mk' _)
  | _ + 1 => 0

/-- The cochain complex `ℚ ⟶ ℚ/ℤ ⟶ 0 ⟶ ⋯` of abelian groups. -/
def ratResolutionCocomplex : CochainComplex AddCommGrpCat.{0} ℕ :=
  CochainComplex.of ratResolutionX ratResolutionD (fun n => by
    cases n <;> exact comp_zero)

instance (n : ℕ) : Injective (ratResolutionCocomplex.X n) := by
  match n with
  | 0 => exact AddCommGrpCat.injective_of_divisible ℚ
  | 1 => exact AddCommGrpCat.injective_of_divisible RatModInt
  | _ + 2 => exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)).injective

lemma intToRat_comp_ratResolutionD :
    AddCommGrpCat.ofHom (Int.castAddHom ℚ) ≫ ratResolutionD 0 = 0 := by
  ext
  change QuotientAddGroup.mk ((1 : ℤ) : ℚ) = (0 : RatModInt)
  rw [QuotientAddGroup.eq_zero_iff, Int.cast_one]
  exact AddSubgroup.mem_zmultiples 1

lemma ratResolutionCocomplex_d_zero_one : ratResolutionCocomplex.d 0 1 = ratResolutionD 0 :=
  CochainComplex.of_d ratResolutionX ratResolutionD 0

/-- The inclusion `ℤ ⟶ ℚ` as a map `ℤ[0] ⟶ (ℚ ⟶ ℚ/ℤ)`. -/
def ratResolutionι :
    (CochainComplex.single₀ AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ) ⟶
      ratResolutionCocomplex :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨AddCommGrpCat.ofHom (Int.castAddHom ℚ), by
    rw [ratResolutionCocomplex_d_zero_one]
    exact intToRat_comp_ratResolutionD⟩

/-- The injective resolution `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0` of the abelian group `ℤ`. -/
def ratResolution : InjectiveResolution (AddCommGrpCat.of ℤ) where
  cocomplex := ratResolutionCocomplex
  ι := ratResolutionι
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso
          (S₂ := ShortComplex.mk _ _ intToRat_comp_ratResolutionD) ?_).2 ⟨?_, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by erw [Category.id_comp]) (by dsimp; erw [Category.id_comp])
        · rw [ShortComplex.ab_exact_iff]
          intro x hx
          change QuotientAddGroup.mk x = (0 : RatModInt) at hx
          obtain ⟨k, hk⟩ :=
            AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff x).1 hx)
          refine ⟨k, ?_⟩
          change ((k : ℤ) : ℚ) = x
          rw [← hk, zsmul_eq_mul, mul_one]
        · rw [AddCommGrpCat.mono_iff_injective]
          intro a b hab
          exact Int.cast_injective (α := ℚ) hab
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · cases n with
        | zero =>
          rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
            ShortComplex.ab_exact_iff]
          intro x _
          obtain ⟨y, hy⟩ :=
            QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ)) x
          refine ⟨y, ?_⟩
          change (ratResolutionCocomplex.d 0 1).hom y = x
          rw [ratResolutionCocomplex_d_zero_one, ← hy]
          rfl
        | succ n =>
          rw [HomologicalComplex.exactAt_iff]
          exact ShortComplex.exact_of_isZero_X₂ _
            (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit))
      · apply CochainComplex.exactAt_succ_single_obj⟩

/-- Nondegeneracy: the target `ℚ ⟶ ℚ/ℤ` of the resolution is not a zero object of `K(Ab)`,
since its `H⁰` is `ℤ`. -/
theorem not_isZero_ratResolution_cochainComplex :
    ¬ IsZero ((HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).obj
      ratResolution.cochainComplex) := by
  intro h
  have h₀ : IsZero (ratResolution.cochainComplex.homology 0) :=
    ((HomotopyCategory.homologyFunctorFactors _ _ 0).app _).isZero_iff.1
      ((HomotopyCategory.homologyFunctor _ _ 0).map_isZero h)
  have hℤ : IsZero (AddCommGrpCat.of ℤ) :=
    ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).symm ≪≫
      isoOfQuasiIsoAt ratResolution.ι' 0).isZero_iff.2 h₀
  have := AddCommGrpCat.subsingleton_of_isZero hℤ
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- **Model.** The injective resolution `ℤ ⟶ (ℚ ⟶ ℚ/ℤ)` is the Bousfield localization of
`ℤ[0]` in the homotopy category `K(Ab)` with respect to the acyclic complexes (a K-injective
resolution, Spaltenstein). -/
theorem isBousfieldLocalization_intRatResolution :
    (HomotopyCategory.subcategoryAcyclic AddCommGrpCat.{0}).IsBousfieldLocalization
      ((HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).map ratResolution.ι') :=
  isBousfieldLocalization_injectiveResolution ratResolution

end Integers

end HT.Witnesses.CategoryTheory.Triangulated.BousfieldLocalization


import Canon.Algebra.Homology.DegreewiseSplit
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Data.ZMod.Basic

universe v u

open CategoryTheory Limits ZeroObject

namespace HomologicalComplex

section General

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V] {ι : Type*} {c : ComplexShape ι}

/-- An r-cofibration is a monomorphism of complexes. -/
theorem mono_of_degreewiseSplitMonomorphisms {K L : HomologicalComplex V c} {f : K ⟶ L}
    (hf : degreewiseSplitMonomorphisms V c f) : Mono f :=
  mono_of_mono_f f fun i => by have := hf i; infer_instance

/-- An r-fibration is an epimorphism of complexes. -/
theorem epi_of_degreewiseSplitEpimorphisms {K L : HomologicalComplex V c} {f : K ⟶ L}
    (hf : degreewiseSplitEpimorphisms V c f) : Epi f :=
  epi_of_epi_f f fun i => by have := hf i; infer_instance

/-- Degenerate case: every map out of a zero complex is an r-cofibration. -/
theorem degreewiseSplitMonomorphisms_of_isZero_src {K L : HomologicalComplex V c} (hK : IsZero K)
    (f : K ⟶ L) : degreewiseSplitMonomorphisms V c f :=
  fun i => IsSplitMono.mk' ⟨0, ((eval V c i).map_isZero hK).eq_of_src _ _⟩

/-- Degenerate case: every map into a zero complex is an r-fibration. -/
theorem degreewiseSplitEpimorphisms_of_isZero_tgt {K L : HomologicalComplex V c} (hL : IsZero L)
    (f : K ⟶ L) : degreewiseSplitEpimorphisms V c f :=
  fun i => IsSplitEpi.mk' ⟨0, ((eval V c i).map_isZero hL).eq_of_tgt _ _⟩

end General

section ShortComplex

variable {V : Type u} [Category.{v} V] {ι : Type*} {c : ComplexShape ι}

/-- In an `R`-split short exact sequence `X ⟶ Y ⟶ Z` of complexes, `X ⟶ Y` is an
r-cofibration and `Y ⟶ Z` is an r-fibration. -/
theorem degreewiseSplit_f_g [Preadditive V] {S : ShortComplex (HomologicalComplex V c)}
    (hS : S.IsDegreewiseSplit) :
    degreewiseSplitMonomorphisms V c S.f ∧ degreewiseSplitEpimorphisms V c S.g :=
  ⟨fun i => (hS i).some.isSplitMono_f, fun i => (hS i).some.isSplitEpi_g⟩

/-- An `R`-split short complex of complexes is short exact. -/
theorem shortExact_of_isDegreewiseSplit [Abelian V] {S : ShortComplex (HomologicalComplex V c)}
    (hS : S.IsDegreewiseSplit) : S.ShortExact :=
  shortExact_of_degreewise_shortExact S fun i => (hS i).some.shortExact

end ShortComplex

namespace DegreewiseSplitExamples

/-- Any map out of a zero object is a split monomorphism. -/
theorem isSplitMono_of_isZero {C : Type*} [Category C] [HasZeroMorphisms C] {X Y : C}
    (hX : IsZero X) (f : X ⟶ Y) : IsSplitMono f :=
  IsSplitMono.mk' ⟨0, hX.eq_of_src _ _⟩

/-- Any map into a zero object is a split epimorphism. -/
theorem isSplitEpi_of_isZero {C : Type*} [Category C] [HasZeroMorphisms C] {X Y : C}
    (hY : IsZero Y) (f : X ⟶ Y) : IsSplitEpi f :=
  IsSplitEpi.mk' ⟨0, hY.eq_of_tgt _ _⟩

/-- Any map between zero objects is an isomorphism. -/
theorem isIso_of_isZero {C : Type*} [Category C] [HasZeroMorphisms C] {X Y : C}
    (hX : IsZero X) (hY : IsZero Y) (f : X ⟶ Y) : IsIso f :=
  ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩⟩

/-- A map whose conjugate by isomorphisms is a split monomorphism is one. -/
theorem isSplitMono_of_conj {C : Type*} [Category C] {X Y X' Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (g : X' ⟶ Y') (h : IsSplitMono (e.hom ≫ g ≫ e'.inv)) : IsSplitMono g := by
  have : IsSplitMono (e.inv ≫ (e.hom ≫ g ≫ e'.inv) ≫ e'.hom) := inferInstance
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using this

/-- A map whose conjugate by isomorphisms is a split epimorphism is one. -/
theorem isSplitEpi_of_conj {C : Type*} [Category C] {X Y X' Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (g : X' ⟶ Y') (h : IsSplitEpi (e.hom ≫ g ≫ e'.inv)) : IsSplitEpi g := by
  have : IsSplitEpi (e.inv ≫ (e.hom ≫ g ≫ e'.inv) ≫ e'.hom) := inferInstance
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using this

/-- `ℤ` as a module over itself. -/
abbrev intMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- `ℤ/2` as a `ℤ`-module. -/
abbrev zmod2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- `ℤ` is not the zero module. -/
theorem not_isZero_intMod : ¬ IsZero intMod := fun h => by
  have := congrArg (fun g : intMod ⟶ intMod => g.hom (1 : ℤ)) ((IsZero.iff_id_eq_zero _).mp h)
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero,
    LinearMap.zero_apply, one_ne_zero] at this

/-- In chain complexes the differential goes from degree `1` to degree `0`. -/
theorem rel_one_zero : (ComplexShape.down ℤ).Rel 1 0 := by
  simp only [ComplexShape.down_Rel, zero_add]

/-- The sphere `S⁰ = ℤ[0]`. -/
noncomputable abbrev sphere0 : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  double (0 : (0 : ModuleCat.{0} ℤ) ⟶ intMod) rel_one_zero

/-- The disk `D¹ = (ℤ --𝟙--> ℤ)` in degrees `1, 0`. -/
noncomputable abbrev disk1 : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  double (𝟙 intMod) rel_one_zero

/-- The sphere `S¹ = ℤ[1]`. -/
noncomputable abbrev sphere1 : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  double (0 : intMod ⟶ 0) rel_one_zero

/-- The complex `(ℤ/2)[1]`. -/
noncomputable abbrev sphere1Mod2 : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  double (0 : zmod2 ⟶ 0) rel_one_zero

/-- `S⁰` vanishes outside degree `0`. -/
theorem isZero_sphere0_X {k : ℤ} (hk : k ≠ 0) : IsZero (sphere0.X k) := by
  by_cases h1 : k = 1
  · subst h1
    exact (Limits.isZero_zero _).of_iso (doubleXIso₀ _ _)
  · exact isZero_double_X _ _ k h1 hk

/-- A complex `X[1]` built as `double (0 : X ⟶ 0)` vanishes outside degree `1`. -/
theorem isZero_double_zero_X (X : ModuleCat.{0} ℤ) {k : ℤ} (hk : k ≠ 1) :
    IsZero ((double (0 : X ⟶ 0) rel_one_zero).X k) := by
  by_cases h0 : k = 0
  · subst h0
    exact (Limits.isZero_zero _).of_iso (doubleXIso₁ _ _ one_ne_zero)
  · exact isZero_double_X _ _ k hk h0

/-- The inclusion `S⁰ ⟶ D¹` of the sphere as the bottom of the disk. -/
noncomputable def sphereToDisk : sphere0 ⟶ disk1 :=
  mkHomFromDouble rel_one_zero one_ne_zero 0
    (doubleXIso₁ (𝟙 intMod) rel_one_zero one_ne_zero).inv (by simp only [zero_comp])
    (fun k _ => by rw [double_d_eq_zero₀ (𝟙 intMod) rel_one_zero 0 k zero_ne_one, comp_zero])

/-- The projection `D¹ ⟶ S¹` of the disk onto its top cell. -/
noncomputable def diskToSphere : disk1 ⟶ sphere1 :=
  mkHomFromDouble rel_one_zero one_ne_zero (doubleXIso₀ (0 : intMod ⟶ 0) rel_one_zero).inv 0
    (by rw [double_d (0 : intMod ⟶ 0) rel_one_zero one_ne_zero]; simp only [zero_comp, comp_zero])
    (fun _ _ => zero_comp)

/-- Multiplication by `2` on `ℤ`. -/
noncomputable abbrev timesTwo : intMod ⟶ intMod := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)

/-- Multiplication by `2` on `S⁰ = ℤ[0]`. -/
noncomputable def sphere0Two : sphere0 ⟶ sphere0 :=
  mkHomFromDouble rel_one_zero one_ne_zero 0
    (timesTwo ≫ (doubleXIso₁ (0 : (0 : ModuleCat.{0} ℤ) ⟶ intMod) rel_one_zero one_ne_zero).inv)
    (by simp only [zero_comp])
    (fun k _ => by
      rw [double_d_eq_zero₀ (0 : (0 : ModuleCat.{0} ℤ) ⟶ intMod) rel_one_zero 0 k zero_ne_one,
        comp_zero])

/-- Reduction modulo `2`, `ℤ → ℤ/2`. -/
def reduceMod2 : ℤ →ₗ[ℤ] ZMod 2 where
  toFun n := n
  map_add' := Int.cast_add
  map_smul' r n := by
    simp only [Int.cast_mul, eq_intCast, Int.cast_eq, zsmul_eq_mul]

/-- Reduction modulo `2` on `S¹`, `ℤ[1] ⟶ (ℤ/2)[1]`. -/
noncomputable def sphere1Reduce : sphere1 ⟶ sphere1Mod2 :=
  mkHomFromDouble rel_one_zero one_ne_zero
    (ModuleCat.ofHom reduceMod2 ≫ (doubleXIso₀ (0 : zmod2 ⟶ 0) rel_one_zero).inv) 0
    (by rw [double_d (0 : zmod2 ⟶ 0) rel_one_zero one_ne_zero]; simp only [zero_comp, comp_zero])
    (fun _ _ => zero_comp)

/-- The cofiber sequence `S⁰ ⟶ D¹ ⟶ S¹`. -/
noncomputable def cofiberSeq : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℤ) :=
  ShortComplex.mk sphereToDisk diskToSphere (by
    refine hom_ext _ _ fun n => ?_
    by_cases hn : n = 0
    · subst hn
      exact (isZero_double_zero_X intMod zero_ne_one).eq_of_tgt _ _
    · exact (isZero_sphere0_X hn).eq_of_src _ _)

/-- The inclusion `S⁰ ⟶ D¹` is an r-cofibration, although it has no retraction as a map of
complexes (the retractions in each degree do not commute with the differential). -/
theorem degreewiseSplitMonomorphisms_sphereToDisk :
    degreewiseSplitMonomorphisms _ _ sphereToDisk ∧ ¬ IsSplitMono sphereToDisk := by
  refine ⟨fun n => ?_, fun _ => ?_⟩
  · by_cases hn : n = 0
    · subst hn
      rw [sphereToDisk, mkHomFromDouble_f₁]
      infer_instance
    · exact isSplitMono_of_isZero (isZero_sphere0_X hn) _
  · have hid := IsSplitMono.id sphereToDisk
    have hc := (retraction sphereToDisk).comm 1 0
    rw [double_d (0 : (0 : ModuleCat.{0} ℤ) ⟶ intMod) rel_one_zero one_ne_zero,
      double_d (𝟙 intMod) rel_one_zero one_ne_zero] at hc
    have h0 : (retraction sphereToDisk).f 0 = 0 :=
      (cancel_epi ((doubleXIso₀ (𝟙 intMod) rel_one_zero).hom ≫ 𝟙 intMod ≫
        (doubleXIso₁ (𝟙 intMod) rel_one_zero one_ne_zero).inv)).1 (by
          rw [← hc]; simp only [zero_comp, comp_zero, Category.id_comp])
    have h1 := congr_hom hid 0
    rw [comp_f, h0, comp_zero, id_f] at h1
    exact not_isZero_intMod (((IsZero.iff_id_eq_zero _).mpr h1.symm).of_iso
      (doubleXIso₁ (0 : (0 : ModuleCat.{0} ℤ) ⟶ intMod) rel_one_zero one_ne_zero).symm)

/-- Multiplication by `2` on `ℤ[0]` is a degreewise monomorphism (a cofibration of the
injective model structure) but not an r-cofibration. -/
theorem not_degreewiseSplitMonomorphisms_sphere0Two :
    (∀ n, Mono (sphere0Two.f n)) ∧ ¬ degreewiseSplitMonomorphisms _ _ sphere0Two := by
  refine ⟨fun n => ?_, fun h => ?_⟩
  · by_cases hn : n = 0
    · subst hn
      rw [sphere0Two, mkHomFromDouble_f₁]
      have : Mono timesTwo := by
        rw [ModuleCat.mono_iff_injective]
        intro a b hab
        simp only [ConcreteCategory.hom_ofHom, zsmul_eq_mul, Int.cast_ofNat,
          Module.End.mul_apply, LinearMap.id_coe, id_eq, Module.End.ofNat_apply, Int.nsmul_eq_mul,
          Nat.cast_ofNat, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at hab
        omega
      infer_instance
    · exact ⟨fun _ _ _ => (isZero_sphere0_X hn).eq_of_tgt _ _⟩
  · have h0 := h 0
    rw [sphere0Two, mkHomFromDouble_f₁] at h0
    have := isSplitMono_of_conj _ _ _ h0
    have h1 := congrArg (fun φ : intMod ⟶ intMod => φ.hom 1) (IsSplitMono.id timesTwo)
    have h2 := map_smul (retraction timesTwo).hom (2 : ℤ) (1 : ℤ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.smul_apply, LinearMap.id_apply, ModuleCat.hom_id] at h1
    rw [h2, smul_eq_mul] at h1
    omega

/-- The projection `D¹ ⟶ S¹` is an r-fibration, although it has no section as a map of
complexes. -/
theorem degreewiseSplitEpimorphisms_diskToSphere :
    degreewiseSplitEpimorphisms _ _ diskToSphere ∧ ¬ IsSplitEpi diskToSphere := by
  refine ⟨fun n => ?_, fun _ => ?_⟩
  · by_cases hn : n = 1
    · subst hn
      rw [diskToSphere, mkHomFromDouble_f₀]
      infer_instance
    · exact isSplitEpi_of_isZero (isZero_double_zero_X intMod hn) _
  · have hid := IsSplitEpi.id diskToSphere
    have hc := (section_ diskToSphere).comm 1 0
    rw [double_d (𝟙 intMod) rel_one_zero one_ne_zero,
      double_d (0 : intMod ⟶ 0) rel_one_zero one_ne_zero] at hc
    have h1 : (section_ diskToSphere).f 1 = 0 :=
      (cancel_mono ((doubleXIso₀ (𝟙 intMod) rel_one_zero).hom ≫ 𝟙 intMod ≫
        (doubleXIso₁ (𝟙 intMod) rel_one_zero one_ne_zero).inv)).1 (by
          rw [hc]; simp only [zero_comp, comp_zero, Category.id_comp])
    have h2 := congr_hom hid 1
    rw [comp_f, h1, zero_comp, id_f] at h2
    exact not_isZero_intMod (((IsZero.iff_id_eq_zero _).mpr h2.symm).of_iso
      (doubleXIso₀ (0 : intMod ⟶ 0) rel_one_zero).symm)

/-- Reduction modulo `2` on `ℤ[1]` is a degreewise epimorphism (a fibration of the projective
model structure) but not an r-fibration. -/
theorem not_degreewiseSplitEpimorphisms_sphere1Reduce :
    (∀ n, Epi (sphere1Reduce.f n)) ∧ ¬ degreewiseSplitEpimorphisms _ _ sphere1Reduce := by
  refine ⟨fun n => ?_, fun h => ?_⟩
  · by_cases hn : n = 1
    · subst hn
      rw [sphere1Reduce, mkHomFromDouble_f₀]
      have : Epi (ModuleCat.ofHom reduceMod2) := by
        rw [ModuleCat.epi_iff_surjective]
        intro x
        obtain ⟨m, hm⟩ := ZMod.intCast_surjective (n := 2) x
        exact ⟨m, hm⟩
      infer_instance
    · exact ⟨fun _ _ _ => (isZero_double_zero_X zmod2 hn).eq_of_src _ _⟩
  · have h1 := h 1
    rw [sphere1Reduce, mkHomFromDouble_f₀] at h1
    have := isSplitEpi_of_conj _ _ _ h1
    have e1 := congrArg (fun φ : zmod2 ⟶ zmod2 => φ.hom 1)
      (IsSplitEpi.id (ModuleCat.ofHom reduceMod2))
    have e2 := map_smul (section_ (ModuleCat.ofHom reduceMod2)).hom (2 : ℤ) (1 : ZMod 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_id,
      LinearMap.id_apply] at e1
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [two_smul, two_smul, h11, map_zero] at e2
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (section_ (ModuleCat.ofHom reduceMod2)).hom 1 = t := ⟨_, rfl⟩
    rw [ht] at e1 e2
    have e3 : (0 : ℤ) = t + t := e2
    rw [show t = 0 by omega, map_zero] at e1
    exact absurd e1 (by decide)

/-- The cofiber sequence `S⁰ ⟶ D¹ ⟶ S¹` is `R`-split but does not split as a sequence of
complexes. -/
theorem isDegreewiseSplit_cofiberSeq :
    cofiberSeq.IsDegreewiseSplit ∧ IsEmpty cofiberSeq.Splitting := by
  refine ⟨fun n => ?_, ⟨fun s => degreewiseSplitMonomorphisms_sphereToDisk.2 s.isSplitMono_f⟩⟩
  by_cases h0 : n = 0
  · subst h0
    refine ⟨ShortComplex.Splitting.ofIsIsoOfIsZero _ ?_ (isZero_double_zero_X intMod zero_ne_one)⟩
    change IsIso (sphereToDisk.f 0)
    rw [sphereToDisk, mkHomFromDouble_f₁]
    infer_instance
  · refine ⟨ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_sphere0_X h0) ?_⟩
    change IsIso (diskToSphere.f n)
    by_cases h1 : n = 1
    · subst h1
      rw [diskToSphere, mkHomFromDouble_f₀]
      infer_instance
    · exact isIso_of_isZero (isZero_double_X _ _ n h1 h0) (isZero_double_zero_X intMod h1) _

end DegreewiseSplitExamples

end HomologicalComplex

import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Groups
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.FlasqueDirectImage
import Canon.Lemmas.LanglandsStatement.Semipurity.FreeOnOpen
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Modules adapted to sections over an open

For a sheaf of rings `R` on a space and an open `U`, the `R`-modules `N` with
`Ext^q(R|_U, N) = 0` for `q > 0` form a class adapted to sections over `U`. Flasque modules belong
to it, and so does the restriction to `R` of an `O_X`-module acyclic on `U` for any map
`R ⟶ O_X`, such as the inclusion of the functions pulled back from a base.

## Main results

* `ClassicalLanglands.isAcyclicClass_sectionsAt`: the adapted class.
* `ClassicalLanglands.isSectionsAcyclic_restrictScalars`: acyclic `O_X`-modules belong to it.
-/

universe u

open CategoryTheory Limits Abelian Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands

section Space

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)]

/-- The module has no higher extensions by the free module on `U`. -/
def IsSectionsAcyclic (U : Opens X) : ObjectProperty (SheafOfModules.{u} R) :=
  fun N ↦ ∀ n, Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) N (n + 1))

/-- Sections over `U` lift along an epimorphism whose kernel has no first extension. -/
theorem sectionsAt_map_surjective {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
    {U : Opens X} [Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) S.X₁ 1)] :
    Function.Surjective ((sectionsAt U).map S.g) := by
  intro s
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ hS
    (Ext.mk₀ ((SheafOfModules.freeOnEquiv U S.X₃).symm s)) (zero_add 1) (Subsingleton.elim _ _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Ext.mk₀_comp_mk₀] at hx
  refine ⟨SheafOfModules.freeOnEquiv U S.X₂ g, ?_⟩
  have h := congrArg (SheafOfModules.freeOnEquiv U S.X₃) ((Ext.mk₀_bijective _ _).1 hx)
  exact ((SheafOfModules.freeOnEquiv_comp g S.g).symm.trans h).trans
    ((SheafOfModules.freeOnEquiv U S.X₃).apply_symm_apply s)

/-- A class of degree one vanishes if it comes from a section that lifts. -/
theorem subsingleton_ext_one_of_surjective {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact) {U : Opens X}
    [Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) S.X₂ 1)]
    (hsurj : Function.Surjective ((sectionsAt U).map S.g)) :
    Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) S.X₁ 1) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS α (Subsingleton.elim _ _) (zero_add 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
  obtain ⟨t, ht⟩ := hsurj (SheafOfModules.freeOnEquiv U S.X₃ f)
  have hf : (SheafOfModules.freeOnEquiv U S.X₂).symm t ≫ S.g = f :=
    (SheafOfModules.freeOnEquiv U S.X₃).injective <|
      (SheafOfModules.freeOnEquiv_comp _ _).trans ((congrArg (S.g.val.app (op U))
        ((SheafOfModules.freeOnEquiv U S.X₂).apply_symm_apply t)).trans ht)
  rw [← hf, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega),
    hS.comp_extClass, Ext.comp_zero]

/-- Higher extensions of the first term vanish with those of the other two. -/
theorem subsingleton_ext_succ_succ {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact) {U : Opens X} {n : ℕ}
    [Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) S.X₂ (n + 1 + 1))]
    [Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) S.X₃ (n + 1))] :
    Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) S.X₁ (n + 1 + 1)) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS α (Subsingleton.elim _ _) rfl
  rw [Subsingleton.elim β 0, Ext.zero_comp]

variable [EnoughInjectives (SheafOfModules.{u} R)]

/-- Flasque modules have no higher extensions by free modules on opens. -/
theorem isSectionsAcyclic_of_isFlasqueModule {N : SheafOfModules.{u} R} (hN : IsFlasqueModule N)
    (U : Opens X) : IsSectionsAcyclic U N := by
  intro n
  induction n generalizing N with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have : Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) S.X₂ 1) :=
      subsingleton_of_forall_eq 0 fun α ↦ α.eq_zero_of_injective
    have : TopCat.Sheaf.IsFlasque (S.map (SheafOfModules.toSheaf R)).X₁ := hN.isFlasque_toSheaf
    exact subsingleton_ext_one_of_surjective hS ((AddCommGrpCat.epi_iff_surjective _).1
      (TopCat.Sheaf.IsFlasque.epi_of_shortExact (shortExact_map_toSheaf hS) (U := U)))
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have hJ : IsFlasqueModule (Injective.under N) := fun _ _ h ↦
      Scheme.Modules.surjective_map_of_injective (Injective.under N) (homOfLE h)
    have : Subsingleton (Ext.{u} (SheafOfModules.freeOn R U) S.X₂ (n + 1 + 1)) :=
      subsingleton_of_forall_eq 0 fun α ↦ α.eq_zero_of_injective
    have hS' := shortExact_map_toSheaf hS
    have : TopCat.Sheaf.IsFlasque (S.map (SheafOfModules.toSheaf R)).X₁ := hN.isFlasque_toSheaf
    have : TopCat.Sheaf.IsFlasque (S.map (SheafOfModules.toSheaf R)).X₂ := hJ.isFlasque_toSheaf
    have := ih (N := S.X₃)
      (.of_toSheaf (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS'))
    exact subsingleton_ext_succ_succ hS

omit [EnoughInjectives (SheafOfModules.{u} R)] in
/-- **The class of modules without higher extensions is adapted to sections.** -/
theorem isAcyclicClass_sectionsAt (U : Opens X) :
    (sectionsAt (R := R) U).IsAcyclicClass (IsSectionsAcyclic U) where
  of_isZero {M} hM n := subsingleton_of_forall_eq 0 fun α ↦ by
    rw [← Ext.comp_mk₀_id α, hM.eq_of_src (𝟙 M) 0, Ext.mk₀_zero, Ext.comp_zero]
  of_injective I _ n := subsingleton_of_forall_eq 0 fun α ↦ α.eq_zero_of_injective
  of_iso {M N} e h n := subsingleton_of_forall_eq 0 fun α ↦ by
    have := h n
    rw [← Ext.comp_mk₀_id α, ← e.inv_hom_id, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, Subsingleton.elim (α.comp _ _) 0, Ext.zero_comp]
  biprod {M N} hM hN n := subsingleton_of_forall_eq 0 fun α ↦ by
    have := hM n
    have := hN n
    rw [← Ext.comp_mk₀_id α, ← biprod.total, Ext.mk₀_add, Ext.comp_add, ← Ext.mk₀_comp_mk₀,
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
      ← Ext.comp_assoc_of_second_deg_zero, Subsingleton.elim (α.comp (Ext.mk₀ biprod.fst) _) 0,
      Subsingleton.elim (α.comp (Ext.mk₀ biprod.snd) _) 0, Ext.zero_comp, Ext.zero_comp, add_zero]
  epi_map {S} hS h := by
    have := h 0
    exact (AddCommGrpCat.epi_iff_surjective _).2 (sectionsAt_map_surjective hS)
  of_shortExact {S} hS h₁ h₂ n := subsingleton_of_forall_eq 0 fun α ↦ by
    have := h₁ (n + 1)
    have := h₂ n
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS α rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim β 0, Ext.zero_comp]

end Space

variable {X : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (θ : R ⟶ X.ringCatSheaf)

/-- Restriction of scalars from `O_X`. -/
abbrev fromModules : X.Modules ⥤ SheafOfModules.{u} R :=
  SheafOfModules.restrictScalars.{u} θ

instance : (fromModules θ).Additive where
  map_add := rfl

/-- Restriction of scalars from `O_X` keeps short exact sequences short exact. -/
theorem shortExact_map_restrictScalars_of_ringCatSheaf {S : ShortComplex X.Modules}
    (hS : S.ShortExact) : (S.map (fromModules θ)).ShortExact := by
  have h : ((S.map (fromModules θ)).map
      (SheafOfModules.toSheaf.{u} R)).ShortExact :=
    Scheme.Modules.shortExact_map_toAbSheaf hS
  exact
    { exact := (SheafOfModules.toSheaf.{u} R).reflects_exact_of_faithful _ h.exact
      mono_f := (SheafOfModules.toSheaf.{u} R).mono_of_mono_map h.mono_f
      epi_g := (SheafOfModules.toSheaf.{u} R).epi_of_epi_map h.epi_g }

/-- **The restriction of an acyclic `O_X`-module has no higher extensions.** -/
theorem isSectionsAcyclic_restrictScalars [HasExt.{u} (SheafOfModules.{u} R)]
    [EnoughInjectives (SheafOfModules.{u} R)] {M : X.Modules} {U : X.Opens}
    (hM : M.IsAcyclicOn U) :
    IsSectionsAcyclic U ((fromModules θ).obj M) := by
  let G := fromModules θ
  have hI (M : X.Modules) : IsSectionsAcyclic U (G.obj (Injective.under M)) :=
    isSectionsAcyclic_of_isFlasqueModule (R := R) (N := G.obj (Injective.under M))
      (fun _ _ h ↦ Scheme.Modules.isFlasque_of_injective (Injective.under M) h) U
  intro n
  induction n generalizing M with
  | zero =>
    have hS := Scheme.Modules.injectiveEmbedding_shortExact M
    have : Subsingleton (Ext.{u} (SheafOfModules.freeOn R U)
        ((Scheme.Modules.injectiveEmbedding M).map G).X₂ 1) := hI M 0
    exact subsingleton_ext_one_of_surjective
      (shortExact_map_restrictScalars_of_ringCatSheaf θ hS)
      (Scheme.Modules.app_surjective_of_openCohomology_eq_zero hS (hM 0))
  | succ n ih =>
    have hS := Scheme.Modules.injectiveEmbedding_shortExact M
    have : Subsingleton (Ext.{u} (SheafOfModules.freeOn R U)
        ((Scheme.Modules.injectiveEmbedding M).map G).X₂ (n + 1 + 1)) := hI M (n + 1)
    have : Subsingleton (Ext.{u} (SheafOfModules.freeOn R U)
        ((Scheme.Modules.injectiveEmbedding M).map G).X₃ (n + 1)) :=
      ih (Scheme.Modules.isAcyclicOn_of_shortExact hS hM
        (Scheme.Modules.isAcyclicOn_of_injective _ U))
    exact subsingleton_ext_succ_succ (shortExact_map_restrictScalars_of_ringCatSheaf θ hS)

end ClassicalLanglands

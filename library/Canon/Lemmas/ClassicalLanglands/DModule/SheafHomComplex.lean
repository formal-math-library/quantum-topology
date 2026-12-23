/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Sheaves of homomorphisms into a K-injective complex and quasi-isomorphisms

If the restriction of scalars of `I` is K-injective, the complex of sheaves of homomorphisms into
`I` takes quasi-isomorphisms to quasi-isomorphisms.

## Main results

* `ClassicalLanglands.SheafHomComplex.quasiIso_complexMap`.
-/

noncomputable section

universe v u

open CategoryTheory Limits TopologicalSpace Opposite LanglandsStatement

namespace CategoryTheory.ShortComplex

/-- A map of short complexes of abelian groups is a quasi-isomorphism if every cycle of the target
is the image of a cycle up to a boundary and only boundaries go to boundaries. -/
theorem quasiIso_of_surjective_of_injective {S₁ S₂ : ShortComplex AddCommGrpCat.{u}} (φ : S₁ ⟶ S₂)
    (hs : ∀ y, S₂.g y = 0 → ∃ x z, S₁.g x = 0 ∧ φ.τ₂ x + S₂.f z = y)
    (hi : ∀ x, S₁.g x = 0 → ∀ z, S₂.f z = φ.τ₂ x → ∃ w, S₁.f w = x) : QuasiIso φ := by
  rw [quasiIso_iff_isIso_leftHomologyMap' φ S₁.abLeftHomologyData S₂.abLeftHomologyData,
    ConcreteCategory.isIso_iff_bijective]
  have key : ∀ c : AddMonoidHom.ker S₁.g.hom,
      leftHomologyMap' φ S₁.abLeftHomologyData S₂.abLeftHomologyData (S₁.abLeftHomologyData.π c) =
        S₂.abLeftHomologyData.π (cyclesMap' φ S₁.abLeftHomologyData S₂.abLeftHomologyData c) :=
    fun c => ConcreteCategory.congr_hom
      (leftHomologyπ_naturality' φ S₁.abLeftHomologyData S₂.abLeftHomologyData) c
  have hval : ∀ c : AddMonoidHom.ker S₁.g.hom,
      (cyclesMap' φ S₁.abLeftHomologyData S₂.abLeftHomologyData c :
        AddMonoidHom.ker S₂.g.hom).1 = φ.τ₂ c.1 := fun c =>
    ConcreteCategory.congr_hom (cyclesMap'_i φ S₁.abLeftHomologyData S₂.abLeftHomologyData)
      (show S₁.abLeftHomologyData.K from c)
  refine ⟨(injective_iff_map_eq_zero (leftHomologyMap' φ _ _).hom).2 fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((key c).symm.trans ht)
    obtain ⟨w, hw⟩ := hi c.1 c.2 z ((congrArg Subtype.val hz).trans (hval c))
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨w, Subtype.ext hw⟩
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨x, z, hx, hxz⟩ := hs y.1 y.2
    refine ⟨S₁.abLeftHomologyData.π ⟨x, hx⟩, (key ⟨x, hx⟩).trans ?_⟩
    refine (QuotientAddGroup.eq (s := AddMonoidHom.range S₂.abToCycles)).2 ⟨z, Subtype.ext ?_⟩
    change S₂.f z = -_ + y.1
    rw [hval, ← hxz]
    abel

end CategoryTheory.ShortComplex

namespace CochainComplex.HomComplex

open mappingCone

variable {C : Type u} [Category.{v} C] [Abelian C] {K L J : CochainComplex C ℤ}

/-- A cochain out of a mapping cone is given by its two components. -/
theorem eq_descCochain (φ : K ⟶ L) {m n : ℤ} (h : m + 1 = n) (γ : Cochain (mappingCone φ) J n) :
    γ = descCochain φ ((inl φ).comp γ (by omega)) ((Cochain.ofHom (inr φ)).comp γ (zero_add n))
      h := by
  refine Cochain.ext _ _ fun p q hpq => (ext_from_iff φ (p + 1) p rfl _ _).2 ⟨?_, ?_⟩
  · rw [inl_v_descCochain_v, Cochain.comp_v _ _ _ (p + 1) p q (by omega) hpq]
  · rw [inr_f_descCochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]

variable [J.IsKInjective] (f : K ⟶ L) [QuasiIso f]

/-- Cocycles into a K-injective complex extend along a quasi-isomorphism up to a coboundary. -/
theorem exists_cocycle_of_quasiIso {m n : ℤ} (hmn : m + 1 = n) (z : Cochain K J n)
    (hz : δ n (n + 1) z = 0) : ∃ (w : Cochain L J n) (a : Cochain K J m),
      δ n (n + 1) w = 0 ∧ (Cochain.ofHom f).comp w (zero_add n) + δ m n a = z := by
  obtain ⟨γ, hγ⟩ := IsKInjective.eq_δ_of_cocycle
    (Cocycle.mk (descCochain f z (0 : Cochain L J (n + 1)) rfl) (n + 2) (by omega) (by
      rw [δ_descCochain f z 0 rfl (n + 2) (by omega)]
      simp [hz])) ((quasiIso_iff_acyclic_mappingCone f).1 inferInstance) n rfl
  rw [eq_descCochain f hmn γ, Cocycle.mk_coe, δ_descCochain f _ _ hmn (n + 1) rfl] at hγ
  set a := (inl f).comp γ (by omega : -1 + n = m)
  set w := (Cochain.ofHom (inr f)).comp γ (zero_add n)
  have h₁ := congrArg (fun c => (inl f).comp c (by omega : -1 + (n + 1) = n)) hγ
  have h₂ := congrArg (fun c => (Cochain.ofHom (inr f)).comp c (zero_add (n + 1))) hγ
  simp only [Cochain.comp_add, inl_fst_assoc, inl_snd_assoc, inr_fst_assoc, inr_snd_assoc,
    inl_descCochain, inr_descCochain, add_zero, zero_add] at h₁ h₂
  refine ⟨(n + 1).negOnePow • w, a, by rw [δ_units_smul, h₂, smul_zero], ?_⟩
  rw [Cochain.comp_units_smul, add_comm]
  exact h₁

/-- A cocycle into a K-injective complex which becomes a coboundary after a quasi-isomorphism is
one. -/
theorem exists_eq_δ_of_quasiIso {m n : ℤ} (hmn : m + 1 = n) (w : Cochain L J n)
    (hw : δ n (n + 1) w = 0) (a : Cochain K J m)
    (ha : δ m n a = (Cochain.ofHom f).comp w (zero_add n)) :
    ∃ b : Cochain L J m, δ m n b = w := by
  obtain ⟨γ, hγ⟩ := IsKInjective.eq_δ_of_cocycle
    (Cocycle.mk (descCochain f (-((n + 1).negOnePow • a)) w hmn) (n + 1) rfl (by
      rw [δ_descCochain f _ _ hmn (n + 1) rfl, hw]
      simp [ha])) ((quasiIso_iff_acyclic_mappingCone f).1 inferInstance) m hmn
  rw [eq_descCochain f (sub_add_cancel m 1) γ, Cocycle.mk_coe,
    δ_descCochain f _ _ (sub_add_cancel m 1) n hmn] at hγ
  set b := (Cochain.ofHom (inr f)).comp γ (zero_add m)
  have h₂ := congrArg (fun c => (Cochain.ofHom (inr f)).comp c (zero_add n)) hγ
  simp only [Cochain.comp_add, inr_fst_assoc, inr_snd_assoc, inr_descCochain, zero_add] at h₂
  exact ⟨b, h₂⟩

end CochainComplex.HomComplex

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

variable {φ : R ⟶ E} (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- The direct image from an open of a K-injective restriction of scalars is K-injective. -/
theorem isKInjective_target
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    (U : Opens T) : (target φ I U).IsKInjective :=
  (openDirectImageAdj U).isKInjective_map _

variable {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)

/-- The cochains into a K-injective complex take a quasi-isomorphism to a quasi-isomorphism. -/
theorem quasiIso_complexMap
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (complexMap hcomm I f) := by
  let G := SheafOfModules.forget S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)
  let g := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (complexMap hcomm I f)
  have hg : QuasiIso g := by
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology g
      (PresheafOfModules.toPresheaf.{u} S.obj), HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    have := isKInjective_target (φ := φ) I U.unop
    refine ⟨fun n => ?_⟩
    rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
    refine ShortComplex.quasiIso_of_surjective_of_injective _ (fun z hz => ?_) fun w hw a ha => ?_
    · obtain ⟨w, a, hw, e⟩ := CochainComplex.HomComplex.exists_cocycle_of_quasiIso f
        (sub_add_cancel n 1) (z : Sections I K n φ U.unop) hz
      exact ⟨w, a, hw, e⟩
    · exact CochainComplex.HomComplex.exists_eq_δ_of_quasiIso f (sub_add_cancel n 1)
        (w : Sections I L n φ U.unop) hw a ha
  let F := PresheafOfModules.sheafification.{u} (𝟙 S.obj)
  have hc : IsIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).counit := inferInstance
  let e : G ⋙ F ≅ 𝟭 _ :=
    @asIso _ _ _ _ (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).counit hc
  have : PreservesFiniteLimits F := inferInstance
  have : F.Additive :=
    (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).left_adjoint_additive
  have : F.PreservesHomology := inferInstance
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology g F
  exact (quasiIso_iff_of_arrow_mk_iso
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g) (complexMap hcomm I f)
    (((Functor.mapArrowFunctor _ _).mapIso
      (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))).app
        (Arrow.mk (complexMap hcomm I f)))).1 inferInstance

end ClassicalLanglands.SheafHomComplex

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Functoriality of the sheaves of homomorphisms in the target

A map of the targets gives a natural map of the complexes of homomorphisms into them.  It is a
quasi-isomorphism when it is one between complexes with K-injective restrictions of scalars.

## Main results

* `ClassicalLanglands.SheafHomComplex.postcomp`: the natural map.
-/

noncomputable section

universe u v

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {K J J' : CochainComplex C ℤ}

/-- Composition after a homotopy equivalence is bijective on classes of cocycles: surjectivity. -/
theorem exists_cocycle_of_homotopyEquiv (e : HomotopyEquiv J J') {m n : ℤ} (hmn : m + 1 = n)
    (z' : Cochain K J' n) (hz : δ n (n + 1) z' = 0) : ∃ (z : Cochain K J n) (a : Cochain K J' m),
      δ n (n + 1) z = 0 ∧ z.comp (Cochain.ofHom e.hom) (add_zero n) + δ m n a = z' := by
  obtain ⟨s, hs⟩ := Cochain.equivHomotopy _ _ e.homotopyInvHomId
  refine ⟨z'.comp (Cochain.ofHom e.inv) (add_zero n),
    -(z'.comp s (by omega : n + (-1) = m)), ?_, ?_⟩
  · rw [δ_comp_ofHom, hz, Cochain.zero_comp]
  · rw [Cochain.comp_assoc_of_second_is_zero_cochain, ← Cochain.ofHom_comp, hs, Cochain.comp_add,
      δ_neg, δ_comp z' s (by omega : n + (-1) = m) (n + 1) 0 n hmn rfl (by simp), hz,
      Cochain.zero_comp, smul_zero, add_zero, Cochain.comp_id]
    abel

/-- Composition after a homotopy equivalence is bijective on classes of cocycles: injectivity. -/
theorem exists_eq_δ_of_homotopyEquiv (e : HomotopyEquiv J J') {m n : ℤ} (hmn : m + 1 = n)
    (z : Cochain K J n) (hz : δ n (n + 1) z = 0) (a : Cochain K J' m)
    (ha : δ m n a = z.comp (Cochain.ofHom e.hom) (add_zero n)) :
    ∃ b : Cochain K J m, δ m n b = z := by
  obtain ⟨s, hs⟩ := Cochain.equivHomotopy _ _ e.homotopyHomInvId
  refine ⟨a.comp (Cochain.ofHom e.inv) (add_zero m) - z.comp s (by omega : n + (-1) = m), ?_⟩
  rw [δ_sub, δ_comp_ofHom, ha, Cochain.comp_assoc_of_second_is_zero_cochain, ← Cochain.ofHom_comp,
    hs, Cochain.comp_add, δ_comp z s (by omega : n + (-1) = m) (n + 1) 0 n hmn rfl (by simp), hz,
    Cochain.zero_comp, smul_zero, add_zero, Cochain.comp_id]
  abel

end CochainComplex.HomComplex

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  {I I' : CochainComplex (SheafOfModules.{u} E) ℤ} (g : I ⟶ I')

/-- A map of targets on the direct images from an open. -/
def targetMap (U : Opens T) : target φ I U ⟶ target φ I' U :=
  ((openDirectImage U).mapHomologicalComplex _).map
    (((SheafOfModules.restrictScalars.{u} φ).mapHomologicalComplex _).map g)

theorem targetMap_restrict {U U' : Opens T} (h : U' ≤ U) :
    targetRestrict φ I h ≫ targetMap g U' = targetMap g U ≫ targetRestrict φ I' h :=
  HomologicalComplex.hom_ext _ _ fun q => ((directImageRestrict h).naturality
    ((SheafOfModules.restrictScalars.{u} φ).map (g.f q))).symm

theorem targetMap_action (U : Opens T) (P : S.obj.obj (op U)) :
    targetAction hcomm I U P ≫ targetMap g U = targetMap g U ≫ targetAction hcomm I' U P :=
  HomologicalComplex.hom_ext _ _ fun q => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ModuleCat.hom_ext (LinearMap.ext fun t =>
      ((g.f q).val.app (op (U ⊓ W.unop))).hom.map_smul
        (ψ.hom.app (op (U ⊓ W.unop)) (S.obj.map (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)).op P))
        (show (I.X q).val.obj (op (U ⊓ W.unop)) from t)))

variable (K : CochainComplex (SheafOfModules.{u} R) ℤ)

/-- Composition after a map of targets, on cochains of degree `n`. -/
def postcompApp (n : ℤ) : cochainSheaf hcomm I K n ⟶ cochainSheaf hcomm I' K n :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections I K n φ U.unop =>
          z.comp (HomComplex.Cochain.ofHom (targetMap g U.unop)) (add_zero n))
        fun z z' => HomComplex.Cochain.add_comp _ _ _ _)
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun z : Sections I K n φ U.unop => HomComplex.Cochain.ext _ _ fun p q hpq => by
          change ((z.comp (HomComplex.Cochain.ofHom (targetRestrict φ I i.unop.le))
              (add_zero n)).comp (HomComplex.Cochain.ofHom (targetMap g V.unop))
              (add_zero n)).v p q hpq =
            ((z.comp (HomComplex.Cochain.ofHom (targetMap g U.unop)) (add_zero n)).comp
              (HomComplex.Cochain.ofHom (targetRestrict φ I' i.unop.le)) (add_zero n)).v p q hpq
          simp only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
            Category.assoc, ← HomologicalComplex.comp_f, targetMap_restrict]) }
    fun U P (z : Sections I K n φ U.unop) => HomComplex.Cochain.ext _ _ fun p q hpq => by
      change ((z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U.unop P))
          (add_zero n)).comp (HomComplex.Cochain.ofHom (targetMap g U.unop))
          (add_zero n)).v p q hpq =
        ((z.comp (HomComplex.Cochain.ofHom (targetMap g U.unop)) (add_zero n)).comp
          (HomComplex.Cochain.ofHom (targetAction hcomm I' U.unop P)) (add_zero n)).v p q hpq
      simp only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
        Category.assoc, ← HomologicalComplex.comp_f, targetMap_action]⟩

/-- Composition after a map of targets. -/
def postcompMap : complex hcomm I K ⟶ complex hcomm I' K where
  f n := postcompApp hcomm g K n
  comm' n m _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun z : Sections I K n φ U.unop =>
      HomComplex.δ_comp_ofHom z (targetMap g U.unop) m))

/-- A map of targets gives a natural map of the functors. -/
def postcomp : functor hcomm I ⟶ functor hcomm I' where
  app K := postcompMap hcomm g K.unop
  naturality K L f := HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
      fun z : Sections I K.unop n φ U.unop =>
        HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain (HomComplex.Cochain.ofHom f.unop) z
          (HomComplex.Cochain.ofHom (targetMap g U.unop)) (zero_add n)))

/-- A quasi-isomorphism of targets with K-injective restrictions of scalars gives a
quasi-isomorphism. -/
theorem quasiIso_postcomp
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I')]
    [QuasiIso g] : QuasiIso (postcompMap hcomm g K) := by
  have hE : ∀ A : Sheaf (Opens.grothendieckTopology T) RingCat.{u},
      (SheafOfModules.toSheaf.{u} A).PreservesHomology := fun A =>
    have : (SheafOfModules.toSheaf.{u} A).PreservesEpimorphisms :=
      ⟨fun g _ => AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map A g⟩
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have := hE E
  have := hE R
  have : QuasiIso (((SheafOfModules.restrictScalars.{u} φ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g) := by
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (SheafOfModules.toSheaf.{u} R)]
    exact (inferInstanceAs (QuasiIso
      (((SheafOfModules.toSheaf.{u} E).mapHomologicalComplex (ComplexShape.up ℤ)).map g)))
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff
    (((SheafOfModules.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map g)).1
      inferInstance
  let G := SheafOfModules.forget S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)
  let h := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (postcompMap hcomm g K)
  have hh : QuasiIso h := by
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology h
      (PresheafOfModules.toPresheaf.{u} S.obj), HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    let eU : HomotopyEquiv (target φ I U.unop) (target φ I' U.unop) :=
      (openDirectImage U.unop).mapHomotopyEquiv e
    have heU : eU.hom = targetMap g U.unop :=
      congrArg (((openDirectImage U.unop).mapHomologicalComplex (ComplexShape.up ℤ)).map) he
    refine ⟨fun n => ?_⟩
    rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
    refine ShortComplex.quasiIso_of_surjective_of_injective _ (fun z hz => ?_) fun w hw a ha => ?_
    · obtain ⟨w, a, hw, e'⟩ := CochainComplex.HomComplex.exists_cocycle_of_homotopyEquiv eU
        (sub_add_cancel n 1) (z : Sections I' K n φ U.unop) hz
      rw [heU] at e'
      exact ⟨w, a, hw, e'⟩
    · exact CochainComplex.HomComplex.exists_eq_δ_of_homotopyEquiv eU (sub_add_cancel n 1)
        (w : Sections I K n φ U.unop) hw a (by rw [heU]; exact ha)
  let F := PresheafOfModules.sheafification.{u} (𝟙 S.obj)
  have hc : IsIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).counit := inferInstance
  let η : G ⋙ F ≅ 𝟭 _ :=
    @asIso _ _ _ _ (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).counit hc
  have : F.Additive :=
    (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).left_adjoint_additive
  have : F.PreservesHomology := inferInstance
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map h) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology h F
  exact (quasiIso_iff_of_arrow_mk_iso
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map h) (postcompMap hcomm g K)
    (((Functor.mapArrowFunctor _ _).mapIso
      (NatIso.mapHomologicalComplex η (ComplexShape.up ℤ))).app
        (Arrow.mk (postcompMap hcomm g K)))).1 inferInstance

end ClassicalLanglands.SheafHomComplex

end

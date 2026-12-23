/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularKoszul

/-!
# Termwise regular families on complexes

If commuting endomorphisms of a complex form in each degree a regular family with quotient the
corresponding term of a second complex, their iterated cone resolves the second complex. For
sheaves of modules it is enough that this holds on the stalks. Applied to resolutions by induced
modules, this identifies derived tensor products with Koszul complexes.

## Main results

* `CochainComplex.quasiIso_iteratedConeAug_of_regular_termwise`
* `SheafOfModules.quasiIso_iteratedConeAug_of_regular_stalk`
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- **A termwise regular family of a complex resolves the complex of quotients.** -/
theorem quasiIso_iteratedConeAug_of_regular_termwise : ∀ (n : ℕ)
    {L N : CochainComplex (ModuleCat.{v} R) ℤ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (a : L ⟶ N) (ha : ∀ i, f i ≫ a = 0),
    (∀ p, IsRegularFamily (fun i ↦ ((f i).f p).hom) (a.f p).hom) →
      QuasiIso (iteratedConeAug n f h a ha)
  | 0, L, N, f, h, a, ha, hreg => by
    have : ∀ p, IsIso (a.f p) := fun p => by
      obtain ⟨hs, hk, -⟩ := hreg p
      refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, hs⟩
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i ↦ i.elim0
    have : IsIso a := HomologicalComplex.Hom.isIso_of_components a
    exact (inferInstance : QuasiIso a)
  | n + 1, L, N, f, h, a, ha, hreg => by
    have h' : ∀ p i j, ((f i).f p).hom ∘ₗ ((f j).f p).hom =
        ((f j).f p).hom ∘ₗ ((f i).f p).hom := fun p i j ↦
      congrArg (fun φ : L ⟶ L => (φ.f p).hom) (h j i)
    choose hinj a' ha' hreg' using fun p => isRegularFamily_quotientEndo (h' p) (hreg p)
    have hle : ∀ p q, LinearMap.range ((f 0).f p).hom ≤
        (LinearMap.range ((f 0).f q).hom).comap (L.d p q).hom := by
      rintro p q _ ⟨y, rfl⟩
      exact ⟨(L.d p q).hom y, (congrArg (fun φ => φ.hom y) ((f 0).comm p q)).symm⟩
    -- the complex of quotients by the image of the first endomorphism
    let K : CochainComplex (ModuleCat.{v} R) ℤ :=
      { X := fun p => ModuleCat.of R (L.X p ⧸ LinearMap.range ((f 0).f p).hom)
        d := fun p q => ModuleCat.ofHom (Submodule.mapQ _ _ (L.d p q).hom (hle p q))
        shape := fun p q hpq => ModuleCat.hom_ext (Submodule.linearMap_qext _
          (LinearMap.ext fun x => congrArg Submodule.Quotient.mk
            (congrArg (fun φ : L.X p ⟶ L.X q => φ.hom x) (L.shape p q hpq))))
        d_comp_d' := fun p q r _ _ => ModuleCat.hom_ext (Submodule.linearMap_qext _
          (LinearMap.ext fun x => congrArg Submodule.Quotient.mk
            (congrArg (fun φ : L.X p ⟶ L.X r => φ.hom x) (L.d_comp_d p q r)))) }
    let q : L ⟶ K :=
      { f := fun p => ModuleCat.ofHom (LinearMap.range ((f 0).f p).hom).mkQ
        comm' := fun _ _ _ => rfl }
    let g : Fin n → (K ⟶ K) := fun i =>
      { f := fun p => ModuleCat.ofHom (quotientEndo (fun i ↦ ((f i).f p).hom) (h' p) i)
        comm' := fun p r _ => ModuleCat.hom_ext (Submodule.linearMap_qext _
          (LinearMap.ext fun x => congrArg Submodule.Quotient.mk
            (congrArg (fun φ : L.X p ⟶ L.X r => φ.hom x) ((f i.succ).comm p r)))) }
    let b : K ⟶ N :=
      { f := fun p => ModuleCat.ofHom (a' p)
        comm' := fun p r _ => ModuleCat.hom_ext (Submodule.linearMap_qext _
          (LinearMap.ext fun x => (congrArg (N.d p r).hom (LinearMap.congr_fun (ha' p) x)).trans
            ((congrArg (fun φ : L.X p ⟶ N.X r => φ.hom x) (a.comm p r)).trans
              (LinearMap.congr_fun (ha' r) ((L.d p r).hom x)).symm))) }
    have hq : f 0 ≫ q = 0 := HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)
    have hg : ∀ i j, g i ≫ g j = g j ≫ g i := fun i j ↦ HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦
        congrArg Submodule.Quotient.mk (LinearMap.congr_fun (h' p j.succ i.succ) x)))
    have hqb : q ≫ b = a := HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (ha' p)
    have hgb : ∀ i, g i ≫ b = 0 := fun i ↦ HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦
        (LinearMap.congr_fun (ha' p) (((f i.succ).f p).hom x)).trans
          (congrArg (fun φ : L ⟶ N => (φ.f p).hom x) (ha i.succ))))
    have hf : ∀ i : Fin n, f i.succ ≫ q = q ≫ g i := fun i ↦ rfl
    let S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) := ShortComplex.mk (f 0) q hq
    have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p =>
      { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
          (Submodule.Quotient.mk_eq_zero _).1 hx
        mono_f := (ModuleCat.mono_iff_injective _).2 (hinj p)
        epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
    have hcom : ∀ i : Fin n, coneEndo (f 0) (f i.succ) (h _ _) ≫
        mappingCone.descShortComplex S = mappingCone.descShortComplex S ≫ g i := fun i ↦
      mappingCone.map_descShortComplex S S
        { τ₁ := f i.succ, τ₂ := f i.succ, τ₃ := g i
          comm₁₂ := (h _ _).symm
          comm₂₃ := hf i }
    have h₁ := quasiIso_iteratedConeMap n (fun i ↦ coneEndo (f 0) (f i.succ) (h _ _)) g
      (fun _ _ ↦ coneEndo_comm _ _ _ _ _ (h _ _)) hg (mappingCone.descShortComplex S) hcom
      (mappingCone.quasiIso_descShortComplex hS)
    have h₂ := quasiIso_iteratedConeAug_of_regular_termwise n g hg b hgb fun p => hreg' p
    have h₃ := iteratedConeMap_aug n (fun i ↦ coneEndo (f 0) (f i.succ) (h _ _)) g
      (fun _ _ ↦ coneEndo_comm _ _ _ _ _ (h _ _)) hg (mappingCone.descShortComplex S) hcom b hgb
    have h₄ : mappingCone.descShortComplex S ≫ b =
        mappingCone.descShortComplex (ShortComplex.mk (f 0) a (ha 0)) := by
      have key : ∀ (t t' : L ⟶ N) (w : f 0 ≫ t = 0) (w' : f 0 ≫ t' = 0), t = t' →
          (mappingCone.descShortComplex (ShortComplex.mk (f 0) t w) : mappingCone (f 0) ⟶ N) =
            mappingCone.descShortComplex (ShortComplex.mk (f 0) t' w') := by
        rintro t _ w w' rfl
        rfl
      exact (descShortComplex_comp S b).trans (key _ _ _ _ hqb)
    have := quasiIso_comp (hφ := h₁) (hφ' := h₂)
    rw [h₃, iteratedConeAug_congr n _ _ (ha' := fun i ↦ by
      rw [← h₄, reassoc_of% hcom i, hgb i, comp_zero]) h₄] at this
    exact this

end CochainComplex

namespace SheafOfModules

open TopologicalSpace CochainComplex

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

variable (R) in
/-- The stalks of the underlying sheaves, as modules over the integers. -/
def stalkIntModule (x : X) : SheafOfModules.{u} R ⥤ ModuleCat.{u} ℤ where
  obj M := ModuleCat.of ℤ ((stalkAb R x).obj M)
  map g := ModuleCat.ofHom ((stalkAb R x).map g).hom.toIntLinearMap
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun t =>
    ConcreteCategory.congr_hom ((stalkAb R x).map_id M) t)
  map_comp g g' := ModuleCat.hom_ext (LinearMap.ext fun t =>
    ConcreteCategory.congr_hom ((stalkAb R x).map_comp g g') t)

instance (x : X) : (stalkIntModule R x).Additive where
  map_add {_ _ g g'} := ModuleCat.hom_ext (LinearMap.ext fun t =>
    ConcreteCategory.congr_hom ((stalkAb R x).map_add (f := g) (g := g')) t)

/-- A complex of sheaves of modules is acyclic if the complexes of its stalks are. -/
theorem acyclic_of_stalkIntModule (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (h : ∀ x, HomologicalComplex.Acyclic
      (((stalkIntModule R x).mapHomologicalComplex _).obj K)) : K.Acyclic := fun p => by
  rw [HomologicalComplex.exactAt_iff, exact_iff_stalkAb]
  intro x
  have e := h x p
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff] at e
  rw [ShortComplex.ab_exact_iff]
  exact e

/-- A map of complexes of sheaves of modules is a quasi-isomorphism if it is one on stalks. -/
theorem quasiIso_of_stalkIntModule {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L)
    (h : ∀ x, QuasiIso (((stalkIntModule R x).mapHomologicalComplex _).map φ)) : QuasiIso φ := by
  refine (CochainComplex.quasiIso_iff_acyclic_mappingCone φ).2
    (acyclic_of_stalkIntModule _ fun x => fun p => ?_)
  exact ((CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 (h x) p).of_iso
    (mappingCone.mapHomologicalComplexIso φ (stalkIntModule R x)).symm

/-- **A family of endomorphisms of a complex of sheaves that is regular on stalks in each degree
resolves the quotient.** -/
theorem quasiIso_iteratedConeAug_of_regular_stalk {n : ℕ}
    {L N : CochainComplex (SheafOfModules.{u} R) ℤ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (a : L ⟶ N) (ha : ∀ i, f i ≫ a = 0)
    (hreg : ∀ x p, IsRegularFamily (fun i ↦ ((stalkIntModule R x).map ((f i).f p)).hom)
      ((stalkIntModule R x).map (a.f p)).hom) :
    QuasiIso (iteratedConeAug n f h a ha) := by
  refine quasiIso_of_stalkIntModule _ fun x => ?_
  rw [map_iteratedConeAug (stalkIntModule R x) n f h a ha]
  have := quasiIso_iteratedConeAug_of_regular_termwise n
    (fun i => ((stalkIntModule R x).mapHomologicalComplex _).map (f i))
    (fun i j => by rw [← Functor.map_comp, h, Functor.map_comp])
    (((stalkIntModule R x).mapHomologicalComplex _).map a)
    (fun i => by rw [← Functor.map_comp, ha, Functor.map_zero]) (hreg x)
  infer_instance

end SheafOfModules

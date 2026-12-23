import Canon.Lemmas.CategoryTheory.Abelian.ExtExactFunctor
import Canon.Lemmas.CategoryTheory.Sites.ComposeEssImage
import Canon.Lemmas.CategoryTheory.StableSystem.Thickenings
import Canon.Lemmas.EtaleDuality.Engine.AffineSite
import Canon.Lemmas.EtaleDuality.Noetherian.Generator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarExtension
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.Adjunction

/-!
# Restriction of scalars of étale sheaves

Let `A → B` be a homomorphism of commutative rings. An injective étale sheaf of `B`-modules has
natural retractions for the covers of affine étale schemes. These are also retractions of sheaves of
`A`-modules. So it has no higher cohomology as a sheaf of `A`-modules, and the cohomology of étale
sheaves of `B`-modules does not change under restriction of scalars.

## Main definitions

* `EtaleDuality.EtaleSheaf.restrictScalars`: the restriction of scalars.
* `EtaleDuality.freeSheafChange`: the change of coefficients of a free sheaf.

## Main results

* `EtaleDuality.ext_freeSheaf_eq_zero`: sheaves with natural retractions have no higher cohomology.
* `EtaleDuality.nonempty_ext_restrictScalars`: the cohomology after restriction of scalars.
* `EtaleDuality.isNoetherianObject_of_restrictScalars`,
  `EtaleDuality.isNoetherianObject_restrictScalars`: noetherian sheaves.
* `EtaleDuality.EtaleSheaf.essImage_restrictScalars`: the sheaves that an element kills.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian ZeroObject
open StatementNotions.EtaleCohomology

noncomputable section

namespace EtaleDuality

open AffineEtale

variable {X : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)

section Retractions

universe v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
  {𝒯 : ∀ U : C, Set (CoverFunctor U)}

/-- Injective sheaves of modules have natural retractions. -/
theorem hasRetractions_of_injective [HasSheafify J (ModuleCat.{u} A)] (h𝒯 : EnoughCovers J A 𝒯)
    (I : Sheaf J (ModuleCat.{u} A)) [Injective I] : HasRetractions 𝒯 I.obj := by
  let O : Sheaf J (ModuleCat.{u} A) := 0
  let S : ShortComplex (Sheaf J (ModuleCat.{u} A)) := .mk (0 : O ⟶ I) (𝟙 I) zero_comp
  let s : S.Splitting := { r := 0, s := 𝟙 I, f_r := (isZero_zero _).eq_of_src _ _ }
  have : Injective S.X₂ := ‹_›
  refine HasRetractions.quotient s.shortExact h𝒯 fun U T hT ↦ ?_
  have h (E : Cᵒᵖ) (x : O.obj.obj E) : x = 0 :=
    have : IsZero (O.obj.obj E) := (sheafToPresheaf J _ ⋙
      (CategoryTheory.evaluation _ _).obj E).map_isZero (isZero_zero _)
    (ModuleCat.subsingleton_of_isZero this).elim _ _
  exact ⟨{
    toLinearMap E := 0
    map f x := (h _ _).trans (h _ _).symm
    restrict E x := (h _ _).trans (h _ _).symm }⟩

/-- Natural retractions are natural retractions after restriction of scalars. -/
theorem hasRetractions_restrictScalars {F : Cᵒᵖ ⥤ ModuleCat.{u} B} (hF : HasRetractions 𝒯 F) :
    HasRetractions 𝒯 (F ⋙ ModuleCat.restrictScalars φ) := fun U T hT ↦ by
  obtain ⟨r⟩ := hF U T hT
  exact ⟨{
    toLinearMap E :=
      { toFun x := r.toLinearMap E x
        map_add' := (r.toLinearMap E).map_add
        map_smul' a := (r.toLinearMap E).map_smul (φ a) }
    map := r.map
    restrict := r.restrict }⟩

end Retractions

/-- An étale sheaf with natural retractions on the affine étale schemes has no higher cohomology on
them. -/
theorem ext_freeSheaf_eq_zero (V : X.AffineEtale) {M : Sheaf X.smallEtaleTopology (ModuleCat.{u} A)}
    (hM : HasRetractions etaleCovers ((AffineEtale.Spec X).op ⋙ M.obj)) {n : ℕ}
    (x : Ext.{u} (freeSheaf A ((AffineEtale.Spec X).obj V)) M (n + 1)) : x = 0 := by
  let e := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  have : e.symm.functor.Additive := { map_add := rfl }
  have : e.functor.Additive := e.symm.inverse_additive
  have h (y : Ext.{u} (freeSheaf A ((AffineEtale.Spec X).obj V))
      (e.functor.obj (e.inverse.obj M)) (n + 1)) : y = 0 := by
    refine ext_eq_zero (enoughCovers_etaleCovers X A) e.functor (fun {G H} g hg f ↦ ?_) hM y
    obtain ⟨t, ht⟩ := hg _ ((e.unitIso.inv.app H).hom.app (op V) (f.hom.app _ (freeSection _)))
    let t' : (e.functor.obj G).obj.obj (op ((AffineEtale.Spec X).obj V)) :=
      (e.unitIso.hom.app G).hom.app (op V) t
    refine ⟨sectionHom t', freeSheaf_hom_ext ?_⟩
    have h₁ : (sectionHom t').hom.app _ (freeSection _) = t' := sectionHom_app_freeSection t'
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app congr(($(e.unitIso.hom.naturality g)).hom) (op V)) t
    have h₃ := ConcreteCategory.congr_hom
      (NatTrans.congr_app congr(($(e.unitIso.inv_hom_id_app H)).hom) (op V))
        (f.hom.app _ (freeSection _))
    refine (congrArg ((e.functor.map g).hom.app _) h₁).trans (h₂.symm.trans (Eq.trans ?_ h₃))
    exact congrArg ((e.unitIso.hom.app H).hom.app (op V)) ht
  have h' := h (x.comp (Ext.mk₀ (e.counitIso.inv.app M)) (add_zero _))
  have := congrArg (fun y ↦ Ext.comp y (Ext.mk₀ (e.counitIso.hom.app M)) (add_zero _)) h'
  simpa using this

variable (X)

/-- The restriction of scalars of étale sheaves of modules. -/
abbrev EtaleSheaf.restrictScalars : Sheaf X.smallEtaleTopology (ModuleCat.{u} B) ⥤
    Sheaf X.smallEtaleTopology (ModuleCat.{u} A) :=
  sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars φ)

open EtaleSheaf

instance : (restrictScalars X φ).Additive where

instance : PreservesFiniteColimits (restrictScalars X φ) := by
  have := (StatementNotions.WebsterWilliamson.sheafComposeAdjunction X.smallEtaleTopology
    (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ)).leftAdjoint_preservesColimits
  infer_instance

instance : PreservesFiniteLimits (restrictScalars X φ) := by
  have := (Sheaf.adjunction X.smallEtaleTopology
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ)).rightAdjoint_preservesLimits
  infer_instance

/-- The free sheaf of an étale scheme maps to the one with other coefficients. -/
def freeSheafChange (U : X.Etale) : freeSheaf A U ⟶ (restrictScalars X φ).obj (freeSheaf B U) :=
  let s : (freeSheaf B U).obj.obj (op U) := freeSection U
  sectionHom (F := (restrictScalars X φ).obj (freeSheaf B U)) s

variable {X}

theorem freeSheafChange_app_freeSection (U : X.Etale) :
    (freeSheafChange X φ U).hom.app (op U) (freeSection U) =
      (freeSection U : (freeSheaf B U).obj.obj (op U)) :=
  sectionHom_app_freeSection (F := (restrictScalars X φ).obj (freeSheaf B U)) _

/-- The morphisms from free sheaves do not depend on the coefficients. -/
theorem bijective_freeSheafChange_comp (U : X.Etale)
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} B)) :
    Function.Bijective fun g : freeSheaf B U ⟶ M ↦
      freeSheafChange X φ U ≫ (restrictScalars X φ).map g := by
  have h (g : freeSheaf B U ⟶ M) :
      (freeSheafChange X φ U ≫ (restrictScalars X φ).map g).hom.app (op U) (freeSection U) =
        g.hom.app (op U) (freeSection U) :=
    congrArg (g.hom.app (op U)) (freeSheafChange_app_freeSection φ U)
  refine ⟨fun g g' hg ↦ freeSheaf_hom_ext ?_, fun f ↦ ?_⟩
  · rw [← h, ← h]
    exact congr(($hg).hom.app (op U) (freeSection U))
  · let s : M.obj.obj (op U) := f.hom.app (op U) (freeSection U)
    exact ⟨sectionHom s, freeSheaf_hom_ext ((h _).trans (sectionHom_app_freeSection s))⟩

/-- The cohomology of an étale sheaf of modules on an affine étale scheme does not change under
restriction of scalars. -/
theorem nonempty_ext_restrictScalars (V : X.AffineEtale)
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} B)) (n : ℕ) :
    Nonempty (Ext (freeSheaf B ((AffineEtale.Spec X).obj V)) M n ≃
      Ext (freeSheaf A ((AffineEtale.Spec X).obj V)) ((restrictScalars X φ).obj M) n) := by
  refine ⟨Equiv.ofBijective _ (bijective_precomp_mapExtAddHom (restrictScalars X φ)
    (bijective_freeSheafChange_comp φ _) (fun I _ n x ↦ ?_) M n)⟩
  let G := (AffineEtale.Spec X).sheafPushforwardContinuous (ModuleCat.{u} B)
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology
  have : Injective (G.obj I) := G.injective_obj I
  have h : HasRetractions etaleCovers ((AffineEtale.Spec X).op ⋙ I.obj) :=
    hasRetractions_of_injective (enoughCovers_etaleCovers X B) (G.obj I)
  exact ext_freeSheaf_eq_zero V (M := (restrictScalars X φ).obj I)
    (hasRetractions_restrictScalars φ h) x

section Noetherian

variable {φ} [IsLocallyNoetherian X] [Finite B]

/-- A sheaf of modules is noetherian if it is so after restriction of scalars. -/
theorem isNoetherianObject_of_restrictScalars {M : Sheaf X.smallEtaleTopology (ModuleCat.{u} B)}
    (h : IsNoetherianObject ((restrictScalars X φ).obj M)) : IsNoetherianObject M := by
  obtain ⟨U, _, e, he⟩ := exists_forall_mem_span ((restrictScalars X φ).obj M)
  refine isNoetherianObject_of_mem_span (F := M) (U := U) e fun W s w ↦ ?_
  obtain ⟨Z, f, hw, h⟩ := he W s w
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  refine ⟨Z, f, hw, ?_⟩
  let N := Submodule.span B (Set.range fun g : Z ⟶ U ↦ M.obj.map g.op e)
  change M.obj.map f.op s ∈ N
  exact hc ▸ N.sum_mem fun g _ ↦ N.smul_mem (φ (c g)) (Submodule.subset_span ⟨g, rfl⟩)

/-- Restriction of scalars keeps noetherian sheaves of modules. -/
theorem isNoetherianObject_restrictScalars [Finite A]
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} B)) [IsNoetherianObject M] :
    IsNoetherianObject ((restrictScalars X φ).obj M) := by
  obtain ⟨U, _, e, he⟩ := exists_forall_mem_span M
  let V (_ : B) : X.Etale := U
  obtain ⟨t, ht⟩ := exists_forall_map_toDisjointUnion (F := M) V fun b ↦ b • e
  refine isNoetherianObject_of_mem_span (F := (restrictScalars X φ).obj M)
    (U := disjointUnion V) t fun W s w ↦ ?_
  obtain ⟨Z, f, hw, h⟩ := he W s w
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  refine ⟨Z, f, hw, ?_⟩
  let N := Submodule.span A (Set.range fun g : Z ⟶ disjointUnion V ↦
    ((restrictScalars X φ).obj M).obj.map g.op t)
  change M.obj.map f.op s ∈ N
  rw [← hc]
  refine N.sum_mem fun g _ ↦ Submodule.subset_span ⟨g ≫ toDisjointUnion V (c g), ?_⟩
  change M.obj.map (g ≫ toDisjointUnion V (c g)).op t = _
  rw [op_comp, M.obj.map_comp, ModuleCat.comp_apply, ht, map_smul]

end Noetherian

/-- The étale sheaves of modules that `a` kills are sheaves of modules over `A ⧸ a`. -/
theorem EtaleSheaf.essImage_restrictScalars {a : A}
    {M : Sheaf X.smallEtaleTopology (ModuleCat.{u} A)} (hM : a • 𝟙 M = 0) :
    (restrictScalars X (Ideal.Quotient.mk (Ideal.span {a}))).essImage M := by
  have := StableSystemCat.full_restrictScalars.{u} (f := Ideal.Quotient.mk (Ideal.span {a}))
    Ideal.Quotient.mk_surjective
  refine Sheaf.essImage_sheafCompose _ (fun P ↦ Presheaf.isSheaf_of_isSheaf_comp _ _ _) fun U ↦
    StableSystemCat.exists_restrictScalars_iso _ ((Ideal.span_singleton_le_iff_mem _).2
      (Module.mem_annihilator.2 fun x ↦ ?_))
  exact congr(($hM).hom.app U x)

end EtaleDuality

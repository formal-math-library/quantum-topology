import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Descent
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Quasi-isomorphisms after sheafification, read on local cycles

A map of complexes of presheaves of modules becomes a quasi-isomorphism after sheafification if
and only if cycles whose images are boundaries are locally boundaries and cycles of the target
are locally images of cycles up to boundaries.

## Main results

* `ClassicalLanglands.DerivedTensor.quasiIso_sheafification_iff_localCycles`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex

universe u

namespace ClassicalLanglands.DerivedTensor

variable {T : TopCat.{u}} {R₀ : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) α]

variable {K L : CochainComplex (PresheafOfModules.{u} R₀) ℤ} (φ : K ⟶ L)

/-- Cycles sent to boundaries are locally boundaries, and cycles of the target are locally images
of cycles up to boundaries. -/
structure IsLocalQuasiIso : Prop where
  /-- A cycle whose image is a boundary is locally a boundary. -/
  injective : ∀ (l n m : ℤ), l + 1 = n → n + 1 = m → ∀ (U : Opens T) (z : (K.X n).obj (op U))
    (w : (L.X l).obj (op U)), (K.d n m).app (op U) z = 0 →
      (φ.f n).app (op U) z = (L.d l n).app (op U) w →
        ∀ x ∈ U, ∃ (V : Opens T) (h : V ≤ U), x ∈ V ∧ ∃ a : (K.X l).obj (op V),
          (K.d l n).app (op V) a = (K.X n).map (homOfLE h).op z
  /-- A cycle of the target is locally the image of a cycle up to a boundary. -/
  surjective : ∀ (l n m : ℤ), l + 1 = n → n + 1 = m → ∀ (U : Opens T) (z : (L.X n).obj (op U)),
    (L.d n m).app (op U) z = 0 → ∀ x ∈ U, ∃ (V : Opens T) (h : V ≤ U), x ∈ V ∧
      ∃ (a : (K.X n).obj (op V)) (b : (L.X l).obj (op V)), (K.d n m).app (op V) a = 0 ∧
        (φ.f n).app (op V) a + (L.d l n).app (op V) b = (L.X n).map (homOfLE h).op z

section Elements

variable (C : CochainComplex (PresheafOfModules.{u} R₀) ℤ)

theorem iCycles_app_injective (n : ℤ) (U : Opens T) :
    Function.Injective ((C.iCycles n).app (op U)) := by
  have := (PresheafOfModules.toPresheaf R₀).map_mono (C.iCycles n)
  exact (AddCommGrpCat.mono_iff_injective _).1
    ((NatTrans.mono_iff_mono_app _).1 this (op U))

theorem exists_iCycles {n m : ℤ} (h : n + 1 = m) {U : Opens T} (z : (C.X n).obj (op U))
    (hz : (C.d n m).app (op U) z = 0) : ∃ c, (C.iCycles n).app (op U) c = z :=
  ((exact_iff_forall_function_exact _).1
    ((ShortComplex.mk (C.iCycles n) (C.d n m) (C.iCycles_d n m)).exact_of_f_is_kernel
      (C.cyclesIsKernel n m ((ComplexShape.up ℤ).next_eq' h))) (op U) z).1 hz

theorem d_iCycles_apply {n m : ℤ} {U : Opens T} (c : (C.cycles n).obj (op U)) :
    (C.d n m).app (op U) ((C.iCycles n).app (op U) c) = 0 :=
  congrArg (fun g : C.cycles n ⟶ C.X m => g.app (op U) c) (C.iCycles_d n m)

theorem homologyπ_app_eq_zero_iff {l n : ℤ} (h : l + 1 = n) {U : Opens T}
    (c : (C.cycles n).obj (op U)) :
    (C.homologyπ n).app (op U) c = 0 ↔
      ∃ w, (C.d l n).app (op U) w = (C.iCycles n).app (op U) c := by
  have hex := (exact_iff_forall_function_exact _).1
    ((ShortComplex.mk (C.toCycles l n) (C.homologyπ n) (C.toCycles_comp_homologyπ l n)).exact_of_g_is_cokernel
      (C.homologyIsCokernel l n ((ComplexShape.up ℤ).prev_eq' h))) (op U) c
  refine hex.trans ⟨fun ⟨w, hw⟩ => ⟨w, ?_⟩, fun ⟨w, hw⟩ => ⟨w, iCycles_app_injective C n U ?_⟩⟩
  · rw [← hw]
    exact (congrArg (fun g : C.X l ⟶ C.X n => g.app (op U) w) (C.toCycles_i l n)).symm
  · refine Eq.trans ?_ hw
    exact congrArg (fun g : C.X l ⟶ C.X n => g.app (op U) w) (C.toCycles_i l n)

theorem homologyπ_app_surjective (n : ℤ) (U : Opens T) :
    Function.Surjective ((C.homologyπ n).app (op U)) := by
  have := (PresheafOfModules.toPresheaf R₀).map_epi (C.homologyπ n)
  exact (AddCommGrpCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 this (op U))

theorem homologyπ_homologyMap_apply (n : ℤ) {U : Opens T} (c : (K.cycles n).obj (op U)) :
    (homologyMap φ n).app (op U) ((K.homologyπ n).app (op U) c) =
      (L.homologyπ n).app (op U) ((cyclesMap φ n).app (op U) c) :=
  congrArg (fun g : K.cycles n ⟶ L.homology n => g.app (op U) c) (homologyπ_naturality φ n)

theorem iCycles_cyclesMap_apply (n : ℤ) {U : Opens T} (c : (K.cycles n).obj (op U)) :
    (L.iCycles n).app (op U) ((cyclesMap φ n).app (op U) c) =
      (φ.f n).app (op U) ((K.iCycles n).app (op U) c) :=
  congrArg (fun g : K.cycles n ⟶ L.X n => g.app (op U) c) (cyclesMap_i φ n)

/-- Maps of presheaves of modules commute with restriction. -/
theorem app_sectionRestrict {M N : PresheafOfModules.{u} R₀} (g : M ⟶ N) {U V : Opens T}
    (h : V ≤ U) (m : M.obj (op U)) :
    g.app (op V) (sectionRestrict M h m) = sectionRestrict N h (g.app (op U) m) :=
  PresheafOfModules.naturality_apply g (homOfLE h).op m

end Elements

/-- A map of complexes of presheaves becomes a quasi-isomorphism of sheaves exactly when it is
locally bijective on homology. -/
theorem quasiIso_sheafification_iff_locallyBijective :
    QuasiIso (((PresheafOfModules.sheafification α).mapHomologicalComplex _).map φ) ↔
      ∀ n, Presheaf.IsLocallyInjective (Opens.grothendieckTopology T)
          ((PresheafOfModules.toPresheaf R₀).map (homologyMap φ n)) ∧
        Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
          ((PresheafOfModules.toPresheaf R₀).map (homologyMap φ n)) := by
  have : (PresheafOfModules.sheafification.{u} α).Additive :=
    (PresheafOfModules.sheafificationAdjunction α).left_adjoint_additive
  rw [quasiIso_map_iff_isIso_map]
  refine forall_congr' fun n => ?_
  rw [← GrothendieckTopology.W_iff_isLocallyBijective, GrothendieckTopology.W_iff,
    ← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf R), ← Functor.comp_map]
  exact NatIso.isIso_map_iff (PresheafOfModules.sheafificationCompToSheaf α) _

/-- A map of complexes of presheaves becomes a quasi-isomorphism after sheafification exactly when
it is one on local cycles. -/
theorem quasiIso_sheafification_iff_localCycles :
    QuasiIso (((PresheafOfModules.sheafification α).mapHomologicalComplex _).map φ) ↔
      IsLocalQuasiIso φ := by
  rw [quasiIso_sheafification_iff_locallyBijective]
  constructor
  · intro H
    refine ⟨fun l n m hl hm U z w hz hzw x hx => ?_, fun l n m hl hm U z hz x hx => ?_⟩
    · obtain ⟨c, rfl⟩ := exists_iCycles K hm z hz
      have := (H n).1
      have h0 : ((PresheafOfModules.toPresheaf R₀).map (homologyMap φ n)).app (op U)
          ((K.homologyπ n).app (op U) c) =
        ((PresheafOfModules.toPresheaf R₀).map (homologyMap φ n)).app (op U) 0 := by
        rw [map_zero]
        refine (homologyπ_homologyMap_apply φ n c).trans ?_
        exact (homologyπ_app_eq_zero_iff L hl _).2
          ⟨w, hzw.symm.trans (iCycles_cyclesMap_apply φ n c).symm⟩
      obtain ⟨V, i, hi, hxV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology T)
        ((PresheafOfModules.toPresheaf R₀).map (homologyMap φ n)) _ _ h0 x hx
      refine ⟨V, i.le, hxV, ?_⟩
      have e : (K.homologyπ n).app (op V) ((K.cycles n).map i.op c) = 0 :=
        (PresheafOfModules.naturality_apply (K.homologyπ n) i.op c).trans (hi.trans (map_zero _))
      obtain ⟨a, ha⟩ := (homologyπ_app_eq_zero_iff K hl _).1 e
      exact ⟨a, ha.trans (PresheafOfModules.naturality_apply (K.iCycles n) i.op c)⟩
    · obtain ⟨c, rfl⟩ := exists_iCycles L hm z hz
      have := (H n).2
      obtain ⟨V, i, ⟨t, ht⟩, hxV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology T)
        ((PresheafOfModules.toPresheaf R₀).map (homologyMap φ n)) ((L.homologyπ n).app (op U) c)
          x hx
      obtain ⟨c', rfl⟩ := homologyπ_app_surjective K n V t
      have e : (L.homologyπ n).app (op V)
          (sectionRestrict (L.cycles n) i.le c - (cyclesMap φ n).app (op V) c') = 0 := by
        rw [map_sub, sub_eq_zero, app_sectionRestrict]
        exact ht.symm.trans (homologyπ_homologyMap_apply φ n c')
      obtain ⟨b, hb⟩ := (homologyπ_app_eq_zero_iff L hl _).1 e
      refine ⟨V, i.le, hxV, (K.iCycles n).app (op V) c', b, d_iCycles_apply K c', ?_⟩
      rw [hb, map_sub, iCycles_cyclesMap_apply, add_sub_cancel, app_sectionRestrict]
      rfl
  · intro H n
    refine ⟨⟨fun {U} t t' htt' x hx => ?_⟩, ⟨fun {U} t x hx => ?_⟩⟩
    · obtain ⟨U⟩ := U
      obtain ⟨c, rfl⟩ := homologyπ_app_surjective K n U t
      obtain ⟨c', rfl⟩ := homologyπ_app_surjective K n U t'
      have e : (L.homologyπ n).app (op U) ((cyclesMap φ n).app (op U) (c - c')) = 0 := by
        rw [← homologyπ_homologyMap_apply, map_sub, map_sub, sub_eq_zero]
        exact htt'
      obtain ⟨w, hw⟩ := (homologyπ_app_eq_zero_iff L (sub_add_cancel n 1) _).1 e
      obtain ⟨V, h, hxV, a, ha⟩ := H.injective (n - 1) n (n + 1) (sub_add_cancel n 1) rfl U
        ((K.iCycles n).app (op U) (c - c')) w (d_iCycles_apply K _)
        ((iCycles_cyclesMap_apply φ n _).symm.trans hw.symm) x hx
      refine ⟨V, homOfLE h, ?_, hxV⟩
      have e' : (K.homologyπ n).app (op V) (sectionRestrict (K.cycles n) h (c - c')) = 0 :=
        (homologyπ_app_eq_zero_iff K (sub_add_cancel n 1) _).2
          ⟨a, ha.trans (app_sectionRestrict (K.iCycles n) h _).symm⟩
      rw [map_sub, map_sub, sub_eq_zero, app_sectionRestrict, app_sectionRestrict] at e'
      exact e'
    · obtain ⟨c, rfl⟩ := homologyπ_app_surjective L n U t
      obtain ⟨V, h, hxV, a, b, ha, hab⟩ := H.surjective (n - 1) n (n + 1) (sub_add_cancel n 1) rfl U
        ((L.iCycles n).app (op U) c) (d_iCycles_apply L _) x hx
      obtain ⟨c', rfl⟩ := exists_iCycles K rfl a ha
      refine ⟨V, homOfLE h, ⟨(K.homologyπ n).app (op V) c', ?_⟩, hxV⟩
      refine (homologyπ_homologyMap_apply φ n c').trans ?_
      refine Eq.trans ?_ (app_sectionRestrict (L.homologyπ n) h c)
      rw [← sub_eq_zero, ← map_sub, homologyπ_app_eq_zero_iff L (sub_add_cancel n 1)]
      refine ⟨-b, ?_⟩
      rw [map_neg, map_sub, iCycles_cyclesMap_apply, app_sectionRestrict]
      refine Eq.trans ?_ (congrArg (HSub.hSub _) hab)
      rw [sub_add_cancel_left]

end ClassicalLanglands.DerivedTensor

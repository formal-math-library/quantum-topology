/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction

/-!
# D-modules determined on an open subset

Let `W` be an open subset meeting every affine open in a quasi-compact set and let the sections of
`M` over every open `V` be those over `V ⊓ W`, as for a direct image from `W`. Then `M` is
quasi-coherent as soon as it is so on `W`, and maps into `M` are maps over `W`.

## Main results

* `SheafOfModules.bijective_overFunctor_map`
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isQuasicoherent_restrict`
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_bijective_restriction`
* `ClassicalLanglands.isQuasicoherentDModule_of_bijective_restriction`
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K B : SheafOfModules.{u} R} {W : Opens X}

/-- Maps into a sheaf whose sections are determined on `W` are maps over `W`. -/
theorem bijective_overFunctor_map
    (hB : ∀ V : Opens X, Function.Bijective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) :
    Function.Bijective (fun f : K ⟶ B => f.over W) := by
  refine ⟨fun f g h => ?_, fun g => exists_over_map_eq hB g⟩
  ext ⟨V⟩ s
  refine (hB V).1 ?_
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  exact congr(($h).val.app (op (Over.mk (homOfLE (inf_le_right : V ⊓ W ≤ W))))
    (K.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s))

end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {M : Y.Modules}

/-- A module localizing on the image of an open subset restricts to one localizing on it. -/
theorem IsLocalizingOn.restrict (f : X ⟶ Y) [IsOpenImmersion f] {V : X.Opens}
    (h : M.IsLocalizingOn (f ''ᵁ V)) : (M.restrict f).IsLocalizingOn V := by
  have hsmul {U : X.Opens} (hU : U ≤ V) (r : Γ(X, V)) (x : Γ(M.restrict f, U)) (n : ℕ) :
      (M.restrictAppIso f U).hom (X.presheaf.map (homOfLE hU).op r ^ n • x) =
        Y.presheaf.map (homOfLE (f.image_mono hU)).op ((f.appIso V).inv r) ^ n •
          (M.restrictAppIso f U).hom x := by
    refine (smul_restrictAppIso_hom_apply _ _ _ _ _).trans (congrArg (· • _) ?_)
    rw [map_pow]
    exact congrArg (· ^ n) (ConcreteCategory.congr_hom
      (Scheme.Hom.appIso_inv_naturality f (homOfLE hU).op) r)
  refine ⟨fun r s => ?_, fun r t ht => ?_⟩
  · obtain ⟨n, t, ht⟩ := h.exists_lift ((f.appIso V).inv r)
      (M.res (Scheme.image_basicOpen f r).ge ((M.restrictAppIso f _).hom s))
    refine ⟨n, (M.restrictAppIso f V).inv t,
      (ConcreteCategory.bijective_of_isIso (M.restrictAppIso f _).hom).1 ?_⟩
    rw [hsmul]
    refine res_injective_of_le (Scheme.image_basicOpen f r).ge (Scheme.image_basicOpen f r).le ?_
    refine Eq.trans ?_ (ht.trans ?_)
    · change M.res _ (M.res (f.image_mono (X.basicOpen_le r)) t) = _
      exact res_res (M := M) (f.image_mono (X.basicOpen_le r)) (Scheme.image_basicOpen f r).ge t
    · simp only [res_smul, map_pow, ← ConcreteCategory.comp_apply, Category.assoc,
        ← Functor.map_comp, ← op_comp, homOfLE_comp]
  · obtain ⟨n, hn⟩ := h.exists_torsion ((f.appIso V).inv r) ((M.restrictAppIso f V).hom t) (by
      refine res_injective_of_le (Scheme.image_basicOpen f r).le (Scheme.image_basicOpen f r).ge ?_
      rw [res_res]
      refine Eq.trans ?_ (map_zero _).symm
      exact congrArg (M.restrictAppIso f _).hom ht)
    refine ⟨n, (ConcreteCategory.bijective_of_isIso (M.restrictAppIso f V).hom).1 ?_⟩
    refine Eq.trans ?_ (hn.trans (map_zero _).symm)
    refine (smul_restrictAppIso_hom_apply _ _ _ _ _).trans (congrArg (· • _) ?_)
    exact map_pow _ r n

/-- If the sections of `M` are those over the intersection with an open `W` with quasi-compact
inclusion and `M` is quasi-coherent on `W`, it is quasi-coherent. -/
theorem isQuasicoherent_of_isQuasicoherent_restrict {W : Y.Opens} [QuasiCompact W.ι]
    [(M.restrict W.ι).IsQuasicoherent]
    (hbij : ∀ V : Y.Opens, Function.Bijective (M.res (inf_le_left : V ⊓ W ≤ V))) :
    M.IsQuasicoherent := by
  have hpush : ((pushforward W.ι).obj (M.restrict W.ι)).IsQuasicoherent :=
    isQuasicoherent_pushforward_obj W.ι
  have : IsIso ((restrictAdjunction W.ι).unit.app M) := Hom.isIso_iff_isIso_app.2 fun U => by
    rw [restrictAdjunction_unit_app_app]
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    have e : W.ι ''ᵁ W.ι ⁻¹ᵁ U = U ⊓ W := by
      rw [W.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    have h1 : Function.Bijective (M.res e.le) :=
      ⟨res_injective_of_le e.le e.ge, fun x => ⟨M.res e.ge x, by rw [res_res, res_self]⟩⟩
    change Function.Bijective (M.res (W.ι.image_preimage_le U))
    have h2 : M.res (W.ι.image_preimage_le U) =
        M.res e.le ∘ M.res (inf_le_left : U ⊓ W ≤ U) := funext fun x => (res_res _ e.le x).symm
    exact h2 ▸ h1.comp (hbij U)
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (asIso ((restrictAdjunction W.ι).unit.app M)).symm hpush

/-- Let `W` meet every affine open in a quasi-compact set and let the sections of `M` be those
over the intersection with `W`. If `M` is localizing on the affine opens inside `W`, it is
quasi-coherent. -/
theorem isQuasicoherent_of_bijective_restriction {W : Y.Opens}
    (hW : ∀ U : Y.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : Y.Opens) : Set Y))
    (hbij : ∀ V : Y.Opens, Function.Bijective (M.res (inf_le_left : V ⊓ W ≤ V)))
    (hloc : ∀ U : Y.Opens, IsAffineOpen U → U ≤ W → M.IsLocalizingOn U) :
    M.IsQuasicoherent := by
  have : QuasiCompact W.ι := by
    refine quasiCompact_iff_forall_isAffineOpen.2 fun U hU => ?_
    rw [W.ι.isOpenEmbedding.isCompact_iff]
    convert hW U hU using 1
    rw [← Scheme.Hom.coe_image, W.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_comm]
  have : (M.restrict W.ι).IsQuasicoherent :=
    (isQuasicoherent_iff_forall_isLocalizingOn _).2 fun V hV =>
      (hloc _ (hV.image_of_isOpenImmersion W.ι) (W.ι_image_le V)).restrict W.ι
  exact isQuasicoherent_of_isQuasicoherent_restrict hbij

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

/-- Let `W` meet every affine open in a quasi-compact set and let the sections of `M` be those
over the intersection with `W`. If `M` is localizing on the affine opens inside `W`, it is a
quasi-coherent D-module. -/
theorem isQuasicoherentDModule_of_bijective_restriction
    (hW : ∀ U : X.left.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : X.left.Opens) : Set X.left))
    (hbij : ∀ V : X.left.Opens, Function.Bijective
      (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hloc : ∀ U : X.left.Opens, IsAffineOpen U → U ≤ W →
      ((forgetAction X).obj M).IsLocalizingOn U) :
    isQuasicoherentDModule X M :=
  Scheme.Modules.isQuasicoherent_of_bijective_restriction (M := (forgetAction X).obj M) hW hbij hloc

end ClassicalLanglands

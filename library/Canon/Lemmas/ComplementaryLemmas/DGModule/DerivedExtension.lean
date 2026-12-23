import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeShift
import Canon.Lemmas.InfinityCat.LocalizationAdjunction
import Canon.Lemmas.InfinityCat.PrLLimits.ColimitClause

/-!
# Derived extension of scalars

Extension of scalars along a map `A ⟶ B` of dg algebras is defined on semifree modules, hence on the
semifree resolution of any dg module.  It is left adjoint to restriction of scalars once the
quasi-isomorphisms are inverted.

## Main definitions and results

* `ComplementaryLemmas.derivedExtension φ`: extension of scalars of the semifree resolution;
* `ComplementaryLemmas.exists_adjunction_restriction`: the adjunction, for any functor that restricts the
  scalars of dg modules.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DGModule CobordismGeneral.Localisation

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B)

/-- Extension of scalars of the semifree resolution of a dg module. -/
def derivedExtension : DGModule A ⥤ DGModule B :=
  resolutionFunctor A ⋙ SemifreeModuleCat.baseChangeFunctor φ ⋙ inducedFunctor _

theorem quasiIsomorphisms_derivedExtension_map {M N : DGModule A} {f : M ⟶ N}
    (hf : quasiIsomorphisms A f) : quasiIsomorphisms B ((derivedExtension φ).map f) :=
  SemifreeModule.quasiIsomorphisms_baseChangeHom _ φ (quasiIsomorphisms_resolutionFunctor_map hf)

/-- The map `m ↦ 1 ⊗ m` from the resolution. -/
def extensionUnit :
    resolutionFunctor A ⋙ inducedFunctor _ ⟶ derivedExtension φ ⋙ restrictFunctor φ where
  app _ := toBaseChangeHom φ _
  naturality _ _ _ := toBaseChangeHom_naturality φ _

/-- The multiplication map from the extension of a restriction. -/
def extensionCounit : restrictFunctor φ ⋙ derivedExtension φ ⟶ 𝟭 (DGModule B) where
  app _ := baseChangeLift φ ((resolutionCounit A).app _)
  naturality _ _ _ := baseChangeLift_naturality φ _ _ _ _ ((resolutionCounit A).naturality _)

/-- On a resolved module the counit undoes the unit. -/
theorem extensionUnit_counit (N : DGModule B) :
    (extensionUnit φ).app ((restrictFunctor φ).obj N) ≫
      (restrictFunctor φ).map ((extensionCounit φ).app N) =
        (resolutionCounit A).app ((restrictFunctor φ).obj N) :=
  toBaseChangeHom_baseChangeLift φ _

/-- A map into a semifree module, extended to the base change of its target, is the base change of
the map. -/
theorem baseChangeLift_comp_toBaseChangeHom {M N : SemifreeModule A}
    (f : M.toDGModule ⟶ N.toDGModule) :
    baseChangeLift φ (f ≫ toBaseChangeHom φ N) = SemifreeModule.baseChangeHom φ f :=
  (M.baseChange φ).hom_ext fun i => (baseChangeLift_gen φ _ i).trans
    (SemifreeModule.baseChangeHom_gen φ f i).symm

/-- The extension of the unit, followed by the counit, is a quasi-isomorphism. -/
theorem quasiIsomorphisms_extension_unit_counit (M : DGModule A) :
    quasiIsomorphisms B ((derivedExtension φ).map ((extensionUnit φ).app M) ≫
      (extensionCounit φ).app ((derivedExtension φ).obj M)) := by
  let ε := (resolutionCounit A).app ((inducedFunctor _).obj ((resolutionFunctor A).obj M))
  have h : (derivedExtension φ).map ((extensionUnit φ).app M) ≫
      (extensionCounit φ).app ((derivedExtension φ).obj M) = SemifreeModule.baseChangeHom φ ε := by
    refine Eq.trans ?_ (baseChangeLift_comp_toBaseChangeHom φ ε)
    refine (baseChangeLift_naturality φ _ (𝟙 _) (ε ≫ (extensionUnit φ).app M) _ ?_).trans
      (Category.comp_id _)
    exact ((resolutionCounit A).naturality ((extensionUnit φ).app M)).trans
      (Category.comp_id _).symm
  exact h ▸ SemifreeModule.quasiIsomorphisms_baseChangeHom _ φ
    (quasiIsomorphisms_resolutionCounit_app _)

variable {LA LB : SSet.QCat.{u + 1}} {i : nerveQCat (DGModule A) ⟶ LA}
  {j : nerveQCat (DGModule B) ⟶ LB}

/-- **Derived extension of scalars is left adjoint to restriction of scalars.** -/
theorem exists_adjunction_restriction
    (hi : IsLocalizationAt (nerveEdges (quasiIsomorphisms A)) i.hom)
    (hj : IsLocalizationAt (nerveEdges (quasiIsomorphisms B)) j.hom) {R : LB ⟶ LA}
    (hR : AreNaturallyEquivalent (j.hom ≫ R.hom) (nerveMap (restrictFunctor φ) ≫ i.hom)) :
    ∃ L : LA ⟶ LB, AreNaturallyEquivalent (i.hom ≫ L.hom) (nerveMap (derivedExtension φ) ≫ j.hom) ∧
      Nonempty (InfinityCat.Adjunction L R) := by
  suffices h : ∃ (L : LA ⟶ LB) (R : LB ⟶ LA),
      AreNaturallyEquivalent (i.hom ≫ L.hom) (nerveMap (derivedExtension φ) ≫ j.hom) ∧
        AreNaturallyEquivalent (j.hom ≫ R.hom) (nerveMap (restrictFunctor φ) ≫ i.hom) ∧
          Nonempty (InfinityCat.Adjunction L R) by
    obtain ⟨L, R', hL, hR', ⟨a⟩⟩ := h
    have := LA.property
    have := LB.property
    exact ⟨L, hL, nonempty_adjunction_of_areNaturallyEquivalent_right a
      (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hj LA.property
        (natEquiv_of_areNaturallyEquivalent (hR'.trans hR.symm))))⟩
  have hA {M N : DGModule A} {f : M ⟶ N} (hf : quasiIsomorphisms A f) :
      IsIso ((localFunctor i).map f) := isIso_localFunctor_map i f (hi.1 _ hf)
  have hB {M N : DGModule B} {f : M ⟶ N} (hf : quasiIsomorphisms B f) :
      IsIso ((localFunctor j).map f) := isIso_localFunctor_map j f (hj.1 _ hf)
  have (M : DGModule A) :
      IsIso ((Functor.whiskerRight (resolutionCounit A) (localFunctor i)).app M) :=
    hA (quasiIsomorphisms_resolutionCounit_app M)
  have : IsIso (Functor.whiskerRight (resolutionCounit A) (localFunctor i)) :=
    NatIso.isIso_of_isIso_app _
  let θ := inv (Functor.whiskerRight (resolutionCounit A) (localFunctor i)) ≫
    Functor.whiskerRight (extensionUnit φ) (localFunctor i)
  have hθ (M : DGModule A) : (localFunctor i).map ((resolutionCounit A).app M) ≫ θ.app M =
      (localFunctor i).map ((extensionUnit φ).app M) :=
    NatTrans.congr_app (IsIso.hom_inv_id_assoc
      (Functor.whiskerRight (resolutionCounit A) (localFunctor i))
      (Functor.whiskerRight (extensionUnit φ) (localFunctor i))) M
  refine exists_adjunction_of_realised hi hj (derivedExtension φ) (restrictFunctor φ)
    (fun _ _ f hf => hj.1 _ (quasiIsomorphisms_derivedExtension_map φ hf))
    (fun _ _ f hf => hi.1 _ (quasiIsomorphisms_restrictHom φ hf)) (θu := θ)
    ((IsRealised.map i (resolutionCounit A)).inv.comp (IsRealised.map i (extensionUnit φ)))
    (IsRealised.map j (extensionCounit φ)) (fun Λ s M => ?_) (fun Λ t N => ?_)
  · have h₁ := hA (quasiIsomorphisms_resolutionCounit_app M)
    have h₂ := hB (quasiIsomorphisms_extension_unit_counit φ M)
    refine (isIso_comp_left_iff
      (Λ.map ((localFunctor i).map ((resolutionCounit A).app M))) _).1 ?_
    have h₃ := s.hom.naturality ((extensionUnit φ).app M)
    rw [← Λ.map_comp_assoc, hθ]
    refine (congrArg IsIso ((reassoc_of% h₃) _)).mpr ?_
    refine (isIso_comp_left_iff (s.hom.app _) _).2 ?_
    refine (congrArg IsIso ((localFunctor j).map_comp _ _)).mp h₂
  · have h₁ := hA (quasiIsomorphisms_resolutionCounit_app ((restrictFunctor φ).obj N))
    refine (isIso_comp_left_iff
      ((localFunctor i).map ((resolutionCounit A).app ((restrictFunctor φ).obj N))) _).1 ?_
    have h₃ := t.inv.naturality ((extensionCounit φ).app N)
    refine (congrArg IsIso ((reassoc_of% (hθ ((restrictFunctor φ).obj N))) _)).mpr ?_
    refine (congrArg (fun α => IsIso ((localFunctor i).map ((extensionUnit φ).app _) ≫ α)) h₃).mp ?_
    have h₄ := congrArg (localFunctor i).map (extensionUnit_counit φ N)
    rw [Functor.map_comp] at h₄
    refine (congrArg IsIso ((reassoc_of% h₄) (t.inv.app N))).mpr ?_
    exact (isIso_comp_left_iff _ _).2 inferInstance

end ComplementaryLemmas

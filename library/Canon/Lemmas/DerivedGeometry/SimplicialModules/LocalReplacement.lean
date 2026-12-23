import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.HomotopyPresentable
import Canon.Lemmas.Algebra.SimplicialModules.ConstantReplacement
import Canon.Lemmas.Algebra.SimplicialModules.Grothendieck
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.DerivedRectification.Functor
import Canon.Lemmas.InfinityCat.LocalizationDescent

/-!
# Local replacements of complexes of simplicial modules

A fibrant replacement of the total complex of the cotensors takes total quasi-isomorphisms to
quasi-isomorphisms and is a quasi-isomorphism on its values.  So a map of complexes is inverted by
a localisation at the total quasi-isomorphisms only if it is one, and every map of the homotopy
category of the localisation is, up to isomorphism of arrows, the image of a map of complexes.

## Main results

* `SimplicialDifferential.exists_localReplacement`.
* `SimplicialDifferential.totalQuasiIsos_of_isIso`.
* `SimplicialDifferential.exists_arrowMk_iso_map`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SimplicialDifferential

variable (A : SimplicialObject CommRingCat.{u})

/-- Let `t : M ⟶ T M` and `η : M ⟶ R M` be natural, `t` in `W'` and `η` in `W ≤ W'`, and let `T`
send `W'` to `W`. Then `M ⟶ R (T M)` is a local replacement for `W'`. -/
private theorem exists_localReplacement_of_le {C : Type*} [Category* C] {W W' : MorphismProperty C}
    [W.HasTwoOutOfThreeProperty] [W'.IsStableUnderComposition] (hW : W ≤ W')
    {P : ObjectProperty C} {T : C ⥤ C} (t : 𝟭 C ⟶ T) (ht : ∀ M, W' (t.app M))
    (hT : ∀ ⦃M N : C⦄ (f : M ⟶ N), W' f → W (T.map f)) (htT : ∀ M, W (t.app (T.obj M)))
    {R : C ⥤ P.FullSubcategory} (η : 𝟭 C ⟶ R ⋙ P.ι) (hη : ∀ M, W (η.app M)) :
    ∃ (F : C ⥤ C) (c : 𝟭 C ⟶ F), (∀ M, P (F.obj M)) ∧ (∀ M, W' (c.app M)) ∧
      (∀ ⦃M N : C⦄ (f : M ⟶ N), W' f → W (F.map f)) ∧ ∀ M, W (c.app (F.obj M)) := by
  refine ⟨T ⋙ R ⋙ P.ι, t ≫ Functor.whiskerLeft T η, fun M => (R.obj (T.obj M)).property,
    fun M => W'.comp_mem _ _ (ht M) (hW _ (hη _)), fun M N f hf => ?_, fun M => ?_⟩
  · exact W.of_precomp _ _ (hη (T.obj M))
      ((η.naturality (T.map f)) ▸ W.comp_mem _ _ (hT f hf) (hη _))
  · refine W.comp_mem _ _ (W.of_precomp _ _ (hη (T.obj M)) ?_) (hη _)
    exact (t.naturality (η.app (T.obj M))) ▸ W.comp_mem _ _ (htT M) (hT _ (hW _ (hη _)))

/-- The class of total quasi-isomorphisms has local replacements by fibrant complexes. -/
theorem exists_localReplacement :
    ∃ (C : ModuleComplex A ⥤ ModuleComplex A) (c : 𝟭 (ModuleComplex A) ⟶ C),
      (∀ M, IsFibrantComplex _ (C.obj M)) ∧ (∀ M, totalQuasiIsos A (c.app M)) ∧
      (∀ ⦃M N⦄ (f : M ⟶ N), totalQuasiIsos A f → QuasiIso (C.map f)) ∧
      ∀ M, QuasiIso (c.app (C.obj M)) := by
  have : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
    isGrothendieckAbelian _
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u}
    (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
  have h₁ := fun (M N : ModuleComplex A) (f : M ⟶ N) (hf : totalQuasiIsos A f) =>
    (HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_cotensorTotal_map hf)
  have h₂ := fun M => (HomologicalComplex.mem_quasiIso_iff _).2
    (quasiIso_toCotensorTotal_cotensorTotal (A := A) M)
  have h₃ := fun M => (HomologicalComplex.mem_quasiIso_iff _).2 (hη M).2
  obtain ⟨F, c, hF, hc, hFc, hcF⟩ := exists_localReplacement_of_le quasiIso_le_totalQuasiIsos
    (toCotensorTotal A) totalQuasiIsos_toCotensorTotal h₁ h₂ η h₃
  exact ⟨F, c, hF, hc, fun _ _ f hf => (HomologicalComplex.mem_quasiIso_iff _).1 (hFc f hf),
    fun M => (HomologicalComplex.mem_quasiIso_iff _).1 (hcF M)⟩

variable {A}

attribute [local instance] HasDerivedCategory.standard

section

variable {D : SSet.{u + 1}} [Quasicategory D] {j : nerve (ModuleComplex A) ⟶ D}
  (hj : IsLocalizationAt (nerveEdges (totalQuasiIsos A)) j)

include hj

/-- **The class of total quasi-isomorphisms is saturated**: it contains every map that becomes
invertible in the localisation. -/
theorem totalQuasiIsos_of_isIso {M N : ModuleComplex A} (f : M ⟶ N)
    (hf : IsIso ((nerveToHo ⋙
      Truncated.mapHomotopyCategory ((truncation 2).map j)).map f)) :
    totalQuasiIsos A f := by
  let L := nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map j)
  have : L.IsLocalization (totalQuasiIsos A) := isLocalization_nerveToHo_comp hj
  obtain ⟨C, c, -, hc, hC, -⟩ := exists_localReplacement A
  let e := ChainComplex.cochainComplexEquivalence
    (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
  have hH : (totalQuasiIsos A).IsInvertedBy (C ⋙ e.functor ⋙ DerivedCategory.Q) := fun M N g hg =>
    have := (quasiIso_cochainComplexEquivalence_functor_map_iff (C.map g)).2 (hC g hg)
    inferInstanceAs (IsIso (DerivedCategory.Q.map (e.functor.map (C.map g))))
  let G := Localization.lift _ hH L
  have hiso : IsIso ((C ⋙ e.functor ⋙ DerivedCategory.Q).map f) :=
    (NatIso.isIso_map_iff (Localization.fac _ hH L) f).1
      (Functor.map_isIso G (L.map f))
  have hq : QuasiIso (C.map f) :=
    (quasiIso_cochainComplexEquivalence_functor_map_iff (C.map f)).1
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ (e.functor.map (C.map f))).1 hiso)
  refine totalQuasiIsos_of_comp_right (hc N) ?_
  rw [show f ≫ c.app N = c.app M ≫ C.map f from c.naturality f]
  exact (totalQuasiIsos A).comp_mem _ _ (hc M) (quasiIso_le_totalQuasiIsos _ hq)

/-- **Every map of the homotopy category of the localisation comes from a map of complexes**, up
to isomorphism of arrows. -/
theorem exists_arrowMk_iso_map {a b : ((truncation 2).obj D).HomotopyCategory} (g : a ⟶ b) :
    ∃ (M N : ModuleComplex A) (f : M ⟶ N), Nonempty (Arrow.mk ((nerveToHo ⋙
      Truncated.mapHomotopyCategory ((truncation 2).map j)).map f) ≅ Arrow.mk g) := by
  have : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
    isGrothendieckAbelian _
  let L := nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map j)
  have : L.IsLocalization (totalQuasiIsos A) := isLocalization_nerveToHo_comp hj
  obtain ⟨C, c, hfib, hc, hC, -⟩ := exists_localReplacement A
  let e := ChainComplex.cochainComplexEquivalence
    (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
  let H := C ⋙ e.functor ⋙ DerivedCategory.Q
  have hH : (totalQuasiIsos A).IsInvertedBy H := fun M N g hg =>
    have := (quasiIso_cochainComplexEquivalence_functor_map_iff (C.map g)).2 (hC g hg)
    inferInstanceAs (IsIso (DerivedCategory.Q.map (e.functor.map (C.map g))))
  have hF : (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).IsInvertedBy (e.inverse ⋙ L) :=
    fun M N g hg =>
      have : QuasiIso g := hg
      Localization.inverts L (totalQuasiIsos A) _
        (quasiIso_le_totalQuasiIsos _ (DerivedRectification.quasiIso_inverse_map g))
  let G := Localization.lift H hH L
  let F := Localization.lift (e.inverse ⋙ L) hF DerivedCategory.Q
  have : ∀ M, IsIso ((Functor.whiskerRight c L).app M) := fun M =>
    Localization.inverts L (totalQuasiIsos A) _ (hc M)
  have : IsIso (Functor.whiskerRight c L) := NatIso.isIso_of_isIso_app _
  let θ : L ⋙ G ⋙ F ≅ L :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Localization.fac H hH L) F ≪≫
      Functor.isoWhiskerLeft (C ⋙ e.functor) (Localization.fac (e.inverse ⋙ L) hF
        DerivedCategory.Q) ≪≫
      Functor.isoWhiskerLeft C (Functor.isoWhiskerRight e.unitIso.symm L) ≪≫
      (asIso (Functor.whiskerRight c L)).symm
  have : Localization.Lifting L (totalQuasiIsos A) L (G ⋙ F) := ⟨θ⟩
  let κ : G ⋙ F ≅ 𝟭 _ :=
    Localization.liftNatIso L (totalQuasiIsos A) L L (G ⋙ F) (𝟭 _) (Iso.refl L)
  have := Localization.essSurj L (totalQuasiIsos A)
  let M := L.objPreimage a
  let N := L.objPreimage b
  let g' : L.obj M ⟶ L.obj N := (L.objObjPreimageIso a).hom ≫ g ≫ (L.objObjPreimageIso b).inv
  let τ := Localization.fac H hH L
  have := ((isFibrantComplex_iff_isKInjective _).1 (hfib N)).1
  obtain ⟨h, hh⟩ := CochainComplex.exists_Q_map_eq (τ.inv.app M ≫ G.map g' ≫ τ.hom.app N :
    DerivedCategory.Q.obj (e.functor.obj (C.obj M)) ⟶
      DerivedCategory.Q.obj (e.functor.obj (C.obj N)))
  let σ := Localization.fac (e.inverse ⋙ L) hF DerivedCategory.Q
  let i₁ : Arrow.mk (F.map (DerivedCategory.Q.map h)) ≅ Arrow.mk (L.map (e.inverse.map h)) :=
    Arrow.isoMk' _ _ (σ.app _) (σ.app _) (σ.hom.naturality h).symm
  let i₂ : Arrow.mk (G.map g') ≅ Arrow.mk (DerivedCategory.Q.map h) :=
    Arrow.isoMk' _ _ (τ.app M) (τ.app N)
      ((congrArg ((τ.app M).hom ≫ ·) hh).trans (τ.hom_inv_id_app_assoc M _))
  let i₃ : Arrow.mk ((G ⋙ F).map g') ≅ Arrow.mk g' :=
    Arrow.isoMk' _ _ (κ.app _) (κ.app _) (κ.hom.naturality g').symm
  let i₄ : Arrow.mk g' ≅ Arrow.mk g :=
    Arrow.isoMk' _ _ (L.objObjPreimageIso a) (L.objObjPreimageIso b) (by simp [g'])
  exact ⟨_, _, e.inverse.map h, ⟨i₁.symm ≪≫ (F.mapArrow.mapIso i₂).symm ≪≫ i₃ ≪≫ i₄⟩⟩

end

end SimplicialDifferential

end

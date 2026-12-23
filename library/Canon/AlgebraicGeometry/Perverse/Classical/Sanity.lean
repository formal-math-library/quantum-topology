import Canon.AlgebraicGeometry.Perverse.Classical
import Mathlib.RingTheory.KrullDimension.Field

universe w u

open CategoryTheory Limits Set AlgebraicGeometry

namespace PerverseSheafClassicalSanity

section SectionsSupportedIn

variable {Y : TopCat.{u}} (R : Type u) [Ring R]

/-- The unit of inverse and direct image along the inclusion of the empty complement of `univ`
vanishes: every sheaf on the empty space is zero, so `j_* j^* F` has only zero sections.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem unit_app_univ_eq_zero (F : Y.Sheaf (ModuleCat.{u} R)) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ((univ : Set Y)ᶜ : Set Y) ⟶ Y)).unit.app F = 0 := by
  apply Sheaf.hom_ext
  ext W x
  have hE : IsEmpty ((univ : Set Y)ᶜ : Set Y) := ⟨fun p => p.2 (mem_univ _)⟩
  have hW : ∀ U : TopologicalSpace.Opens (TopCat.of ((univ : Set Y)ᶜ : Set Y)), U = ⊥ :=
    fun U => TopologicalSpace.Opens.ext (Set.eq_empty_of_isEmpty _)
  have hz : ∀ U : TopologicalSpace.Opens (TopCat.of ((univ : Set Y)ᶜ : Set Y)),
      Subsingleton (((TopCat.Sheaf.pullback (ModuleCat.{u} R)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of ((univ : Set Y)ᶜ : Set Y) ⟶ Y)).obj F).obj.obj (Opposite.op U)) := by
    intro U
    rw [hW U]
    have h := TopCat.Sheaf.isTerminalOfEmpty ((TopCat.Sheaf.pullback (ModuleCat.{u} R)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of ((univ : Set Y)ᶜ : Set Y) ⟶ Y)).obj F)
    have e := h.hom_ext (𝟙 _) 0
    refine ⟨fun a b => ?_⟩
    have ha : a = 0 := by simpa using congrArg (fun f => f.hom a) e
    have hb : b = 0 := by simpa using congrArg (fun f => f.hom b) e
    rw [ha, hb]
  exact @Subsingleton.elim _ (hz ((TopologicalSpace.Opens.map _).obj W.unop)) _ _

/-- `Γ_Y = 𝟭`: for `S = univ` the inclusion `Γ_S(F) ⟶ F` is an isomorphism for every sheaf `F`.
Fails if the unit is taken along `S ↪ Y` (then `Γ_Y(F) = 0`).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem isIso_sectionsSupportedIn_univ_ι (F : Y.Sheaf (ModuleCat.{u} R)) :
    IsIso ((kernel.ι (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ((univ : Set Y)ᶜ : Set Y) ⟶ Y)).unit).app F) := by
  have hc := kernelComparison_comp_ι (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ((univ : Set Y)ᶜ : Set Y) ⟶ Y)).unit ((evaluation _ _).obj F)
  simp only [evaluation_obj_map] at hc
  rw [← hc]
  have : IsIso (kernel.ι ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ((univ : Set Y)ᶜ : Set Y) ⟶ Y)).unit.app F)) := by
    rw [unit_app_univ_eq_zero]
    infer_instance
  infer_instance

/-- `Γ_Y(F) ≅ F` for every sheaf `F` (`sectionsSupportedIn` at `S = univ`).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem sectionsSupportedIn_univ_iso (F : Y.Sheaf (ModuleCat.{u} R)) :
    Nonempty ((TopCat.Sheaf.sectionsSupportedIn R (univ : Set Y)).obj F ≅ F) := by
  exact ⟨@asIso _ _ _ _ _ (isIso_sectionsSupportedIn_univ_ι R F)⟩

/-- `Γ_Y ≅ 𝟭` as functors on sheaves of modules on `Y`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
noncomputable def gammaUnivIso :
    TopCat.Sheaf.sectionsSupportedIn R (univ : Set Y) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F => @asIso _ _ _ _ _ (isIso_sectionsSupportedIn_univ_ι R F))
    (fun f => (kernel.ι (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ((univ : Set Y)ᶜ : Set Y) ⟶ Y)).unit).naturality f)

/-- `Γ_Y ≅ 𝟭` on the bounded-below homotopy category (after composing with the functor that
`𝟭` induces there).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
noncomputable def gammaUnivIsoPlus :
    (TopCat.Sheaf.sectionsSupportedIn R (univ : Set Y)).mapHomotopyCategoryPlus ⋙
      (𝟭 (Y.Sheaf (ModuleCat.{u} R))).mapHomotopyCategoryPlus ≅
      (𝟭 (Y.Sheaf (ModuleCat.{u} R))).mapHomotopyCategoryPlus :=
  Functor.mapHomotopyCategoryPlusCompIso (F := TopCat.Sheaf.sectionsSupportedIn R (univ : Set Y))
    (G := 𝟭 _) (H := 𝟭 _) (Functor.rightUnitor _ ≪≫ gammaUnivIso R)

/-- The functor that `𝟭` induces on the bounded-below homotopy category is the identity on maps.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem id_mapHomotopyCategoryPlus_map
    {K L : HomotopyCategory.Plus (Y.Sheaf (ModuleCat.{u} R))} (g : K ⟶ L) :
    (𝟭 (Y.Sheaf (ModuleCat.{u} R))).mapHomotopyCategoryPlus.map g = g := by
  ext
  change ((𝟭 _).mapHomotopyCategory _).map g.hom = g.hom
  rw [← HomotopyCategory.quotient_map_out g.hom]
  erw [Functor.mapHomotopyCategory_map]

end SectionsSupportedIn

section LocalCohomologyUniv

variable {Y : TopCat.{u}} (R : Type u) [Ring R] [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

/-- The unit `Γ_Y ⟶ RΓ_Y` (on the homotopy category) of the right derived functor is an
isomorphism: `Γ_Y ≅ 𝟭` sends quasi-isomorphisms to quasi-isomorphisms.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem isIso_localCohomology_univ_unit :
    IsIso (TopCat.Sheaf.sectionsSupportedIn R (univ : Set Y)).rightDerivedFunctorPlusUnit := by
  refine Functor.isIso_of_isRightDerivedFunctor_of_inverts (L := DerivedCategory.Plus.Qh)
    (W := HomotopyCategory.Plus.quasiIso _) _ _ ?_
  intro K L f hf
  have := Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) f hf
  have h := congrArg DerivedCategory.Plus.Qh.map ((gammaUnivIsoPlus R).hom.naturality f)
  rw [Functor.comp_map, id_mapHomotopyCategoryPlus_map, id_mapHomotopyCategoryPlus_map] at h
  have h' := (DerivedCategory.Plus.Qh.map_comp _ _).symm.trans
    (h.trans (DerivedCategory.Plus.Qh.map_comp _ _))
  have hK : IsIso (DerivedCategory.Plus.Qh.map ((gammaUnivIsoPlus R).hom.app K)) :=
    (DerivedCategory.Plus.Qh.mapIso ((gammaUnivIsoPlus R).app K)).isIso_hom
  have hL : IsIso (DerivedCategory.Plus.Qh.map ((gammaUnivIsoPlus R).hom.app L)) :=
    (DerivedCategory.Plus.Qh.mapIso ((gammaUnivIsoPlus R).app L)).isIso_hom
  have hr : IsIso (DerivedCategory.Plus.Qh.map ((gammaUnivIsoPlus R).hom.app K) ≫
      DerivedCategory.Plus.Qh.map f) := IsIso.comp_isIso' hK this
  have hc : IsIso (DerivedCategory.Plus.Qh.map
      ((TopCat.Sheaf.sectionsSupportedIn R univ).mapHomotopyCategoryPlus.map f) ≫
        DerivedCategory.Plus.Qh.map ((gammaUnivIsoPlus R).hom.app L)) := h' ▸ hr
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hL hc

/-- `RΓ_Y K ≅ K` for every bounded-below complex `K` (`localCohomology` at `S = univ`). Fails if
`Γ_S` is taken along `S ↪ Y` (then `RΓ_Y = 0`).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem localCohomology_univ_iso (K : DerivedCategory.Plus (Y.Sheaf (ModuleCat.{u} R))) :
    Nonempty ((TopCat.Sheaf.localCohomology R (univ : Set Y)).obj K ≅ K) := by
  have hu := isIso_localCohomology_univ_unit (Y := Y) R
  have := Localization.essSurj (DerivedCategory.Plus.Qh (C := Y.Sheaf (ModuleCat.{u} R)))
    (HomotopyCategory.Plus.quasiIso (Y.Sheaf (ModuleCat.{u} R)))
  let e := (DerivedCategory.Plus.Qh (C := Y.Sheaf (ModuleCat.{u} R))).objObjPreimageIso K
  exact ⟨(TopCat.Sheaf.localCohomology R univ).mapIso e.symm ≪≫
    (@asIso _ _ _ _ _ (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ hu
      ((DerivedCategory.Plus.Qh (C := Y.Sheaf (ModuleCat.{u} R))).objPreimage K))).symm ≪≫
    (DerivedCategory.Plus.Qh (C := Y.Sheaf (ModuleCat.{u} R))).mapIso
      ((gammaUnivIsoPlus R).app _) ≪≫ e⟩

/-- `Hⁱ_Y(K) ≅ Hⁱ(K)|_Y`: with supports in the whole space, the cohomology sheaves with supports
are the cohomology sheaves (`localCohomologySheaf` at `S = univ`).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem localCohomologySheaf_univ_iso (K : DerivedCategory.Plus (Y.Sheaf (ModuleCat.{u} R)))
    (i : ℤ) :
    Nonempty (TopCat.Sheaf.localCohomologySheaf R (univ : Set Y) K i ≅
      ((DerivedCategory.homologyFunctor _ i).obj (DerivedCategory.Plus.ι.obj K)).restrictSubset
        (univ : Set Y)) := by
  obtain ⟨e⟩ := localCohomology_univ_iso R K
  exact ⟨(TopCat.Sheaf.pullback (ModuleCat.{u} R) _).mapIso
    ((DerivedCategory.homologyFunctor _ i).mapIso (DerivedCategory.Plus.ι.mapIso e))⟩

end LocalCohomologyUniv

section Point

variable (k : Type) [Field k] [HasDerivedCategory.{w}
  ((TopCat.of (Scheme.ComplexPoints (Spec (.of ℂ)) (𝟙 _))).Sheaf (ModuleCat.{0} k))]

/-- On the point `Spec ℂ`, `Z = univ` is an irreducible locally closed subset of dimension `0`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem point_univ : IsLocallyClosed (univ : Set (Spec (.of ℂ))) ∧
    IsIrreducible (univ : Set (Spec (.of ℂ))) ∧
    topologicalKrullDim (univ : Set (Spec (.of ℂ))) = ((0 : ℕ) : WithBot ℕ∞) := by
  have hU : Unique (Spec (.of ℂ)) := inferInstanceAs (Unique (PrimeSpectrum ℂ))
  refine ⟨isOpen_univ.isLocallyClosed, ?_, ?_⟩
  · rw [Set.univ_unique]
    exact isIrreducible_singleton
  · rw [(Homeomorph.Set.univ (Spec (.of ℂ))).isHomeomorph.topologicalKrullDim_eq]
    change topologicalKrullDim (PrimeSpectrum ℂ) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    rfl

/-- On the point, the only Zariski open `V` dense in `univ` is `univ`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem point_dense_eq_univ (V : Set (Spec (.of ℂ))) (h : univ ⊆ closure V) : V = univ := by
  have hU : Unique (Spec (.of ℂ)) := inferInstanceAs (Unique (PrimeSpectrum ℂ))
  rcases V.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp at h
  · exact eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx

/-- BBD §0 on the point `X = Spec ℂ` (`d = 0`, `Z = X`): a perverse `K` has `Hⁱ(K) = 0` on
`X(ℂ)` for `i > 0`. Fails if `Z = X` is excluded from the conditions.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem point_support (K : Scheme.BoundedAnalyticConstructibleDerivedCategory.{w} (𝟙 _) k)
    (hK : Scheme.IsPerverseSheaf.{w} (𝟙 (Spec (.of ℂ))) k K) (i : ℤ) (hi : 0 < i) :
    IsZero (((DerivedCategory.homologyFunctor _ i).obj K.obj).restrictSubset
      (Scheme.analyticPreimage (𝟙 (Spec (.of ℂ))) univ)) := by
  obtain ⟨hlc, hirr, hdim⟩ := point_univ
  obtain ⟨V, -, -, hd, hb, -⟩ := hK univ hlc hirr 0 hdim
  obtain rfl := point_dense_eq_univ V hd
  exact hb i (by simpa using hi)

/-- BBD §0 on the point `X = Spec ℂ` (`d = 0`, `Z = X`): a perverse `K` has `Hⁱ_{X(ℂ)}(K) = 0`
for `i < 0`. Fails if `Z = X` is excluded from the conditions.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem point_coSupport (K : Scheme.BoundedAnalyticConstructibleDerivedCategory.{w} (𝟙 _) k)
    (hK : Scheme.IsPerverseSheaf.{w} (𝟙 (Spec (.of ℂ))) k K) (i : ℤ) (hi : i < 0) :
    IsZero (TopCat.Sheaf.localCohomologySheaf k (Scheme.analyticPreimage (𝟙 (Spec (.of ℂ))) univ)
      ⟨K.obj, K.property.1.1⟩ i) := by
  obtain ⟨hlc, hirr, hdim⟩ := point_univ
  obtain ⟨V, -, -, hd, -, hc⟩ := hK univ hlc hirr 0 hdim
  obtain rfl := point_dense_eq_univ V hd
  exact hc i (by simpa using hi)

/-- An object `P` of the category of perverse sheaves on the point `Spec ℂ` has its cohomology
sheaves in degrees `i > 0` zero on `X(ℂ)`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
theorem perverseSheaf_point_support (P : Scheme.PerverseSheaf.{w} (𝟙 (Spec (.of ℂ))) k) (i : ℤ)
    (hi : 0 < i) :
    IsZero (((DerivedCategory.homologyFunctor _ i).obj P.obj.obj).restrictSubset
      (Scheme.analyticPreimage (𝟙 (Spec (.of ℂ))) univ)) :=
  point_support k P.obj P.property i hi

end Point

end PerverseSheafClassicalSanity

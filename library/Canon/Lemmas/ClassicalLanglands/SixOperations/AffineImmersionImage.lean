import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.DModule.OpenDirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.DegreeZeroImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ImmersionSplit

/-!
# Direct image of a module along an affine immersion

Let `j : Z ⟶ Y` be an immersion into a locally Noetherian scheme and `T` a bimodule on `Z` which,
over the preimages of affine opens of `Y` in which `j` is closed, is free from the right and
localizing for the left action of functions, as the transfer bimodule of `j` is. For a module `L`
quasi-coherent over the structure sheaf, for example a connection, `j_* (T ⊗ L)` is quasi-coherent
and, if `j` is affine, it is the derived direct image of `L` along `T`. Its sections over small
affine opens are those of the presheaf `T ⊗ L`
(`RelativeBimodule.IsFreeBelow.bijective_tensorSection`).

## Main results

* `AlgebraicGeometry.IsAffineOpen.preimage_of_le_coborderRange`
* `ClassicalLanglands.RelativeBimodule.isQuasicoherent_pushforward_sheafTensor`
* `ClassicalLanglands.RelativeBimodule.nonempty_iso_pushforward_of_isAffineImmersion`
* `ClassicalLanglands.RelativeBimodule.nonempty_iso_rightAdjointComp_pushforward`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe w v' u

namespace AlgebraicGeometry

variable {Z Y : Scheme.{u}} (j : Z ⟶ Y) [IsImmersion j]

/-- The preimage of an affine open in which an immersion is closed is affine. -/
theorem IsAffineOpen.preimage_of_le_coborderRange {O : Y.Opens} (hO : IsAffineOpen O)
    (hle : O ≤ j.coborderRange) : IsAffineOpen (j ⁻¹ᵁ O) := by
  obtain ⟨O', rfl⟩ : ∃ O', j.coborderRange.ι ''ᵁ O' = O :=
    ⟨j.coborderRange.ι ⁻¹ᵁ O, by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.2 hle]⟩
  rw [← j.liftCoborder_preimage]
  exact ((j.coborderRange.ι.isAffineOpen_iff_of_isOpenImmersion).1 hO).preimage j.liftCoborder

end AlgebraicGeometry

namespace ClassicalLanglands.RelativeBimodule

variable {Z Y : Scheme.{u}} (j : Z ⟶ Y) [IsImmersion j]
  {S R' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (θ : Y.ringCatSheaf ⟶ ((Opens.map j.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z)).obj S)
  (T : RelativeBimodule (𝟙 Z.toTopCat) S.obj R'.obj) (c : Z.ringCatSheaf ⟶ R')
  (h : ∀ z : Z, ∃ O : Y.Opens, IsAffineOpen O ∧ O ≤ j.coborderRange ∧ j z ∈ O ∧
    ∃ (ι : Type u) (e : ι → T.carrier.obj (op (j ⁻¹ᵁ O))),
      T.IsFreeBelow e ∧ T.IsLeftLocalizingOn j θ O)
  (L : SheafOfModules.{u} R') [hL : ((toModules c).obj L).IsQuasicoherent]

omit hL in
include h in
/-- Free charts make the bimodule locally free from the right. -/
theorem isLocallyFreeRight_of_charts : T.IsLocallyFreeRight := fun z ↦ by
  obtain ⟨O, -, -, hz, ι, e, he, -⟩ := h z
  exact ⟨j ⁻¹ᵁ O, hz, ι, e, he⟩

include c h hL

/-- The direct image `j_* (T ⊗ L)` localizes on a cover of the open in which `j` is closed. -/
lemma exists_isLocalizingOn_imageModules (w : Y) (hw : w ∈ j.coborderRange) :
    ∃ O : Y.Opens, IsAffineOpen O ∧ O ≤ j.coborderRange ∧ w ∈ O ∧
      (imageModules j θ (T.sheafTensorOnSheaves.obj L)).IsLocalizingOn O := by
  by_cases hz : ∃ z, j z = w
  · obtain ⟨z, rfl⟩ := hz
    obtain ⟨O, hO, hle, hzO, ι, e, he, hT⟩ := h z
    exact ⟨O, hO, hle, hzO,
      isLocalizingOn_pushforward_sheafTensor c L (hO.preimage_of_le_coborderRange j hle) he hT⟩
  · obtain ⟨C, hC, hCr⟩ : ∃ C : Set Y, IsClosed C ∧ C ∩ j.coborderRange = Set.range j :=
      ⟨closure (Set.range j), isClosed_closure, closure_inter_coborder⟩
    obtain ⟨_, ⟨O, hO, rfl⟩, hwO, hle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show w ∈ (j.coborderRange : Set Y) ∩ Cᶜ from ⟨hw, fun hc ↦ hz (hCr.le ⟨hc, hw⟩)⟩)
      (j.coborderRange.2.inter hC.isOpen_compl)
    let N := imageModules j θ (T.sheafTensorOnSheaves.obj L)
    have hbot : ∀ V : Y.Opens, V ≤ O → ∀ x y : Γ(N, V), x = y := fun V hV x y ↦
      TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf S).obj (T.sheafTensorOnSheaves.obj L))
        (fun i : Empty ↦ i.elim) (j ⁻¹ᵁ V) (fun i ↦ i.elim)
        (fun z hz' ↦ absurd (hCr.ge ⟨z, rfl⟩).1 (hle (hV hz')).2) x y fun i ↦ i.elim
    exact ⟨O, hO, fun x hx ↦ (hle hx).1, hwO,
      ⟨fun f _ ↦ ⟨0, 0, hbot _ (Y.basicOpen_le f) _ _⟩, fun f _ _ ↦ ⟨0, hbot O le_rfl _ _⟩⟩⟩

/-- **The direct image of `T ⊗ L` along an immersion is quasi-coherent.** -/
theorem isQuasicoherent_pushforward_sheafTensor [IsLocallyNoetherian Y] :
    (imageModules j θ (T.sheafTensorOnSheaves.obj L)).IsQuasicoherent := by
  let N := imageModules j θ (T.sheafTensorOnSheaves.obj L)
  let v := j.coborderRange.ι
  choose O hO hle hwO hN using fun w : j.coborderRange ↦
    T.exists_isLocalizingOn_imageModules j θ c h L w.1 w.2
  have hv : ∀ w, v ''ᵁ v ⁻¹ᵁ O w = O w := fun w ↦ by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.2 (hle w)]
  have : (N.restrict v).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ (fun w ↦ v ⁻¹ᵁ O w)
      (fun w ↦ (v.isAffineOpen_iff_of_isOpenImmersion).1 ((hv w).symm ▸ hO w))
      (top_le_iff.1 fun w _ ↦ Opens.mem_iSup.2 ⟨w, hwO w⟩)
      fun w ↦ ((hv w).symm ▸ hN w : N.IsLocalizingOn (v ''ᵁ v ⁻¹ᵁ O w)).restrict v
  refine Scheme.Modules.isQuasicoherent_of_isQuasicoherent_restrict (W := j.coborderRange)
    fun V ↦ ?_
  have e : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ (V ⊓ j.coborderRange) := fun z hz ↦
    ⟨hz, subset_coborder (Set.mem_range_self z)⟩
  let F := (SheafOfModules.toSheaf S).obj (T.sheafTensorOnSheaves.obj L)
  have hres : ∀ {U : Z.Opens} (hU : U ≤ U) (x : F.obj.obj (op U)), sheafRes F hU x = x :=
    fun {U} hU x ↦ by
      change F.obj.map (homOfLE hU).op x = x
      rw [Subsingleton.elim (homOfLE hU) (𝟙 U), op_id, F.obj.map_id]
      rfl
  exact Function.bijective_iff_has_inverse.2 ⟨sheafRes F e,
    fun x ↦ (sheafRes_sheafRes F _ _ x).trans (hres _ x),
    fun x ↦ (sheafRes_sheafRes F _ _ x).trans (hres _ x)⟩

/-- `T ⊗ L` has split sections on the affine opens inside preimages of affine opens. -/
theorem hasSplitSections_sheafTensor [IsLocallyNoetherian Y] :
    HasSplitSections j (T.sheafTensorOnSheaves.obj L) :=
  have := T.isQuasicoherent_pushforward_sheafTensor j θ c h L
  hasSplitSections_of_isQuasicoherent_pushforward j θ _

attribute [local instance] ClassicalLanglands.pushforwardAdditive

variable [IsLocallyNoetherian Y] [IsAffineHom j] {k : Type u} [Field k]
  (α : constRing Z.toTopCat k ⟶ R'.obj)
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (φ : R ⟶ ((Opens.map j.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z)).obj S)
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)] [HasDerivedCategory.{v'} (SheafOfModules.{u} R)]

/-- **Direct image along an affine immersion is in degree zero.** If a K-injective complex
represents the derived tensor product of `L` with `T`, its direct image is `j_* (T ⊗ L)`. -/
theorem nonempty_iso_pushforward_of_isAffineImmersion
    {I : CochainComplex (SheafOfModules.{u} S) ℤ} [I.IsKInjective]
    (e : DerivedCategory.Q.obj ((tensorComplex α T).obj
      ((CochainComplex.singleFunctor (SheafOfModules.{u} R') 0).obj L)) ≅
        DerivedCategory.Q.obj I) :
    Nonempty (DerivedCategory.Q.obj
        (((SheafOfModules.pushforward.{u} φ).mapHomologicalComplex _).obj I) ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (SheafOfModules.{u} R) 0).obj
        ((SheafOfModules.pushforward.{u} φ).obj (T.sheafTensorOnSheaves.obj L)))) := by
  refine T.nonempty_iso_pushforward_of_isKInjective j φ α (T.isLocallyFreeRight_of_charts j θ h) L
    (T.hasSplitSections_sheafTensor j θ c h L)
    (DerivedCategory.Q.mapIso ((tensorComplex α T).mapIso ?_) ≪≫ e)
  exact eqToIso rfl

/-- The derived direct image of the derived tensor product of `L` with `T` is `j_* (T ⊗ L)` in
degree zero. -/
theorem nonempty_iso_rightAdjointComp_pushforward
    [(DerivedCategory.Qh (C := SheafOfModules.{u} S)).IsLeftAdjoint]
    {X : DerivedCategory (SheafOfModules.{u} S)}
    (e : X ≅ DerivedCategory.Q.obj ((tensorComplex α T).obj
      ((CochainComplex.singleFunctor (SheafOfModules.{u} R') 0).obj L))) :
    Nonempty ((DerivedCategory.Qh.rightAdjoint ⋙
        (SheafOfModules.pushforward.{u} φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).obj X ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (SheafOfModules.{u} R) 0).obj
        ((SheafOfModules.pushforward.{u} φ).obj (T.sheafTensorOnSheaves.obj L)))) := by
  have := SheafOfModules.isGrothendieckAbelian S
  obtain ⟨F, η, hF⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} S)
  let K := (tensorComplex α T).obj
    ((CochainComplex.singleFunctor (SheafOfModules.{u} R') 0).obj L)
  have : (F.obj K).IsKInjective := (hF K).2.2.1
  have : QuasiIso (η.app K) := (hF K).2.1
  let a := asIso (DerivedCategory.Q.map (η.app K))
  obtain ⟨b⟩ := DerivedCategory.nonempty_iso_rightAdjointComp_obj
    (SheafOfModules.pushforward.{u} φ) (e ≪≫ a)
  obtain ⟨d⟩ := T.nonempty_iso_pushforward_of_isAffineImmersion j θ c h L α φ a
  exact ⟨b ≪≫ d⟩

end ClassicalLanglands.RelativeBimodule

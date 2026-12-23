import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Bundle
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageConnection
import Canon.Lemmas.ClassicalLanglands.DModule.DualityConcentration
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionDual
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Operators
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesDerived

/-!
# The conjugate of the direct image by duality, on the functions

Along an affine immersion `j` the composite `D j_* D` takes `D O` to the dual of `j_* O`, a
holonomic module in degree zero which is not zero.  For the punctured line `j_* O` maps onto a
module at the origin, so its dual receives a non-zero map from a module at the origin; a direct
image receives none.

## Main results

* `ClassicalLanglands.isZero_homology_conjugate_directImage`
* `ClassicalLanglands.not_isZero_homology_conjugate_directImage`
* `ClassicalLanglands.exists_ne_zero_hom_conjugate_puncturedLine`
* `ClassicalLanglands.eq_zero_hom_to_directImage`
-/

universe w w' u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace
open DerivedCategory (homologyFunctor singleFunctor)

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {Z Y : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- The functions are an integrable connection. -/
theorem isIntegrableConnection_functions (X : Over (Spec (CommRingCat.of k))) :
    IsIntegrableConnection (structureModule X) := by
  refine Scheme.Modules.IsLocallyFreeOfRank.isVectorBundle (n := 1)
    (Scheme.Modules.isLocallyFreeOfRank_of_frames fun _ =>
      ⟨⊤, fun _ => (1 : Γ(X.left, ⊤)), trivial, fun W hW => ?_⟩)
  have e : ∀ c : Fin 1 → Γ(X.left, W), restrictSections X le_rfl (c 0) *
      restrictSections X hW 1 = c 0 := fun c => by
    rw [restrictSections_self, map_one, mul_one]
  refine Function.bijective_iff_has_inverse.2 ⟨fun (a : Γ(X.left, W)) _ => a,
    fun c => funext fun i => (Fin.sum_univ_one _).trans ((e c).trans ?_),
    fun (a : Γ(X.left, W)) => (Fin.sum_univ_one _).trans (e fun _ => a)⟩
  rw [Subsingleton.elim i 0]

/-! ### Maps from a module away from the image to a direct image -/

omit [CharZero k] in
/-- A module that is zero on an open containing the image has only the zero map to a
pushforward. -/
theorem eq_zero_hom_to_pushforwardModules (j : Z ⟶ Y) {U : Y.left.Opens}
    (hU : Set.range j.left ⊆ U) {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hN : IsZeroOn N U)
    {M : SheafOfModules.{u} (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj)}
    (g : N ⟶ (pushforwardModules j).obj M) : g = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ => ModuleCat.hom_ext
    (LinearMap.ext fun s => ?_))
  refine (bijective_restriction_pushforward j (operatorsToPushforward j) M
    (inf_le_left : V ⊓ U ≤ V) fun x hx => ⟨hx.1, hU hx.2⟩).1 ?_
  refine (PresheafOfModules.naturality_apply g.val (homOfLE inf_le_left).op s).symm.trans ?_
  refine (congrArg (g.val.app (op (V ⊓ U))) ((hN _ inf_le_right).elim _ 0)).trans ?_
  exact (map_zero (g.val.app (op (V ⊓ U))).hom).trans
    (map_zero (((pushforwardModules j).obj M).val.map (homOfLE inf_le_left).op).hom).symm

variable [Smooth Z.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **A module that is zero on an open containing the image has only the zero map to a direct
image.** -/
theorem eq_zero_hom_to_directImage (j : Z ⟶ Y) {U : Y.left.Opens}
    (hU : Set.range j.left ⊆ U) {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hN : IsZeroOn N U)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)))
    (g : (singleFunctor _ 0).obj N ⟶ (directImage j).obj K) : g = 0 := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj))
  have h : IsZero ((inverseImageModules j.left.base (differentialOperatorSheaf Y)).obj N) :=
    (IsZero.iff_id_eq_zero _).2 <|
      ((inverseImageModulesAdjunction j.left.base (differentialOperatorSheaf Y)).homEquiv _ _
        ).injective <| (eq_zero_hom_to_pushforwardModules j hU hN _).trans
          (eq_zero_hom_to_pushforwardModules j hU hN _).symm
  have h' : IsZero ((inverseImageModules j.left.base
      (differentialOperatorSheaf Y)).mapDerivedCategory.obj ((singleFunctor _ 0).obj N)) :=
    ((singleFunctor _ 0).map_isZero h).of_iso
      (((inverseImageModules j.left.base
        (differentialOperatorSheaf Y)).mapDerivedCategorySingleFunctor 0).app N)
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj)
  exact ((derivedInverseImageAdjunction j.left.base
    (differentialOperatorSheaf Y)).homEquiv _ _).symm.injective (h'.eq_of_src _ _)

/-! ### Along an affine immersion -/

section AffineImmersion

variable (j : Z ⟶ Y) [IsImmersion j.left] [IsAffineHom j.left]

/-- The direct image of the functions along an affine immersion is a holonomic module in degree
zero. -/
theorem isHolonomicDModule_homology_directImage_structureModule :
    IsHolonomicDModule ((homologyFunctor _ 0).obj
      ((directImage j).obj ((singleFunctor _ 0).obj (structureModule Z)))) :=
  isHolonomicDModule_homology_directImage (hasTransferCharts j)
    (isIntegrableConnection_functions Z)
    fun _ hU hV _ _ c hle hc => isGeneratedAlong_pushforwardModules j _ hU hV hle c hc

/-- The conjugate of the direct image takes the dual of the functions to the dual of their direct
image. -/
theorem nonempty_iso_conjugate_directImage :
    Nonempty ((duality Y).obj (op ((directImage j).obj ((duality Z).obj
        (op ((duality Z).obj (op ((singleFunctor _ 0).obj (structureModule Z)))))))) ≅
      (duality Y).obj (op ((singleFunctor _ 0).obj ((homologyFunctor _ 0).obj
        ((directImage j).obj ((singleFunctor _ 0).obj (structureModule Z))))))) := by
  have := isIso_biduality_app_single _ (isHolonomicDModule_structureModule (X := Z)).1 0
  obtain ⟨a⟩ := DerivedCategory.nonempty_iso_singleFunctor_homology
    ((directImage j).obj ((singleFunctor _ 0).obj (structureModule Z)))
    fun i hi => isZero_homology_directImage_of_ne_zero (hasTransferCharts j)
      (isIntegrableConnection_functions Z).isQuasicoherentDModule hi
  exact ⟨(duality Y).mapIso (((directImage j).mapIso
    (asIso ((biduality Z).app ((singleFunctor _ 0).obj (structureModule Z)))).symm ≪≫ a).symm.op)⟩

/-- **The conjugate of the direct image of the dual of the functions is in degree zero.** -/
theorem isZero_homology_conjugate_directImage {i : ℤ} (hi : i ≠ 0) :
    IsZero ((homologyFunctor _ i).obj ((duality Y).obj (op ((directImage j).obj ((duality Z).obj
      (op ((duality Z).obj (op ((singleFunctor _ 0).obj (structureModule Z)))))))))) := by
  obtain ⟨e⟩ := nonempty_iso_conjugate_directImage j
  exact (isZero_homology_duality_single
    (isHolonomicDModule_homology_directImage_structureModule j) hi).of_iso
      ((homologyFunctor _ i).mapIso e)

/-- The direct image of the functions along an affine immersion is not zero. -/
theorem not_isZero_homology_directImage_structureModule [Nonempty Z.left] :
    ¬ IsZero ((homologyFunctor _ 0).obj
      ((directImage j).obj ((singleFunctor _ 0).obj (structureModule Z)))) := fun h0 => by
  obtain ⟨z⟩ := ‹Nonempty Z.left›
  obtain ⟨U, hU, hzU, hle, hbot | ⟨hV, -, r, d, c, hc⟩⟩ :=
    exists_adapted_affineOpen j le_rfl (subset_coborder ⟨z, rfl⟩ : j.left z ∈ j.left.coborderRange)
  · have hz : z ∈ (⊥ : Z.left.Opens) := hbot ▸ hzU
    exact hz.elim
  obtain ⟨g, hinj, -⟩ := isGeneratedAlong_homology_directImage (hasTransferCharts j)
    (isIntegrableConnection_functions Z)
    (fun _ hU hV _ _ c hle hc => isGeneratedAlong_pushforwardModules j _ hU hV hle c hc)
    U hU hV r d c hle hc
  have : Nonempty (j.left ⁻¹ᵁ U : Z.left.Opens) := ⟨⟨z, hzU⟩⟩
  have hsub := (SheafOfModules.evaluation (differentialOperatorSheaf Y) (op U)).map_isZero h0
  have : Subsingleton (sectionsModule Y ((homologyFunctor _ 0).obj ((directImage j).obj
      ((singleFunctor _ 0).obj (structureModule Z)))) U) := ModuleCat.subsingleton_of_isZero hsub
  exact not_subsingleton Γ(Z.left, j.left ⁻¹ᵁ U) hinj.subsingleton

/-- **The conjugate of the direct image of the dual of the functions is not zero.** -/
theorem not_isZero_homology_conjugate_directImage [Nonempty Z.left] :
    ¬ IsZero ((homologyFunctor _ 0).obj ((duality Y).obj (op ((directImage j).obj ((duality Z).obj
      (op ((duality Z).obj (op ((singleFunctor _ 0).obj (structureModule Z)))))))))) := fun h => by
  obtain ⟨e⟩ := nonempty_iso_conjugate_directImage j
  have hQ := isHolonomicDModule_homology_directImage_structureModule j
  obtain ⟨b⟩ := DerivedCategory.nonempty_iso_singleFunctor_homology _
    fun i hi => isZero_homology_duality_single hQ (n := i) hi
  have hD := ((singleFunctor _ 0).map_isZero
    (h.of_iso ((homologyFunctor _ 0).mapIso e).symm)).of_iso b
  have := isIso_biduality_app_single _ hQ.1 0
  refine not_isZero_homology_directImage_structureModule j ?_
  exact (Functor.map_isZero (homologyFunctor _ 0) (((duality Y).map_isZero hD.op).of_iso
    (asIso ((biduality Y).app ((singleFunctor _ 0).obj _))))).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm

/-- **A quotient of the direct image of the functions away from an open gives a map from a module
away from it to the conjugate of the direct image.** -/
theorem exists_ne_zero_hom_conjugate_directImage {U : Y.left.Opens}
    {δ : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hδ : IsHolonomicDModule δ)
    (hzero : IsZeroOn δ U) (g : (homologyFunctor _ 0).obj
      ((directImage j).obj ((singleFunctor _ 0).obj (structureModule Z))) ⟶ δ) (hg : g ≠ 0) :
    ∃ N : SheafOfModules.{u} (differentialOperatorSheaf Y), IsZeroOn N U ∧
      ∃ ψ : (singleFunctor _ 0).obj N ⟶ (duality Y).obj (op ((directImage j).obj ((duality Z).obj
        (op ((duality Z).obj (op ((singleFunctor _ 0).obj (structureModule Z)))))))),
        ψ ≠ 0 := by
  obtain ⟨e⟩ := nonempty_iso_conjugate_directImage j
  obtain ⟨b⟩ := DerivedCategory.nonempty_iso_singleFunctor_homology _
    fun i hi => isZero_homology_duality_single hδ (n := i) hi
  have hover : IsZero (δ.over U) := (SheafOfModules.isZero_over_iff (W := U) δ).2 hzero
  have hN : IsZeroOn ((homologyFunctor _ 0).obj
      ((duality Y).obj (op ((singleFunctor _ 0).obj δ)))) U :=
    (SheafOfModules.isZero_over_iff (W := U) _).1 (isZero_over_homology_duality_single Y hover 0 0)
  refine ⟨_, hN,
    b.inv ≫ (duality Y).map ((singleFunctor _ 0).map g).op ≫ e.inv, fun h => ?_⟩
  have h' := (cancel_mono e.inv).1 (((cancel_epi b.inv).1 (h.trans comp_zero.symm)).trans
    zero_comp.symm)
  have := isIso_biduality_app_single _ hδ.1 0
  exact hg (DerivedCategory.singleFunctor_map_eq_zero_of_natTrans (biduality Y) g h')

end AffineImmersion

end ClassicalLanglands

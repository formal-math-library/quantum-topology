import Canon.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.EssentiallySmall
import Canon.Bridge.Proofs.InfinityCat.Dualisable.RightExactRestriction
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.EssentiallySmall
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IsIndCompletion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactInclusion
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite
import Canon.DerivedGeometry.DG.CoherentModules
import Canon.Lemmas.DerivedGeometry.IndCoherent.Compact
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ModuleInputs

/-!
# Ind-coherent modules and their map to all modules

Over a semifree algebra with Noetherian homology in degree zero the coherent modules form an
essentially small stable full subcategory of the modules, closed under retracts.  So their
Ind-category is stable, the extension of their inclusion preserving small filtered colimits
preserves all small colimits, and the compact ind-coherent modules are the coherent ones.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.5.1.9, Lemma 5.4.2.4.

## Main results

* `DerivedGeometry.exists_isYonedaEmbedding_indCoherentModules`
* `DerivedGeometry.isIndCompletion_of_isYonedaEmbedding`
* `DerivedGeometry.isStableCategory_indCoherentModules`
* `DerivedGeometry.exists_isFilteredExtension_indCoherentModules`
* `DerivedGeometry.isCardinalCompact_indCoherentModules_iff`
-/

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped Cardinal

namespace InfinityCat

variable {C D E : SSet.{w + 1}}

/-- An Ind-completion of an essentially small stable infinity-category is stable, has small
colimits and small fillers. -/
theorem IsIndCompletion.isStableCategory_isCocomplete_hasSmallFillers {j : C ⟶ D}
    (hj : IsIndCompletion.{w} j) {J : SSet.{w + 1}} [∀ n, Small.{w} (J.obj n)] {φ : J ⟶ C}
    (hφ : IsEquivalence φ) (hC : IsStableCategory C) :
    IsStableCategory D ∧ SSet.IsCocomplete.{w} D ∧ HasSmallFillers.{w} D := by
  obtain ⟨hJ, hCq, ψ, h₁, h₂⟩ := id hφ
  have : Quasicategory J := hJ
  have hk := hj.equivalence_comp hφ
  have hJst : IsStableCategory J :=
    isStableCategory_of_isEquivalence (show IsEquivalence ψ from ⟨hCq, hJ, φ, h₂.symm, h₁.symm⟩) hC
  obtain ⟨_, hP⟩ := IsIndCompletion.isPresentable.{w, w + 1} hk (hasFiniteColimits_of_stable hJst)
  exact ⟨IsIndCompletion.isStableCategory.{w, w + 1} hk hJst, hP.1,
    hasSmallFillers_of_locallySmall hP.2.1⟩

/-- A functor out of an Ind-completion of an essentially small stable infinity-category that
preserves filtered colimits preserves all small colimits if its restriction is right exact. -/
theorem IsIndCompletion.preservesSmallColimits_of_stable [Quasicategory E] {j : C ⟶ D}
    (hj : IsIndCompletion.{w} j) {J : SSet.{w + 1}} [∀ n, Small.{w} (J.obj n)] {φ : J ⟶ C}
    (hφ : IsEquivalence φ) (hC : IsStableCategory C) (hE : HasSmallFillers.{w} E) {F : D ⟶ E}
    (hF : PreservesFilteredColimits.{w} F) (hr : SSet.IsRightExact (j ≫ F)) :
    SSet.PreservesSmallColimits.{w} F := by
  obtain ⟨_, _, -, hff, -⟩ := id hj
  obtain ⟨hD, -, hDs⟩ := hj.isStableCategory_isCocomplete_hasSmallFillers hφ hC
  have hjr : SSet.IsRightExact j := hj.isRightExact fun N _ =>
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hD) N
  let S : Set (C _⦋0⦌) := Set.range (φ.app (op ⦋0⦌))
  have : Small.{w} S := small_range _
  have hS : ∀ a, ∃ s ∈ S, ∃ e : Edge (j.app _ s) (j.app _ a), IsInvertibleEdge e := fun a => by
    obtain ⟨x, ⟨i⟩⟩ := hφ.exists_vertexIso_app a
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (a := φ.app _ x) (b := a) i
    exact ⟨_, ⟨x, rfl⟩, e.map j, he.map j⟩
  rw [preservesSmallColimits_iff]
  intro K _ h x hh
  exact hh.map_of_overObjects (hj.exists_isStronglyFinal_overObjects
    hDs hE hF S hS fun N _ p hp =>
      exists_isColimitCocone_values (hasFiniteColimits_of_stable hC) hff hjr S hS hr N p hp)

/-- A retract of a value of a fully faithful map out of a full subcategory is a value, if a map
back extends the inclusion and the subcategory is closed under retracts. -/
theorem exists_iso_app_of_retract_of_extension {X A : SSet.{u}} [Quasicategory X]
    [Quasicategory A] {P : Set (X _⦋0⦌)} [Quasicategory (fullSubcomplex X P : SSet.{u})]
    (hP : ∀ {x y : X _⦋0⦌}, Retract (hoObj x) (hoObj y) → y ∈ P → x ∈ P)
    {f : (fullSubcomplex X P : SSet.{u}) ⟶ A} (hf : SSet.Quasicategory.IsFullyFaithful f)
    {F : A ⟶ X} (hF : AreNaturallyEquivalent (f ≫ F) (fullSubcomplex X P).ι)
    {x : A _⦋0⦌} {a : (fullSubcomplex X P : SSet.{u}) _⦋0⦌}
    (r : Retract (hoObj x) (hoObj (f.app (op ⦋0⦌) a))) :
    ∃ a', Nonempty (hoObj (f.app (op ⦋0⦌) a') ≅ hoObj x) := by
  let P' := mapHomotopyCategory ((truncation 2).map F)
  let J := mapHomotopyCategory ((truncation 2).map f)
  let I := mapHomotopyCategory ((truncation 2).map (fullSubcomplex X P).ι)
  have : I.Full := full_mapHomotopyCategory_ι P
  have : I.Faithful := faithful_mapHomotopyCategory_ι P
  obtain ⟨h, h₀, h₁, hh⟩ := hF
  have hinv := (MapEdge.isInvertibleTransformation_iff h h₀ h₁).1 hh a
  let c : P'.obj (J.obj (HomotopyCategory.mk a)) ≅ I.obj (HomotopyCategory.mk a) :=
    @asIso _ _ _ _ _ hinv
  let r' : Retract (HomotopyCategory.mk (V := (truncation 2).obj A) x)
      (J.obj (HomotopyCategory.mk a)) := r
  obtain ⟨E, hE⟩ := TwoCells.exists_homMk_eq (x := f.app _ a) (y := f.app _ a) (r'.r ≫ r'.i)
  obtain ⟨e, he⟩ := exists_homMk_map_eq_of_isFullyFaithful hf E
  let s : Retract (P'.obj (HomotopyCategory.mk x)) (I.obj (HomotopyCategory.mk a)) :=
    (r'.map P').trans ⟨c.hom, c.inv, c.hom_inv_id⟩
  let a' : (fullSubcomplex X P : SSet.{u}) _⦋0⦌ := ⟨F.app _ x,
    (vertex_mem_fullSubcomplex_iff _).2 (hP s ((vertex_mem_fullSubcomplex_iff _).1 a.2))⟩
  exact ⟨a', DerivedGeometry.Prestack.nonempty_iso_of_splitting (J := J) (P := P') I r'
    (B := HomotopyCategory.mk a') (e := HomotopyCategory.homMk e.toTruncated) (he.trans hE) c
    (homMk_component_square h h₀ h₁ e).symm (Iso.refl _)⟩

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The coherent modules form a stable infinity-category with right exact inclusion. -/
theorem isStableCategory_coherentModules [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] :
    IsStableCategory (coherentModules R : SSet.{u + 1}) ∧
      SSet.IsRightExact (coherentModulesIncl R) := by
  have hS := isStableCategory_moduleCategory R
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf (algebraVertex R)).1) := ‹_›
  have h₀ : ∃ v ∈ coherentModuleObjects R, IsZeroVertex (moduleCategory R) v := by
    obtain ⟨x, hx⟩ := hS.exists_zero
    exact ⟨x, (homologyVanishes_and_isCoherent_of_isZeroVertex (v := algebraVertex R) hx).2, hx⟩
  have hiso : ∀ {x y : (moduleCategory R) _⦋0⦌}, (hoObj x ≅ hoObj y) →
      x ∈ coherentModuleObjects R → y ∈ coherentModuleObjects R :=
    fun e hx => mem_coherentModuleObjects_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hx
  have hcof : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ coherentModuleObjects R →
      z.app _ (unitSquareVertex 1 0) ∈ coherentModuleObjects R →
      z.app _ (unitSquareVertex 1 1) ∈ coherentModuleObjects R := fun z hz hpo h₀ h₁ =>
    isCoherent_of_isPushoutSquare_fibre (v := algebraVertex R) hz hpo h₀ h₁
  have hfib : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ coherentModuleObjects R →
      z.app _ (unitSquareVertex 1 1) ∈ coherentModuleObjects R →
      z.app _ (unitSquareVertex 0 0) ∈ coherentModuleObjects R := fun z hz hpb h₀ h₁ =>
    isCoherent_source_of_isPushoutSquare_fibre (v := algebraVertex R) hz
      ((isPullbackSquare_iff_isPushoutSquare hS z hz).1 hpb) h₀ h₁
  exact ⟨InfinityCat.isStableCategory_fullSubcomplex hS h₀ hiso hcof hfib,
    (InfinityCat.isExact_fullSubcomplex_ι hS h₀ hiso hcof hfib).1⟩

omit [CharZero k] in
/-- The coherent modules are essentially small. -/
theorem exists_small_equivalence_coherentModules [Algebra ℚ k] :
    ∃ (J : SSet.{u + 1}) (φ : J ⟶ (coherentModules R : SSet.{u + 1})),
      (∀ n, Small.{u} (J.obj n)) ∧ IsEquivalence φ := by
  have := quasicategory_moduleCategory R
  obtain ⟨S, hS, hmodel⟩ := SemifreeModule.exists_small_models R.1.obj
  refine (hasSmallSimplices_moduleCategory R).exists_small_equivalence_fullSubcomplex _
    (fun G : S => moduleObject R G.1) fun x hx => ?_
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨G, hG, H, f, g, hf, hg⟩ := hmodel M (hx (0 : Fin 1)).2
  obtain ⟨e₁⟩ := vertexIso_moduleObject hf
  obtain ⟨e₂⟩ := vertexIso_moduleObject hg
  exact ⟨⟨G, hG⟩, ⟨e₂.symm ≪≫ e₁⟩⟩

omit [CharZero k] in
/-- Prescribed vertices leave few simplices among the coherent modules. -/
theorem hasSmallSimplices_coherentModules [Algebra ℚ k] :
    HasSmallSimplices.{u} (coherentModules R : SSet.{u + 1}) :=
  (hasSmallSimplices_moduleCategory R).of_injective (coherentModulesIncl R)
    fun _ ↦ Subtype.val_injective

/-- The coherent modules have a Yoneda embedding in the ind-coherent ones. -/
theorem exists_isYonedaEmbedding_indCoherentModules :
    ∃ j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1}),
      InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι) := by
  have := quasicategory_moduleCategory R
  have hC := hasSmallSimplices_coherentModules R
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding_of_hasSmallSimplices hC
  have : Quasicategory (coherentModules R : SSet.{u + 1}).op := JoyalHorn.quasicategory_op
  obtain ⟨jI, hjI, -⟩ := exists_isIndCompletion_indCategory_of_hasColimitsAlong hj
    hC.op.hasColimitsAlong_point
  exact ⟨jI, by rw [hjI]; exact hj⟩

/-- A Yoneda embedding exhibits the ind-coherent modules as an Ind-completion of the coherent
ones. -/
theorem isIndCompletion_of_isYonedaEmbedding
    {j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1})}
    (hj : InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι)) :
    IsIndCompletion.{u} j := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (coherentModules R : SSet.{u + 1}).op := JoyalHorn.quasicategory_op
  obtain ⟨jI, hjI, h⟩ := exists_isIndCompletion_indCategory_of_hasColimitsAlong hj
    (hasSmallSimplices_coherentModules R).op.hasColimitsAlong_point
  rwa [(cancel_mono _).1 hjI] at h

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
  {j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1})}

/-- The ind-coherent modules form a stable infinity-category. -/
theorem isStableCategory_indCoherentModules (hj : IsIndCompletion.{u} j) :
    IsStableCategory (indCoherentModules R : SSet.{u + 1}) := by
  obtain ⟨J, φ, hJ, hφ⟩ := exists_small_equivalence_coherentModules R
  exact (hj.isStableCategory_isCocomplete_hasSmallFillers hφ
    (isStableCategory_coherentModules R).1).1

/-- The ind-coherent modules have small colimits. -/
theorem isCocomplete_indCoherentModules (hj : IsIndCompletion.{u} j) :
    SSet.IsCocomplete.{u} (indCoherentModules R : SSet.{u + 1}) := by
  obtain ⟨J, φ, hJ, hφ⟩ := exists_small_equivalence_coherentModules R
  exact (hj.isStableCategory_isCocomplete_hasSmallFillers hφ
    (isStableCategory_coherentModules R).1).2.1

/-- The ind-coherent modules are locally small. -/
theorem hasSmallFillers_indCoherentModules (hj : IsIndCompletion.{u} j) :
    HasSmallFillers.{u} (indCoherentModules R : SSet.{u + 1}) := by
  obtain ⟨J, φ, hJ, hφ⟩ := exists_small_equivalence_coherentModules R
  exact (hj.isStableCategory_isCocomplete_hasSmallFillers hφ
    (isStableCategory_coherentModules R).1).2.2

omit [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] in
/-- Up to isomorphism the coherent modules form a small set. -/
theorem exists_small_representatives_coherentModules :
    ∃ S : Set ((coherentModules R : SSet.{u + 1}) _⦋0⦌), Small.{u} S ∧
      ∀ c, ∃ s ∈ S, Nonempty (hoObj s ≅ hoObj c) := by
  obtain ⟨J, φ, hJ, hφ⟩ := exists_small_equivalence_coherentModules R
  exact ⟨Set.range (φ.app (op ⦋0⦌)), small_range _, fun c =>
    (hφ.exists_vertexIso_app c).elim fun x hx => ⟨_, ⟨x, rfl⟩, hx⟩⟩

/-- **The map from ind-coherent modules to modules.**  The inclusion of the coherent modules
extends along an Ind-completion preserving small filtered colimits, and such an extension
preserves all small colimits. -/
theorem exists_isFilteredExtension_indCoherentModules (hj : IsIndCompletion.{u} j) :
    ∃ Ψ : (indCoherentModules R : SSet.{u + 1}) ⟶ moduleCategory R,
      SSet.PreservesSmallColimits.{u} Ψ ∧
        IsFilteredExtension.{u} j (coherentModulesIncl R) Ψ := by
  obtain ⟨J, φ, hJ, hφ⟩ := exists_small_equivalence_coherentModules R
  obtain ⟨hC, hincl⟩ := isStableCategory_coherentModules R
  have := quasicategory_moduleCategory R
  have := hC.quasicategory
  obtain ⟨Ψ, hΨ⟩ := hj.exists_isFilteredExtension hφ
    (fun K hK _ p => moduleCategory_exists_isColimitCocone R K hK p) (coherentModulesIncl R)
  exact ⟨Ψ, hj.preservesSmallColimits_of_stable hφ hC
    (hasSmallFillers_of_locallySmall (exists_small_homSpace_moduleCategory R)) hΨ.1
    (isRightExact_of_areNaturallyEquivalent
      (hasFiniteColimits_of_stable (isStableCategory_moduleCategory R)) hincl hΨ.2.symm), hΨ⟩

/-- **The compact ind-coherent modules are the coherent ones.** -/
theorem isCardinalCompact_indCoherentModules_iff (hj : IsIndCompletion.{u} j)
    (x : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
      ∃ c, Nonempty (SSet.hoObj (j.app (op ⦋0⦌) c) ≅ SSet.hoObj x) := by
  obtain ⟨hCq, hDq, -, hff, hcpt, -⟩ := id hj
  refine ⟨fun hx => ?_, fun ⟨a, ⟨i⟩⟩ =>
    isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩ (hcpt a)⟩
  have := quasicategory_moduleCategory R
  obtain ⟨Ψ, -, hΨ⟩ := exists_isFilteredExtension_indCoherentModules R hj
  obtain ⟨a, ⟨r⟩⟩ := hj.exists_retract hx
  exact exists_iso_app_of_retract_of_extension (fun r h => mem_coherentModuleObjects_of_retract r h)
    hff hΨ.2 r

end DerivedGeometry

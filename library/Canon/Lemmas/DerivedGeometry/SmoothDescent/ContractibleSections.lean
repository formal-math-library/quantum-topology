import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.InfinityCat.ContractibleFibres
import Canon.Lemmas.InfinityCat.LocalAlongTransformation
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PrismExtension
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ContractibleSections

/-!
# Contractible sections of left fibrations over a covered base

A left fibration over `B` has contractible sections over `v : T ⟶ B` when the space of maps from `T`
to it over `B` is contractible.  Let `f` be a left fibration to a quasicategory `B` that is
surjective on vertices.  If a left fibration has contractible sections over all fibre powers of `f`,
it has contractible sections over `B`: they descend along the Čech nerve of `f`.

## Main definitions and results

* `DerivedGeometry.HasContractibleSections`;
* `DerivedGeometry.hasContractibleSections_of_fibres`: contractible fibres suffice;
* `DerivedGeometry.hasContractibleSections_of_fibrePower`: descent along a cover.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {U B T T' : SSet.{u}} {W : Over B} {v : T ⟶ B} {v' : T' ⟶ B}

/-- A left fibration over `B` *has contractible sections* over `v : T ⟶ B` if the space of maps
from `T` to it over `B` is contractible. -/
abbrev HasContractibleSections (W : Over B) (v : T ⟶ B) : Prop :=
  SSet.trivialFibrations (toUnit (mapOver v W.hom))

namespace HasContractibleSections

/-- Contractibility of sections moves along maps for which the fibration is local. -/
theorem of_isLocalAlong (hW : SSet.leftFibrations W.hom) (g : Over.mk v ⟶ Over.mk v')
    (hg : IsLocalAlong g W) (h : HasContractibleSections W v) : HasContractibleSections W v' :=
  (SatakeTheory.trivialFibrations_toUnit_iff_of_isLocalAlong hW hg).2 h

/-- A left fibration with contractible sections has a section. -/
theorem exists_section (h : HasContractibleSections W v) : ∃ s : T ⟶ W.left, s ≫ W.hom = v := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (toUnit (mapOver v W.hom)) (toUnit _) := ⟨toUnit_unique _ _⟩
  exact ⟨mapOverVertex (SSet.yonedaEquiv sq.lift), mapOverVertex_comp _⟩

/-- Two sections of a left fibration with contractible sections are joined by a path of sections. -/
theorem exists_homotopy (h : HasContractibleSections W v) {s t : T ⟶ W.left} (hs : s ≫ W.hom = v)
    (ht : t ≫ W.hom = v) : ∃ H : T ⊗ Δ[1] ⟶ W.left, H ≫ W.hom = fst _ _ ≫ v ∧ ι₀ ≫ H = s ∧
      ι₁ ≫ H = t := by
  have := h ∂Δ[1].ι (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨G, hG, hGs, hGt⟩ := exists_boundaryOne_family (π := W.hom) s t (fst T Δ[1] ≫ v)
    (by rw [ι₀_fst_assoc, hs]) (by rw [ι₁_fst_assoc, ht])
  have sq : CommSq (mapOver.curry v W.hom G (hG.trans (whiskerLeft_fst_assoc _ _ _))) ∂Δ[1].ι
    (toUnit (mapOver v W.hom)) (toUnit _) := ⟨toUnit_unique _ _⟩
  refine ⟨T ◁ sq.lift ≫ mapOver.ev v W.hom, ?_, ends_of_boundaryOne ?_ hGs hGt⟩
  · rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, sq.fac_left, mapOver.whiskerLeft_curry_ev]

end HasContractibleSections

variable [Quasicategory B]

/-- Where the fibres of a left fibration are contractible, so are its sections. -/
theorem hasContractibleSections_of_fibres (hW : SSet.leftFibrations W.hom) (v : T ⟶ B)
    (h : ∀ t, SSet.trivialFibrations (toUnit (fibre W.hom (v.app (op ⦋0⦌) t) : SSet.{u}))) :
    HasContractibleSections W v := by
  rw [HasContractibleSections, SSet.trivialFibrations, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  have : Mono (T ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) :=
    (NatTrans.mono_iff_mono_app _).2 fun m => (mono_iff_injective _).2 fun x y hxy =>
      Prod.ext (congrArg Prod.fst hxy :) (Subtype.ext (congrArg Prod.snd hxy :))
  obtain ⟨l, hl, hl'⟩ := hW.isCoCartesianFibration.exists_lift_of_contractible
    (T ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) (fst _ _ ≫ v) (fun x => h x.1)
    (T ◁ a ≫ mapOver.ev v W.hom) (by simp [mapOver.ev_comp])
  exact ⟨⟨⟨mapOver.curry _ _ l hl', mapOver.hom_ext _ _ (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_curry_ev, hl]),
    toUnit_unique _ _⟩⟩⟩

/-- **Sections over a covered base.**  If a left fibration has contractible sections over all fibre
powers of a left fibration that is surjective on vertices, it has contractible sections. -/
theorem hasContractibleSections_of_fibrePower (hW : SSet.leftFibrations W.hom)
    {f : U ⟶ B} (hf : SSet.leftFibrations f) (hs : Function.Surjective (f.app (op ⦋0⦌)))
    (h : ∀ m, HasContractibleSections W (fibrePowerObj.image f m)) :
    HasContractibleSections W (𝟙 B) := by
  let A := InfinityCat.fullSubcomplex B (imageVertices f)
  have hA : HasContractibleSections W A.ι := .of_isLocalAlong hW _
    ((SSet.descends_iff_isLocalAlong hW _ A.ι).1
      (descends_lift_augmentation hW.isCoCartesianFibration hf A.ι))
    (SatakeTheory.trivialFibrations_toUnit_desc hW (fibrePowerImage f) (𝟙 B) fun i => h _)
  have hι : IsIso A.ι := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => (isIso_iff_bijective _).2
      ⟨Subtype.val_injective, fun x => ⟨⟨x, fun v => hs _⟩, rfl⟩⟩
  have : IsIso (Over.homMk A.ι (Category.comp_id _) : Over.mk A.ι ⟶ Over.mk (𝟙 B)) :=
    have : IsIso ((Over.forget B).map (Over.homMk A.ι (Category.comp_id _) :
      Over.mk A.ι ⟶ Over.mk (𝟙 B))) := hι
    isIso_of_reflects_iso _ (Over.forget B)
  exact hA.of_isLocalAlong hW _ (isLocalAlong_of_isIso hW
    (Over.homMk A.ι (Category.comp_id _) : Over.mk A.ι ⟶ Over.mk (𝟙 B)))

end DerivedGeometry

import Canon.Lemmas.DerivedGeometry.SmoothDescent.DetectedSections

/-!
# Sections detected after a trivial fibration

Let `t` be a trivial fibration to a quasicategory in which some vertices detect sections of left
fibrations.  A left fibration has contractible sections over the source of `t` as soon as its fibres
over the vertices that `t` maps to these are contractible.

## Main results

* `DerivedGeometry.DetectsSections.hasContractibleSections`
* `DerivedGeometry.DetectsSections.hasContractibleSections_of_trivialFibrations`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat hiding const_app_vertex

noncomputable section

namespace DerivedGeometry.DetectsSections

variable {B K T : SSet.{u}} {P : Set (K _⦋0⦌)} (hP : DetectsSections P) {W : Over B}
  (hW : SSet.leftFibrations W.hom)

include hP hW

/-- **Sections over a map** whose source has vertices that detect sections. -/
theorem hasContractibleSections {v : K ⟶ B}
    (h : ∀ y ∈ P, SSet.trivialFibrations (toUnit (fibre W.hom (v.app _ y) : SSet.{u}))) :
    HasContractibleSections W v := by
  have sq := IsPullback.of_hasPullback W.hom v
  have := hP (Over.mk (pullback.snd W.hom v))
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hW)
    fun y hy => (trivialFibrations_toUnit_iff_of_iso (fibreIsoOfIsPullback sq y)).2 (h y hy)
  have e := (trivialFibrations_toUnit_iff_of_iso (mapOverIsoOfIsPullback sq (𝟙 K))).1 this
  rwa [Category.id_comp] at e

/-- **Sections after a trivial fibration.** -/
theorem hasContractibleSections_of_trivialFibrations [Quasicategory B] [Quasicategory K]
    [Quasicategory T] {t : T ⟶ K} (ht : SSet.trivialFibrations t) {v : T ⟶ B}
    (h : ∀ z, t.app _ z ∈ P →
      SSet.trivialFibrations (toUnit (fibre W.hom (v.app _ z) : SSet.{u}))) :
    HasContractibleSections W v := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations ht
  have hte : InfinityCat.IsEquivalence t := isEquivalence_of_trivialFibration t fun n =>
    ht _ (MorphismProperty.monomorphisms.infer_property _)
  have hse : InfinityCat.IsEquivalence s :=
    IsEquivalence.of_comp_right hte (hs ▸ isEquivalence_of_isIso (𝟙 K))
  refine (hP.hasContractibleSections hW (v := s ≫ v) fun y hy => h _ ?_).of_isLocalAlong hW
    (Over.homMk s rfl : Over.mk (s ≫ v) ⟶ Over.mk v) (isLocalAlong_of_isEquivalence _ hse hW)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) y).symm ▸ hy

end DerivedGeometry.DetectsSections

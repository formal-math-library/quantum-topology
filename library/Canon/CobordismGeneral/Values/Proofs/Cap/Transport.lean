import Canon.CobordismLow.DimensionOne.Proofs.Power.Constants

/-!
# Restrictions of chosen components along an equivalence of maps

When two maps of Kan complexes are related by weak equivalences, the restriction of one to chosen
components and their image is a weak equivalence as soon as the other's is, the components
corresponding.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_componentsLift_image_of_square`
-/

open CategoryTheory Simplicial Opposite
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

/-- The points of a chosen union of components go to the image of those components. -/
theorem π₀_mk_mem_image {X Y : SSet.{0}} (P : X ⟶ Y) (S : Set (SSet.π₀ X))
    (z : (componentsSubcomplex X S : SSet.{0}) _⦋0⦌) :
    SSet.π₀.mk (((componentsSubcomplex X S).ι ≫ P).app (op ⦋0⦌) z) ∈ SSet.mapπ₀ P '' S :=
  ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩

/-- The corestriction of a map to the image of chosen components. -/
abbrev componentsImage {X Y : SSet.{0}} (P : X ⟶ Y) (S : Set (SSet.π₀ X)) :=
  componentsLift (SSet.mapπ₀ P '' S) ((componentsSubcomplex X S).ι ≫ P) (π₀_mk_mem_image P S)

/-- **Transport of restrictions to chosen components.** In a square with horizontal weak
equivalences, the left map is a weak equivalence from components to their image when the right
one is from the corresponding components to theirs. -/
theorem isWeakEquivalence_componentsLift_image_of_square {X Y X' Y' : SSet.{0}}
    [SSet.KanComplex X] [SSet.KanComplex X'] [SSet.KanComplex Y] [SSet.KanComplex Y']
    {a : X ⟶ X'} {b : Y ⟶ Y'} {P : X ⟶ Y} {P' : X' ⟶ Y'} (w : P ≫ b = a ≫ P')
    (ha : Canon.IsWeakEquivalence a) (hb : Canon.IsWeakEquivalence b)
    (S' : Set (SSet.π₀ X')) (h : Canon.IsWeakEquivalence (componentsImage P' S')) :
    Canon.IsWeakEquivalence (componentsImage P (SSet.mapπ₀ a ⁻¹' S')) := by
  have wπ : ∀ c, SSet.mapπ₀ b (SSet.mapπ₀ P c) = SSet.mapπ₀ P' (SSet.mapπ₀ a c) := fun c ↦ by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app w _) x)
  let S : Set (SSet.π₀ X) := SSet.mapπ₀ a ⁻¹' S'
  let a' : (componentsSubcomplex X S : SSet.{0}) ⟶ componentsSubcomplex X' S' :=
    componentsLift S' ((componentsSubcomplex X S).ι ≫ a) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk a]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex S z
  let b' : (componentsSubcomplex Y (SSet.mapπ₀ P '' S) : SSet.{0}) ⟶
      componentsSubcomplex Y' (SSet.mapπ₀ P' '' S') :=
    componentsLift (SSet.mapπ₀ P' '' S') ((componentsSubcomplex Y _).ι ≫ b) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk b]
      obtain ⟨c, hc, e⟩ := Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ P '' S) z
      exact ⟨_, hc, (wπ c).symm.trans (congrArg _ e)⟩
  have hinj : ∀ c, c ∈ SSet.mapπ₀ P '' S ↔ SSet.mapπ₀ b c ∈ SSet.mapπ₀ P' '' S' := fun c ↦ by
    refine ⟨fun ⟨x, hx, e⟩ ↦ ⟨_, hx, (wπ x).symm.trans (congrArg _ e)⟩, fun ⟨x, hx, e⟩ ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := ha.bijective_mapπ₀.2 x
    exact ⟨x₀, hx, hb.bijective_mapπ₀.1 ((wπ x₀).trans e)⟩
  have ha' : Canon.IsWeakEquivalence a' :=
    Canon.isWeakEquivalence_componentsLift ha (fun _ ↦ Iff.rfl) rfl
  have hb' : Canon.IsWeakEquivalence b' :=
    Canon.isWeakEquivalence_componentsLift hb hinj rfl
  have e : componentsImage P S ≫ b' = a' ≫ componentsImage P' S' :=
    (cancel_mono (componentsSubcomplex Y' (SSet.mapπ₀ P' '' S')).ι).1 (by
      simp only [Category.assoc, a', b', componentsImage, Canon.componentsLift_ι]
      rw [← Category.assoc, Canon.componentsLift_ι, ← Category.assoc, Canon.componentsLift_ι,
        Category.assoc, Category.assoc, w])
  refine (Canon.IsWeakEquivalence.comp_iff_left hb').1 ?_
  rw [e]
  exact ha'.comp h

end CobordismGeneral.Values

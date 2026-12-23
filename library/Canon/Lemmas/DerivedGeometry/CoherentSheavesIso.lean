import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Coherent sheaves and isomorphisms of prestacks

An isomorphism of prestacks matches affine open points, so pullback along it keeps coherent
sheaves coherent.

## Main results

* `DerivedGeometry.Prestack.valueTuple_pullback`: the modules of a pullback at a dg point;
* `DerivedGeometry.Prestack.pullback_mem_coherentObjects`: coherence pulls back along
  isomorphisms.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- A point that an isomorphism sends to an affine open is an affine open. -/
theorem isAffineOpenPoint_of_app (e : X ≅ Y) {x : X.points _⦋0⦌}
    (h : IsAffineOpenPoint Y ((Hom.points e.hom).app _ x)) : IsAffineOpenPoint X x := by
  obtain ⟨P, hP, hxP, hinit⟩ := h
  refine ⟨(Hom.points e.hom).app _ ⁻¹' P, ?_, ?_⟩
  · rw [← Hom.points_proj e.hom]
    intro z
    obtain ⟨W, hW⟩ := hP ((Hom.points e.hom).app _ z)
    exact ⟨W, fun y d => hW _ (d.map (Hom.points e.hom))⟩
  · set Q := (Hom.points e.hom).app _ ⁻¹' P with hQ
    refine ⟨(vertex_mem_fullSubcomplex_iff _).2 ((vertex_mem_fullSubcomplex_iff (P := P) _).1 hxP),
      ?_⟩
    let φ : (fullSubcomplex X.points Q : SSet.{u + 1}) ⟶ fullSubcomplex Y.points P :=
      SSet.Subcomplex.lift ((fullSubcomplex X.points Q).ι ≫ Hom.points e.hom)
        (range_le_fullSubcomplex _ fun y => ((vertex_mem_fullSubcomplex_iff (P := Q) _).1 y.2 :))
    let ψ : (fullSubcomplex Y.points P : SSet.{u + 1}) ⟶ fullSubcomplex X.points Q :=
      SSet.Subcomplex.lift ((fullSubcomplex Y.points P).ι ≫ Hom.points e.inv)
        (range_le_fullSubcomplex _ fun y => by
          change (Hom.points e.inv ≫ Hom.points e.hom).app _ y.1 ∈ P
          rw [show Hom.points e.inv ≫ Hom.points e.hom = 𝟙 _ by
            simp only [Hom.points, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
              e.inv_hom_id]; rfl]
          exact (vertex_mem_fullSubcomplex_iff _).1 y.2)
    have : IsIso φ := ⟨ψ, by
      rw [← cancel_mono (fullSubcomplex X.points Q).ι]
      simp only [φ, ψ, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
        Category.id_comp, Hom.points, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
        e.hom_inv_id]
      rfl, by
      rw [← cancel_mono (fullSubcomplex Y.points P).ι]
      simp only [φ, ψ, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
        Category.id_comp, Hom.points, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
        e.inv_hom_id]
      rfl⟩
    exact (isStronglyInitial_app_iff_of_isIso φ _).1 hinit

variable [Algebra ℚ k]

/-- Pullback of single sheaves along the identity is the identity. -/
theorem underlyingPullback_refl (X : Prestack k) : underlyingPullback (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (QCoh X).ι, underlyingPullback, SSet.Subcomplex.lift_ι, pullback_id,
    Category.comp_id, Category.id_comp]

/-- Pullback of single sheaves along a composite is the composite of the pullbacks. -/
theorem underlyingPullback_trans {Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    underlyingPullback g ≫ underlyingPullback f = underlyingPullback (f ≫ g) := by
  rw [← cancel_mono (QCoh X).ι, Category.assoc, underlyingPullback, underlyingPullback,
    underlyingPullback, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
    SSet.Subcomplex.lift_ι, Category.assoc, pullback_comp]

/-- The modules of a pullback at a dg point are those at its image. -/
theorem valueTuple_pullback (f : X ⟶ Y) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    valueTuple X ((underlyingPullback f).app _ F) y =
      valueTuple Y F ((dgPointsMap f).app _ y) := by
  have h₁ : ((underlyingPullback f).app _ F).1 = (pullback f).app _ F.1 := rfl
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback_evaluation_ι f y) (op ⦋0⦌)) F.1
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h₂
  simp only [valueTuple]
  rw [h₁]
  exact congrArg tupleOf h₂

/-- Pullback along an isomorphism of prestacks keeps coherent sheaves coherent. -/
theorem pullback_mem_coherentObjects (e : X ≅ Y) {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ coherentObjects Y) :
    (underlyingPullback e.hom).app _ F ∈ coherentObjects X := by
  obtain ⟨⟨b, c, hbc⟩, hcoh⟩ := hF
  have key : ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌, IsAffineOpenPoint X y.1.1 →
      IsAffineOpenPoint Y ((dgPointsMap e.hom).app _ y).1.1 := fun y hy => by
    refine isAffineOpenPoint_of_app e.symm ?_
    change IsAffineOpenPoint X ((Hom.points e.hom ≫ Hom.points e.inv).app _ y.1.1)
    rw [show Hom.points e.hom ≫ Hom.points e.inv = 𝟙 _ by
      simp only [Hom.points, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
        e.hom_inv_id]; rfl]
    exact hy
  refine ⟨⟨b, c, fun y hy a n hn => ?_⟩, fun y hy a n => ?_⟩
  · revert a
    rw [valueTuple_pullback]
    exact fun a => hbc _ (key y hy) a n hn
  · revert a
    rw [valueTuple_pullback]
    exact fun a => hcoh _ (key y hy) a n

end DerivedGeometry.Prestack

import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceInitial
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.ZeroCover
import Canon.Lemmas.InfinityCat.Representability.SquareExtension

/-!
# Arrows into a final point

The arrows from any point to a strongly final point form a contractible space.  So maps from the
arrows out of an algebra with zero `π₀` into those out of any other descend to the empty sieve.

## Main results

* `InfinityCat.LeftLocalization.restricts_const_of_isStronglyFinal`: maps from a final point.
* `DerivedGeometry.restricts_empty_slice`: descent along the empty cover.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat.LeftLocalization

/-- Maps from a strongly final point into the arrows out of any point restrict to those from the
empty set by a trivial fibration. -/
theorem restricts_const_of_isStronglyFinal {B : SSet.{u}} {s : B _⦋0⦌}
    (hs : IsStronglyFinal s) (t : B _⦋0⦌) {E : Over B} [IsEmpty (E.left _⦋0⦌)]
    (j : E ⟶ Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ B)) :
    Restricts j (Over.mk (sliceEnd t)) := by
  intro P Q a ha
  have : Mono a := ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu _ _ ↦ ?_
  have : Mono ((Δ[0] : SSet.{u}) ◁ a) :=
    (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun x y e ↦
      Prod.ext (congrArg Prod.fst e :) ((mono_iff_injective (a.app d)).1 inferInstance
        (congrArg Prod.snd e :))
  let S := SSet.Subcomplex.range ((Δ[0] : SSet.{u}) ◁ a)
  let φ := inv (SSet.Subcomplex.toRange ((Δ[0] : SSet.{u}) ◁ a))
  let G : (S : SSet.{u}) ⊗ Δ[1] ⟶ B :=
    (φ ▷ Δ[1]) ≫ (β_ _ Δ[1]).hom ≫ (Δ[1] ◁ u) ≫ sliceEval t
  have e₀ : ∀ Z : SSet.{u}, (SSet.ι₀ : Z ⟶ Z ⊗ Δ[1]) ≫ (β_ Z Δ[1]).hom = endIncl 0 Z := fun Z ↦ by
    ext d z <;> rfl
  have e₁ : ∀ Z : SSet.{u}, (SSet.ι₁ : Z ⟶ Z ⊗ Δ[1]) ≫ (β_ Z Δ[1]).hom = endIncl 1 Z := fun Z ↦ by
    ext d z <;> rfl
  have hend : ∀ {Z : SSet.{u}} (f : Z ⟶ slice t),
      endIncl 1 Z ≫ (Δ[1] ◁ f) ≫ sliceEval t = f ≫ sliceEnd t := fun f ↦ by
    rw [← endIncl_one_sliceEval, endIncl, endIncl, lift_whiskerLeft_assoc, Category.id_comp,
      comp_lift_assoc, SSet.comp_const, Category.comp_id]
  obtain ⟨F, hF₀, hF₁, hF⟩ := IsStronglyFinal.exists_extension_ends hs G
    (SSet.const t) (SSet.const s)
    (by
      rw [SSet.ι₀_comp_assoc, reassoc_of% (e₀ _), endIncl, lift_const_whiskerLeft_sliceEval,
        SSet.comp_const, SSet.comp_const])
    (by
      rw [SSet.ι₁_comp_assoc, reassoc_of% (e₁ _), hend]
      refine Eq.trans (congrArg (φ ≫ ·) hu) ?_
      exact ((congrArg (φ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)).trans
        (SSet.comp_const _ _).symm)
    fun _ _ _ ↦ SSet.InitialVertex.const_app_zero s _
  let F' : Δ[1] ⊗ ((Δ[0] : SSet.{u}) ⊗ Q) ⟶ B := (β_ Δ[1] _).hom ≫ F
  have hF' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F' = SSet.const t := by
    rw [← hF₀]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (by ext d z <;> rfl))
  refine ⟨sliceLift F' hF', ?_, ?_, ?_⟩
  · refine (hend (sliceLift F' hF')).symm.trans ?_
    rw [whiskerLeft_sliceLift_sliceEval]
    refine Eq.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) ?_))
      (hF₁.trans (SSet.comp_const _ _).symm)
    ext d z <;> rfl
  · refine slice_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_sliceLift_sliceEval]
    have e : (Δ[1] ◁ ((Δ[0] : SSet.{u}) ◁ a)) ≫ F' =
        (β_ Δ[1] _).hom ≫
          (SSet.Subcomplex.toRange ((Δ[0] : SSet.{u}) ◁ a) ▷ Δ[1]) ≫ (S.ι ▷ Δ[1] ≫ F) := by
      rw [← comp_whiskerRight_assoc, SSet.Subcomplex.toRange_ι]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F)
        (BraidedCategory.braiding_naturality_right _ _)).trans (Category.assoc _ _ _))
    refine e.trans ?_
    rw [hF, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp,
      SymmetricCategory.symmetry_assoc]
  · have : IsEmpty ((E.left ⊗ Q) _⦋0⦌) := inferInstanceAs (IsEmpty (E.left _⦋0⦌ × Q _⦋0⦌))
    exact hom_ext_of_isEmpty_vertex _ _

end InfinityCat.LeftLocalization

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **Descent along the empty cover.** Maps from the arrows out of an animated algebra with zero
`π₀` into the arrows out of another descend to the empty sieve. -/
theorem restricts_empty_slice (t s : (animatedAlgebras k) _⦋0⦌)
    (hs : Subsingleton (pointRing (animatedAlgebras.piZero k) (𝟙 _) s)) :
    Restricts (subι (sliceEnd s) (InfinityCat.fullSubcomplex (slice s) ∅))
      (Over.mk (sliceEnd t)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c, hc, -, hci⟩ := exists_isStronglyInitial_slice (animatedAlgebras.piZero k) s
  let R := InfinityCat.fullSubcomplex (slice s) ∅
  have : IsEmpty ((R : SSet.{u + 1}) _⦋0⦌) :=
    ⟨fun a => (vertex_mem_fullSubcomplex_iff a.1).1 a.2⟩
  have : IsEmpty ((sub (sliceEnd s) R).left _⦋0⦌) := ‹_›
  obtain ⟨i⟩ := nonempty_hom_of_isEmpty (X := (R : SSet.{u + 1})) (Δ[0] : SSet.{u + 1})
  let i' : sub (sliceEnd s) R ⟶ Over.mk (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    Over.homMk i (hom_ext_of_isEmpty_vertex _ _)
  let j : Over.mk (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ _) ⟶ Over.mk (sliceEnd s) :=
    Over.homMk (SSet.yonedaEquiv.symm c) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hc.trans (SSet.yonedaEquiv_const _).symm))
  have h := (restricts_const_of_isStronglyFinal (isStronglyFinal_of_subsingleton_piZero hs) t
    i').comp (restricts_of_leftAnodyne j hci.leftAnodyne (leftFibrations_sliceEnd t))
  exact (Over.OverMorphism.ext (hom_ext_of_isEmpty_vertex _ _) :
    i' ≫ j = subι (sliceEnd s) R) ▸ h

end DerivedGeometry

end

import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Where two points of a separated scheme agree

Two points of a separated scheme over `k` in an algebra `A` agree after a map of algebras exactly
when the map kills an ideal of `A`, the ideal of their equaliser.

## Main results

* `AlgebraicGeometry.exists_ideal_forall_map_comp_eq_iff`
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- **The ideal on which two points of a separated scheme agree.** -/
theorem exists_ideal_forall_map_comp_eq_iff [IsSeparated X.hom] {A : CommAlgCat.{u} k}
    (g₁ g₂ : (algSpec k).obj (op A) ⟶ X) :
    ∃ K : Ideal A, ∀ (B : CommAlgCat.{u} k) (h : A ⟶ B),
      (algSpec k).map h.op ≫ g₁ = (algSpec k).map h.op ≫ g₂ ↔
        K ≤ RingHom.ker h.hom.toRingHom := by
  let ι := equalizer.ι g₁ g₂
  obtain ⟨I, e, hι⟩ := (IsClosedImmersion.Spec_iff (R := CommRingCat.of A) (f := ι.left)).1
    (isClosedImmersion_equalizer_ι_left g₁ g₂)
  refine ⟨I, fun B h => ⟨fun hh => ?_, fun hI => Over.OverMorphism.ext ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := Spec.map_surjective (R := CommRingCat.of (A ⧸ I)) (S := CommRingCat.of B)
      ((equalizer.lift ((algSpec k).map h.op) hh).left ≫ e.hom)
    have hm : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ ψ) =
        Spec.map (CommRingCat.ofHom h.hom.toRingHom) :=
      (Spec.map_comp _ _).trans ((congrArg (· ≫ _) hψ).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hι.symm).trans
          (congrArg CommaMorphism.left (equalizer.lift_ι ((algSpec k).map h.op) hh)))))
    intro a ha
    have := ConcreteCategory.congr_hom (Spec.map_injective hm) a
    exact this.symm.trans
      ((congrArg ψ.hom (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero _))
  · let ψ : CommRingCat.of (A ⧸ I) ⟶ CommRingCat.of B :=
      CommRingCat.ofHom (Ideal.Quotient.lift I h.hom.toRingHom fun a ha => hI ha)
    let l : Spec (CommRingCat.of B) ⟶ (equalizer g₁ g₂).left := Spec.map ψ ≫ e.inv
    have hm : ((algSpec k).map h.op).left = l ≫ ι.left :=
      ((congrArg (l ≫ ·) hι).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (e.inv_hom_id_assoc _)).trans (Spec.map_comp _ _).symm))).symm
    exact (congrArg (· ≫ g₁.left) hm).trans ((Category.assoc _ _ _).trans
      ((congrArg (l ≫ ·) (congrArg CommaMorphism.left (equalizer.condition g₁ g₂))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g₂.left) hm).symm)))

end AlgebraicGeometry

end

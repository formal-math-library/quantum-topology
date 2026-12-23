import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentPoints
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Bridge.Proofs.InfinityCat.Representability.Continuous
import Canon.Lemmas.InfinityCat.Representability.UniversalArrowLimits
import Canon.Lemmas.InfinityCat.Transport.UliftColimit

/-!
# Representable presheaves of spaces are the continuous ones

Every space is the colimit of a constant diagram at the point, so representable presheaves of
spaces preserve small limits; on a presentable infinity-category the converse holds.

See more: Lurie, *Higher topos theory*, Propositions 5.1.3.2 and 5.5.2.2.

## Main results

* `InfinityCat.exists_isColimitCocone_const_point`
* `InfinityCat.isRepresentable_iff_preservesSmallLimits`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Every space is the colimit of a constant diagram at the point. -/
theorem exists_isColimitCocone_const_point (x : SSet.kanComplexNerve.{w} _⦋0⦌) :
    ∃ (L : SSet.{w + 1}) (h : L ⊗ Δ[1] ⟶ SSet.kanComplexNerve.{w}),
      ι₀ ≫ h = SSet.const SSet.kanComplexNerve.point.{w} ∧ IsColimitCocone h x := by
  let Z := SSet.kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩
  let P := x.obj ⟨⟨0⟩⟩
  let _ : ∀ c, Unique (Z.obj.obj c) := fun c =>
    { default := SSet.stdSimplex.const 0 0 c
      uniq := fun y => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _ }
  obtain ⟨ν, -, hν⟩ := KanExtensions.exists_isColimitCocone_points
    (KanExtensions.detectsByPoints_fullSubcategory Z) P
  rw [KanNerveConstColimit.eq_vertexOf x]
  refine ⟨_, MapSpace.family ν, ?_, hν⟩
  rw [MapSpace.ι₀_family]
  exact congrArg SSet.const (KanNerveConstColimit.eq_vertexOf _).symm

/-- **A presheaf of spaces on a presentable infinity-category is representable exactly when it
preserves small limits.** -/
theorem isRepresentable_iff_preservesSmallLimits {C : SSet.{max (w + 1) u}} [Quasicategory C]
    (hC : IsPresentable.{w} C)
    (F : C.op ⟶ SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w}) :
    IsRepresentable.{w, u} F ↔ PreservesSmallLimits.{w} F := by
  refine ⟨fun ⟨x, η, hη⟩ => ?_, isRepresentable_of_preservesSmallLimits hC⟩
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory SSet.infinityCategoryOfSpaces.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  refine preservesSmallLimits_of_isUniversalArrow hη fun ⟨a⟩ => ?_
  obtain ⟨L, h, h₀, hc⟩ := exists_isColimitCocone_const_point a
  refine ⟨_, uliftCylinder.{u} h, ?_, (isColimitCocone_ulift_iff h a).2 hc⟩
  exact (ι₀_uliftCylinder.{u} h).trans
    ((congrArg (fun φ => SSet.uliftFunctor.{u}.map φ) h₀).trans rfl)

end InfinityCat

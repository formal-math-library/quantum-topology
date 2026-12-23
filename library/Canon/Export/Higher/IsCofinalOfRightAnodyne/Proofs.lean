import Canon.Bridge.Proofs.Export.Higher.CofinalBaseChange
import Canon.Bridge.Proofs.Export.Higher.RightAnodyne
import Canon.Export.Higher.IsCofinalOfRightAnodyne.Statements

/-!
# Right anodyne maps are cofinal: proof

Right anodyne maps and cofinal maps are read in the older part of the library, where the theorem is proved;
the clause on pullbacks is base change of maps over a base.
-/

universe u

open CategoryTheory Limits

namespace Export

-- the instance paths of the statements file
attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

/-- A right anodyne map is cofinal; pullbacks of right fibrations along it are right fibrations,
both spaces of sections are Kan complexes, and composition with the projection identifies the
sections of the pullback with the lifts of the map.

Route: `SSet.isCofinal_of_rightAnodyne` (restriction of sections of a right fibration along a
right anodyne map is a trivial fibration) through `Export.isCofinal_iff_o` and
`Export.rightAnodyne_iff_o`; base change by `Export.isRightFibration_of_isPullback`; the Kan
complexes by `Export.kanComplex_mapOver`; the isomorphism is the universal property of the
pullback, simplex by simplex. -/
theorem isCofinal_of_rightAnodyne_proved {A K : SSet.{u}} (f : A ⟶ K) (hf : rightAnodyne f) :
    InfinityCat.IsCofinal f ∧
      ∀ (X : SSet.{u}) (q : X ⟶ K), InfinityCat.IsRightFibration q →
        InfinityCat.IsRightFibration (pullback.snd q f) ∧
          SSet.KanComplex (liftSpace (𝟙 K) q) ∧ SSet.KanComplex (liftSpace f q) ∧
          ∃ e : liftSpace (𝟙 A) (pullback.snd q f) ≅ liftSpace f q,
            ∀ n s, (e.hom.app n s).1 = s.1 ≫ pullback.fst q f := by
  refine ⟨(isCofinal_iff_o f).2 (SSet.isCofinal_of_rightAnodyne ((rightAnodyne_iff_o f).1 hf)),
    fun X q hq ↦ ?_⟩
  have h : IsPullback (pullback.fst q f) (pullback.snd q f) q f := IsPullback.of_hasPullback q f
  let c : ∀ n, (liftSpace (𝟙 A) (pullback.snd q f)).obj n ≃ (liftSpace f q).obj n := fun n ↦
    { toFun := fun s ↦ ⟨s.1 ≫ pullback.fst q f, by
        rw [Category.assoc, h.w, ← Category.assoc, s.2, Category.comp_id]⟩
      invFun := fun s ↦ ⟨h.lift s.1 (CartesianMonoidalCategory.fst _ _) s.2, by
        rw [h.lift_snd, Category.comp_id]⟩
      left_inv := fun s ↦ Subtype.ext (h.hom_ext (h.lift_fst _ _ _)
        ((h.lift_snd _ _ _).trans (s.2.trans (Category.comp_id _)).symm))
      right_inv := fun s ↦ Subtype.ext (h.lift_fst _ _ _) }
  exact ⟨isRightFibration_of_isPullback h hq, kanComplex_mapOver _ hq, kanComplex_mapOver _ hq,
    NatIso.ofComponents (fun n ↦ (c n).toIso) (fun φ ↦ ConcreteCategory.hom_ext _ _
      fun _ ↦ Subtype.ext (Category.assoc _ _ _)), fun _ _ ↦ rfl⟩

end Export

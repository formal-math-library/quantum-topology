import Canon.HigherCat.CoherentNat.Witnesses.Invariance
import Canon.HigherCat.HomotopyRightKan

/-!
# The criterion for homotopy right Kan extensions of diagrams of Kan complexes

When the extended diagram has Kan values no replacement is needed: a transformation exhibits a
homotopy right Kan extension exactly when restricting and composing with it is a weak equivalence
out of every representable.

## Main results

* `HigherCat.isHomotopyRightKanExtension_iff`
* `HigherCat.isHomotopyRightKanExtension_id_iff`
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {C D : Type} [SmallCategory C] [SmallCategory D] {f : C ⥤ D}
  {G : Dᵒᵖ ⥤ SSet.{0}} {F : Cᵒᵖ ⥤ SSet.{0}}

/-- For a diagram of Kan complexes the replacement may be omitted. -/
theorem isHomotopyRightKanExtension_iff (hF : ∀ c, SSet.KanComplex (F.obj c))
    (η : f.op ⋙ G ⟶ F) :
    IsHomotopyRightKanExtension f η ↔ ∀ d : D, IsWeakEquivalence
      (coherentNat.reindex f.op (yoneda.obj d ⋙ SimplicialObject.const Type) G ≫
        coherentNat.postcomp _ η) := by
  refine ⟨fun ⟨F', w, hF', hw, h⟩ d => ?_, fun h => ⟨F, 𝟙 F, hF, fun c => ?_, fun d => ?_⟩⟩
  · refine (coherentNat.isWeakEquivalence_postcomp_of_levelwise _ hw hF hF').of_comp_right ?_
    simpa only [coherentNat.postcomp_comp, Category.assoc] using h d
  · exact isWeakEquivalence_id _
  · simpa only [Category.comp_id] using h d

/-- A diagram of Kan complexes is the homotopy right Kan extension of its restriction exactly when
restricting the transformations out of every representable is a weak equivalence. -/
theorem isHomotopyRightKanExtension_id_iff (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ G)) ↔ ∀ d : D, IsWeakEquivalence
      (coherentNat.reindex f.op (yoneda.obj d ⋙ SimplicialObject.const Type) G) := by
  refine (isHomotopyRightKanExtension_iff (fun c => hG (op (f.obj c.unop))) _).trans
    (forall_congr' fun d => ?_)
  rw [coherentNat.postcomp_id, Category.comp_id]

end HigherCat

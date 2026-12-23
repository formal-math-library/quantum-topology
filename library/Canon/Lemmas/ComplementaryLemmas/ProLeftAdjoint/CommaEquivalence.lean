import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.AdjunctionRetract
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# Equivalences of comma objects over their pairs

Two maps to a comma object of quasicategories that lie over the same pair of maps are naturally
equivalent over the pairs as soon as their arrows have the same class.  So two comma objects with
the same legs are equivalent over the pairs when classes of arrows correspond.

## Main results

* `ComplementaryLemmas.isInvertibleEdge_comma`: an edge of a comma object is invertible when its image
  in the pairs is.
* `ComplementaryLemmas.areNaturallyEquivalentOver_comma`: maps with arrows of the same class.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.MapEdge

namespace ComplementaryLemmas

variable {E F B : SSet.{u}} [Quasicategory E] [Quasicategory F] [Quasicategory B] {p : E ⟶ B}
  {q : F ⟶ B}

/-- An edge of a comma object is invertible when its image in the pairs is invertible. -/
theorem isInvertibleEdge_comma {x y : (comma p q) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge (e.map (comma.toProd p q))) : IsInvertibleEdge e := by
  have sq := FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds p q
  have : Quasicategory (E ⊗ F) := quasicategory_tensorObj E F
  have : Quasicategory (B ⊗ B) := quasicategory_tensorObj B B
  refine InfinityCat.IsInvertibleEdge.of_isPullback (isIsofibration_arrowEnds B).2.2.1 sq.flip e he
    (FieldTheoryResults.DefectTriple.isInvertibleEdge_of_arrowEnds _ ?_ ?_)
  · refine isInvertibleEdge_of_edge_eq ?_ ((he.map (fst E F)).map p)
    exact congrArg (fun φ : comma p q ⟶ B => φ.app _ e.edge)
      (show comma.toProd p q ≫ fst E F ≫ p = comma.toArrow p q ≫ arrowEnd B 0 from
        (by simp : _ = (comma.toProd p q ≫ (p ⊗ₘ q)) ≫ fst B B).trans
          ((sq.w =≫ fst B B).symm.trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (lift_fst _ _)))))
  · refine isInvertibleEdge_of_edge_eq ?_ ((he.map (snd E F)).map q)
    exact congrArg (fun φ : comma p q ⟶ B => φ.app _ e.edge)
      (show comma.toProd p q ≫ snd E F ≫ q = comma.toArrow p q ≫ arrowEnd B 1 from
        (by simp : _ = (comma.toProd p q ≫ (p ⊗ₘ q)) ≫ snd B B).trans
          ((sq.w =≫ snd B B).symm.trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (lift_snd _ _)))))

/-- **Maps to a comma object** over the same pair of maps with arrows of the same class are
naturally equivalent over the pairs. -/
theorem areNaturallyEquivalentOver_comma {T : SSet.{u}} (f f' : T ⟶ comma p q)
    (he : f ≫ comma.toProd p q = f' ≫ comma.toProd p q) {s t : T ⟶ B}
    {hs : ι₀ ≫ commaCylinder f = s} {ht : ι₁ ≫ commaCylinder f = t}
    {hs' : ι₀ ≫ commaCylinder f' = s} {ht' : ι₁ ≫ commaCylinder f' = t}
    (hcls : cls (commaCylinder f) hs ht = cls (commaCylinder f') hs' ht') :
    AreNaturallyEquivalentOver (comma.toProd p q) f f' := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_commaHomotopy f f' he hcls
  have : InnerFibration (comma.toProd p q) :=
    (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd p q).2.2.1
  refine areNaturallyEquivalentOver_of_transformation H h₀ h₁ hH fun k => ?_
  refine isInvertibleEdge_comma _ (isInvertibleEdge_of_edge_eq (f := Edge.id _)
    (app_component_eq hH k).symm (isInvertibleEdge_id _))

end ComplementaryLemmas

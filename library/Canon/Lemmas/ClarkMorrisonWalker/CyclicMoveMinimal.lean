/-
The Euler characteristics of the surfaces of the cyclic closed third move.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresCircle
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresIsotopy
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresStraightHigh
import Canon.Lemmas.ClarkMorrisonWalker.TableMinimal

/-!
# The surfaces of the cyclic closed third move as interactions in the hole

The inclusion and the slides join points through the ends of the hole alone and have the Euler
characteristic of a product.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

/-- The nested arc at an end of the hole. -/
def endArc : ArcEnd (Fin (0 + 1)) (fun j => (withActiveString str noStrings j).length) 0 → Fin 3
  | inl q => q.elim0
  | inr ⟨⟨0, _⟩, p⟩ => (![0, 1, 2, 2, 1, 0] : Fin 6 → Fin 3) p
  | inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The arcs at the ends of the hole. -/
theorem onStrand_iff :
    (∀ (d : frame₀.toCode.1.Dart) z,
      code.toPlanarArcCode.toArcDiagram.OnStrand (pieces L₀ others) false (inl z)
        (ArcDiagram.dartPoint (pieces L₀ others) d) ↔ (outerArc₀ d).val = (endArc z).val) ∧
    ∀ (d : frame₁.toCode.1.Dart) z,
      code.toPlanarArcCode.toArcDiagram.OnStrand (pieces L₁ others) false (inl z)
        (ArcDiagram.dartPoint (pieces L₁ others) d) ↔ (outerArc₁ d).val = (endArc z).val := by
  decide +kernel

/-- The joins through the ends before and after the slide are those of the table. -/
theorem actJoin₀₁ :
    ActJoin code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (fun _ _ => False) = dartJoin sameArc₀₁ := by
  have key : ∀ (u : frame₀.toCode.1.Dart) (v : frame₁.toCode.1.Dart), (∃ z,
      (outerArc₀ u).val = (endArc z).val ∧ (outerArc₁ v).val = (endArc z).val) ↔
        sameArc₀₁ u v = true := by
    decide +kernel
  funext p q
  refine propext ⟨?_, ?_⟩
  · rintro (⟨u | l, v | l', z, rfl, rfl, hu, hv⟩ | ⟨x, -, -⟩ | ⟨x, y, h, -⟩)
    · exact ⟨u, v, rfl, rfl,
        (key u v).1 ⟨z, (onStrand_iff.1 u z).1 hu, (onStrand_iff.2 v z).1 hv⟩⟩
    · exact (Fin.cast loops₁ l').elim0
    · exact (Fin.cast loops₀ l).elim0
    · exact (Fin.cast loops₀ l).elim0
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      · exact j.elim0
      · exact l.elim0
      · exact j.elim0
    · exact h.elim
  · rintro ⟨u, v, rfl, rfl, h⟩
    obtain ⟨z, hu, hv⟩ := (key u v).2 h
    exact .inl ⟨inl u, inl v, z, rfl, rfl, (onStrand_iff.1 u z).2 hu, (onStrand_iff.2 v z).2 hv⟩

/-- The joins through the ends between two states of the first side are those of the table. -/
theorem actJoin₀₀ :
    ActJoin code others region₀ seam₀ isRegionGluing₀ region₀ seam₀ isRegionGluing₀
      (fun _ _ => False) = dartJoin sameArc₀₀ := by
  have key : ∀ (u : frame₀.toCode.1.Dart) (v : frame₀.toCode.1.Dart), (∃ z,
      (outerArc₀ u).val = (endArc z).val ∧ (outerArc₀ v).val = (endArc z).val) ↔
        sameArc₀₀ u v = true := by
    decide +kernel
  funext p q
  refine propext ⟨?_, ?_⟩
  · rintro (⟨u | l, v | l', z, rfl, rfl, hu, hv⟩ | ⟨x, -, -⟩ | ⟨x, y, h, -⟩)
    · exact ⟨u, v, rfl, rfl,
        (key u v).1 ⟨z, (onStrand_iff.1 u z).1 hu, (onStrand_iff.1 v z).1 hv⟩⟩
    · exact (Fin.cast loops₀ l').elim0
    · exact (Fin.cast loops₀ l).elim0
    · exact (Fin.cast loops₀ l).elim0
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      · exact j.elim0
      · exact l.elim0
      · exact j.elim0
    · exact h.elim
  · rintro ⟨u, v, rfl, rfl, h⟩
    obtain ⟨z, hu, hv⟩ := (key u v).2 h
    exact .inl ⟨inl u, inl v, z, rfl, rfl, (onStrand_iff.1 u z).2 hu, (onStrand_iff.1 v z).2 hv⟩

/-- The surface `slideP` has the Euler characteristic of a product. -/
theorem eulerChar_slideP : slideP.eulerChar = 0 := by
  refine (eulerChar_stateSurface_eq _ Isotopy.slidePRegions Isotopy.slidePCurves ![0, 1, 2, 1, 3, 4]
    (by decide +kernel)).trans ?_
  decide +kernel

/-- The surface `slideU` has the Euler characteristic of a product. -/
theorem eulerChar_slideU : slideU.eulerChar = 0 := by
  refine (eulerChar_stateSurface_eq _ Isotopy.slideURegions Isotopy.slideUCurves ![0, 1, 2, 2, 1, 3, 4, 5]
    (by decide +kernel)).trans ?_
  decide +kernel

/-- The surface `slideV` has the Euler characteristic of a product. -/
theorem eulerChar_slideV : slideV.eulerChar = 0 := by
  refine (eulerChar_stateSurface_eq _ Isotopy.slideVRegions Isotopy.slideVCurves ![0, 1, 2, 3, 4, 3, 5, 2]
    (by decide +kernel)).trans ?_
  decide +kernel

/-- The surface `slideT` has the Euler characteristic of a product. -/
theorem eulerChar_slideT : slideT.eulerChar = 0 := by
  refine (eulerChar_stateSurface_eq _ Isotopy.slideTRegions Isotopy.slideTCurves ![0, 1, 2, 3, 4, 4, 3, 5, 6, 2]
    (by decide +kernel)).trans ?_
  decide +kernel

/-- The surface `slideS` has the Euler characteristic of a product. -/
theorem eulerChar_slideS : slideS.eulerChar = 0 := by
  refine (eulerChar_stateSurface_eq _ StraightHigh.slideSRegions StraightHigh.slideSCurves ![0, 1, 2, 2, 3, 4]
    (by decide +kernel)).trans ?_
  decide +kernel

/-- The surface `slideCircle` has the Euler characteristic of a product. -/
theorem eulerChar_slideCircle : slideCircle.eulerChar = 0 := by
  refine (eulerChar_stateSurface_eq _ StraightHigh.slideCircleRegions StraightHigh.slideCircleCurves ![0, 1, 2, 2, 3, 2]
    (by decide +kernel)).trans ?_
  decide +kernel

/-- The surface `inclusion` has the Euler characteristic of a product. -/
theorem eulerChar_inclusion : inclusion.eulerChar = 0 := by
  refine (eulerChar_stateSurface_eq _ Circle.inclusionRegions Circle.inclusionCurves ![0, 1, 2, 3, 1, 2]
    (by decide +kernel)).trans ?_
  decide +kernel

end ClarkMorrisonWalker.CyclicClosure

end

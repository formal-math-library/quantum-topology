/-
The equations of the tetrahedra of a 4-simplex in a bicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Simplex

/-!
# Five tetrahedra

The 2-cells on the triangles of a 4-simplex satisfy the equation of one tetrahedron if they satisfy
the other four; for the first and the last tetrahedron this holds after composition with the edge
outside it.

* `ComparisonTheorems.TCPresentation.IsTetrahedron.acde`, `IsTetrahedron.abde`, `IsTetrahedron.abce`: the
  tetrahedra opposite to the inner vertices.
* `ComparisonTheorems.TCPresentation.IsTetrahedron.whiskerLeft_bcde`,
  `IsTetrahedron.whiskerRight_abcd`: the tetrahedra opposite to the first and the last vertex.
-/

open CategoryTheory Bicategory

universe v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B]

namespace IsTetrahedron

variable {a b c d e : B} {ab : a ⟶ b} {bc : b ⟶ c} {cd : c ⟶ d} {de : d ⟶ e} {ac : a ⟶ c}
  {bd : b ⟶ d} {ce : c ⟶ e} {ad : a ⟶ d} {be : b ⟶ e} {ae : a ⟶ e}
  {abc : ab ≫ bc ≅ ac} {abd : ab ≫ bd ≅ ad} {abe : ab ≫ be ≅ ae} {acd : ac ≫ cd ≅ ad}
  {ace : ac ≫ ce ≅ ae} {ade : ad ≫ de ≅ ae} {bcd : bc ≫ cd ≅ bd} {bce : bc ≫ ce ≅ be}
  {bde : bd ≫ de ≅ be} {cde : cd ≫ de ≅ ce}

/-- The path through the tetrahedron `abde`. -/
theorem abde_iff : IsTetrahedron abd ade bde abe ↔
    ((α_ ab bc cd).hom ≫ ab ◁ bcd.hom ≫ abd.hom) ▷ de ≫ ade.hom =
      (α_ ab bc cd).hom ▷ de ≫ (α_ ab (bc ≫ cd) de).hom ≫ ab ◁ (bcd.hom ▷ de ≫ bde.hom) ≫
        abe.hom := by
  have h₁ : ((α_ ab bc cd).hom ≫ ab ◁ bcd.hom ≫ abd.hom) ▷ de ≫ ade.hom =
      ((α_ ab bc cd).hom ▷ de ≫ (ab ◁ bcd.hom) ▷ de) ≫ abd.hom ▷ de ≫ ade.hom := by simp
  have h₂ : (α_ ab bc cd).hom ▷ de ≫ (α_ ab (bc ≫ cd) de).hom ≫ ab ◁ (bcd.hom ▷ de ≫ bde.hom) ≫
      abe.hom = ((α_ ab bc cd).hom ▷ de ≫ (ab ◁ bcd.hom) ▷ de) ≫ (α_ ab bd de).hom ≫
        ab ◁ bde.hom ≫ abe.hom := by simp
  rw [h₁, h₂, cancel_epi]
  rfl

/-- The path through the tetrahedron `abce`. -/
theorem abce_iff : IsTetrahedron abc ace bce abe ↔
    (α_ (ab ≫ bc) cd de).hom ≫ (ab ≫ bc) ◁ cde.hom ≫ abc.hom ▷ ce ≫ ace.hom =
      (α_ ab bc cd).hom ▷ de ≫ (α_ ab (bc ≫ cd) de).hom ≫
        ab ◁ ((α_ bc cd de).hom ≫ bc ◁ cde.hom ≫ bce.hom) ≫ abe.hom := by
  have h₂ : (α_ ab bc cd).hom ▷ de ≫ (α_ ab (bc ≫ cd) de).hom ≫
      ab ◁ ((α_ bc cd de).hom ≫ bc ◁ cde.hom ≫ bce.hom) ≫ abe.hom =
      ((α_ (ab ≫ bc) cd de).hom ≫ (ab ≫ bc) ◁ cde.hom) ≫ (α_ ab bc ce).hom ≫ ab ◁ bce.hom ≫
        abe.hom := by simp
  rw [h₂, ← Category.assoc, cancel_epi]
  rfl

/-- The path through the tetrahedron `acde`. -/
theorem acde_iff : IsTetrahedron acd ade cde ace ↔
    (abc.hom ▷ cd ≫ acd.hom) ▷ de ≫ ade.hom =
      (α_ (ab ≫ bc) cd de).hom ≫ (ab ≫ bc) ◁ cde.hom ≫ abc.hom ▷ ce ≫ ace.hom := by
  have h₁ : (abc.hom ▷ cd ≫ acd.hom) ▷ de ≫ ade.hom =
      (abc.hom ▷ cd) ▷ de ≫ acd.hom ▷ de ≫ ade.hom := by simp
  have h₂ : (α_ (ab ≫ bc) cd de).hom ≫ (ab ≫ bc) ◁ cde.hom ≫ abc.hom ▷ ce ≫ ace.hom =
      (abc.hom ▷ cd) ▷ de ≫ (α_ ac cd de).hom ≫ ac ◁ cde.hom ≫ ace.hom := by
    rw [whisker_exchange_assoc]
    simp
  rw [h₁, h₂, cancel_epi]
  rfl

/-- The tetrahedron opposite to the second vertex. -/
theorem acde (h₁ : IsTetrahedron abc acd bcd abd) (h₂ : IsTetrahedron abc ace bce abe)
    (h₃ : IsTetrahedron abd ade bde abe) (h₄ : IsTetrahedron bcd bde cde bce) :
    IsTetrahedron acd ade cde ace :=
  acde_iff.2 <| ((congrArg (fun t => t ▷ de ≫ ade.hom) h₁).trans (abde_iff.1 h₃)).trans
    ((congrArg (fun t => _ ≫ _ ≫ ab ◁ t ≫ abe.hom) h₄).trans (abce_iff.1 h₂).symm)

/-- The tetrahedron opposite to the third vertex. -/
theorem abde (h₁ : IsTetrahedron abc acd bcd abd) (h₂ : IsTetrahedron abc ace bce abe)
    (h₃ : IsTetrahedron acd ade cde ace) (h₄ : IsTetrahedron bcd bde cde bce) :
    IsTetrahedron abd ade bde abe :=
  abde_iff.2 <| ((congrArg (fun t => t ▷ de ≫ ade.hom) h₁).symm.trans (acde_iff.1 h₃)).trans
    ((abce_iff.1 h₂).trans (congrArg (fun t => _ ≫ _ ≫ ab ◁ t ≫ abe.hom) h₄).symm)

/-- The tetrahedron opposite to the fourth vertex. -/
theorem abce (h₁ : IsTetrahedron abc acd bcd abd) (h₂ : IsTetrahedron abd ade bde abe)
    (h₃ : IsTetrahedron acd ade cde ace) (h₄ : IsTetrahedron bcd bde cde bce) :
    IsTetrahedron abc ace bce abe :=
  abce_iff.2 <| (acde_iff.1 h₃).symm.trans <|
    ((congrArg (fun t => t ▷ de ≫ ade.hom) h₁).trans (abde_iff.1 h₂)).trans
      (congrArg (fun t => _ ≫ _ ≫ ab ◁ t ≫ abe.hom) h₄)

/-- The equation of the tetrahedron opposite to the first vertex holds after composition with the
first edge. -/
theorem whiskerLeft_bcde (h₁ : IsTetrahedron abc acd bcd abd) (h₂ : IsTetrahedron abc ace bce abe)
    (h₃ : IsTetrahedron abd ade bde abe) (h₄ : IsTetrahedron acd ade cde ace) :
    ab ◁ (bcd.hom ▷ de ≫ bde.hom) =
      ab ◁ ((α_ bc cd de).hom ≫ bc ◁ cde.hom ≫ bce.hom) := by
  have h := (((congrArg (fun t => t ▷ de ≫ ade.hom) h₁).trans (abde_iff.1 h₃)).symm.trans
    (acde_iff.1 h₄)).trans (abce_iff.1 h₂)
  simpa only [cancel_epi, cancel_mono] using h

/-- The equation of the tetrahedron opposite to the last vertex holds after composition with the
last edge. -/
theorem whiskerRight_abcd (h₁ : IsTetrahedron abc ace bce abe) (h₂ : IsTetrahedron abd ade bde abe)
    (h₃ : IsTetrahedron acd ade cde ace) (h₄ : IsTetrahedron bcd bde cde bce) :
    (abc.hom ▷ cd ≫ acd.hom) ▷ de = ((α_ ab bc cd).hom ≫ ab ◁ bcd.hom ≫ abd.hom) ▷ de := by
  have h := ((acde_iff.1 h₃).trans (abce_iff.1 h₁)).trans
    ((congrArg (fun t => _ ≫ _ ≫ ab ◁ t ≫ abe.hom) h₄).symm.trans (abde_iff.1 h₂).symm)
  exact (cancel_mono _).1 h

end IsTetrahedron

end ComparisonTheorems.TCPresentation

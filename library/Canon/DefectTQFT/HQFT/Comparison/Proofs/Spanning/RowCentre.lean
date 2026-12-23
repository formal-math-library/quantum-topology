/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.CentreMates
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowTranspose
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# The slits of a row in the `G`-centre

The induced objects of slits, one after another, are an object of the `G`-centre, and its
half-braiding is the mate of that of the dual surgery row.  So the morphisms between rows of
slits that commute with these half-braidings are the mates of the moved morphisms of the centre
between surgery rows.

## Main definitions

* `DefectTQFT.SurgeryHQFT.slotsCentre`: the slits as an object of the centre.

## Main results

* `DefectTQFT.SurgeryHQFT.matesHalfBraiding_row`: a row and its slits.
* `DefectTQFT.SurgeryHQFT.exists_rightMate_moved_eq`: morphisms of slits from coupon morphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre
open FieldTheoryResults.SurgeryHQFT

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsIdempotentComplete C]
  {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} (S S' : J → C)

/-- The half-braiding of slits, one after another. -/
def slotsBraiding : ∀ ts : List (G × J × J),
    RelativeHalfBraiding (γ.component 1) (slotsObj S S' R ts (𝟙_ C))
  | [] => (𝟙_ γ.GCentre).2
  | t :: ts =>
    (MonoidalCategory.tensorObj (C := γ.GCentre) ⟨_, slotsBraiding ts⟩
      (inducedAt (hR t.1) (S t.2.1 ⊗ S' t.2.2))).2

/-- **The slits as an object of the `G`-centre.** -/
abbrev slotsCentre (ts : List (G × J × J)) : γ.GCentre :=
  ⟨slotsObj S S' R ts (𝟙_ C), slotsBraiding hR S S' ts⟩

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {S S'} (an : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (S' j))
  {ι : Type} (hi lo : ι → J) {w : ∀ g, Fin (n g) → k}
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _) (hw0 : ∀ g i, w g i ≠ 0)

include hw in
omit [IsIdempotentComplete C] in
/-- The half-braiding of a strand and that of the induced object of its slit are mates. -/
theorem matesHalfBraiding_strand (s : G × ι) :
    letI : ExactPairing (cr s.1 (slitColour hR S S' hi lo s.2)).pt.1
        (inducedAt (hR s.1⁻¹) (S (hi s.2) ⊗ S' (lo s.2))).1 :=
      strandPairing hR an cr D hi lo hw0 s
    MatesHalfBraiding (cr s.1 (slitColour hR S S' hi lo s.2)).pt
      (inducedAt (hR s.1⁻¹) (S (hi s.2) ⊗ S' (lo s.2))) := by
  let _ := colourPairing D hi lo s.2
  let _ : ExactPairing
      (inducedAt (hR s.1⁻¹) (S (lo s.2) ⊗ S' (hi s.2))).1
      (inducedAt (hR s.1⁻¹) (S (hi s.2) ⊗ S' (lo s.2))).1 :=
    inducedPairing (R := R) D hi lo hw0 s.1⁻¹ s.2
  let _ := inducedPairing (R := R) D hi lo hw0 s.1⁻¹ s.2
  let _ : ExactPairing (cr s.1 (slitColour hR S S' hi lo s.2)).pt.1
      (inducedAt (hR s.1⁻¹) (S (hi s.2) ⊗ S' (lo s.2))).1 :=
    strandPairing hR an cr D hi lo hw0 s
  refine MatesHalfBraiding.of_hom
    (crossingIsoInducedAt (hR s.1⁻¹) (hR 1) (S (lo s.2) ⊗ S' (hi s.2)) (an s.1)
      (cr s.1 (slitColour hR S S' hi lo s.2))).hom
    (rightMate_inducedCrossingIso hR an cr D hi lo hw0 s) ?_
  intro U U' _ hU hU'
  refine (congrArg (rightMate (indObj (R s.1⁻¹) (duals (R s.1⁻¹)) (S (lo s.2) ⊗ S' (hi s.2)) ⊗ U)
    (U' ⊗ cutObj S S' R (dualSlit hi lo s))
    (U ⊗ indObj (R s.1⁻¹) (duals (R s.1⁻¹)) (S (lo s.2) ⊗ S' (hi s.2)))
    (cutObj S S' R (dualSlit hi lo s) ⊗ U')) (segHom_congr (hR s.1⁻¹) (hR s.1⁻¹)
    (S (lo s.2) ⊗ S' (hi s.2)) U (Uᘁ : C) U' hU (mul_one _))).trans ?_
  exact rightMate_segHom (hR s.1⁻¹) (hR s.1⁻¹) _ (S (hi s.2) ⊗ S' (lo s.2)) (hw _) (hw0 _)
    (hw _) (hw0 _) U U' (U'ᘁ : C) hU (mul_one _) hU' (mul_one _)

include hw in
/-- **The half-braiding of a surgery row and that of its slits are mates.** -/
theorem matesHalfBraiding_row : ∀ r : List (G × ι),
    letI := rowPairing hR an cr D hi lo hw0 r
    MatesHalfBraiding (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r)
      (slotsCentre hR S S' (dualRow hi lo r))
  | [] => by
    let _ := rowPairing hR an cr D hi lo hw0 ([] : List (G × ι))
    intro U U' _ hU hU'
    change rightMate (𝟙_ C ⊗ U) (U' ⊗ 𝟙_ C) (U ⊗ 𝟙_ C) (𝟙_ C ⊗ U') ((λ_ U).hom ≫ (ρ_ U).inv) =
      (λ_ U').hom ≫ (ρ_ U').inv
    rw [rightMate_comp (Y' := U'), rightMate_leftUnitor_hom, rightMate_rightUnitor_inv]
  | s :: r => by
    let _ : ExactPairing (cr s.1 (slitColour hR S S' hi lo s.2)).pt.1
        (inducedAt (hR s.1⁻¹) (S (hi s.2) ⊗ S' (lo s.2))).1 :=
      strandPairing hR an cr D hi lo hw0 s
    let _ := rowPairing hR an cr D hi lo hw0 r
    exact (matesHalfBraiding_strand hR an cr D hi lo hw hw0 s).tensor (matesHalfBraiding_row r)

include hw in
/-- **A morphism of slits that commutes with their half-braidings** is the mate of a moved
morphism of the centre between two surgery rows. -/
theorem exists_rightMate_moved_eq (g : G) (r r' : List (G × ι))
    (φ : slotsObj S S' R (dualRow hi lo (r'.map (moveLabel g))) (𝟙_ C) ⟶
      slotsObj S S' R (dualRow hi lo (r.map (moveLabel g))) (𝟙_ C))
    (hφ : ∀ U (hU : γ.component 1 U),
      φ ▷ U ≫ ((slotsCentre hR S S' (dualRow hi lo (r.map (moveLabel g)))).2.β U hU).hom =
        ((slotsCentre hR S S' (dualRow hi lo (r'.map (moveLabel g)))).2.β U hU).hom ≫ U ◁ φ) :
    letI := rowPairing hR an cr D hi lo hw0 (r.map (moveLabel g))
    letI := rowPairing hR an cr D hi lo hw0 (r'.map (moveLabel g))
    ∃ f : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r ⟶
        rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r',
      rightMate
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (r.map (moveLabel g))).1 _
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (r'.map (moveLabel g))).1 _
        ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g r).hom ≫
          ((Crossing.structure' an cr).action.F g).map f ≫
          (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g r').inv).f = φ := by
  let P := Crossing.structure' an cr
  let V := slitColour hR S S' hi lo
  let _ := rowPairing hR an cr D hi lo hw0 (r.map (moveLabel g))
  let _ := rowPairing hR an cr D hi lo hw0 (r'.map (moveLabel g))
  obtain ⟨e, he⟩ := GCentre.exists_hom_rightMate_eq
    (matesHalfBraiding_row hR an cr D hi lo hw hw0 (r.map (moveLabel g)))
    (matesHalfBraiding_row hR an cr D hi lo hw hw0 (r'.map (moveLabel g))) φ hφ
  obtain ⟨f, hf⟩ := (P.action.F g).map_surjective
    ((rowMoveIso P V g r).inv ≫ e ≫ (rowMoveIso P V g r').hom)
  refine ⟨f, ?_⟩
  rw [hf]
  simpa using he

end DefectTQFT.SurgeryHQFT

end

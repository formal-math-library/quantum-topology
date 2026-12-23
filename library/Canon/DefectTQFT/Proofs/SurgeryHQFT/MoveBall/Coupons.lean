import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.PillowBallExists
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralMovesThreeFour

/-!
# The coupons of the two-element patterns of moves

Degrees on five ordered places colour the ten triangles of the places and give the ten coupons of
the five tetrahedra.  In the neutral component of a `G`-modular category the composites of the
coupons on the two sides of the patterns `{1, 4}`, `{0, 1}`, `{3, 4}`, in both signs, differ by the
dimension of the colour of the edge of the pattern.

## Main definitions

* `DefectTQFT.SurgeryHQFT.placeColour`: the colour of three places.
* `DefectTQFT.SurgeryHQFT.posCoupon`, `DefectTQFT.SurgeryHQFT.negCoupon`: the coupons of four
  places.

## Main results

* `DefectTQFT.SurgeryHQFT.oneFour_coupons`, `DefectTQFT.SurgeryHQFT.zeroOne_coupons`,
  `DefectTQFT.SurgeryHQFT.threeFour_coupons`, each with an `_opposite` companion.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (leftDualPairing)

universe w' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)

/-- The colour of the triangle on three places in their order. -/
abbrev placeColour (a b d : Fin 5) (hab : a < b := by first | done | decide)
    (hbd : b < d := by first | done | decide) :
    (S.grading.component 1).FullSubcategory :=
  ⟨NeutralBraiding.triangle ((c (g a d)).objᘁ : C) (c (g a b)).obj (c (g b d)).obj,
    (triangleColour c (g a b) (g b d) (g a d) (hg a b d hab hbd)).property⟩

/-- The positive coupon on four places in their order. -/
abbrev posCoupon (a b d e : Fin 5) (hab : a < b := by first | done | decide)
    (hbd : b < d := by first | done | decide)
    (hde : d < e := by first | done | decide) :=
  (NeutralBraiding.ofCrossed S).tetraHom (P := S.grading.component 1) (fun h => h)
    (NeutralBraiding.leftEv (c (g b e)).obj) (η_ (c (g a d)).obj ((c (g a d)).objᘁ : C))
    (placeColour S c g hg a b e hab (hbd.trans hde)).property
    (placeColour S c g hg b d e hbd hde).property
    (placeColour S c g hg a d e (hab.trans hbd) hde).property
    (placeColour S c g hg a b d hab hbd).property

/-- The negative coupon on four places in their order. -/
abbrev negCoupon (a b d e : Fin 5) (hab : a < b := by first | done | decide)
    (hbd : b < d := by first | done | decide)
    (hde : d < e := by first | done | decide) :=
  (NeutralBraiding.ofCrossed S).tetraNegHom (P := S.grading.component 1) (fun h => h)
    (NeutralBraiding.leftEv (c (g a d)).obj) (η_ (c (g b e)).obj ((c (g b e)).objᘁ : C))
    (placeColour S c g hg a d e (hab.trans hbd) hde).property
    (placeColour S c g hg a b d hab hbd).property
    (placeColour S c g hg a b e hab (hbd.trans hde)).property
    (placeColour S c g hg b d e hbd hde).property

section Degrees

omit [MonoidalLinear k C] [PivotalCategoryB C]

/-- The dual of a colour has the inverse degree. -/
theorem rightDual_colour_mem (a : G) : S.grading.component a⁻¹ ((c a).objᘁ : C) :=
  S.grading.of_exactPairing_right (c a).obj ((c a).objᘁ : C) (c a).property

include hg in
/-- A path of three edges closed by the long edge has degree one. -/
theorem mem_path {a b d e : Fin 5} (hab : a < b) (hbd : b < d) (hde : d < e) :
    S.grading.component 1 (((c (g a e)).objᘁ : C) ⊗
      ((c (g a b)).obj ⊗ ((c (g b d)).obj ⊗ (c (g d e)).obj))) := by
  simpa [hg a b e hab (hbd.trans hde), hg b d e hbd hde, mul_assoc] using
    S.grading.tensor_mem (rightDual_colour_mem S c (g a e)) (S.grading.tensor_mem
      (c (g a b)).property (S.grading.tensor_mem (c (g b d)).property (c (g d e)).property))

include hg in
/-- A path of three edges, bracketed at the left, closed by the long edge has degree one. -/
theorem mem_path' {a b d e : Fin 5} (hab : a < b) (hbd : b < d) (hde : d < e) :
    S.grading.component 1 (((c (g a e)).objᘁ : C) ⊗
      (((c (g a b)).obj ⊗ (c (g b d)).obj) ⊗ (c (g d e)).obj)) := by
  simpa [hg a b e hab (hbd.trans hde), hg b d e hbd hde, mul_assoc] using
    S.grading.tensor_mem (rightDual_colour_mem S c (g a e)) (S.grading.tensor_mem
      (S.grading.tensor_mem (c (g a b)).property (c (g b d)).property) (c (g d e)).property)

include hg in
/-- The long edge followed back along the two short ones has degree one. -/
theorem mem_fold {a b d : Fin 5} (hab : a < b) (hbd : b < d) :
    S.grading.component 1 ((c (g a d)).obj ⊗
      (((c (g b d)).objᘁ : C) ⊗ ((c (g a b)).objᘁ : C))) := by
  simpa [hg a b d hab hbd, mul_assoc] using
    S.grading.tensor_mem (c (g a d)).property (S.grading.tensor_mem
      (rightDual_colour_mem S c (g b d)) (rightDual_colour_mem S c (g a b)))

include hg in
/-- The two short edges followed back and the double dual of the long one have degree one. -/
theorem mem_fold' {a b d : Fin 5} (hab : a < b) (hbd : b < d) :
    S.grading.component 1 ((((c (g b d)).objᘁ : C) ⊗ ((c (g a b)).objᘁ : C)) ⊗
      (((c (g a d)).objᘁ : C)ᘁ : C)) := by
  simpa [hg a b d hab hbd, mul_assoc] using
    S.grading.tensor_mem (S.grading.tensor_mem (rightDual_colour_mem S c (g b d))
      (rightDual_colour_mem S c (g a b)))
      (S.grading.of_exactPairing_right ((c (g a d)).objᘁ : C) (((c (g a d)).objᘁ : C)ᘁ : C)
        (rightDual_colour_mem S c (g a d)))

/-- An edge and its dual have degree one. -/
theorem mem_edge (a b : Fin 5) :
    S.grading.component 1 (((c (g a b)).objᘁ : C) ⊗ (c (g a b)).obj) := by
  simpa using S.grading.tensor_mem (rightDual_colour_mem S c (g a b)) (c (g a b)).property

/-- A triangle between an edge and its dual has degree one. -/
theorem mem_edge_place {a b d : Fin 5} (hab : a < b) (hbd : b < d) (u w : Fin 5) :
    S.grading.component 1 (((c (g u w)).objᘁ : C) ⊗
      ((placeColour S c g hg a b d hab hbd).obj ⊗ (c (g u w)).obj)) := by
  simpa using S.grading.tensor_mem (rightDual_colour_mem S c (g u w))
    (S.grading.tensor_mem (placeColour S c g hg a b d hab hbd).property (c (g u w)).property)

end Degrees

variable (hS : S.IsGModular)
include hS

/-- **The move `{1, 4}`**: the three coupons are the dimension of the edge `14` times the two. -/
theorem oneFour_coupons :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    (α_ (placeColour S c g hg 0 3 4) (placeColour S c g hg 0 1 3)
      (placeColour S c g hg 1 2 3)).inv ≫ negCoupon S c g hg 0 1 3 4
        ▷ (placeColour S c g hg 1 2 3) ≫ (α_ _ _ _).hom ≫
        (placeColour S c g hg 0 1 4) ◁ negCoupon S c g hg 1 2 3 4 ≫ (α_ _ _ _).inv ≫
          posCoupon S c g hg 0 1 2 4 ▷ (placeColour S c g hg 2 3 4) ≫ (α_ _ _ _).hom =
      colourDim (k := k) c (g 1 4) • ((placeColour S c g hg 0 3 4) ◁ posCoupon S c g hg 0 1 2 3 ≫
        (α_ _ _ _).inv ≫ negCoupon S c g hg 0 2 3 4 ▷ (placeColour S c g hg 0 1 2) ≫
        (α_ _ _ _).hom ≫ (placeColour S c g hg 0 2 4) ◁ (β_ (placeColour S c g hg 0 1 2)
          (placeColour S c g hg 2 3 4)).inv) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have := hS.2.1
  exact (NeutralBraiding.ofCrossed S).oneFourHom_three_eq_smul_two (P := S.grading.component 1)
    (fun h => h)
    _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) (mem_path S c g hg (by decide) (by decide) (by decide))
    (mem_path' S c g hg (by decide) (by decide) (by decide))
    (colourDim_scalars hS c _).2.2

/-- **The move `{1, 4}`** with the signs changed. -/
theorem oneFour_coupons_opposite :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    (α_ (placeColour S c g hg 0 2 4) (placeColour S c g hg 0 1 2)
      (placeColour S c g hg 2 3 4)).inv ≫ negCoupon S c g hg 0 1 2 4
        ▷ (placeColour S c g hg 2 3 4) ≫ (α_ _ _ _).hom ≫
        (placeColour S c g hg 0 1 4) ◁ posCoupon S c g hg 1 2 3 4 ≫ (α_ _ _ _).inv ≫
          posCoupon S c g hg 0 1 3 4 ▷ (placeColour S c g hg 1 2 3) ≫ (α_ _ _ _).hom =
      colourDim (k := k) c (g 1 4) • ((placeColour S c g hg 0 2 4)
        ◁ (β_ (placeColour S c g hg 0 1 2) (placeColour S c g hg 2 3 4)).hom ≫ (α_ _ _ _).inv ≫
          posCoupon S c g hg 0 2 3 4 ▷ (placeColour S c g hg 0 1 2) ≫
        (α_ _ _ _).hom ≫ (placeColour S c g hg 0 3 4) ◁ negCoupon S c g hg 0 1 2 3) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have := hS.2.1
  exact (NeutralBraiding.ofCrossed S).oneFourHom_three_eq_smul_two_opposite
    (P := S.grading.component 1) (fun h => h)
    _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) (mem_path S c g hg (by decide) (by decide) (by decide))
    (mem_path' S c g hg (by decide) (by decide) (by decide))
    (colourDim_scalars hS c _).2.2

/-- **The move `{0, 1}`**: the three coupons are the dimension of the edge `01` times the two. -/
theorem zeroOne_coupons :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    (𝟙 ((placeColour S c g hg 0 3 4) ⊗ ((placeColour S c g hg 0 2 3) ⊗
      (HasRightDual.rightDual (placeColour S c g hg 1 2 3)))) ⊗≫
        ((placeColour S c g hg 0 3 4) ⊗ (placeColour S c g hg 0 2 3)) ◁ η_
          (placeColour S c g hg 0 1 2) (HasRightDual.rightDual (placeColour S c g hg 0 1 2))
          ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        (placeColour S c g hg 0 3 4) ◁ negCoupon S c g hg 0 1 2 3
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3))) ⊗≫
        ((placeColour S c g hg 0 3 4) ⊗ (placeColour S c g hg 0 1 3))
          ◁ (β_ (HasRightDual.rightDual (placeColour S c g hg 0 1 2))
          (placeColour S c g hg 1 2 3)).inv ▷ (HasRightDual.rightDual
          (placeColour S c g hg 1 2 3)) ⊗≫
        (((placeColour S c g hg 0 3 4) ⊗ (placeColour S c g hg 0 1 3)) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 0 1 2)))
          ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 1 2 3)) ⊗≫
        negCoupon S c g hg 0 1 3 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗≫
        (placeColour S c g hg 0 1 4) ◁ (β_ (HasRightDual.rightDual (placeColour S c g hg 0 1 2))
          (placeColour S c g hg 1 3 4)).inv ⊗≫
        (placeColour S c g hg 0 1 4) ◁ η_ (placeColour S c g hg 1 2 4)
          (HasRightDual.rightDual (placeColour S c g hg 1 2 4))
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗
          (placeColour S c g hg 1 3 4)) ⊗≫
        posCoupon S c g hg 0 1 2 4 ▷ ((HasRightDual.rightDual (placeColour S c g hg 1 2 4)) ⊗
          ((HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗ (placeColour S c g hg 1 3 4))) ⊗≫
        (placeColour S c g hg 0 2 4) ◁ (β_ (placeColour S c g hg 0 1 2)
          (HasRightDual.rightDual (placeColour S c g hg 1 2 4))).hom
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗
          (placeColour S c g hg 1 3 4)) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 1 2 4)))
          ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 0 1 2)) ▷ (placeColour S c g hg 1 3 4) ⊗≫
        𝟙 ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 1 2 4)) ⊗
          (placeColour S c g hg 1 3 4)))) =
      colourDim (k := k) c (g 0 1) • (𝟙 ((placeColour S c g hg 0 3 4) ⊗
        ((placeColour S c g hg 0 2 3) ⊗ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)))) ⊗≫
        negCoupon S c g hg 0 2 3 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        (placeColour S c g hg 0 2 4) ◁ @ExactPairing.coevaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 1 2 4))
          ▷ ((placeColour S c g hg 2 3 4) ⊗ (HasRightDual.rightDual
          (placeColour S c g hg 1 2 3))) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 1 2 4)))
          ◁ posCoupon S c g hg 1 2 3 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        (((placeColour S c g hg 0 2 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 1 2 4))) ⊗
          (placeColour S c g hg 1 3 4)) ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 1 2 3)) ⊗≫
        𝟙 ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 1 2 4)) ⊗
          (placeColour S c g hg 1 3 4)))) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have := hS.2.1
  exact (NeutralBraiding.ofCrossed S).zeroOneHom_three_eq_smul_two (P := S.grading.component 1)
    (fun h => h)
    _ _ _ _ _ _ _ _ _ _ hS.1.isNonDegenerate (fun _ h => S.grading.rightDual_mem h)
    (fun _ _ => rfl) (S.grading.unit_mem) (mem_path S c g hg (by decide) (by decide) (by decide))
    (mem_path' S c g hg (by decide) (by decide) (by decide))
    (mem_fold S c g hg (by decide) (by decide)) (mem_fold' S c g hg (by decide) (by decide))
    (colourDim_scalars hS c _).1

/-- **The move `{0, 1}`** with the signs changed. -/
theorem zeroOne_coupons_opposite :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    (𝟙 ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 1 2 4)) ⊗
      (placeColour S c g hg 1 3 4))) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 1 2 4)))
          ◁ η_ (placeColour S c g hg 0 1 2) (HasRightDual.rightDual (placeColour S c g hg 0 1 2))
          ▷ (placeColour S c g hg 1 3 4) ⊗≫
        (placeColour S c g hg 0 2 4) ◁ (β_ (placeColour S c g hg 0 1 2)
          (HasRightDual.rightDual (placeColour S c g hg 1 2 4))).inv
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗
          (placeColour S c g hg 1 3 4)) ⊗≫
        negCoupon S c g hg 0 1 2 4 ▷ ((HasRightDual.rightDual (placeColour S c g hg 1 2 4)) ⊗
          ((HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗ (placeColour S c g hg 1 3 4))) ⊗≫
        (placeColour S c g hg 0 1 4) ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 1 2 4))
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗
          (placeColour S c g hg 1 3 4)) ⊗≫
        (placeColour S c g hg 0 1 4) ◁ (β_ (HasRightDual.rightDual (placeColour S c g hg 0 1 2))
          (placeColour S c g hg 1 3 4)).hom ⊗≫
        posCoupon S c g hg 0 1 3 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗≫
        (((placeColour S c g hg 0 3 4) ⊗ (placeColour S c g hg 0 1 3)) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 0 1 2))) ◁ η_ (placeColour S c g hg 1 2 3)
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        ((placeColour S c g hg 0 3 4) ⊗ (placeColour S c g hg 0 1 3))
          ◁ (β_ (HasRightDual.rightDual (placeColour S c g hg 0 1 2))
          (placeColour S c g hg 1 2 3)).hom ▷ (HasRightDual.rightDual
          (placeColour S c g hg 1 2 3)) ⊗≫
        (placeColour S c g hg 0 3 4) ◁ posCoupon S c g hg 0 1 2 3
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 1 2)) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3))) ⊗≫
        ((placeColour S c g hg 0 3 4) ⊗ (placeColour S c g hg 0 2 3))
          ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 0 1 2))
          ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        𝟙 ((placeColour S c g hg 0 3 4) ⊗ ((placeColour S c g hg 0 2 3) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3))))) =
      colourDim (k := k) c (g 0 1) • (𝟙 ((placeColour S c g hg 0 2 4) ⊗
        ((HasRightDual.rightDual (placeColour S c g hg 1 2 4)) ⊗ (placeColour S c g hg 1 3 4))) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 1 2 4)) ⊗
          (placeColour S c g hg 1 3 4))) ◁ η_ (placeColour S c g hg 1 2 3)
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 1 2 4)))
          ◁ negCoupon S c g hg 1 2 3 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        (placeColour S c g hg 0 2 4) ◁ ε_ (placeColour S c g hg 1 2 4)
          (HasRightDual.rightDual (placeColour S c g hg 1 2 4))
          ▷ ((placeColour S c g hg 2 3 4) ⊗ (HasRightDual.rightDual
          (placeColour S c g hg 1 2 3))) ⊗≫
        posCoupon S c g hg 0 2 3 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        𝟙 ((placeColour S c g hg 0 3 4) ⊗ ((placeColour S c g hg 0 2 3) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3))))) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have := hS.2.1
  exact (NeutralBraiding.ofCrossed S).zeroOneHom_three_eq_smul_two_opposite
    (P := S.grading.component 1) (fun h => h)
    _ _ _ _ _ _ _ _ _ _ hS.1.isNonDegenerate (fun _ h => S.grading.rightDual_mem h)
    (fun _ _ => rfl) (S.grading.unit_mem) (mem_path S c g hg (by decide) (by decide) (by decide))
    (mem_path' S c g hg (by decide) (by decide) (by decide))
    (mem_fold S c g hg (by decide) (by decide)) (mem_fold' S c g hg (by decide) (by decide))
    (colourDim_scalars hS c _).1

/-- **The move `{3, 4}`**: the three coupons are the dimension of the edge `34` times the two. -/
theorem threeFour_coupons :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    (𝟙 ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
      (placeColour S c g hg 0 1 3))) ⊗≫
        (placeColour S c g hg 0 2 4) ◁ η_ (placeColour S c g hg 2 3 4)
          (HasRightDual.rightDual (placeColour S c g hg 2 3 4))
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
          (placeColour S c g hg 0 1 3)) ⊗≫
        posCoupon S c g hg 0 2 3 4 ▷ ((HasRightDual.rightDual (placeColour S c g hg 2 3 4)) ⊗
          ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗ (placeColour S c g hg 0 1 3))) ⊗≫
        (placeColour S c g hg 0 3 4) ◁ (β_ (placeColour S c g hg 0 2 3)
          (HasRightDual.rightDual (placeColour S c g hg 2 3 4))).hom
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
          (placeColour S c g hg 0 1 3)) ⊗≫
        ((placeColour S c g hg 0 3 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 2 3 4)))
          ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 0 2 3)) ▷ (placeColour S c g hg 0 1 3) ⊗≫
        (placeColour S c g hg 0 3 4) ◁ (β_ (placeColour S c g hg 0 1 3)
          (HasRightDual.rightDual (placeColour S c g hg 2 3 4))).inv ⊗≫
        negCoupon S c g hg 0 1 3 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 2 3 4)) ⊗≫
        ((placeColour S c g hg 0 1 4) ⊗ (placeColour S c g hg 1 3 4)) ◁ η_
          (placeColour S c g hg 1 2 3) (HasRightDual.rightDual (placeColour S c g hg 1 2 3))
          ▷ (HasRightDual.rightDual (placeColour S c g hg 2 3 4)) ⊗≫
        (placeColour S c g hg 0 1 4) ◁ negCoupon S c g hg 1 2 3 4
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 2 3 4))) ⊗≫
        ((placeColour S c g hg 0 1 4) ⊗ (placeColour S c g hg 1 2 4))
          ◁ (β_ (HasRightDual.rightDual (placeColour S c g hg 1 2 3))
          (placeColour S c g hg 2 3 4)).inv ▷ (HasRightDual.rightDual
          (placeColour S c g hg 2 3 4)) ⊗≫
        (((placeColour S c g hg 0 1 4) ⊗ (placeColour S c g hg 1 2 4)) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3)))
          ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 2 3 4)) ⊗≫
        𝟙 ((placeColour S c g hg 0 1 4) ⊗ ((placeColour S c g hg 1 2 4) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3))))) =
      colourDim (k := k) c (g 3 4) • (𝟙 ((placeColour S c g hg 0 2 4) ⊗
        ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗ (placeColour S c g hg 0 1 3))) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
          (placeColour S c g hg 0 1 3))) ◁ η_ (placeColour S c g hg 1 2 3)
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 0 2 3)))
          ◁ posCoupon S c g hg 0 1 2 3 ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        (placeColour S c g hg 0 2 4) ◁ ε_ (placeColour S c g hg 0 2 3)
          (HasRightDual.rightDual (placeColour S c g hg 0 2 3))
          ▷ ((placeColour S c g hg 0 1 2) ⊗ (HasRightDual.rightDual
          (placeColour S c g hg 1 2 3))) ⊗≫
        negCoupon S c g hg 0 1 2 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        𝟙 ((placeColour S c g hg 0 1 4) ⊗ ((placeColour S c g hg 1 2 4) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3))))) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have := hS.2.1
  exact (NeutralBraiding.ofCrossed S).threeFourHom_three_eq_smul_two (P := S.grading.component 1)
    (fun h => h)
    _ _ _ _ _ _ _ _ _ _ hS.1.isNonDegenerate (fun _ h => S.grading.rightDual_mem h)
    (fun _ _ => rfl) (S.grading.unit_mem) (mem_path S c g hg (by decide) (by decide) (by decide))
    (mem_edge S c g 2 3) (mem_edge_place S c g hg (by decide) (by decide) 2 3)
    (colourDim_scalars hS c _).1

/-- **The move `{3, 4}`** with the signs changed. -/
theorem threeFour_coupons_opposite :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    (𝟙 ((placeColour S c g hg 0 1 4) ⊗ ((placeColour S c g hg 1 2 4) ⊗
      (HasRightDual.rightDual (placeColour S c g hg 1 2 3)))) ⊗≫
        (((placeColour S c g hg 0 1 4) ⊗ (placeColour S c g hg 1 2 4)) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 1 2 3))) ◁ η_ (placeColour S c g hg 2 3 4)
          (HasRightDual.rightDual (placeColour S c g hg 2 3 4)) ⊗≫
        ((placeColour S c g hg 0 1 4) ⊗ (placeColour S c g hg 1 2 4))
          ◁ (β_ (HasRightDual.rightDual (placeColour S c g hg 1 2 3))
          (placeColour S c g hg 2 3 4)).hom ▷ (HasRightDual.rightDual
          (placeColour S c g hg 2 3 4)) ⊗≫
        (placeColour S c g hg 0 1 4) ◁ posCoupon S c g hg 1 2 3 4
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗
          (HasRightDual.rightDual (placeColour S c g hg 2 3 4))) ⊗≫
        ((placeColour S c g hg 0 1 4) ⊗ (placeColour S c g hg 1 3 4))
          ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 1 2 3))
          ▷ (HasRightDual.rightDual (placeColour S c g hg 2 3 4)) ⊗≫
        posCoupon S c g hg 0 1 3 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 2 3 4)) ⊗≫
        (placeColour S c g hg 0 3 4) ◁ (β_ (placeColour S c g hg 0 1 3)
          (HasRightDual.rightDual (placeColour S c g hg 2 3 4))).hom ⊗≫
        ((placeColour S c g hg 0 3 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 2 3 4)))
          ◁ η_ (placeColour S c g hg 0 2 3) (HasRightDual.rightDual (placeColour S c g hg 0 2 3))
          ▷ (placeColour S c g hg 0 1 3) ⊗≫
        (placeColour S c g hg 0 3 4) ◁ (β_ (placeColour S c g hg 0 2 3)
          (HasRightDual.rightDual (placeColour S c g hg 2 3 4))).inv
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
          (placeColour S c g hg 0 1 3)) ⊗≫
        negCoupon S c g hg 0 2 3 4 ▷ ((HasRightDual.rightDual (placeColour S c g hg 2 3 4)) ⊗
          ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗ (placeColour S c g hg 0 1 3))) ⊗≫
        (placeColour S c g hg 0 2 4) ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 2 3 4))
          ▷ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
          (placeColour S c g hg 0 1 3)) ⊗≫
        𝟙 ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
          (placeColour S c g hg 0 1 3)))) =
      colourDim (k := k) c (g 3 4) • (𝟙 ((placeColour S c g hg 0 1 4) ⊗
        ((placeColour S c g hg 1 2 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)))) ⊗≫
        posCoupon S c g hg 0 1 2 4 ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        (placeColour S c g hg 0 2 4) ◁ @ExactPairing.coevaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 0 2 3))
          ▷ ((placeColour S c g hg 0 1 2) ⊗ (HasRightDual.rightDual
          (placeColour S c g hg 1 2 3))) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ (HasRightDual.rightDual (placeColour S c g hg 0 2 3)))
          ◁ negCoupon S c g hg 0 1 2 3 ▷ (HasRightDual.rightDual (placeColour S c g hg 1 2 3)) ⊗≫
        ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
          (placeColour S c g hg 0 1 3))) ◁ @ExactPairing.evaluation _ _ _ _ _
          (leftDualPairing (placeColour S c g hg 1 2 3)) ⊗≫
        𝟙 ((placeColour S c g hg 0 2 4) ⊗ ((HasRightDual.rightDual (placeColour S c g hg 0 2 3)) ⊗
          (placeColour S c g hg 0 1 3)))) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have := hS.2.1
  exact (NeutralBraiding.ofCrossed S).threeFourHom_three_eq_smul_two_opposite
    (P := S.grading.component 1) (fun h => h)
    _ _ _ _ _ _ _ _ _ _ hS.1.isNonDegenerate (fun _ h => S.grading.rightDual_mem h)
    (fun _ _ => rfl) (S.grading.unit_mem) (mem_path S c g hg (by decide) (by decide) (by decide))
    (mem_edge S c g 2 3) (mem_edge_place S c g hg (by decide) (by decide) 2 3)
    (colourDim_scalars hS c _).1

end DefectTQFT.SurgeryHQFT

end

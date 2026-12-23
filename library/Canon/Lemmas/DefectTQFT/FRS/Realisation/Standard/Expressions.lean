/-
The expressions of the standard fragment of a bulk insertion, without and with a loop around it.
-/
import Canon.Lemmas.DefectTQFT.FRS.BulkLoop
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Canon.Lemmas.RibbonDiagram.Eval

/-!
# The expressions of a standard fragment

The standard fragment of a bulk field is drawn from a pair, whose second leg is capped, and the
field; it stands in the middle cell of a column with `U` coming from below at the left and `V` at
the right.  An expression with a pair of `A` created between `U` and `V`, drawn out under
`U` and over `V` and joined above the fragment to its exit, draws a loop around it.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.Standard.fragment`: the fragment.
* `DefectTQFT.FrobeniusNetwork.Standard.looped`: the fragment with a loop around it.

## Main results

* `DefectTQFT.FrobeniusNetwork.Standard.eval_fragment`,
  `DefectTQFT.FrobeniusNetwork.Standard.eval_join`: the values of the fragment and of the join.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj
open RibbonDiagramB (obj)

noncomputable section

namespace DefectTQFT.FrobeniusNetwork.Standard

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {U V : C}

/-- The row of one ribbon of colour `X`, pointing upwards. -/
abbrev up (X : C) : FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.of (X, true)

variable (C) in
/-- The empty row. -/
abbrev empty : FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.unit

/-- The fragment: the pair between `U` and `V`, its second leg capped by a vertex with one leg
and an edge, and the field. -/
def fragment (φ : (U ⊗ A) ⊗ V ⟶ A) : RibbonDiagramB C (up U ⊗ up V) (up A) :=
  (RibbonDiagramB.struct
      (up U ◁ (λ_ (up V)).inv : up U ⊗ up V ⟶ up U ⊗ ((empty C) ⊗ up V))).comp
  (((RibbonDiagramB.id (up U)).tensor
      ((RibbonDiagramB.coupon (empty C) (up A ⊗ up A) (copairing A)).tensor
        (RibbonDiagramB.id (up V)))).comp
  ((RibbonDiagramB.struct
      (up U ◁ ((up A ◁ (ρ_ (up A)).inv) ▷ up V) :
        up U ⊗ ((up A ⊗ up A) ⊗ up V) ⟶ up U ⊗ ((up A ⊗ (up A ⊗ (empty C))) ⊗ up V))).comp
  (((RibbonDiagramB.id (up U)).tensor
      (((RibbonDiagramB.id (up A)).tensor ((RibbonDiagramB.id (up A)).tensor
        (RibbonDiagramB.coupon (empty C) (up A) (fan A 0)))).tensor (RibbonDiagramB.id (up V)))).comp
  (((RibbonDiagramB.id (up U)).tensor
      (((RibbonDiagramB.id (up A)).tensor
        (RibbonDiagramB.coupon (up A ⊗ up A) (empty C) (pairing A))).tensor
        (RibbonDiagramB.id (up V)))).comp
  ((RibbonDiagramB.struct
      (up U ◁ ((ρ_ (up A)).hom ▷ up V) :
        up U ⊗ ((up A ⊗ (empty C)) ⊗ up V) ⟶ up U ⊗ (up A ⊗ up V))).comp
  (RibbonDiagramB.coupon (up U ⊗ (up A ⊗ up V)) (up A) ((α_ U A V).inv ≫ φ)))))))

/-- The fragment between strands of the row `R` at either side. -/
def middle (φ : (U ⊗ A) ⊗ V ⟶ A) (R : FreeMonoidalCategory (C × Bool)) :
    RibbonDiagramB C ((R ⊗ (up U ⊗ up V)) ⊗ R) ((R ⊗ up A) ⊗ R) :=
  ((RibbonDiagramB.id R).tensor (fragment A φ)).tensor (RibbonDiagramB.id R)

/-- The rows `R` created between `U` and `V` by `c` and drawn out, under `U` to the left and over
`V` to the right. -/
def bottom (R : FreeMonoidalCategory (C × Bool)) (c : RibbonDiagramB C (empty C) (R ⊗ R)) :
    RibbonDiagramB C (up U ⊗ ((empty C) ⊗ up V)) ((R ⊗ (up U ⊗ up V)) ⊗ R) :=
  (((RibbonDiagramB.id (up U)).tensor (c.tensor (RibbonDiagramB.id (up V)))).comp
    (RibbonDiagramB.struct
      (up U ◁ (α_ R R (up V)).hom ≫ (α_ (up U) R (R ⊗ up V)).inv :
        up U ⊗ ((R ⊗ R) ⊗ up V) ⟶ (up U ⊗ R) ⊗ (R ⊗ up V)))).comp
  (((RibbonDiagramB.crossing (up U) R).tensor (RibbonDiagramB.crossing R (up V))).comp
    (RibbonDiagramB.struct
      ((α_ R (up U) (up V ⊗ R)).hom ≫ R ◁ (α_ (up U) (up V) R).inv ≫
          (α_ R (up U ⊗ up V) R).inv :
        (R ⊗ up U) ⊗ (up V ⊗ R) ⟶ (R ⊗ (up U ⊗ up V)) ⊗ R)))

/-- The two sides of the loop joined to the exit: a vertex with four legs beside it, and edges
pairing two of its legs with the exit and the left side and one with the right side. -/
def join : RibbonDiagramB C ((up A ⊗ up A) ⊗ up A) (((empty C) ⊗ up A) ⊗ (empty C)) :=
  (RibbonDiagramB.struct
      ((up A ⊗ up A) ◁ (λ_ (up A)).inv :
        (up A ⊗ up A) ⊗ up A ⟶ (up A ⊗ up A) ⊗ ((empty C) ⊗ up A))).comp
  (((RibbonDiagramB.id (up A ⊗ up A)).tensor
      ((RibbonDiagramB.coupon (empty C) (up A ⊗ (up A ⊗ (up A ⊗ up A))) (fan A 3)).tensor
        (RibbonDiagramB.id (up A)))).comp
  ((RibbonDiagramB.struct
      ((α_ (up A) (up A) ((up A ⊗ (up A ⊗ (up A ⊗ up A))) ⊗ up A)).hom ≫
          up A ◁ (up A ◁ ((α_ (up A) (up A ⊗ (up A ⊗ up A)) (up A)).hom ≫
            up A ◁ ((α_ (up A) (up A ⊗ up A) (up A)).hom ≫
              up A ◁ (α_ (up A) (up A) (up A)).hom))) ≫
          up A ◁ ((α_ (up A) (up A) (up A ⊗ (up A ⊗ (up A ⊗ up A)))).inv ≫
            (α_ (up A ⊗ up A) (up A) (up A ⊗ (up A ⊗ up A))).inv) ≫
          (α_ (up A) ((up A ⊗ up A) ⊗ up A) (up A ⊗ (up A ⊗ up A))).inv :
        (up A ⊗ up A) ⊗ ((up A ⊗ (up A ⊗ (up A ⊗ up A))) ⊗ up A) ⟶
          (up A ⊗ ((up A ⊗ up A) ⊗ up A)) ⊗ (up A ⊗ (up A ⊗ up A)))).comp
  ((((RibbonDiagramB.id (up A)).tensor
      ((RibbonDiagramB.coupon (up A ⊗ up A) (empty C) (pairing A)).tensor
        (RibbonDiagramB.id (up A)))).tensor
      ((RibbonDiagramB.id (up A)).tensor
        (RibbonDiagramB.coupon (up A ⊗ up A) (empty C) (pairing A)))).comp
  ((RibbonDiagramB.struct
      ((up A ◁ (λ_ (up A)).hom) ▷ (up A ⊗ (empty C)) ≫ (up A ⊗ up A) ◁ (ρ_ (up A)).hom :
        (up A ⊗ ((empty C) ⊗ up A)) ⊗ (up A ⊗ (empty C)) ⟶ (up A ⊗ up A) ⊗ up A)).comp
  (((RibbonDiagramB.coupon (up A ⊗ up A) (empty C) (pairing A)).tensor
      (RibbonDiagramB.id (up A))).comp
    (RibbonDiagramB.struct
      ((ρ_ ((empty C) ⊗ up A)).inv : (empty C) ⊗ up A ⟶ ((empty C) ⊗ up A) ⊗ (empty C))))))))

/-- The fragment with a loop around it. -/
def looped (φ : (U ⊗ A) ⊗ V ⟶ A) :
    RibbonDiagramB C (up U ⊗ ((empty C) ⊗ up V)) (((empty C) ⊗ up A) ⊗ (empty C)) :=
  (bottom (up A) (RibbonDiagramB.coupon (empty C) (up A ⊗ up A) (copairing A))).comp
    ((middle A φ (up A)).comp (join A))

theorem project_map_whiskerLeft (X : FreeMonoidalCategory (C × Bool))
    {Y Z : FreeMonoidalCategory (C × Bool)} (s : Y ⟶ Z) :
    (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (X ◁ s) =
      (obj X ◁ (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map s :
        obj X ⊗ obj Y ⟶ obj X ⊗ obj Z) := by
  rw [← id_tensorHom, RibbonDiagramB.project_map_tensorHom, CategoryTheory.Functor.map_id]
  exact id_tensorHom _ _

theorem project_map_whiskerRight {Y Z : FreeMonoidalCategory (C × Bool)} (s : Y ⟶ Z)
    (X : FreeMonoidalCategory (C × Bool)) :
    (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (s ▷ X) =
      ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map s ▷ obj X :
        obj Y ⊗ obj X ⟶ obj Z ⊗ obj X) := by
  rw [← tensorHom_id, RibbonDiagramB.project_map_tensorHom, CategoryTheory.Functor.map_id]
  exact tensorHom_id _ _

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The fragment is the field with the unit in the middle. -/
theorem eval_fragment (φ : (U ⊗ A) ⊗ V ⟶ A) :
    RibbonDiagramB.eval θ (fragment A φ) = bareField A φ := by
  have hcap : copairing A ≫ A ◁ ((ρ_ A).inv ≫ A ◁ η[A] ≫ pairing A) ≫ (ρ_ A).hom = η[A] := by
    rw [copairing, pairing, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc, Category.assoc,
      ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]
  have hfan : fan A 0 = η[A] := Category.comp_id _
  show U ◁ (λ_ V).inv ≫ (𝟙 U ⊗ₘ (copairing A ⊗ₘ 𝟙 V)) ≫ (FreeMonoidalCategory.project
      RibbonDiagramB.signedObj).map (up U ◁ ((up A ◁ (ρ_ (up A)).inv) ▷ up V)) ≫
    (𝟙 U ⊗ₘ ((𝟙 A ⊗ₘ (𝟙 A ⊗ₘ fan A 0)) ⊗ₘ 𝟙 V)) ≫ (𝟙 U ⊗ₘ ((𝟙 A ⊗ₘ pairing A) ⊗ₘ 𝟙 V)) ≫
      (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
        (up U ◁ ((ρ_ (up A)).hom ▷ up V)) ≫ ((α_ U A V).inv ≫ φ) = _
  rw [hfan]
  show U ◁ (λ_ V).inv ≫ (𝟙 U ⊗ₘ (copairing A ⊗ₘ 𝟙 V)) ≫ U ◁ ((A ◁ (ρ_ A).inv) ▷ V) ≫
    (𝟙 U ⊗ₘ ((𝟙 A ⊗ₘ (𝟙 A ⊗ₘ η[A])) ⊗ₘ 𝟙 V)) ≫ (𝟙 U ⊗ₘ ((𝟙 A ⊗ₘ pairing A) ⊗ₘ 𝟙 V)) ≫
      U ◁ ((ρ_ A).hom ▷ V) ≫ ((α_ U A V).inv ≫ φ) = _
  simp only [id_tensorHom, tensorHom_id, bareField, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← comp_whiskerRight]
  rw [hcap]

/-- The two sides of the loop are multiplied with the exit. -/
theorem eval_join :
    RibbonDiagramB.eval θ (join A) = μ[A] ▷ A ≫ μ[A] ≫ (λ_ A).inv ≫ (ρ_ (𝟙_ C ⊗ A)).inv := by
  have hfan : fan A 3 = copairing A ≫ A ◁ (Δ[A] ≫ A ◁ Δ[A]) := by
    show η[A] ≫ Δ[A] ≫ A ◁ (Δ[A] ≫ A ◁ (Δ[A] ≫ A ◁ 𝟙 A)) = _
    simp [copairing]
  simp only [join, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_tensor,
    RibbonDiagramB.eval_id, RibbonDiagramB.eval_struct,
    project_map_whiskerLeft, project_map_whiskerRight, Functor.map_comp,
    RibbonDiagramB.project_map_associator_hom, RibbonDiagramB.project_map_associator_inv,
    RibbonDiagramB.project_map_leftUnitor_inv]
  show (A ⊗ A) ◁ (λ_ A).inv ≫
      (𝟙 (A ⊗ A) ⊗ₘ fan A 3 ⊗ₘ 𝟙 A) ≫
        ((α_ A A ((A ⊗ A ⊗ A ⊗ A) ⊗ A)).hom ≫
            A ◁ A ◁ ((α_ A (A ⊗ A ⊗ A) A).hom ≫
              A ◁ ((α_ A (A ⊗ A) A).hom ≫ A ◁ (α_ A A A).hom)) ≫
            A ◁ ((α_ A A (A ⊗ A ⊗ A ⊗ A)).inv ≫ (α_ (A ⊗ A) A (A ⊗ A ⊗ A)).inv) ≫
            (α_ A ((A ⊗ A) ⊗ A) (A ⊗ A ⊗ A)).inv) ≫
          ((𝟙 A ⊗ₘ pairing A ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 A ⊗ₘ pairing A) ≫
            ((A ◁ (λ_ A).hom) ▷ (A ⊗ 𝟙_ C) ≫ (A ⊗ A) ◁ (ρ_ A).hom) ≫
              (pairing A ⊗ₘ 𝟙 A) ≫ (ρ_ (𝟙_ C ⊗ A)).inv = _
  rw [hfan]
  calc _ = 𝟙 _ ⊗≫ A ◁ ((A ◁ copairing A ⊗≫ pairing A ▷ A) ▷ A) ⊗≫
          A ◁ ((Δ[A] ≫ A ◁ Δ[A]) ▷ A) ⊗≫ A ◁ A ◁ A ◁ pairing A ⊗≫
          pairing A ▷ A ⊗≫ 𝟙 _ := by
        trans 𝟙 _ ⊗≫ (A ⊗ A) ◁ (copairing A ▷ A) ⊗≫
            ((A ⊗ A ⊗ A) ◁ ((Δ[A] ≫ A ◁ Δ[A]) ▷ A) ≫
              (A ◁ pairing A) ▷ ((A ⊗ A ⊗ A) ⊗ A)) ⊗≫
            A ◁ A ◁ A ◁ pairing A ⊗≫ pairing A ▷ A ⊗≫ 𝟙 _
        · simp only [MonoidalCategory.tensorHom_def]
          monoidal
        · rw [whisker_exchange]
          monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (Δ[A] ▷ A) ⊗≫
          A ◁ A ◁ (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ pairing A) ⊗≫
          pairing A ▷ A ⊗≫ 𝟙 _ := by
        have hz : A ◁ copairing A ⊗≫ pairing A ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
          rw [← whiskerLeft_copairing_pairing A]
          monoidal
        rw [hz]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (Δ[A] ▷ A) ⊗≫ ((A ⊗ A) ◁ μ[A] ≫ pairing A ▷ A) ⊗≫ 𝟙 _ := by
        rw [comul_whiskerRight_pairing]
        monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ pairing A ▷ A) ▷ A ⊗≫ μ[A] ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [whiskerLeft_comul_pairing]
        monoidal

end DefectTQFT.FrobeniusNetwork.Standard

end

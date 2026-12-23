import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.DualData
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreInverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreTrivial

/-!
# The Serre automorphism of fully dual data

The Serre automorphism is built from the right adjoint of the evaluation, its inverse from the
left adjoint. In terms of them the two adjoints of the evaluation are the coevaluation followed
by the automorphism, respectively its inverse, on the first object.

## Main results

* `CobordismLow.nonempty_state_iso`: a 1-morphism from the unit to the pair is the coevaluation
  followed by an endomorphism of the first object.
* `CobordismLow.FullyDualData.nonempty_serre_comp_serreInv`,
  `CobordismLow.FullyDualData.nonempty_serreInv_comp_serre`: the Serre automorphism is invertible.
* `CobordismLow.FullyDualData.nonempty_evRight_iso`,
  `CobordismLow.FullyDualData.nonempty_evLeft_iso`.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

section Symmetric

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- With one zigzag trivial, a 1-morphism from the unit is the coevaluation followed by its own
zigzag on the other object. -/
theorem coev_comp_zigzag {a b : C} (e : a ⊗ b ⟶ 𝟙_ C) (c c' : 𝟙_ C ⟶ b ⊗ a)
    (h : (λ_ b).inv ≫ c ▷ b ≫ (α_ b a b).hom ≫ b ◁ e ≫ (ρ_ b).hom = 𝟙 b) :
    c ≫ b ◁ ((ρ_ a).inv ≫ a ◁ c' ≫ (α_ a b a).inv ≫ e ▷ a ≫ (λ_ a).hom) = c' := by
  symm
  calc c' = c' ≫ ((λ_ b).inv ≫ c ▷ b ≫ (α_ b a b).hom ≫ b ◁ e ≫ (ρ_ b).hom) ▷ a := by
        rw [h, id_whiskerRight, Category.comp_id]
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ c' ≫ c ▷ (b ⊗ a)) ⊗≫ b ◁ e ▷ a ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ (𝟙_ C) ≫ (b ⊗ a) ◁ c') ⊗≫ b ◁ e ▷ a ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = c ≫ b ◁ ((ρ_ a).inv ≫ a ◁ c' ≫ (α_ a b a).inv ≫ e ▷ a ≫ (λ_ a).hom) := by monoidal

end Symmetric

/-- The endomorphism of an object with a dual given by a 1-morphism from the unit to the pair, by
the formula of the Serre automorphism. -/
abbrev stateEndo {X : M} (d : DualData X) (F : (unit : M) ⟶ tensorObj X d.dual) : X ⟶ X :=
  (rightUnitor X).hom ≫ tensorHom (𝟙 X) F ≫ (associator X X d.dual).inv ≫
    tensorHom (braiding X X) (𝟙 d.dual) ≫ (associator X X d.dual).hom ≫ tensorHom (𝟙 X) d.ev ≫
      (rightUnitor X).inv

open MonoidalCategory ClassCategory in
/-- A 1-morphism from the unit to the pair is the turned coevaluation followed by its endomorphism
on the first object. -/
theorem nonempty_state_iso {X : M} (d : DualData X) (F : (unit : M) ⟶ tensorObj X d.dual) :
    Nonempty (F ≅ (d.coev ≫ braiding d.dual X) ≫ tensorHom (stateEndo d F) (𝟙 d.dual)) := by
  obtain ⟨z'⟩ := d.zigzag'
  let x : ClassCategory M := ⟨X⟩
  let y : ClassCategory M := ⟨d.dual⟩
  let S : x ⟶ x := cls (stateEndo d F)
  have hS : S = (ρ_ x).inv ≫ x ◁ (cls F ≫ (β_ x y).hom) ≫ (α_ x y x).inv ≫ cls d.ev ▷ x ≫
      (λ_ x).hom :=
    serre_eq_turnedCoev (X := x) (D := y) (cls d.ev) (cls F)
  have h : cls d.coev ≫ y ◁ S = cls F ≫ (β_ x y).hom := by
    rw [hS]
    exact coev_comp_zigzag (a := x) (b := y) (cls d.ev) (cls d.coev) _ (cls_eq z')
  refine nonempty_iso ?_
  change cls F = (cls d.coev ≫ (β_ y x).hom) ≫ S ▷ y
  rw [Category.assoc, ← BraidedCategory.braiding_naturality_right, ← Category.assoc, h,
    Category.assoc, SymmetricCategory.symmetry]
  exact (Category.comp_id _).symm

namespace FullyDualData

variable (D : FullyDualData M)

/-- The Serre automorphism, built from the right adjoint of the evaluation. -/
abbrev serre : D.plus ⟶ D.plus := serreAutomorphism D.serreData

/-- The inverse of the Serre automorphism, built from the left adjoint of the evaluation. -/
abbrev serreInv : D.plus ⟶ D.plus := stateEndo D.dualData D.evLeft

/-- The Serre automorphism followed by its inverse is isomorphic to the identity. -/
theorem nonempty_serre_comp_serreInv : Nonempty (D.serre ≫ D.serreInv ≅ 𝟙 D.plus) :=
  (D.serreData.nonempty_inverse D.adjLeft).1

/-- The inverse followed by the Serre automorphism is isomorphic to the identity. -/
theorem nonempty_serreInv_comp_serre : Nonempty (D.serreInv ≫ D.serre ≅ 𝟙 D.plus) :=
  (D.serreData.nonempty_inverse D.adjLeft).2

/-- The coevaluation braided twice is the coevaluation. -/
theorem nonempty_coev_turn_iso :
    Nonempty ((D.coev ≫ braiding D.plus D.minus) ≫ braiding D.minus D.plus ≅ D.coev) :=
  ⟨(Bord2.coevBraidTwice D.coev).symm⟩

/-- The right adjoint of the evaluation is the coevaluation followed by the Serre automorphism. -/
theorem nonempty_evRight_iso :
    Nonempty (D.evRight ≅ D.coev ≫ tensorHom D.serre (𝟙 D.minus)) := by
  obtain ⟨i⟩ := nonempty_state_iso D.dualData D.evRight
  obtain ⟨j⟩ := D.nonempty_coev_turn_iso
  exact ⟨i ≪≫ Bicategory.whiskerRightIso j _⟩

/-- The left adjoint of the evaluation is the coevaluation followed by the inverse of the Serre
automorphism. -/
theorem nonempty_evLeft_iso :
    Nonempty (D.evLeft ≅ D.coev ≫ tensorHom D.serreInv (𝟙 D.minus)) := by
  obtain ⟨i⟩ := nonempty_state_iso D.dualData D.evLeft
  obtain ⟨j⟩ := D.nonempty_coev_turn_iso
  exact ⟨i ≪≫ Bicategory.whiskerRightIso j _⟩

end FullyDualData

end CobordismLow

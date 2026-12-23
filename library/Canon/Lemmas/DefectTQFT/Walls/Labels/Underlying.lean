/-
Frobenius algebras of bimodules over a pair as algebras over the pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Frobenius
import Canon.Lemmas.DefectTQFT.Walls.Labels.Inclusion
import Canon.Lemmas.DefectTQFT.Walls.Labels.UnitCounit

/-!
# The label of a Frobenius algebra of bimodules over the pair

Projecting before multiplying, including after comultiplying, and composing with the units and
the counits of `A` and `B` makes a Frobenius object of bimodules over the pair a Frobenius algebra
over the pair.

* `DefectTQFT.Walls.underlyingMul`, `DefectTQFT.Walls.underlyingComul`: the product and the
  coproduct underneath, with their laws.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  (P : Bimod (Mon.mk A) (Mon.mk B))

/-- The product with the unit on the left, underneath. -/
theorem leftUnitIso_inv_hom :
    (leftUnitIso hA hB P).inv.hom =
      (λ_ P.X).inv ≫ pairUnitElement A B ▷ P.X ≫ proj hA hB (pairUnit A B) P :=
  rfl

/-- The product with the unit on the right, underneath. -/
theorem rightUnitIso_inv_hom :
    (rightUnitIso hA hB P).inv.hom =
      (ρ_ P.X).inv ≫ P.X ◁ pairUnitElement A B ≫ proj hA hB P (pairUnit A B) :=
  rfl

section Laws

variable {hA hB P} (e : pairUnit A B ⟶ P) (m : tensor hA hB P P ⟶ P)
  (ε' : P ⟶ pairUnit A B) (δ : P ⟶ tensor hA hB P P)

variable (hA hB) in
/-- The multiplication underneath. -/
noncomputable def underlyingMul : P.X ⊗ P.X ⟶ P.X :=
  proj hA hB P P ≫ m.hom

variable (hA hB) in
/-- The comultiplication underneath. -/
noncomputable def underlyingComul : P.X ⟶ P.X ⊗ P.X :=
  δ.hom ≫ incl hA hB P P

/-- The left unit law underneath. -/
theorem underlying_one_mul
    (h : tensorMap hA hB e (𝟙 P) ≫ m = (leftUnitIso hA hB P).hom) :
    (pairUnitElement A B ≫ e.hom) ▷ P.X ≫ underlyingMul hA hB m = (λ_ P.X).hom := by
  have h' := congrArg (fun t => proj hA hB (pairUnit A B) P ≫ Bimod.Hom.hom t) h
  simp only [Bimod.comp_hom', proj_tensorMap_assoc, proj_leftUnitIso, Bimod.id_hom',
    tensorHom_id] at h'
  rw [underlyingMul, comp_whiskerRight, Category.assoc, h']
  exact ((Iso.inv_comp_eq _).1 (pairUnitElement_pairUnitAct P)).trans (Category.comp_id _)

/-- The right unit law underneath. -/
theorem underlying_mul_one
    (h : tensorMap hA hB (𝟙 P) e ≫ m = (rightUnitIso hA hB P).hom) :
    P.X ◁ (pairUnitElement A B ≫ e.hom) ≫ underlyingMul hA hB m = (ρ_ P.X).hom := by
  have h' := congrArg (fun t => proj hA hB P (pairUnit A B) ≫ Bimod.Hom.hom t) h
  simp only [Bimod.comp_hom', proj_tensorMap_assoc, proj_rightUnitIso, Bimod.id_hom',
    id_tensorHom] at h'
  rw [underlyingMul, MonoidalCategory.whiskerLeft_comp, Category.assoc, h']
  exact ((Iso.inv_comp_eq _).1 (actPairUnit_pairUnitElement P)).trans (Category.comp_id _)

/-- Associativity underneath. -/
theorem underlying_mul_assoc
    (h : tensorMap hA hB m (𝟙 P) ≫ m =
      (assocIso hA hB P P P).hom ≫ tensorMap hA hB (𝟙 P) m ≫ m) :
    underlyingMul hA hB m ▷ P.X ≫ underlyingMul hA hB m =
      (α_ P.X P.X P.X).hom ≫ P.X ◁ underlyingMul hA hB m ≫ underlyingMul hA hB m := by
  have h' := congrArg (fun t =>
    proj hA hB P P ▷ P.X ≫ proj hA hB (tensor hA hB P P) P ≫ Bimod.Hom.hom t) h
  simp only [Bimod.comp_hom', proj_tensorMap_assoc, proj_assocIso_assoc, Bimod.id_hom',
    tensorHom_id, id_tensorHom] at h'
  simp only [underlyingMul, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact h'

/-- The left counit law underneath. -/
theorem underlying_counit_comul
    (h : δ ≫ tensorMap hA hB ε' (𝟙 P) = (leftUnitIso hA hB P).inv) :
    underlyingComul hA hB δ ≫ (ε'.hom ≫ pairUnitCounit A B) ▷ P.X = (λ_ P.X).inv := by
  have h' := congrArg (fun t => Bimod.Hom.hom t ≫ incl hA hB (pairUnit A B) P ≫
    pairUnitCounit A B ▷ P.X) h
  simp only [Bimod.comp_hom', leftUnitIso_inv_hom, Category.assoc, tensorMap_incl_assoc,
    proj_incl_assoc, Bimod.id_hom', tensorHom_id] at h'
  rw [underlyingComul, comp_whiskerRight, Category.assoc, h', ← cancel_mono (λ_ P.X).hom,
    Iso.inv_hom_id]
  simpa only [Category.assoc] using pairUnitElement_projector_counit P

/-- The right counit law underneath. -/
theorem underlying_comul_counit
    (h : δ ≫ tensorMap hA hB (𝟙 P) ε' = (rightUnitIso hA hB P).inv) :
    underlyingComul hA hB δ ≫ P.X ◁ (ε'.hom ≫ pairUnitCounit A B) = (ρ_ P.X).inv := by
  have h' := congrArg (fun t => Bimod.Hom.hom t ≫ incl hA hB P (pairUnit A B) ≫
    P.X ◁ pairUnitCounit A B) h
  simp only [Bimod.comp_hom', rightUnitIso_inv_hom, Category.assoc, tensorMap_incl_assoc,
    proj_incl_assoc, Bimod.id_hom', id_tensorHom] at h'
  rw [underlyingComul, MonoidalCategory.whiskerLeft_comp, Category.assoc, h',
    ← cancel_mono (ρ_ P.X).hom, Iso.inv_hom_id]
  simpa only [Category.assoc] using projector_pairUnitElement_counit P

/-- Coassociativity underneath. -/
theorem underlying_comul_assoc
    (h : δ ≫ tensorMap hA hB (𝟙 P) δ =
      δ ≫ tensorMap hA hB δ (𝟙 P) ≫ (assocIso hA hB P P P).hom) :
    underlyingComul hA hB δ ≫ P.X ◁ underlyingComul hA hB δ =
      underlyingComul hA hB δ ≫ underlyingComul hA hB δ ▷ P.X ≫ (α_ P.X P.X P.X).hom := by
  have h' := congrArg (fun t => Bimod.Hom.hom t ≫ incl hA hB P (tensor hA hB P P) ≫
    P.X ◁ incl hA hB P P) h
  simp only [Bimod.comp_hom', Category.assoc, tensorMap_incl_assoc, assocIso_incl,
    Bimod.id_hom', tensorHom_id, id_tensorHom] at h'
  simp only [underlyingComul, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  exact h'

/-- The first Frobenius law underneath. -/
theorem underlying_mul_comul
    (h : m ≫ δ = tensorMap hA hB δ (𝟙 P) ≫ (assocIso hA hB P P P).hom ≫
      tensorMap hA hB (𝟙 P) m) :
    underlyingMul hA hB m ≫ underlyingComul hA hB δ =
      underlyingComul hA hB δ ▷ P.X ≫ (α_ P.X P.X P.X).hom ≫ P.X ◁ underlyingMul hA hB m := by
  have h' := congrArg (fun t => proj hA hB P P ≫ Bimod.Hom.hom t ≫ incl hA hB P P) h
  simp only [Bimod.comp_hom', Category.assoc, proj_tensorMap_assoc, tensorMap_incl,
    Bimod.id_hom', tensorHom_id, id_tensorHom] at h'
  simp only [underlyingMul, underlyingComul, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [h', incl_proj_whiskerLeft_assoc]

/-- The second Frobenius law underneath. -/
theorem underlying_mul_comul'
    (h : m ≫ δ = tensorMap hA hB (𝟙 P) δ ≫ (assocIso hA hB P P P).inv ≫
      tensorMap hA hB m (𝟙 P)) :
    underlyingMul hA hB m ≫ underlyingComul hA hB δ =
      P.X ◁ underlyingComul hA hB δ ≫ (α_ P.X P.X P.X).inv ≫ underlyingMul hA hB m ▷ P.X := by
  have h' := congrArg (fun t => proj hA hB P P ≫ Bimod.Hom.hom t ≫ incl hA hB P P) h
  simp only [Bimod.comp_hom', Category.assoc, proj_tensorMap_assoc, tensorMap_incl,
    Bimod.id_hom', tensorHom_id, id_tensorHom] at h'
  simp only [underlyingMul, underlyingComul, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [h', incl_proj_whiskerRight_assoc]

/-- `A` acts on a product through the first factor. -/
theorem actLeft_underlyingMul :
    A ◁ underlyingMul hA hB m ≫ P.actLeft = pairLeftFst P P ≫ underlyingMul hA hB m := by
  rw [underlyingMul, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← bimod_hom_actLeft m,
    ← reassoc_of% (proj_actLeft hA hB P P)]

/-- `B` acts on a product through the second factor. -/
theorem actRight_underlyingMul :
    underlyingMul hA hB m ▷ B ≫ P.actRight = pairRightSnd P P ≫ underlyingMul hA hB m := by
  rw [underlyingMul, comp_whiskerRight, Category.assoc, ← bimod_hom_actRight m,
    ← reassoc_of% (proj_actRight hA hB P P)]

/-- The actions through the two factors agree on a product underneath. -/
theorem underlying_actLeft_mul_braiding :
    P.actLeft ▷ P.X ≫ underlyingMul hA hB m =
      (β_ A P.X).hom ▷ P.X ≫ (α_ P.X A P.X).hom ≫ P.X ◁ P.actLeft ≫ underlyingMul hA hB m := by
  have h := (reassoc_of% (proj_balanced hA hB P P).1) m.hom
  simp only [pairLeftFst, pairLeftSnd, Category.assoc, cancel_epi] at h
  exact h

/-- The actions of `B` through the two factors agree on a product underneath. -/
theorem underlying_actRight_mul_braiding :
    P.actRight ▷ P.X ≫ underlyingMul hA hB m =
      (α_ P.X B P.X).hom ≫ P.X ◁ ((β_ P.X B).inv ≫ P.actRight) ≫ underlyingMul hA hB m := by
  have h := (reassoc_of% (proj_balanced hA hB P P).2) m.hom
  simp only [pairRightFst, pairRightSnd, Category.assoc, cancel_epi] at h
  have h' := congrArg (fun t => P.X ◁ (β_ P.X B).inv ≫ t) h
  simp only [whiskerLeft_inv_hom_assoc] at h'
  rw [Iso.inv_comp_eq] at h'
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact h'

end Laws

variable (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ]

/-- The underlying bimodule. -/
abbrev underlyingBimod : Bimod (Mon.mk A) (Mon.mk B) := Ψ

end DefectTQFT.Walls

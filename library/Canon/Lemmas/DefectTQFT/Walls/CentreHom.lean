/-
Morphisms between the objects of the centre of the bimodules given by half-braidings.
-/
import Canon.Lemmas.DefectTQFT.Walls.CentralLift

/-!
# Morphisms of induced central bimodules

* `DefectTQFT.Walls.IsCentralAction.comm_braidHom`: a morphism of bimodules that commutes with two
  half-braidings commutes with the induced ones.
* `DefectTQFT.Walls.IsCentralAction.comm_tensor`: a morphism out of a product that commutes, after
  the projection, with the half-braidings commutes with the induced ones.
* `DefectTQFT.Walls.IsCentralAction.comm_unit`: the same out of the unit.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls.IsCentralAction

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [IsIdempotentComplete E] [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}
  {P P' P'' : BimodulesOverPair hA hB} {b : HalfBraiding ((under hA hB).obj P)}
  {b' : HalfBraiding ((under hA hB).obj P')} {b'' : HalfBraiding ((under hA hB).obj P'')}
  (h : IsCentralLift P b) (h' : IsCentralLift P' b') (h'' : IsCentralLift P'' b'')

/-- A morphism of bimodules commuting with two half-braidings commutes with the induced ones. -/
theorem comm_braidHom (f : P ⟶ P')
    (hf : ∀ U : E, (under hA hB).map f ▷ U ≫ (b'.β U).hom =
      (b.β U).hom ≫ U ◁ (under hA hB).map f) (Q : BimodulesOverPair hA hB) :
    f ▷ Q ≫ h'.braidHom Q = h.braidHom Q ≫ Q ◁ f := by
  refine hom_ext_tensor ?_
  rw [(under hA hB).map_comp, (under hA hB).map_comp,
    ← Functor.LaxMonoidal.μ_natural_left_assoc, h'.proj_braidHom, ← Category.assoc, hf,
    h.proj_braidHom_assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_right]

/-- A morphism out of a product commuting with the half-braidings after the projection commutes
with the induced ones. -/
theorem comm_tensor (g : P ⊗ P' ⟶ P'')
    (hg : ∀ U : E, (proj hA hB P P' ≫ (under hA hB).map g) ▷ U ≫ (b''.β U).hom =
      (α_ _ _ _).hom ≫ (under hA hB).obj P ◁ (b'.β U).hom ≫ (α_ _ _ _).inv ≫
        (b.β U).hom ▷ (under hA hB).obj P' ≫ (α_ _ _ _).hom ≫
          U ◁ (proj hA hB P P' ≫ (under hA hB).map g)) (Q : BimodulesOverPair hA hB) :
    g ▷ Q ≫ h''.braidHom Q =
      ((α_ P P' Q).hom ≫ P ◁ h'.braidHom Q ≫ (α_ P Q P').inv ≫
        h.braidHom Q ▷ P' ≫ (α_ Q P P').hom) ≫ Q ◁ g := by
  refine hom_ext_tensor₃ ?_
  simp only [(under hA hB).map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, h''.proj_braidHom, ← comp_whiskerRight_assoc,
    ← Category.assoc ((proj hA hB P P' ≫ (under hA hB).map g) ▷ _), hg]
  simp only [Category.assoc]
  rw [proj_assoc',
    ← Functor.LaxMonoidal.μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    h'.proj_braidHom]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [proj_assoc,
    ← (under hA hB).map_comp_assoc (α_ P Q P').hom, Iso.hom_inv_id, (under hA hB).map_id,
    Category.id_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc,
    h.proj_braidHom, comp_whiskerRight, Category.assoc, proj_assoc',
    ← Functor.LaxMonoidal.μ_natural_right]

/-- A morphism out of the unit commuting, after the unit comparison, with the half-braiding
commutes with the induced one. -/
theorem comm_unit (e : 𝟙_ (BimodulesOverPair hA hB) ⟶ P)
    (he : ∀ U : E, (Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map e) ▷ U ≫ (b.β U).hom =
      (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ (Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map e))
    (Q : BimodulesOverPair hA hB) :
    e ▷ Q ≫ h.braidHom Q = ((λ_ Q).hom ≫ (ρ_ Q).inv) ≫ Q ◁ e := by
  rw [← cancel_epi (λ_ Q).inv, Category.assoc, Iso.inv_hom_id_assoc]
  refine hom_ext_underlying ?_
  simp only [(under hA hB).map_comp]
  rw [← Functor.LaxMonoidal.left_unitality_inv_assoc,
    ← Functor.LaxMonoidal.μ_natural_left_assoc, h.proj_braidHom, ← comp_whiskerRight_assoc,
    ← Category.assoc ((_ ≫ _) ▷ _), he]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc,
    ← Functor.LaxMonoidal.right_unitality_inv_assoc (under hA hB),
    ← Functor.LaxMonoidal.μ_natural_right, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end DefectTQFT.Walls.IsCentralAction

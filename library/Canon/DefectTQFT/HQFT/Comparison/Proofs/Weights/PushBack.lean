/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.PushNatural

/-!
# The pushes take a moved morphism back

Moving a row twice is moving it by the product, compatibly with moving morphisms.  So the pushes by
a side of degree `s` carry the mate of a morphism of rows moved by `s` to that of the morphism
moved by the neutral element.

## Main results

* `FieldTheoryResults.CouponWeights.rowMoveIso_mul`: moving twice.
* `FieldTheoryResults.CouponWeights.pushCuts_slotsHom_movedBack`: the pushes take the morphism back.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat Pivotal
  TensorCat.Grading TensorCat.Grading.GCentre StateSum CategoryTheory.Semisimple
open DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.SurgeryHQFT
open Functor.LaxMonoidal

universe w w' v u z'

noncomputable section

namespace FieldTheoryResults.CouponWeights

section Rows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (P : BraidedGCrossed k G C) {ι : Type}
  (V : ι → C)

theorem map_moveLabel_map_moveLabel (g h : G) (r : List (G × ι)) :
    (r.map (moveLabel h)).map (moveLabel g) = r.map (moveLabel (g * h)) := by
  simp [Function.comp_def, moveLabel, mul_assoc]

/-- **Moving a row twice is moving it by the product.** -/
theorem rowMoveIso_mul (g h : G) : ∀ r : List (G × ι),
    (rowMoveIso P V g (r.map (moveLabel h))).hom ≫ (P.action.F g).map (rowMoveIso P V h r).hom ≫
        (P.action.γ g h).hom.app (rowObj P V r) =
      eqToHom (congrArg (rowObj P V) (map_moveLabel_map_moveLabel g h r)) ≫
        (rowMoveIso P V (g * h) r).hom
  | [] => by
    have := (P.action.γ_monoidal g h).unit
    simp only [Functor.LaxMonoidal.comp_ε] at this
    exact (Category.assoc _ _ _).symm.trans (this.trans (Category.id_comp _).symm)
  | a :: r => by
    have hm := (P.action.γ_monoidal g h).tensor
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at hm
    have ha : (P.action.γ g (h * a.1)).inv.app (V a.2) ≫
          (P.action.F g).map ((P.action.γ h a.1).inv.app (V a.2)) ≫
          (P.action.γ g h).hom.app ((P.action.F a.1).obj (V a.2)) =
        eqToHom (congrArg (fun m => (P.action.F m).obj (V a.2)) (mul_assoc g h a.1).symm) ≫
          (P.action.γ (g * h) a.1).inv.app (V a.2) := by
      rw [← cancel_mono ((P.action.γ (g * h) a.1).hom.app (V a.2))]
      simp only [Category.assoc, P.action.assoc, Iso.inv_hom_id_app, Category.comp_id]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
      simp
    have key : ∀ {A A' X X' Y Y' R R₁ : C} (x : A ⟶ (P.action.F g).obj X)
        (y : R ⟶ (P.action.F g).obj Y) (p : X ⟶ (P.action.F h).obj X')
        (q : Y ⟶ (P.action.F h).obj Y') (eA : A = A') (eR : R = R₁)
        (i : A' ⟶ (P.action.F (g * h)).obj X') (j : R₁ ⟶ (P.action.F (g * h)).obj Y')
        (eU : A ⊗ R = A' ⊗ R₁),
        x ≫ (P.action.F g).map p ≫ (P.action.γ g h).hom.app X' = eqToHom eA ≫ i →
        y ≫ (P.action.F g).map q ≫ (P.action.γ g h).hom.app Y' = eqToHom eR ≫ j →
        ((x ⊗ₘ y) ≫ μ (P.action.F g) X Y) ≫
            (P.action.F g).map ((p ⊗ₘ q) ≫ μ (P.action.F h) X' Y') ≫
            (P.action.γ g h).hom.app (X' ⊗ Y') =
          eqToHom eU ≫ (i ⊗ₘ j) ≫ μ (P.action.F (g * h)) X' Y' := by
      intro A A' X X' Y Y' R R₁ x y p q eA eR i j eU hx hy
      subst eA eR
      simp only [eqToHom_refl, Category.id_comp] at hx hy ⊢
      rw [← hx, ← hy, Functor.map_comp, Category.assoc, Category.assoc, ← μ_natural_assoc,
        hm, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc,
        Category.assoc]
    exact key _ _ _ _
      (congrArg (fun m => (P.action.F m).obj (V a.2)) (mul_assoc g h a.1).symm)
      (congrArg (rowObj P V) (map_moveLabel_map_moveLabel g h r)) _ _ _ ha (rowMoveIso_mul g h r)

/-- A morphism of rows moved twice is it moved by the product. -/
theorem rowMoveIso_map_mul (g h : G) {r r' : List (G × ι)}
    (f : rowObj P V r ⟶ rowObj P V r') :
    (rowMoveIso P V g (r.map (moveLabel h))).hom ≫
        (P.action.F g).map ((rowMoveIso P V h r).hom ≫ (P.action.F h).map f ≫
          (rowMoveIso P V h r').inv) ≫
        (rowMoveIso P V g (r'.map (moveLabel h))).inv =
      eqToHom (congrArg (rowObj P V) (map_moveLabel_map_moveLabel g h r)) ≫
        ((rowMoveIso P V (g * h) r).hom ≫ (P.action.F (g * h)).map f ≫
          (rowMoveIso P V (g * h) r').inv) ≫
        eqToHom (congrArg (rowObj P V) (map_moveLabel_map_moveLabel g h r')).symm := by
  have hnat : (P.action.F g).map ((P.action.F h).map f) ≫ (P.action.γ g h).hom.app _ =
      (P.action.γ g h).hom.app _ ≫ (P.action.F (g * h)).map f :=
    (P.action.γ g h).hom.naturality f
  rw [← cancel_mono ((rowMoveIso P V g (r'.map (moveLabel h))).hom ≫
    (P.action.F g).map (rowMoveIso P V h r').hom ≫ (P.action.γ g h).hom.app (rowObj P V r'))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [Functor.map_comp_assoc, hnat, ← Category.assoc, ← Category.assoc,
    Category.assoc (rowMoveIso P V g _).hom, rowMoveIso_mul, rowMoveIso_mul]
  simp

end Rows

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsIdempotentComplete C]
  {γ : Grading G C} (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {J : Type z'} [Fintype J] [DecidableEq J]
  {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (S' j))
  {deg : J → G} (hS : ∀ j, γ.component (deg j) (S j)) {ι : Type} (hi lo : ι → J)
  {w : ∀ g, Fin (n g) → k} (hw0 : ∀ g i, w g i ≠ 0)
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _)
  (z : J) {s : G} (hs : deg z = s)

include hw hs in
omit [Fintype J] [DecidableEq J] [DecidableEq G] in
/-- **The pushes take the moved morphism back** to the morphism moved by the neutral element. -/
theorem pushCuts_slotsHom_movedBack (i o : List (G × ι))
    (f : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) i ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) o) (X : C)
    (e : (dualRow hi lo (o.map (moveLabel s))).map (shiftSlit deg z) =
      dualRow hi lo (o.map (moveLabel 1)))
    (e' : (dualRow hi lo (i.map (moveLabel s))).map (shiftSlit deg z) =
      dualRow hi lo (i.map (moveLabel 1))) :
    letI := rowPairing hR an cr D hi lo hw0 (i.map (moveLabel s))
    letI := rowPairing hR an cr D hi lo hw0 (o.map (moveLabel s))
    letI := rowPairing hR an cr D hi lo hw0 (i.map (moveLabel 1))
    letI := rowPairing hR an cr D hi lo hw0 (o.map (moveLabel 1))
    pushCuts S S' D hR hS z (dualRow hi lo (o.map (moveLabel s))) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) e) ≫
        slotsHom R S S' (rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (i.map (moveLabel 1))).1
          (slotsObj S S' R (dualRow hi lo (i.map (moveLabel 1))) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (o.map (moveLabel 1))).1
          (slotsObj S S' R (dualRow hi lo (o.map (moveLabel 1))) (𝟙_ C))
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) 1 i).hom ≫
            ((Crossing.structure' an cr).action.F 1).map f ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) 1 o).inv).f)
          (X ⊗ S z) =
      slotsHom R S S' (rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (i.map (moveLabel s))).1
          (slotsObj S S' R (dualRow hi lo (i.map (moveLabel s))) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (o.map (moveLabel s))).1
          (slotsObj S S' R (dualRow hi lo (o.map (moveLabel s))) (𝟙_ C))
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) s i).hom ≫
            ((Crossing.structure' an cr).action.F s).map f ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) s o).inv).f) X ▷
          S z ≫
        pushCuts S S' D hR hS z (dualRow hi lo (i.map (moveLabel s))) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) e') := by
  have hg : deg z = (s⁻¹)⁻¹ := by rw [hs, inv_inv]
  have hi' : (i.map (moveLabel s)).map (moveLabel s⁻¹) = i.map (moveLabel 1) := by
    rw [map_moveLabel_map_moveLabel, inv_mul_cancel]
  have ho' : (o.map (moveLabel s)).map (moveLabel s⁻¹) = o.map (moveLabel 1) := by
    rw [map_moveLabel_map_moveLabel, inv_mul_cancel]
  have h := pushCuts_slotsHom_rightMate an cr hR D hS hi lo hw0 hw z hg (i.map (moveLabel s))
    (o.map (moveLabel s))
    ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) s i).hom ≫
      ((Crossing.structure' an cr).action.F s).map f ≫
      (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) s o).inv) X
  have hf : ∀ (g : G) (eg : g = 1),
      ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g i).hom ≫
          ((Crossing.structure' an cr).action.F g).map f ≫
          (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g o).inv) =
        eqToHom (by rw [eg]) ≫
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) 1 i).hom ≫
            ((Crossing.structure' an cr).action.F 1).map f ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) 1 o).inv) ≫
          eqToHom (by rw [eg]) := by
    rintro _ rfl
    simp
  rw [rowMoveIso_map_mul, hf _ (inv_mul_cancel s)] at h
  let K := fun {I O : List (G × ι)}
      (φ : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) I ⟶
        rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) O)
      (E : (dualRow hi lo (o.map (moveLabel s))).map (shiftSlit deg z) = dualRow hi lo O)
      (E' : (dualRow hi lo (i.map (moveLabel s))).map (shiftSlit deg z) = dualRow hi lo I) =>
    letI := rowPairing hR an cr D hi lo hw0 I
    letI := rowPairing hR an cr D hi lo hw0 O
    letI := rowPairing hR an cr D hi lo hw0 (i.map (moveLabel s))
    letI := rowPairing hR an cr D hi lo hw0 (o.map (moveLabel s))
    pushCuts S S' D hR hS z (dualRow hi lo (o.map (moveLabel s))) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) E) ≫
        slotsHom R S S' (rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) I).1
          (slotsObj S S' R (dualRow hi lo I) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) O).1
          (slotsObj S S' R (dualRow hi lo O) (𝟙_ C)) φ.f) (X ⊗ S z) =
      slotsHom R S S' (rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (i.map (moveLabel s))).1
          (slotsObj S S' R (dualRow hi lo (i.map (moveLabel s))) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (o.map (moveLabel s))).1
          (slotsObj S S' R (dualRow hi lo (o.map (moveLabel s))) (𝟙_ C))
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) s i).hom ≫
            ((Crossing.structure' an cr).action.F s).map f ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) s o).inv).f) X ▷
          S z ≫
        pushCuts S S' D hR hS z (dualRow hi lo (i.map (moveLabel s))) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) E')
  have key : ∀ {I I' O O' : List (G × ι)} (hI : I = I') (hO : O = O')
      (ψ : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) I ⟶
        rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) O)
      (φ : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) I' ⟶
        rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) O')
      (_ : ψ = eqToHom (by rw [hI]) ≫ φ ≫ eqToHom (by rw [hO])) E E' E₁ E₁',
      K ψ E E' → K φ E₁ E₁' := by
    rintro _ _ _ _ rfl rfl ψ φ rfl E E' E₁ E₁' hK
    simpa using hK
  refine key hi' ho' _ _ ?_ (map_shiftSlit_dualRow hi lo z hg _)
    (map_shiftSlit_dualRow hi lo z hg _) e e' h
  simp

end FieldTheoryResults.CouponWeights

end

/-
Endomorphisms of unit objects acting on external products and composites of bimodule categories.
-/
import Canon.PrTensor.ExternalProduct
import Canon.Lemmas.BraidedDualizability.UnitEnd

/-!
# Endomorphisms of units acting on products and composites

* `BraidedDualizability.unitActLeft`: the action of an endomorphism of the unit object on a left
  module category; on external products and composites it acts on the factors.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

section Left

variable {C : Type*} [Category C] [MonoidalCategory C] {N : Type*} [Category N]
  [MonoidalLeftAction C N]

/-- The endomorphism of an object of a left module category by which an endomorphism of the
unit object of the acting category acts. -/
def unitActLeft (r : 𝟙_ C ⟶ 𝟙_ C) (n : N) : n ⟶ n :=
  (λₗ n).inv ≫ r ⊵ₗ n ≫ (λₗ n).hom

/-- The action of an endomorphism of the unit is natural. -/
@[reassoc]
theorem unitActLeft_naturality (r : 𝟙_ C ⟶ 𝟙_ C) {n n' : N} (f : n ⟶ n') :
    unitActLeft r n ≫ f = f ≫ unitActLeft r n' := by
  simp only [unitActLeft, Category.assoc]
  rw [MonoidalLeftAction.actionUnitIso_hom_naturality,
    ← MonoidalLeftAction.action_exchange_assoc,
    MonoidalLeftAction.actionUnitIso_inv_naturality_assoc]

/-- The identity of the unit acts as the identity. -/
theorem unitActLeft_id (n : N) : unitActLeft (𝟙 (𝟙_ C)) n = 𝟙 n := by
  simp [unitActLeft]

open Functor.LaxLeftLinear in
/-- A linear functor of left module categories commutes with the action. -/
theorem unitActLeft_map {N' : Type*} [Category N'] [MonoidalLeftAction C N'] (F : N ⥤ N')
    [F.LaxLeftLinear C] (r : 𝟙_ C ⟶ 𝟙_ C) (n : N) :
    F.map (unitActLeft r n) = unitActLeft r (F.obj n) := by
  rw [unitActLeft, unitActLeft, μₗ_unitality F n, μₗ_naturality_left_assoc,
    μₗ_unitality_inv_assoc, ← F.map_comp, ← F.map_comp]

end Left

section Right

variable {C : Type*} [Category C] [MonoidalCategory C] {N : Type*} [Category N]
  [MonoidalRightAction C N]

open Functor.LaxRightLinear in
/-- A linear functor of right module categories commutes with the action. -/
theorem unitActMul_map {N' : Type*} [Category N'] [MonoidalRightAction C N'] (F : N ⥤ N')
    [F.LaxRightLinear C] (r : 𝟙_ C ⟶ 𝟙_ C) (n : N) :
    F.map (unitActMul r n) = unitActMul r (F.obj n) := by
  rw [unitActMul, unitActMul, μᵣ_unitality F n, μᵣ_naturality_right_assoc,
    μᵣ_unitality_inv_assoc, ← F.map_comp, ← F.map_comp]

end Right

variable {k : Type u} [Field k]

section Cells

variable {A₁ A₂ A B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁} {N : BimodCatB A₂ B₂}
  {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B} {P : BimodCatB A B}

/-- On an external product a pair of endomorphisms of units acts from the left factorwise. -/
theorem unitActLeft_externalProduct (E : BimodCatB.ExternalProduct M N TA TB P)
    (a : 𝟙_ A₁.carrier ⟶ 𝟙_ A₁.carrier) (b : 𝟙_ A₂.carrier ⟶ 𝟙_ A₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    unitActLeft (unitEndMap TA.functor (Prod.mkHom a b)) ((E.functor.obj m).obj n) =
      (E.functor.map (unitActLeft a m)).app n ≫ (E.functor.obj m).map (unitActLeft b n) := by
  have hu := E.leftIso_unitality m n
  have hn := E.leftIso_naturality a b (𝟙 m) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id] at hn
  rw [← cancel_epi ((E.functor.map (λₗ[A₁.carrier] m).hom).app (𝟙_ A₂.carrier ⊙ₗ n) ≫
    (E.functor.obj m).map (λₗ[A₂.carrier] n).hom)]
  calc _ = (E.leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom ≫
        (TA.functor.map (Prod.mkHom a b) ⊵ₗ (E.functor.obj m).obj n) ≫
          (η TA.functor ⊵ₗ (E.functor.obj m).obj n) ≫ (λₗ ((E.functor.obj m).obj n)).hom := by
        rw [← hu]
        simp only [unitActLeft, Category.assoc, Iso.hom_inv_id_assoc]
        simp only [← MonoidalLeftAction.comp_actionHomLeft_assoc, unitEndMap,
          Functor.Monoidal.η_ε_assoc]
    _ = _ := by
        rw [← reassoc_of% hn, hu]
        simp only [unitActLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc,
          NatTrans.naturality_assoc]
        simp [← Functor.map_comp]

/-- On an external product a pair of endomorphisms of units acts from the right factorwise. -/
theorem unitActMul_externalProduct (E : BimodCatB.ExternalProduct M N TA TB P)
    (a : 𝟙_ B₁.carrier ⟶ 𝟙_ B₁.carrier) (b : 𝟙_ B₂.carrier ⟶ 𝟙_ B₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    unitActMul (unitEndMap TB.functor (Prod.mkHom a b)) ((E.functor.obj m).obj n) =
      (E.functor.map (unitActMul a m)).app n ≫ (E.functor.obj m).map (unitActMul b n) := by
  have hu := E.rightIso_unitality m n
  have hn := E.rightIso_naturality (𝟙 m) (𝟙 n) a b
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id] at hn
  rw [← cancel_epi ((E.functor.map (ρᵣ[B₁.carrier] m).hom).app (n ⊙ᵣ 𝟙_ B₂.carrier) ≫
    (E.functor.obj m).map (ρᵣ[B₂.carrier] n).hom)]
  calc _ = (E.rightIso m n (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).hom ≫
        ((E.functor.obj m).obj n ⊴ᵣ TB.functor.map (Prod.mkHom a b)) ≫
          ((E.functor.obj m).obj n ⊴ᵣ η TB.functor) ≫ (ρᵣ ((E.functor.obj m).obj n)).hom := by
        rw [← hu]
        simp only [unitActMul, Category.assoc, Iso.hom_inv_id_assoc]
        simp only [← MonoidalRightAction.actionHomRight_comp_assoc, unitEndMap,
          Functor.Monoidal.η_ε_assoc]
    _ = _ := by
        rw [← reassoc_of% hn, hu]
        simp only [unitActMul, Functor.map_comp, NatTrans.comp_app, Category.assoc,
          NatTrans.naturality_assoc]
        simp [← Functor.map_comp]

variable {X Y Z : TensCat k} {I : BimodCatB X Y} {J : BimodCatB Y Z} {Q : BimodCatB X Z}

/-- In a composite an endomorphism of the middle unit may act on either factor. -/
theorem composite_map_unitActMul (c : BimodCatB.Composite I J Q) (r : 𝟙_ Y.carrier ⟶ 𝟙_ Y.carrier)
    (i : I.carrier) (j : J.carrier) :
    (c.functor.functor.map (unitActMul r i)).app j =
      (c.functor.functor.obj i).map (unitActLeft r j) := by
  have hn := c.functor.balancing_naturality (𝟙 i) r (𝟙 j)
  simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hn
  rw [← cancel_epi ((c.functor.functor.map (ρᵣ[Y.carrier] i).hom).app j)]
  calc _ = (c.functor.functor.map (i ⊴ᵣ r)).app j ≫
        (c.functor.functor.map (ρᵣ[Y.carrier] i).hom).app j := by
        simp only [← NatTrans.comp_app, ← Functor.map_comp, unitActMul, Iso.hom_inv_id_assoc]
    _ = (c.functor.balancing i (𝟙_ Y.carrier) j).hom ≫ (c.functor.functor.obj i).map (r ⊵ₗ j) ≫
        (c.functor.functor.obj i).map (λₗ[Y.carrier] j).hom := by
        rw [← c.functor.triangle i j, reassoc_of% hn]
    _ = _ := by
        rw [← c.functor.triangle i j, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          unitActLeft, Iso.hom_inv_id_assoc]

/-- An endomorphism of the unit acts on a composite from the left through the first factor. -/
theorem unitActLeft_composite (c : BimodCatB.Composite I J Q) (r : 𝟙_ X.carrier ⟶ 𝟙_ X.carrier)
    (i : I.carrier) (j : J.carrier) :
    unitActLeft r ((c.functor.functor.obj i).obj j) =
      (c.functor.functor.map (unitActLeft r i)).app j :=
  (unitActLeft_map (c.functor.functor.flip.obj j) r i).symm

/-- An endomorphism of the unit acts on a composite from the right through the second factor. -/
theorem unitActMul_composite (c : BimodCatB.Composite I J Q) (r : 𝟙_ Z.carrier ⟶ 𝟙_ Z.carrier)
    (i : I.carrier) (j : J.carrier) :
    unitActMul r ((c.functor.functor.obj i).obj j) =
      (c.functor.functor.obj i).map (unitActMul r j) :=
  (unitActMul_map (c.functor.functor.obj i) r j).symm

end Cells

section Zero

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A B E : TensCat k}

/-- The zero endomorphism of the unit is central. -/
theorem isCentralUnitEnd_zero : IsCentralUnitEnd (0 : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) := fun x => by
  have := (A.isPrTensor.isCocontinuousBilinear_curriedTensor.2 x).1
  have := (A.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x).1
  have hl : (0 : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) ▷ x = 0 :=
    ((curriedTensor A.carrier).flip.obj x).map_zero _ _
  have hr : x ◁ (0 : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) = 0 :=
    ((curriedTensor A.carrier).obj x).map_zero _ _
  simp [unitLeftMul, unitRightMul, hl, hr]

/-- The zero endomorphism of the unit acts by zero from the left. -/
theorem unitActLeft_zero (M : BimodCatB A B) (m : M.carrier) :
    unitActLeft (0 : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) m = 0 := by
  have := (M.leftAction_bilinear.2 m).1
  have h : (0 : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) ⊵ₗ m = 0 :=
    ((MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj m).map_zero _ _
  simp [unitActLeft, h]

/-- The zero endomorphism of the unit acts by zero from the right. -/
theorem unitActMul_zero (M : BimodCatB A B) (m : M.carrier) :
    unitActMul (0 : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier) m = 0 := by
  have := (M.rightAction_bilinear.2 m).1
  have h : m ⊴ᵣ (0 : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier) = 0 :=
    ((MonoidalRightAction.curriedAction B.carrier M.carrier).flip.obj m).map_zero _ _
  simp [unitActMul, h]

/-- A product carries a zero in the first factor to zero. -/
theorem unitEndMap_zero_left (T : TensCat.Product A B E) :
    unitEndMap T.functor (Prod.mkHom 0 (𝟙 (𝟙_ B.carrier))) = 0 := by
  have := (T.isDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ B.carrier)).1
  have h : T.functor.map (Prod.mkHom (0 : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) (𝟙 (𝟙_ B.carrier))) =
      (0 : T.functor.obj (𝟙_ A.carrier, 𝟙_ B.carrier) ⟶ _) :=
    ((Functor.curry.obj T.functor).flip.obj (𝟙_ B.carrier)).map_zero _ _
  change ε T.functor ≫ T.functor.map _ ≫ η T.functor = 0
  rw [h, zero_comp, comp_zero]

/-- A product carries a zero in the second factor to zero. -/
theorem unitEndMap_zero_right (T : TensCat.Product A B E) :
    unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ A.carrier)) 0) = 0 := by
  have := (T.isDeligneKellyProduct.isCocontinuousBilinear.1 (𝟙_ A.carrier)).1
  have h : T.functor.map (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (0 : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier)) =
      (0 : T.functor.obj (𝟙_ A.carrier, 𝟙_ B.carrier) ⟶ _) :=
    ((Functor.curry.obj T.functor).obj (𝟙_ A.carrier)).map_zero _ _
  change ε T.functor ≫ T.functor.map _ ≫ η T.functor = 0
  rw [h, zero_comp, comp_zero]

end Zero

end BraidedDualizability

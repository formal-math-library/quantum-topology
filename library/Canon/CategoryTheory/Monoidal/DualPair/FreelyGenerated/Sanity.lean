import Canon.CategoryTheory.Monoidal.DualPair.FreelyGenerated

open CategoryTheory MonoidalCategory
open CategoryTheory.SymmetricCategory

universe v u

namespace FreelyGeneratedSanity

section Squares

variable {C : Type u} [Category.{v} C]

theorem comp_sq {X Y Z X' Y' Z' : C} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'}
    {i : X ⟶ X'} {j : Y ⟶ Y'} {k : Z ⟶ Z'} (h₁ : a ≫ j = i ≫ a') (h₂ : b ≫ k = j ≫ b') :
    (a ≫ b) ≫ k = i ≫ (a' ≫ b') := by
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

variable [MonoidalCategory C]

theorem whiskerLeft_sq {A A' Y Z Y' Z' : C} (i : A ⟶ A') {b : Y ⟶ Z} {b' : Y' ⟶ Z'}
    {j : Y ⟶ Y'} {k : Z ⟶ Z'} (h : b ≫ k = j ≫ b') :
    (A ◁ b) ≫ (i ⊗ₘ k) = (i ⊗ₘ j) ≫ (A' ◁ b') := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, h]

theorem whiskerRight_sq {X Y X' Y' D D' : C} {a : X ⟶ Y} {a' : X' ⟶ Y'} {i : X ⟶ X'}
    {j : Y ⟶ Y'} (h : a ≫ j = i ≫ a') (k : D ⟶ D') :
    (a ▷ D) ≫ (j ⊗ₘ k) = (i ⊗ₘ k) ≫ (a' ▷ D') := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, h]

theorem tensor_sq {X Y X' Y' U V U' V' : C} {a : X ⟶ Y} {a' : X' ⟶ Y'} {i : X ⟶ X'}
    {j : Y ⟶ Y'} {b : U ⟶ V} {b' : U' ⟶ V'} {k : U ⟶ U'} {l : V ⟶ V'}
    (h₁ : a ≫ j = i ≫ a') (h₂ : b ≫ l = k ≫ b') :
    (a ⊗ₘ b) ≫ (j ⊗ₘ l) = (i ⊗ₘ k) ≫ (a' ⊗ₘ b') := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁, h₂]

theorem associator_sq {X Y Z X' Y' Z' : C} (i : X ⟶ X') (j : Y ⟶ Y') (k : Z ⟶ Z') :
    (α_ X Y Z).hom ≫ (i ⊗ₘ (j ⊗ₘ k)) = ((i ⊗ₘ j) ⊗ₘ k) ≫ (α_ X' Y' Z').hom :=
  (associator_naturality i j k).symm

theorem associator_inv_sq {X Y Z X' Y' Z' : C} (i : X ⟶ X') (j : Y ⟶ Y') (k : Z ⟶ Z') :
    (α_ X Y Z).inv ≫ ((i ⊗ₘ j) ⊗ₘ k) = (i ⊗ₘ (j ⊗ₘ k)) ≫ (α_ X' Y' Z').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact associator_naturality i j k

theorem leftUnitor_sq {X Y : C} (i : X ⟶ Y) :
    (λ_ X).hom ≫ i = (𝟙 (𝟙_ C) ⊗ₘ i) ≫ (λ_ Y).hom := by
  rw [id_tensorHom, leftUnitor_naturality]

theorem leftUnitor_inv_sq {X Y : C} (i : X ⟶ Y) :
    (λ_ X).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ i) = i ≫ (λ_ Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (leftUnitor_sq i).symm

theorem rightUnitor_sq {X Y : C} (i : X ⟶ Y) :
    (ρ_ X).hom ≫ i = (i ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom := by
  rw [tensorHom_id, rightUnitor_naturality]

theorem rightUnitor_inv_sq {X Y : C} (i : X ⟶ Y) :
    (ρ_ X).inv ≫ (i ⊗ₘ 𝟙 (𝟙_ C)) = i ≫ (ρ_ Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (rightUnitor_sq i).symm

theorem id_sq_hom {X Y Z : C} (f : X ⊗ Y ⟶ Z) : f ≫ 𝟙 Z = (𝟙 X ⊗ₘ 𝟙 Y) ≫ f := by
  rw [Category.comp_id, id_tensorHom_id, Category.id_comp]

theorem id_sq_inv {X Y Z : C} (f : Z ⟶ X ⊗ Y) : f ≫ (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 Z ≫ f := by
  rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

theorem braiding_sq (br : BraidedCategory C) {X Y X' Y' : C} (i : X ⟶ X') (j : Y ⟶ Y') :
    (br.braiding X Y).hom ≫ (j ⊗ₘ i) = (i ⊗ₘ j) ≫ (br.braiding X' Y').hom := by
  let this : BraidedCategory C := br
  exact (BraidedCategory.braiding_naturality i j).symm

theorem braiding_inv_sq (br : BraidedCategory C) {X Y X' Y' : C} (i : X ⟶ X') (j : Y ⟶ Y') :
    (br.braiding X Y).inv ≫ (i ⊗ₘ j) = (j ⊗ₘ i) ≫ (br.braiding X' Y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (braiding_sq br i j).symm

end Squares

open FreeDualPair

/-- The comparison of a word of `FreeDualPair φ` with its interpretation in `FreeDualPair φ` by
the generating dual pair: the identity on the letters and on `I`, the tensor product of the
comparisons on `w₁ ⊗ w₂`. -/
def interpIso (φ : Flavour) : (A : FreeMonoidalCategory Letter) →
    (interpWord (dualPair φ) A ≅ (A : FreeDualPair φ))
  | .of .x => Iso.refl _
  | .of .y => Iso.refl _
  | .unit => Iso.refl _
  | .tensor A B => tensorIso (interpIso φ A) (interpIso φ B)

/-- The comparison is natural: the interpretation of an expression by the generating dual pair
is the class of the expression, across `interpIso`. -/
theorem interpExpr_comp_interpIso {φ : Flavour} {A B : FreeMonoidalCategory Letter}
    (e : Expr φ A B) :
    interpExpr (dualPair φ) (fun h ↦ braidedCategory h) e ≫ (interpIso φ B).hom =
      (interpIso φ A).hom ≫ (⟦e⟧ : @Quiver.Hom (FreeDualPair φ) _ A B) := by
  induction e with
  | id A => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | α_hom A B D =>
    exact associator_sq (interpIso φ A).hom (interpIso φ B).hom (interpIso φ D).hom
  | α_inv A B D =>
    exact associator_inv_sq (interpIso φ A).hom (interpIso φ B).hom (interpIso φ D).hom
  | l_hom A => exact leftUnitor_sq (interpIso φ A).hom
  | l_inv A => exact leftUnitor_inv_sq (interpIso φ A).hom
  | ρ_hom A => exact rightUnitor_sq (interpIso φ A).hom
  | ρ_inv A => exact rightUnitor_inv_sq (interpIso φ A).hom
  | ev => exact id_sq_hom _
  | coev => exact id_sq_inv _
  | β_hom h A B => exact braiding_sq (braidedCategory h) (interpIso φ A).hom (interpIso φ B).hom
  | β_inv h A B =>
    exact braiding_inv_sq (braidedCategory h) (interpIso φ A).hom (interpIso φ B).hom
  | comp f g ih₁ ih₂ => exact comp_sq ih₁ ih₂
  | whiskerLeft A f ih => exact whiskerLeft_sq (interpIso φ A).hom ih
  | whiskerRight f D ih => exact whiskerRight_sq ih (interpIso φ D).hom
  | tensor f g ih₁ ih₂ => exact tensor_sq ih₁ ih₂

/-- The functor induced by the generating dual pair of `FreeDualPair φ` is isomorphic to the
identity functor. -/
def inducedIso (φ : Flavour) :
    interpFunctor (dualPair φ) (fun h ↦ braidedCategory h)
        (fun h hs X Y ↦ Quot.sound (.symmetry h hs X Y)) ≅ 𝟭 (FreeDualPair φ) :=
  NatIso.ofComponents (fun A ↦ interpIso φ A) (by
    rintro A B ⟨e⟩
    exact interpExpr_comp_interpIso e)

/-- The standard example: `Fsd = FreeDualPair .symmetric` is freely generated by its generating
dual pair `(X, Y, e, c)`: the functor induced by the generating pair is isomorphic to the
identity. The category is not degenerate (it has the non-identity braiding of `X` with itself
among its morphisms), but the example is the tautological one.
Catalogue: qt-con-generators-and-relations-for-the-oriented-1-dimensional-bord. -/
theorem isFreelyGeneratedByDualPair_freeDualPair :
    IsFreelyGeneratedByDualPair (FreeDualPair.dualPair .symmetric) := by
  have e : (FreeDualPair.dualPair .symmetric).inducedSymmetricFunctor ≅
      𝟭 (FreeDualPair .symmetric) := inducedIso .symmetric
  exact Functor.isEquivalence_of_iso e.symm

section Consequences

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {P : DualPair C}

/-- What the predicate contains: the functor induced by `P` is an equivalence of categories,
and it takes the letter `X` to `P.left` and the letter `Y` to `P.right` (by definition). Fails
if the clause "is an equivalence" is dropped, or weakened to "fully faithful" or to a
surjectivity condition alone.
Catalogue: qt-con-generators-and-relations-for-the-oriented-1-dimensional-bord. -/
theorem isEquivalence_of_isFreelyGeneratedByDualPair (h : IsFreelyGeneratedByDualPair P) :
    P.inducedSymmetricFunctor.IsEquivalence ∧
      P.inducedSymmetricFunctor.obj (FreeDualPair.dualPair .symmetric).left = P.left ∧
      P.inducedSymmetricFunctor.obj (FreeDualPair.dualPair .symmetric).right = P.right :=
  ⟨h, rfl, rfl⟩

/-- Every object of a category freely generated by a dual pair is isomorphic to the image of a
word in the two letters (the induced functor is essentially surjective). Fails if the functor
is only asked to be fully faithful.
Catalogue: qt-con-generators-and-relations-for-the-oriented-1-dimensional-bord. -/
theorem exists_iso_of_isFreelyGeneratedByDualPair (h : IsFreelyGeneratedByDualPair P) (Y : C) :
    ∃ w : FreeDualPair .symmetric, Nonempty (P.inducedSymmetricFunctor.obj w ≅ Y) := by
  have : P.inducedSymmetricFunctor.IsEquivalence := h
  exact ⟨P.inducedSymmetricFunctor.objPreimage Y,
    ⟨P.inducedSymmetricFunctor.objObjPreimageIso Y⟩⟩

/-- The balance `#X − #Y` of a binary word. -/
def balance : FreeMonoidalCategory Letter → ℤ
  | .of .x => 1
  | .of .y => -1
  | .unit => 0
  | .tensor A B => balance A + balance B

/-- Every generating expression preserves the balance. -/
theorem balance_eq_of_expr {φ : Flavour} {A B : FreeMonoidalCategory Letter} (f : Expr φ A B) :
    balance A = balance B := by
  induction f <;> (try simp only [balance] at *) <;> omega

/-- Degenerate case: a degenerate category is not freely generated by a dual pair. The first
object of a freely generating dual pair is not isomorphic to the unit, as the letter `X` is not
isomorphic to `I` in `Fsd` (their balances are `1` and `0`) and an equivalence reflects
isomorphisms.
Catalogue: qt-con-generators-and-relations-for-the-oriented-1-dimensional-bord. -/
theorem isEmpty_iso_unit_of_isFreelyGeneratedByDualPair (h : IsFreelyGeneratedByDualPair P) :
    IsEmpty (P.left ≅ 𝟙_ C) := by
  refine ⟨fun i ↦ ?_⟩
  have : P.inducedSymmetricFunctor.IsEquivalence := h
  let j : (FreeDualPair.dualPair .symmetric).left ≅ 𝟙_ (FreeDualPair .symmetric) :=
    P.inducedSymmetricFunctor.preimageIso i
  obtain ⟨e, -⟩ := Quotient.exists_rep j.hom
  have hb : balance (FreeMonoidalCategory.of Letter.x) = balance FreeMonoidalCategory.unit :=
    balance_eq_of_expr e
  simp [balance] at hb

end Consequences

end FreelyGeneratedSanity


import Canon.Lemmas.CategoryTheory.KaroubiRigid
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.DrinfeldCenter.Pivotal
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# The pivotal structure of the Karoubi envelope

Let `C` be a right rigid monoidal category in which every chosen right dual `Xᘁ` is also a left
dual of `X`, by a family of exact pairings for which the two mates of every morphism agree and
which is compatible with the tensor product.  Such a family is a pivotal structure on `C`
(`CategoryTheory.PivotalCategoryB.ofMatesAgree`), and it gives one on the Karoubi envelope of
`C`: the right dual of `(X, p)` is `(Xᘁ, pᘁ)`, and the pairings of `X` cut down by the
idempotents make it a left dual as well.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.ofMatesAgree`: the pivotal structure of a family of
  left-duality pairings for which mates agree; its traces are the traces of
  `Canon.Lemmas.Pivotal.Trace` for the two-sided duals.
* `CategoryTheory.Idempotents.Karoubi.IsCutPairing`: an exact pairing of `(X, p)` and
  `(X', p')` in the Karoubi envelope is cut from an exact pairing of `X` and `X'`.  Mates and
  traces for such pairings are those of the underlying morphisms
  (`IsCutPairing.rightMate_f`, `IsCutPairing.leftMate_f`, `IsCutPairing.rightTrace_f`,
  `IsCutPairing.leftTrace_f`), and the tensor product of two such pairings is again one
  (`IsCutPairing.tensor`).
* `CategoryTheory.Idempotents.Karoubi.cutPairing`: the pairing of `(X, p)` and `(X', p')` cut
  from a pairing of `X` and `X'`, when `p'` is the mate of `p`.
* `CategoryTheory.Idempotents.Karoubi.pivotalOfMatesAgree`: the pivotal structure of the Karoubi
  envelope, with `rightTrace_pivotalOfMatesAgree_f` and `leftTrace_pivotalOfMatesAgree_f`: its
  traces are those of `C` on the underlying endomorphisms.
-/

open CategoryTheory MonoidalCategory Pivotal CenterInduction

universe v u

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section LeftRight

variable (X X' Y Y' : C) [ExactPairing X' X] [ExactPairing Y' Y]

/-- The right mate, for the pairings `(Y', Y)` and `(X', X)`, of the left mate of a morphism
is the morphism. -/
theorem rightMate_leftMate (f : X ⟶ Y) :
    rightMate Y' Y X' X (leftMate X X' Y Y' f) = f :=
  (eq_rightMate_of_coevaluation Y' Y X' X (leftMate X X' Y Y' f) f
    (coevaluation_leftMate X X' Y Y' f).symm).symm

/-- The left mate of the right mate, for the pairings `(Y', Y)` and `(X', X)`, of a morphism
is the morphism. -/
theorem leftMate_rightMate (g : Y' ⟶ X') :
    leftMate X X' Y Y' (rightMate Y' Y X' X g) = g :=
  (eq_leftMate_of_coevaluation X X' Y Y' (rightMate Y' Y X' X g) g
    (coevaluation_rightMate Y' Y X' X g).symm).symm

end LeftRight

section Unitor

variable (X X' : C) [ExactPairing X' X]

/-- The left mate of a right unitor, for the tensor pairing with the unit object, is an
inverse left unitor. -/
theorem leftMate_rightUnitor_hom :
    leftMate (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') X X' (ρ_ X).hom = (λ_ X').inv := by
  symm
  apply eq_leftMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

end Unitor

/-- The two mates of a right unitor agree, for the tensor pairings with the unit object. -/
theorem matesAgree_rightUnitor_hom (X X' : C) [ExactPairing X X'] [ExactPairing X' X] :
    MatesAgree (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') X X' (ρ_ X).hom := by
  dsimp only [MatesAgree]
  rw [rightMate_rightUnitor_hom, leftMate_rightUnitor_hom]

end CenterInduction

namespace CategoryTheory

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coevaluation of a tensor product of exact pairings, with the associators and the
unitor written out. -/
theorem ExactPairing.tensor_coevaluation_eq_comp {X₁ X₂ Y₁ Y₂ : C}
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ≫ (ρ_ X₁).inv ▷ Y₁ ≫ (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ≫
      (α_ X₁ X₂ Y₂).inv ▷ Y₁ ≫ (α_ (X₁ ⊗ X₂) Y₂ Y₁).hom := by
  rw [ExactPairing.tensor_coevaluation]
  monoidal

end Tensor

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section

variable (p : ∀ X : C, ExactPairing (Xᘁ : C) X)

/-- If the two mates of every morphism agree, for the chosen right duals and a family of
left-duality pairings on them, every morphism slides through the evaluations of the family as
its right mate. -/
theorem whiskerRight_comp_evaluation_of_matesAgree
    (h₁ : ∀ {X Y : C} (f : X ⟶ Y),
      @MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (p X) _ (p Y) f)
    {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Yᘁ : C) Y (p Y) =
      X ◁ fᘁ ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (p X) := by
  rw [← @leftMate_evaluation C _ _ X (Xᘁ : C) Y (Yᘁ : C) (p X) (p Y) f, ← h₁ f]
  rfl

/-- If the two mates of the identity of a tensor product agree, between its chosen dual and
the tensor product of the duals, the pairing of the family on the tensor product is the tensor
product of the pairings. -/
theorem whiskerLeft_rightDualTensorIso_inv_comp_evaluation_of_matesAgree
    (h₂ : ∀ X Y : C, @MatesAgree C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) _
      (p (X ⊗ Y)) _ (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X))
      (𝟙 (X ⊗ Y)))
    (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (p (X ⊗ Y)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)) := by
  have h' := @leftMate_evaluation C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
    ((Yᘁ : C) ⊗ (Xᘁ : C)) (p (X ⊗ Y))
    (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)) (𝟙 (X ⊗ Y))
  rw [id_whiskerRight, Category.id_comp] at h'
  rw [← h', ← h₂ X Y]
  rfl

variable (h₁ : ∀ {X Y : C} (f : X ⟶ Y),
    @MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (p X) _ (p Y) f)
  (h₂ : ∀ X Y : C, @MatesAgree C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) _
    (p (X ⊗ Y)) _ (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X))
    (𝟙 (X ⊗ Y)))

/-- A pivotal structure from left-duality pairings on the chosen right duals for which the two
mates of every morphism agree, and for which the two mates of the identity of a tensor product
agree between its chosen dual and the tensor product of the duals.  It is a definition, not an
instance. -/
@[instance_reducible]
def ofMatesAgree : PivotalCategoryB C :=
  ofLeftDualPairings p (whiskerRight_comp_evaluation_of_matesAgree p h₁)
    (whiskerLeft_rightDualTensorIso_inv_comp_evaluation_of_matesAgree p h₂)

/-- The right trace for the pivotal structure of a family of left-duality pairings is the
right trace for the two-sided duals. -/
theorem rightTrace_ofMatesAgree {X : C} (f : X ⟶ X) :
    @rightTrace C _ _ _ (ofMatesAgree p h₁ h₂) X f =
      @Pivotal.rightTrace C _ _ X (Xᘁ : C) _ (p X) f :=
  rightTrace_ofLeftDualPairings p (whiskerRight_comp_evaluation_of_matesAgree p h₁)
    (whiskerLeft_rightDualTensorIso_inv_comp_evaluation_of_matesAgree p h₂) f

/-- The left trace for the pivotal structure of a family of left-duality pairings is the
left trace for the two-sided duals. -/
theorem leftTrace_ofMatesAgree {X : C} (f : X ⟶ X) :
    @leftTrace C _ _ _ (ofMatesAgree p h₁ h₂) X f =
      @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (p X) f :=
  leftTrace_ofLeftDualPairings p (whiskerRight_comp_evaluation_of_matesAgree p h₁)
    (whiskerLeft_rightDualTensorIso_inv_comp_evaluation_of_matesAgree p h₂) f

end

end PivotalCategoryB

namespace Idempotents.Karoubi

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Pushing idempotents through the coevaluation of a tensor product of pairings. -/
theorem coevaluation_tensor_cut {X X' Y Y' : C} (p : X ⟶ X) (p' : X' ⟶ X') (q : Y ⟶ Y)
    (q' : Y' ⟶ Y') (hp : p ≫ p = p) (hp' : p' ≫ p' = p') (hq : q ≫ q = q) (hq' : q' ≫ q' = q')
    (η₁ : 𝟙_ C ⟶ X ⊗ X') (η₂ : 𝟙_ C ⟶ Y ⊗ Y') :
    (η₁ ≫ (p ⊗ₘ p')) ≫ ((p ≫ (ρ_ X).inv) ⊗ₘ p') ≫ ((p ⊗ₘ (η₂ ≫ (q ⊗ₘ q'))) ⊗ₘ p') ≫
        (((p ⊗ₘ (q ⊗ₘ q')) ≫ (α_ X Y Y').inv) ⊗ₘ p') ≫
          ((((p ⊗ₘ q) ⊗ₘ q') ⊗ₘ p') ≫ (α_ (X ⊗ Y) Y' X').hom) =
      (η₁ ≫ (ρ_ X).inv ▷ X' ≫ (X ◁ η₂) ▷ X' ≫ (α_ X Y Y').inv ▷ X' ≫
        (α_ (X ⊗ Y) Y' X').hom) ≫ ((p ⊗ₘ q) ⊗ₘ (q' ⊗ₘ p')) := by
  have hA : (p ⊗ₘ (η₂ ≫ (q ⊗ₘ q'))) ≫ (p ⊗ₘ (q ⊗ₘ q')) = p ⊗ₘ (η₂ ≫ (q ⊗ₘ q')) := by
    rw [tensorHom_comp_tensorHom, hp, Category.assoc, tensorHom_comp_tensorHom, hq, hq']
  have hB : p ≫ (ρ_ X).inv ≫ (p ⊗ₘ (η₂ ≫ (q ⊗ₘ q'))) =
      (ρ_ X).inv ≫ X ◁ η₂ ≫ (p ⊗ₘ (q ⊗ₘ q')) := by
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, hp,
      Category.id_comp, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h1 : p ≫ p ≫ (ρ_ X).inv ≫ (p ⊗ₘ (η₂ ≫ (q ⊗ₘ q'))) ≫ (p ⊗ₘ (q ⊗ₘ q')) ≫
      (α_ X Y Y').inv ≫ ((p ⊗ₘ q) ⊗ₘ q') =
      ((ρ_ X).inv ≫ X ◁ η₂ ≫ (α_ X Y Y').inv) ≫ ((p ⊗ₘ q) ⊗ₘ q') := by
    rw [reassoc_of% hp, reassoc_of% hA, reassoc_of% hB, associator_inv_naturality_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp, hq, hq']
    simp only [Category.assoc]
  have hC : (((ρ_ X).inv ≫ X ◁ η₂ ≫ (α_ X Y Y').inv) ≫ ((p ⊗ₘ q) ⊗ₘ q')) ⊗ₘ p' =
      ((ρ_ X).inv ≫ X ◁ η₂ ≫ (α_ X Y Y').inv) ▷ X' ≫ (((p ⊗ₘ q) ⊗ₘ q') ⊗ₘ p') := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  calc
    _ = η₁ ≫ ((p ≫ p ≫ (ρ_ X).inv ≫ (p ⊗ₘ (η₂ ≫ (q ⊗ₘ q'))) ≫ (p ⊗ₘ (q ⊗ₘ q')) ≫
          (α_ X Y Y').inv ≫ ((p ⊗ₘ q) ⊗ₘ q')) ⊗ₘ p') ≫ (α_ (X ⊗ Y) Y' X').hom := by
      simp only [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, hp']
    _ = _ := by
      rw [h1, hC, Category.assoc, associator_naturality]
      simp only [comp_whiskerRight, Category.assoc]

/-- Pushing idempotents through the evaluation of a tensor product of pairings. -/
theorem evaluation_tensor_cut {X X' Y Y' : C} (p : X ⟶ X) (p' : X' ⟶ X') (q : Y ⟶ Y) (q' : Y' ⟶ Y')
    (hp : p ≫ p = p) (hp' : p' ≫ p' = p') (hq : q ≫ q = q) (hq' : q' ≫ q' = q')
    (ε₁ : X' ⊗ X ⟶ 𝟙_ C) (ε₂ : Y' ⊗ Y ⟶ 𝟙_ C) :
    (((q' ⊗ₘ p') ⊗ₘ (p ⊗ₘ q)) ≫ (α_ Y' X' (X ⊗ Y)).hom) ≫
        (q' ⊗ₘ ((p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv)) ≫
          (q' ⊗ₘ (((p' ⊗ₘ p) ≫ ε₁) ⊗ₘ q)) ≫ (q' ⊗ₘ ((𝟙_ C ◁ q) ≫ (λ_ Y).hom)) ≫
            ((q' ⊗ₘ q) ≫ ε₂) =
      ((q' ⊗ₘ p') ⊗ₘ (p ⊗ₘ q)) ≫ (α_ Y' X' (X ⊗ Y)).hom ≫ Y' ◁ (α_ X' X Y).inv ≫
        Y' ◁ (ε₁ ▷ Y) ≫ Y' ◁ (λ_ Y).hom ≫ ε₂ := by
  have h1 : ((p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv) ≫ (((p' ⊗ₘ p) ≫ ε₁) ⊗ₘ q) ≫
      ((𝟙_ C ◁ q) ≫ (λ_ Y).hom) ≫ q =
      (p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv ≫ ε₁ ▷ Y ≫ (λ_ Y).hom := by
    rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whiskerLeft_comp_assoc, hq,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, hq,
      associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      ← Category.assoc (p' ⊗ₘ p), tensorHom_comp_tensorHom, hp', hp, hq,
      associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
  calc
    _ = ((q' ⊗ₘ p') ⊗ₘ (p ⊗ₘ q)) ≫ (α_ Y' X' (X ⊗ Y)).hom ≫
          (q' ⊗ₘ (((p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv) ≫ (((p' ⊗ₘ p) ≫ ε₁) ⊗ₘ q) ≫
            ((𝟙_ C ◁ q) ≫ (λ_ Y).hom) ≫ q)) ≫ ε₂ := by
      simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hq']
    _ = ((q' ⊗ₘ p') ⊗ₘ (p ⊗ₘ q)) ≫ (α_ Y' X' (X ⊗ Y)).hom ≫
          (q' ⊗ₘ (p' ⊗ₘ (p ⊗ₘ q))) ≫ Y' ◁ ((α_ X' X Y).inv ≫ ε₁ ▷ Y ≫ (λ_ Y).hom) ≫ ε₂ := by
      rw [h1, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = _ := by
      rw [← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hq', hp', hp, hq]
      simp only [whiskerLeft_comp, Category.assoc]

/-- An exact pairing of two objects `(X, p)` and `(X', p')` of the Karoubi envelope is cut from
an exact pairing of `X` and `X'` when `p'` is the mate of `p` and the coevaluation and the
evaluation are those of `X` and `X'` cut down by the idempotents. -/
structure IsCutPairing (P P' : Karoubi C) [ExactPairing P P'] [ExactPairing P.X P'.X] :
    Prop where
  /-- The coevaluation is the coevaluation of the underlying objects cut down. -/
  coevaluation_f : (η_ P P').f = η_ P.X P'.X ≫ (P.p ⊗ₘ P'.p)
  /-- The evaluation is the evaluation of the underlying objects cut down. -/
  evaluation_f : (ε_ P P').f = (P'.p ⊗ₘ P.p) ≫ ε_ P.X P'.X
  /-- The second idempotent is the mate of the first. -/
  mate : P'.p = rightMate P.X P'.X P.X P'.X P.p

namespace IsCutPairing

section Right

variable {P P' Q Q' : Karoubi C} [ExactPairing P P'] [ExactPairing P.X P'.X]
  [ExactPairing Q Q'] [ExactPairing Q.X Q'.X]

/-- The coevaluation of the underlying objects absorbs the second idempotent into the
first. -/
theorem coevaluation_comp_whiskerLeft (hP : IsCutPairing P P') :
    η_ P.X P'.X ≫ P.X ◁ P'.p = η_ P.X P'.X ≫ P.p ▷ P'.X := by
  rw [hP.mate, coevaluation_rightMate]

/-- The mate of a morphism of the Karoubi envelope, for pairings cut from pairings of the
underlying objects, is the mate of the underlying morphism. -/
theorem rightMate_f (hP : IsCutPairing P P') (hQ : IsCutPairing Q Q') (f : P ⟶ Q) :
    (rightMate P P' Q Q' f).f = rightMate P.X P'.X Q.X Q'.X f.f := by
  have hc : Q'.p ≫ rightMate P.X P'.X Q.X Q'.X f.f ≫ P'.p =
      rightMate P.X P'.X Q.X Q'.X f.f := by
    rw [hP.mate, hQ.mate, ← CenterInduction.rightMate_comp, ← CenterInduction.rightMate_comp,
      Category.assoc, f.comm]
  have h1 : Q'.p ≫ rightMate P.X P'.X Q.X Q'.X f.f = rightMate P.X P'.X Q.X Q'.X f.f := by
    rw [hQ.mate, ← CenterInduction.rightMate_comp, comp_p]
  have key : (η_ Q.X Q'.X ≫ (Q.p ⊗ₘ Q'.p)) ≫ (Q.p ⊗ₘ rightMate P.X P'.X Q.X Q'.X f.f) =
      (η_ P.X P'.X ≫ (P.p ⊗ₘ P'.p)) ≫ (f.f ⊗ₘ P'.p) := by
    rw [Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Q.idem, P'.idem, h1, p_comp,
      tensorHom_def', ← Category.assoc, coevaluation_rightMate, Category.assoc,
      ← comp_whiskerRight, comp_p, tensorHom_def', ← Category.assoc,
      hP.coevaluation_comp_whiskerLeft, Category.assoc, ← comp_whiskerRight, p_comp]
  have hg : (⟨rightMate P.X P'.X Q.X Q'.X f.f, hc⟩ : Q' ⟶ P') = rightMate P P' Q Q' f := by
    refine eq_rightMate_of_coevaluation P P' Q Q' f _ (Hom.ext ?_)
    change (η_ Q Q').f ≫ (Q.p ⊗ₘ rightMate P.X P'.X Q.X Q'.X f.f) =
      (η_ P P').f ≫ (f.f ⊗ₘ P'.p)
    rw [hQ.coevaluation_f, hP.coevaluation_f]
    exact key
  rw [← hg]

end Right

section Left

variable {P P' Q Q' : Karoubi C} [ExactPairing P' P] [ExactPairing P'.X P.X]
  [ExactPairing Q' Q] [ExactPairing Q'.X Q.X]

/-- For a pairing `(P', P)` cut from a pairing of the underlying objects, the first idempotent
is the left mate of the second. -/
theorem eq_leftMate (hP : IsCutPairing P' P) : P'.p = leftMate P.X P'.X P.X P'.X P.p := by
  rw [hP.mate, leftMate_rightMate]

/-- The coevaluation `𝟙 ⟶ X' ⊗ X` of the underlying objects absorbs the first idempotent into
the second. -/
theorem coevaluation_comp_whiskerRight (hP : IsCutPairing P' P) :
    η_ P'.X P.X ≫ P'.p ▷ P.X = η_ P'.X P.X ≫ P'.X ◁ P.p := by
  rw [hP.mate, coevaluation_rightMate]

/-- The left mate of a morphism of the Karoubi envelope, for pairings cut from pairings of the
underlying objects, is the left mate of the underlying morphism. -/
theorem leftMate_f (hP : IsCutPairing P' P) (hQ : IsCutPairing Q' Q) (f : P ⟶ Q) :
    (leftMate P P' Q Q' f).f = leftMate P.X P'.X Q.X Q'.X f.f := by
  have hc : Q'.p ≫ leftMate P.X P'.X Q.X Q'.X f.f ≫ P'.p =
      leftMate P.X P'.X Q.X Q'.X f.f := by
    rw [hP.eq_leftMate, hQ.eq_leftMate, ← leftMate_comp, ← leftMate_comp, Category.assoc,
      f.comm]
  have h1 : Q'.p ≫ leftMate P.X P'.X Q.X Q'.X f.f = leftMate P.X P'.X Q.X Q'.X f.f := by
    rw [hQ.eq_leftMate, ← leftMate_comp, comp_p]
  have key : (η_ Q'.X Q.X ≫ (Q'.p ⊗ₘ Q.p)) ≫ (leftMate P.X P'.X Q.X Q'.X f.f ⊗ₘ Q.p) =
      (η_ P'.X P.X ≫ (P'.p ⊗ₘ P.p)) ≫ (P'.p ⊗ₘ f.f) := by
    rw [Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Q.idem, P'.idem, h1, p_comp,
      tensorHom_def, ← Category.assoc, coevaluation_leftMate, Category.assoc,
      ← whiskerLeft_comp, comp_p, tensorHom_def, ← Category.assoc,
      hP.coevaluation_comp_whiskerRight, Category.assoc, ← whiskerLeft_comp, p_comp]
  have hg : (⟨leftMate P.X P'.X Q.X Q'.X f.f, hc⟩ : Q' ⟶ P') = leftMate P P' Q Q' f := by
    refine eq_leftMate_of_coevaluation P P' Q Q' f _ (Hom.ext ?_)
    change (η_ Q' Q).f ≫ (leftMate P.X P'.X Q.X Q'.X f.f ⊗ₘ Q.p) =
      (η_ P' P).f ≫ (P'.p ⊗ₘ f.f)
    rw [hQ.coevaluation_f, hP.coevaluation_f]
    exact key
  rw [← hg]

end Left

section TwoSided

variable {P P' Q Q' : Karoubi C} [ExactPairing P P'] [ExactPairing P.X P'.X]
  [ExactPairing P' P] [ExactPairing P'.X P.X] [ExactPairing Q Q'] [ExactPairing Q.X Q'.X]
  [ExactPairing Q' Q] [ExactPairing Q'.X Q.X]

/-- The two mates of a morphism of the Karoubi envelope agree, for two-sided duals cut from
two-sided duals of the underlying objects, when the two mates of the underlying morphism
agree. -/
theorem matesAgree (hP : IsCutPairing P P') (hP' : IsCutPairing P' P) (hQ : IsCutPairing Q Q')
    (hQ' : IsCutPairing Q' Q) (f : P ⟶ Q) (hf : MatesAgree P.X P'.X Q.X Q'.X f.f) :
    MatesAgree P P' Q Q' f := by
  dsimp only [MatesAgree] at hf ⊢
  apply Hom.ext
  rw [hP.rightMate_f hQ, hP'.leftMate_f hQ', hf]

/-- The right trace of an endomorphism of the Karoubi envelope, for a two-sided dual cut from a
two-sided dual of the underlying object, is the right trace of the underlying endomorphism. -/
theorem rightTrace_f (hP : IsCutPairing P P') (hP' : IsCutPairing P' P) (f : P ⟶ P) :
    (rightTrace P P' f).f = rightTrace P.X P'.X f.f := by
  have key : (η_ P.X P'.X ≫ (P.p ⊗ₘ P'.p)) ≫ (f.f ⊗ₘ P'.p) ≫ (P.p ⊗ₘ P'.p) ≫ ε_ P'.X P.X =
      η_ P.X P'.X ≫ f.f ▷ P'.X ≫ ε_ P'.X P.X := by
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, P'.idem,
      P'.idem, p_comp, comp_p, tensorHom_def', ← Category.assoc, ← Category.assoc,
      hP.coevaluation_comp_whiskerLeft, Category.assoc, Category.assoc,
      ← comp_whiskerRight_assoc, p_comp]
  change (η_ P P').f ≫ (f.f ⊗ₘ P'.p) ≫ (ε_ P' P).f = _
  rw [hP.coevaluation_f, hP'.evaluation_f]
  exact key

/-- The left trace of an endomorphism of the Karoubi envelope, for a two-sided dual cut from a
two-sided dual of the underlying object, is the left trace of the underlying endomorphism. -/
theorem leftTrace_f (hP : IsCutPairing P P') (hP' : IsCutPairing P' P) (f : P ⟶ P) :
    (leftTrace P P' f).f = leftTrace P.X P'.X f.f := by
  have key : (η_ P'.X P.X ≫ (P'.p ⊗ₘ P.p)) ≫ (P'.p ⊗ₘ f.f) ≫ (P'.p ⊗ₘ P.p) ≫ ε_ P.X P'.X =
      η_ P'.X P.X ≫ P'.X ◁ f.f ≫ ε_ P.X P'.X := by
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, P'.idem,
      P'.idem, p_comp, comp_p, tensorHom_def, ← Category.assoc, ← Category.assoc,
      hP'.coevaluation_comp_whiskerRight, Category.assoc, Category.assoc,
      ← whiskerLeft_comp_assoc, p_comp]
  change (η_ P' P).f ≫ (P'.p ⊗ₘ f.f) ≫ (ε_ P P').f = _
  rw [hP'.coevaluation_f, hP.evaluation_f]
  exact key

end TwoSided

section Tensor

variable {P P' Q Q' : Karoubi C} [ExactPairing P P'] [ExactPairing P.X P'.X]
  [ExactPairing Q Q'] [ExactPairing Q.X Q'.X]

/-- The tensor product of two pairings cut from pairings of the underlying objects is cut from
the tensor product of these. -/
theorem tensor (hP : IsCutPairing P P') (hQ : IsCutPairing Q Q') :
    @IsCutPairing C _ _ (P ⊗ Q) (Q' ⊗ P') _
      (ExactPairing.tensor (X₁ := P.X) (X₂ := Q.X) (Y₁ := P'.X) (Y₂ := Q'.X)) := by
  let _ : ExactPairing (P ⊗ Q).X (Q' ⊗ P').X :=
    ExactPairing.tensor (X₁ := P.X) (X₂ := Q.X) (Y₁ := P'.X) (Y₂ := Q'.X)
  refine ⟨?_, ?_, ?_⟩
  · have h := coevaluation_tensor_cut P.p P'.p Q.p Q'.p P.idem P'.idem Q.idem Q'.idem
      (η_ P.X P'.X) (η_ Q.X Q'.X)
    rw [← ExactPairing.tensor_coevaluation_eq_comp] at h
    have e : ((η_ (P ⊗ Q) (Q' ⊗ P')).f : 𝟙_ C ⟶ (P.X ⊗ Q.X) ⊗ (Q'.X ⊗ P'.X)) =
        (η_ P P').f ≫ ((P.p ≫ (ρ_ P.X).inv) ⊗ₘ P'.p) ≫ ((P.p ⊗ₘ (η_ Q Q').f) ⊗ₘ P'.p) ≫
          (((P.p ⊗ₘ (Q.p ⊗ₘ Q'.p)) ≫ (α_ P.X Q.X Q'.X).inv) ⊗ₘ P'.p) ≫
            ((((P.p ⊗ₘ Q.p) ⊗ₘ Q'.p) ⊗ₘ P'.p) ≫ (α_ (P.X ⊗ Q.X) Q'.X P'.X).hom) := by
      rw [ExactPairing.tensor_coevaluation_eq_comp]
      rfl
    refine e.trans ?_
    rw [hP.coevaluation_f, hQ.coevaluation_f]
    exact h
  · have h := evaluation_tensor_cut P.p P'.p Q.p Q'.p P.idem P'.idem Q.idem Q'.idem
      (ε_ P.X P'.X) (ε_ Q.X Q'.X)
    rw [← ExactPairing.tensor_evaluation_eq_comp] at h
    have e : ((ε_ (P ⊗ Q) (Q' ⊗ P')).f : (Q'.X ⊗ P'.X) ⊗ (P.X ⊗ Q.X) ⟶ 𝟙_ C) =
        (((Q'.p ⊗ₘ P'.p) ⊗ₘ (P.p ⊗ₘ Q.p)) ≫ (α_ Q'.X P'.X (P.X ⊗ Q.X)).hom) ≫
          (Q'.p ⊗ₘ ((P'.p ⊗ₘ (P.p ⊗ₘ Q.p)) ≫ (α_ P'.X P.X Q.X).inv)) ≫
            (Q'.p ⊗ₘ ((ε_ P P').f ⊗ₘ Q.p)) ≫ (Q'.p ⊗ₘ ((𝟙_ C ◁ Q.p) ≫ (λ_ Q.X).hom)) ≫
              (ε_ Q Q').f := by
      rw [ExactPairing.tensor_evaluation_eq_comp]
      rfl
    refine e.trans ?_
    rw [hP.evaluation_f, hQ.evaluation_f]
    exact h
  · change Q'.p ⊗ₘ P'.p = rightMate (P.X ⊗ Q.X) (Q'.X ⊗ P'.X) (P.X ⊗ Q.X) (Q'.X ⊗ P'.X)
      (P.p ⊗ₘ Q.p)
    rw [tensorHom_def P.p Q.p, CenterInduction.rightMate_comp (Y' := Q'.X ⊗ P'.X),
      rightMate_whiskerLeft, rightMate_whiskerRight, ← hP.mate, ← hQ.mate, tensorHom_def]

end Tensor

end IsCutPairing

/-- The exact pairing of two objects `(X, p)` and `(X', p')` of the Karoubi envelope cut from an
exact pairing of `X` and `X'`, when `p'` is the mate of `p`: the coevaluation is
`η_ X X' ≫ (p ⊗ₘ p')` and the evaluation is `(p' ⊗ₘ p) ≫ ε_ X X'`. -/
@[instance_reducible]
def cutPairing (P P' : Karoubi C) [ExactPairing P.X P'.X]
    (h : P'.p = rightMate P.X P'.X P.X P'.X P.p) : ExactPairing P P' where
  coevaluation' :=
    { f := η_ P.X P'.X ≫ (P.p ⊗ₘ P'.p)
      comm := by
        change 𝟙 (𝟙_ C) ≫ (η_ P.X P'.X ≫ (P.p ⊗ₘ P'.p)) ≫ (P.p ⊗ₘ P'.p) =
          η_ P.X P'.X ≫ (P.p ⊗ₘ P'.p)
        rw [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom, P.idem, P'.idem] }
  evaluation' :=
    { f := (P'.p ⊗ₘ P.p) ≫ ε_ P.X P'.X
      comm := by
        change (P'.p ⊗ₘ P.p) ≫ ((P'.p ⊗ₘ P.p) ≫ ε_ P.X P'.X) ≫ 𝟙 (𝟙_ C) =
          (P'.p ⊗ₘ P.p) ≫ ε_ P.X P'.X
        rw [Category.comp_id, tensorHom_comp_tensorHom_assoc, P.idem, P'.idem] }
  coevaluation_evaluation' := by
    let _ : HasRightDual P.X := ⟨P'.X⟩
    have hm := mate_zigzag (X := P.X) (p := P.p) P.idem
    apply Hom.ext
    rw [show (P.pᘁ : P'.X ⟶ P'.X) = P'.p from h.symm] at hm
    exact hm
  evaluation_coevaluation' := by
    let _ : HasRightDual P.X := ⟨P'.X⟩
    have hm := zigzag_of_idem (X := P.X) (p := P.p) P.idem
    apply Hom.ext
    rw [show (P.pᘁ : P'.X ⟶ P'.X) = P'.p from h.symm] at hm
    exact hm

/-- The pairing cut from a pairing of the underlying objects is cut from it. -/
theorem isCutPairing_cutPairing (P P' : Karoubi C) [ExactPairing P.X P'.X]
    (h : P'.p = rightMate P.X P'.X P.X P'.X P.p) :
    @IsCutPairing C _ _ P P' (cutPairing P P' h) _ :=
  @IsCutPairing.mk C _ _ P P' (cutPairing P P' h) _ rfl rfl h

/-- The chosen right dual of an object of the Karoubi envelope of a right rigid monoidal
category is cut from the chosen right dual of the underlying object. -/
theorem isCutPairing_exactPairing [RightRigidCategory C] (P : Karoubi C) :
    @IsCutPairing C _ _ P (rightDualObj P) (exactPairing P)
      (inferInstanceAs (ExactPairing P.X (P.Xᘁ : C))) :=
  @IsCutPairing.mk C _ _ P (rightDualObj P) (exactPairing P)
    (inferInstanceAs (ExactPairing P.X (P.Xᘁ : C))) rfl rfl rfl

section Pivotal

variable [RightRigidCategory C] (p : ∀ X : C, ExactPairing (Xᘁ : C) X)
  (h₁ : ∀ {X Y : C} (f : X ⟶ Y), @MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (p X) _ (p Y) f)

include h₁ in
/-- If the two mates of the idempotent of an object `(X, p)` agree, for a left-duality pairing
on the right dual of `X`, then `p` is the mate of its mate for that pairing. -/
theorem p_eq_rightMate_rightAdjointMate (P : Karoubi C) :
    P.p = @rightMate C _ _ (P.Xᘁ : C) P.X (P.Xᘁ : C) P.X (p P.X) (p P.X) (P.pᘁ) := by
  have h : (P.pᘁ : (P.Xᘁ : C) ⟶ (P.Xᘁ : C)) =
      @leftMate C _ _ P.X (P.Xᘁ : C) P.X (P.Xᘁ : C) (p P.X) (p P.X) P.p := h₁ P.p
  rw [h]
  exact (@rightMate_leftMate C _ _ P.X (P.Xᘁ : C) P.X (P.Xᘁ : C) (p P.X) (p P.X) P.p).symm

/-- The left-duality pairing on the right dual `(Xᘁ, pᘁ)` of an object `(X, p)` of the Karoubi
envelope cut from a left-duality pairing on the right dual of `X` for which the two mates of
every morphism agree. -/
@[instance_reducible]
def leftDualPairing (P : Karoubi C) : ExactPairing (rightDualObj P) P :=
  @cutPairing C _ _ (rightDualObj P) P (p P.X) (p_eq_rightMate_rightAdjointMate p h₁ P)

/-- The left-duality pairing of the Karoubi envelope is cut from the given one. -/
theorem isCutPairing_leftDualPairing (P : Karoubi C) :
    @IsCutPairing C _ _ (rightDualObj P) P (leftDualPairing p h₁ P) (p P.X) :=
  @isCutPairing_cutPairing C _ _ (rightDualObj P) P (p P.X)
    (p_eq_rightMate_rightAdjointMate p h₁ P)

/-- The two mates of every morphism of the Karoubi envelope agree, for the chosen right duals
and the left-duality pairings cut from the given ones. -/
theorem matesAgree_leftDualPairing {P Q : Karoubi C} (f : P ⟶ Q) :
    @MatesAgree (Karoubi C) _ _ P (rightDualObj P) Q (rightDualObj Q) (exactPairing P)
      (leftDualPairing p h₁ P) (exactPairing Q) (leftDualPairing p h₁ Q) f :=
  @IsCutPairing.matesAgree C _ _ P (rightDualObj P) Q (rightDualObj Q) (exactPairing P)
    (inferInstanceAs (ExactPairing P.X (P.Xᘁ : C))) (leftDualPairing p h₁ P) (p P.X)
    (exactPairing Q) (inferInstanceAs (ExactPairing Q.X (Q.Xᘁ : C))) (leftDualPairing p h₁ Q)
    (p Q.X) (isCutPairing_exactPairing P) (isCutPairing_leftDualPairing p h₁ P)
    (isCutPairing_exactPairing Q) (isCutPairing_leftDualPairing p h₁ Q) f (h₁ f.f)

variable (h₂ : ∀ X Y : C, @MatesAgree C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
    ((Yᘁ : C) ⊗ (Xᘁ : C)) _ (p (X ⊗ Y)) _
    (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)) (𝟙 (X ⊗ Y)))

include h₂ in
/-- The two mates of the identity of a tensor product of the Karoubi envelope agree, between
its chosen dual and the tensor product of the duals. -/
theorem matesAgree_leftDualPairing_tensor (P Q : Karoubi C) :
    @MatesAgree (Karoubi C) _ _ (P ⊗ Q) (rightDualObj (P ⊗ Q)) (P ⊗ Q)
      (rightDualObj Q ⊗ rightDualObj P) (exactPairing (P ⊗ Q)) (leftDualPairing p h₁ (P ⊗ Q))
      (@ExactPairing.tensor (Karoubi C) _ _ P Q (rightDualObj P) (rightDualObj Q)
        (exactPairing P) (exactPairing Q))
      (@ExactPairing.tensor (Karoubi C) _ _ (rightDualObj Q) (rightDualObj P) Q P
        (leftDualPairing p h₁ Q) (leftDualPairing p h₁ P)) (𝟙 (P ⊗ Q)) := by
  have hf : @MatesAgree C _ _ (P.X ⊗ Q.X) ((P.X ⊗ Q.X)ᘁ : C) (P.X ⊗ Q.X)
      ((Q.Xᘁ : C) ⊗ (P.Xᘁ : C)) _ (p (P.X ⊗ Q.X)) _
      (@ExactPairing.tensor C _ _ (Q.Xᘁ : C) (P.Xᘁ : C) Q.X P.X (p Q.X) (p P.X))
      (P.p ⊗ₘ Q.p) := by
    have h := @matesAgree_comp C _ _ (P.X ⊗ Q.X) ((P.X ⊗ Q.X)ᘁ : C) (P.X ⊗ Q.X)
      ((P.X ⊗ Q.X)ᘁ : C) _ (p (P.X ⊗ Q.X)) _ (p (P.X ⊗ Q.X)) (P.X ⊗ Q.X)
      ((Q.Xᘁ : C) ⊗ (P.Xᘁ : C)) _
      (@ExactPairing.tensor C _ _ (Q.Xᘁ : C) (P.Xᘁ : C) Q.X P.X (p Q.X) (p P.X))
      (P.p ⊗ₘ Q.p) (𝟙 _) (h₁ (P.p ⊗ₘ Q.p)) (h₂ P.X Q.X)
    rwa [Category.comp_id] at h
  exact @IsCutPairing.matesAgree C _ _ (P ⊗ Q) (rightDualObj (P ⊗ Q)) (P ⊗ Q)
    (rightDualObj Q ⊗ rightDualObj P) (exactPairing (P ⊗ Q))
    (inferInstanceAs (ExactPairing (P.X ⊗ Q.X) ((P.X ⊗ Q.X)ᘁ : C)))
    (leftDualPairing p h₁ (P ⊗ Q)) (p (P.X ⊗ Q.X))
    (@ExactPairing.tensor (Karoubi C) _ _ P Q (rightDualObj P) (rightDualObj Q)
      (exactPairing P) (exactPairing Q))
    (ExactPairing.tensor (X₁ := P.X) (X₂ := Q.X) (Y₁ := (P.Xᘁ : C)) (Y₂ := (Q.Xᘁ : C)))
    (@ExactPairing.tensor (Karoubi C) _ _ (rightDualObj Q) (rightDualObj P) Q P
      (leftDualPairing p h₁ Q) (leftDualPairing p h₁ P))
    (@ExactPairing.tensor C _ _ (Q.Xᘁ : C) (P.Xᘁ : C) Q.X P.X (p Q.X) (p P.X))
    (isCutPairing_exactPairing (P ⊗ Q)) (isCutPairing_leftDualPairing p h₁ (P ⊗ Q))
    (@IsCutPairing.tensor C _ _ P (rightDualObj P) Q (rightDualObj Q) (exactPairing P)
      (inferInstanceAs (ExactPairing P.X (P.Xᘁ : C))) (exactPairing Q)
      (inferInstanceAs (ExactPairing Q.X (Q.Xᘁ : C))) (isCutPairing_exactPairing P)
      (isCutPairing_exactPairing Q))
    (@IsCutPairing.tensor C _ _ (rightDualObj Q) Q (rightDualObj P) P (leftDualPairing p h₁ Q)
      (p Q.X) (leftDualPairing p h₁ P) (p P.X) (isCutPairing_leftDualPairing p h₁ Q)
      (isCutPairing_leftDualPairing p h₁ P))
    (𝟙 (P ⊗ Q)) hf

/-- **The Karoubi envelope of a pivotal category is pivotal.**  Let `C` be a right rigid
monoidal category with left-duality pairings on the chosen right duals for which the two mates
of every morphism agree, compatibly with the tensor product.  Then the Karoubi envelope of
`C`, with the right duals `(Xᘁ, pᘁ)`, has the pivotal structure of the pairings cut down by
the idempotents. -/
@[instance_reducible]
noncomputable def pivotalOfMatesAgree :
    @PivotalCategoryB (Karoubi C) _ monoidalCategory rightRigidCategory :=
  @PivotalCategoryB.ofMatesAgree (Karoubi C) _ monoidalCategory rightRigidCategory
    (leftDualPairing p h₁) (fun f => matesAgree_leftDualPairing p h₁ f)
    (fun P Q => matesAgree_leftDualPairing_tensor p h₁ h₂ P Q)

/-- The right trace of an endomorphism of the Karoubi envelope, for the pivotal structure cut
from the given pairings, is the right trace of the underlying endomorphism. -/
theorem rightTrace_pivotalOfMatesAgree_f {P : Karoubi C} (f : P ⟶ P) :
    (@PivotalCategoryB.rightTrace (Karoubi C) _ monoidalCategory rightRigidCategory
      (pivotalOfMatesAgree p h₁ h₂) P f).f =
      @Pivotal.rightTrace C _ _ P.X (P.Xᘁ : C) _ (p P.X) f.f :=
  (congrArg Hom.f (@PivotalCategoryB.rightTrace_ofMatesAgree (Karoubi C) _ monoidalCategory
    rightRigidCategory (leftDualPairing p h₁) (fun f => matesAgree_leftDualPairing p h₁ f)
    (fun P Q => matesAgree_leftDualPairing_tensor p h₁ h₂ P Q) P f)).trans
    (@IsCutPairing.rightTrace_f C _ _ P (rightDualObj P) (exactPairing P)
      (inferInstanceAs (ExactPairing P.X (P.Xᘁ : C))) (leftDualPairing p h₁ P) (p P.X)
      (isCutPairing_exactPairing P) (isCutPairing_leftDualPairing p h₁ P) f)

/-- The left trace of an endomorphism of the Karoubi envelope, for the pivotal structure cut
from the given pairings, is the left trace of the underlying endomorphism. -/
theorem leftTrace_pivotalOfMatesAgree_f {P : Karoubi C} (f : P ⟶ P) :
    (@PivotalCategoryB.leftTrace (Karoubi C) _ monoidalCategory rightRigidCategory
      (pivotalOfMatesAgree p h₁ h₂) P f).f =
      @Pivotal.leftTrace C _ _ P.X (P.Xᘁ : C) _ (p P.X) f.f :=
  (congrArg Hom.f (@PivotalCategoryB.leftTrace_ofMatesAgree (Karoubi C) _ monoidalCategory
    rightRigidCategory (leftDualPairing p h₁) (fun f => matesAgree_leftDualPairing p h₁ f)
    (fun P Q => matesAgree_leftDualPairing_tensor p h₁ h₂ P Q) P f)).trans
    (@IsCutPairing.leftTrace_f C _ _ P (rightDualObj P) (exactPairing P)
      (inferInstanceAs (ExactPairing P.X (P.Xᘁ : C))) (leftDualPairing p h₁ P) (p P.X)
      (isCutPairing_exactPairing P) (isCutPairing_leftDualPairing p h₁ P) f)

end Pivotal

end Idempotents.Karoubi

end CategoryTheory

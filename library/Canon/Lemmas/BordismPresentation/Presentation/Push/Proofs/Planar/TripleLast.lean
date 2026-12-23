/-
A cell on the last two of three inputs at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TripleProduct

/-!
# The last two of three inputs

The associativity of the pants at the head is built from the associator of the product, so a cell
on the last two inputs, read on the product bracketed to the left, is that cell at a merge behind
the first letter.

## Main definitions

* `Push.factorHom`: automorphisms tensored behind a factor.
* `Push.lastHom`: cells on the last two inputs, on the product bracketed to the left.

## Main results

* `Push.tripleIso_last`: the two readings agree along the associativity of the pants.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

section Chase

variable {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : B}

/-- A cell at the end of a path of squares, moved to its start. -/
theorem lastChase {z : B} {b : z ⟶ x₁} {f₁ g₁ : x₁ ⟶ x₆} {h₁ : x₁ ⟶ x₂} {j₁ : x₂ ⟶ x₁}
    {u₁ : x₂ ⟶ x₃} {w : x₃ ⟶ x₆} {T : f₁ ⟶ f₁} {Aα : f₁ ⟶ g₁} {T' : g₁ ⟶ g₁}
    (hα : T ≫ Aα = Aα ≫ T') {C₃ : h₁ ≫ u₁ ≫ w ≅ g₁} {T₁ : u₁ ⟶ u₁}
    (h3 : T' ≫ C₃.inv = C₃.inv ≫ h₁ ◁ (T₁ ▷ w)) {y₀ : z ⟶ x₄} {y₁ : x₄ ⟶ x₂}
    (P : y₀ ≫ y₁ ≫ j₁ ≅ b) {G : z ⟶ x₆} (t : G ⟶ b ≫ f₁) (K : j₁ ≫ h₁ ≅ 𝟙 x₂)
    {v₀ : x₄ ⟶ x₅} {v₁ : x₅ ⟶ x₃} {S : v₀ ≫ v₁ ≅ y₁ ≫ u₁} (T₂ : v₀ ⟶ v₀)
    (hN : y₁ ◁ T₁ ≫ S.inv = S.inv ≫ T₂ ▷ v₁) {k : z ⟶ x₅} (L : y₀ ≫ v₀ ≅ k) :
    t ≫ b ◁ T ≫ b ◁ (Aα ≫ C₃.inv) ⊗≫ P.inv ▷ (h₁ ≫ u₁ ≫ w) ⊗≫
        (y₀ ≫ y₁) ◁ (K.hom ▷ (u₁ ≫ w)) ⊗≫ y₀ ◁ (S.inv ▷ w) ⊗≫ L.hom ▷ (v₁ ≫ w) ⊗≫
          𝟙 (k ≫ v₁ ≫ w) =
      (t ≫ b ◁ (Aα ≫ C₃.inv) ⊗≫ P.inv ▷ (h₁ ≫ u₁ ≫ w) ⊗≫
        (y₀ ≫ y₁) ◁ (K.hom ▷ (u₁ ≫ w)) ⊗≫ y₀ ◁ (S.inv ▷ w) ⊗≫ L.hom ▷ (v₁ ≫ w) ⊗≫
          𝟙 (k ≫ v₁ ≫ w)) ≫ (L.inv ≫ y₀ ◁ T₂ ≫ L.hom) ▷ (v₁ ≫ w) := by
  calc _ = t ≫ b ◁ (T ≫ Aα ≫ C₃.inv) ⊗≫ P.inv ▷ (h₁ ≫ u₁ ≫ w) ⊗≫
        (y₀ ≫ y₁) ◁ (K.hom ▷ (u₁ ≫ w)) ⊗≫ y₀ ◁ (S.inv ▷ w) ⊗≫ L.hom ▷ (v₁ ≫ w) ⊗≫
          𝟙 (k ≫ v₁ ≫ w) := by bicategory
    _ = t ≫ b ◁ (Aα ≫ C₃.inv) ⊗≫ (b ◁ (h₁ ◁ (T₁ ▷ w)) ≫ P.inv ▷ (h₁ ≫ u₁ ≫ w)) ⊗≫
        (y₀ ≫ y₁) ◁ (K.hom ▷ (u₁ ≫ w)) ⊗≫ y₀ ◁ (S.inv ▷ w) ⊗≫ L.hom ▷ (v₁ ≫ w) ⊗≫
          𝟙 (k ≫ v₁ ≫ w) := by
        rw [reassoc_of% hα, h3]; bicategory
    _ = t ≫ b ◁ (Aα ≫ C₃.inv) ⊗≫ P.inv ▷ (h₁ ≫ u₁ ≫ w) ⊗≫
        (y₀ ≫ y₁) ◁ ((j₁ ≫ h₁) ◁ (T₁ ▷ w) ≫ K.hom ▷ (u₁ ≫ w)) ⊗≫ y₀ ◁ (S.inv ▷ w) ⊗≫
          L.hom ▷ (v₁ ≫ w) ⊗≫ 𝟙 (k ≫ v₁ ≫ w) := by
        rw [whisker_exchange]; bicategory
    _ = t ≫ b ◁ (Aα ≫ C₃.inv) ⊗≫ P.inv ▷ (h₁ ≫ u₁ ≫ w) ⊗≫
        (y₀ ≫ y₁) ◁ (K.hom ▷ (u₁ ≫ w)) ⊗≫ y₀ ◁ ((y₁ ◁ T₁ ≫ S.inv) ▷ w) ⊗≫
          L.hom ▷ (v₁ ≫ w) ⊗≫ 𝟙 (k ≫ v₁ ≫ w) := by
        rw [whisker_exchange]; bicategory
    _ = t ≫ b ◁ (Aα ≫ C₃.inv) ⊗≫ P.inv ▷ (h₁ ≫ u₁ ≫ w) ⊗≫
        (y₀ ≫ y₁) ◁ (K.hom ▷ (u₁ ≫ w)) ⊗≫ y₀ ◁ (S.inv ▷ w) ⊗≫
          (L.hom ≫ (L.inv ≫ y₀ ◁ T₂ ≫ L.hom)) ▷ (v₁ ≫ w) ⊗≫ 𝟙 (k ≫ v₁ ≫ w) := by
        rw [hN, Iso.hom_inv_id_assoc]; bicategory
    _ = _ := by bicategory

end Chase

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

variable (a) in
/-- An automorphism tensored behind a factor. -/
def factorHom {b b' : M} (g : b ⟶ b') : Aut g →* Aut (tensorHom (𝟙 a) g) where
  toFun x := tensorIso (Iso.refl _) x
  map_one' := Iso.ext (HomFunctor.tensorHom₂_id _ _)
  map_mul' x y := Iso.ext (by
    show tensorHom₂ (𝟙 (𝟙 a)) (y.hom ≫ x.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) y.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) x.hom
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp])

@[simp]
theorem factorHom_hom {b b' : M} (g : b ⟶ b') (x : Aut g) :
    (factorHom a g x).hom = tensorHom₂ (𝟙 (𝟙 a)) x.hom :=
  rfl

variable {m : tensorObj a a ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- A cell on the last two inputs, on the product bracketed to the left. -/
def lastHom : Aut m →* Aut (tensorHom m (𝟙 a) ≫ m) :=
  (carryHom α.symm).comp ((beforeHom _ _).comp ((afterHom _ m).comp (factorHom a m)))

/-- **A cell on the last two inputs is a cell at the merge behind the first.** -/
theorem tripleIso_last (Y : M) (y : Aut m) :
    (carryHom (tripleIso m Y).symm (beforeHom
        ((associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv) _
        (besideHom (tensorHom m (𝟙 a) ≫ m) Y (lastHom α y)))).hom =
      (carryHom (Forest.pantsAssoc α Y) (afterHom (tensorHom (𝟙 a) (Forest.pantsHead m Y))
        (Forest.pantsHead m Y) (factorHom a _ (pantsHom m Y y)))).hom := by
  let z : m ⟶ m := y.hom
  let A := associator a a a
  let z₁ := tensorHom₂ (𝟙 (𝟙 a)) z
  have h3 : tensorHom₂ (A.hom ◁ (z₁ ▷ m)) (𝟙 (𝟙 Y)) ≫
        (comp₃TensorRight A.hom (tensorHom (𝟙 a) m) m Y).inv =
      (comp₃TensorRight A.hom (tensorHom (𝟙 a) m) m Y).inv ≫
        tensorHom A.hom (𝟙 Y) ◁ (tensorHom₂ z₁ (𝟙 (𝟙 Y)) ▷ tensorHom m (𝟙 Y)) := by
    have h₁ := SymmetricMonoidalBicategoryData.SwapWord.compTensorRight_natural z₁ (𝟙 m) Y
    have h₂ := SymmetricMonoidalBicategoryData.SwapWord.compTensorRight_natural (𝟙 A.hom)
      (z₁ ▷ m) Y
    simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id,
      id_whiskerRight, Category.id_comp] at h₁ h₂
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    simp only [comp₃TensorRight]
    generalize compTensorRight (tensorHom (𝟙 a) m) m Y = C₁ at h₁ ⊢
    generalize compTensorRight A.hom (tensorHom (𝟙 a) m ≫ m) Y = C₂ at h₂ ⊢
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← h₂, ← whiskerLeft_comp_assoc, ← h₁, whiskerLeft_comp_assoc]
  have hN : (associator a (tensorObj a a) Y).inv ◁ tensorHom₂ z₁ (𝟙 (𝟙 Y)) ≫
        (associatorInvNatSecond a m Y).inv =
      (associatorInvNatSecond a m Y).inv ≫
        tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ z (𝟙 (𝟙 Y))) ▷ (associator a a Y).inv := by
    have h := associatorInvNat_natural (𝟙 (𝟙 a)) z (𝟙 (𝟙 Y))
    simp only [BicatSquare.IsNatural] at h
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h.symm
  have hL := HomFunctor.compTensorLeft_natural_right a (associator a a Y).inv
    (tensorHom₂ z (𝟙 (𝟙 Y)))
  have hL' : tensorHom₂ (𝟙 (𝟙 a)) ((associator a a Y).inv ◁ tensorHom₂ z (𝟙 (𝟙 Y))) =
      (compTensorLeft a (associator a a Y).inv (tensorHom m (𝟙 Y))).inv ≫
        tensorHom (𝟙 a) (associator a a Y).inv ◁
          tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ z (𝟙 (𝟙 Y))) ≫
            (compTensorLeft a (associator a a Y).inv (tensorHom m (𝟙 Y))).hom := by
    rw [hL, Iso.inv_hom_id_assoc]
  have hα : tensorHom₂ (α.hom ≫ A.hom ◁ (z₁ ▷ m) ≫ α.inv) (𝟙 (𝟙 Y)) ≫
      tensorHom₂ α.hom (𝟙 (𝟙 Y)) =
        tensorHom₂ α.hom (𝟙 (𝟙 Y)) ≫ tensorHom₂ (A.hom ◁ (z₁ ▷ m)) (𝟙 (𝟙 Y)) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  change (tripleIso m Y).hom ≫ ((associator a a (tensorObj a Y)).inv ≫
      (associator (tensorObj a a) a Y).inv) ◁
        tensorHom₂ (α.hom ≫ A.hom ◁ (z₁ ▷ m) ≫ α.inv) (𝟙 (𝟙 Y)) ≫ (tripleIso m Y).inv =
    (Forest.pantsAssoc α Y).inv ≫
      tensorHom₂ (𝟙 (𝟙 a)) ((associator a a Y).inv ◁ tensorHom₂ z (𝟙 (𝟙 Y))) ▷
        Forest.pantsHead m Y ≫ (Forest.pantsAssoc α Y).hom
  have e : (Forest.pantsAssoc α Y).inv = (tripleIso m Y).hom ≫
      (((associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv) ◁
        (tensorHom₂ α.hom (𝟙 (𝟙 Y)) ≫ (comp₃TensorRight A.hom (tensorHom (𝟙 a) m) m Y).inv)) ⊗≫
      (pentagonatorInv a a a Y).inv ▷
        (tensorHom A.hom (𝟙 Y) ≫ tensorHom (tensorHom (𝟙 a) m) (𝟙 Y) ≫ tensorHom m (𝟙 Y)) ⊗≫
      (tensorHom (𝟙 a) (associator a a Y).inv ≫ (associator a (tensorObj a a) Y).inv) ◁
        (((WeakInverse.ofEquivalence A).tensorRight Y).counit.hom ▷
          (tensorHom (tensorHom (𝟙 a) m) (𝟙 Y) ≫ tensorHom m (𝟙 Y))) ⊗≫
      tensorHom (𝟙 a) (associator a a Y).inv ◁
        ((associatorInvNatSecond a m Y).inv ▷ tensorHom m (𝟙 Y)) ⊗≫
      (compTensorLeft a (associator a a Y).inv (tensorHom m (𝟙 Y))).hom ▷
        ((associator a a Y).inv ≫ tensorHom m (𝟙 Y)) ⊗≫ 𝟙 _ := by
    simp only [Forest.pantsAssoc, tripleIso]
    generalize associatorInvNatFirst m a Y = N
    generalize compTensorRight (tensorHom m (𝟙 a)) m Y = C
    generalize comp₃TensorRight A.hom (tensorHom (𝟙 a) m) m Y = C₃
    generalize pentagonatorInv a a a Y = P
    generalize ((WeakInverse.ofEquivalence A).tensorRight Y).counit = K
    generalize associatorInvNatSecond a m Y = S
    generalize compTensorLeft a (associator a a Y).inv (tensorHom m (𝟙 Y)) = L
    dsimp [bicategoricalIsoComp, whiskerLeftIso, whiskerRightIso]
    bicategory
  rw [← cancel_mono (Forest.pantsAssoc α Y).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e, hL', Iso.inv_hom_id_assoc]
  generalize comp₃TensorRight A.hom (tensorHom (𝟙 a) m) m Y = C₃ at h3 ⊢
  generalize pentagonatorInv a a a Y = P
  generalize ((WeakInverse.ofEquivalence A).tensorRight Y).counit = K
  generalize associatorInvNatSecond a m Y = S at hN ⊢
  generalize compTensorLeft a (associator a a Y).inv (tensorHom m (𝟙 Y)) = L
  generalize tensorHom₂ (α.hom ≫ A.hom ◁ (z₁ ▷ m) ≫ α.inv) (𝟙 (𝟙 Y)) = T at hα ⊢
  generalize tensorHom₂ α.hom (𝟙 (𝟙 Y)) = Aα at hα ⊢
  generalize tensorHom₂ (A.hom ◁ (z₁ ▷ m)) (𝟙 (𝟙 Y)) = T' at hα h3 ⊢
  generalize tensorHom₂ z₁ (𝟙 (𝟙 Y)) = T₁ at h3 hN ⊢
  generalize tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ z (𝟙 (𝟙 Y))) = T₂ at hN ⊢
  have key := lastChase hα h3 P (tripleIso m Y).hom K T₂ hN L
  refine (Eq.trans ?_ key).trans ?_
  · bicategory
  · bicategory

end BordismPresentation.Push

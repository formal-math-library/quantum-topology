/-
Squares with inverted ends are mates.
-/
import Canon.Lemmas.Bicategory.InverseSquare

/-!
# Squares with inverted ends are mates

* `CategoryTheory.Bicategory.IsInverseSquare.symm_eq_mateSquare`: given a triangle identity of the
  first end, the square with inverted ends is the inverse of the mate.
-/

namespace CategoryTheory.Bicategory

variable {D : Type*} [Bicategory D] {a b p q : D} {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b}
  {v : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p}

/-- An inverse square is the inverse of the mate, given a triangle identity of the first end. -/
theorem IsInverseSquare.symm_eq_mateSquare {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'}
    {n : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u} (h : IsInverseSquare η η' n Z) (ε : y ≫ x ≅ 𝟙 b)
    (hz : rightZigzag η.hom ε.hom = (ρ_ y).hom ≫ (λ_ y).inv) :
    Z.symm = mateSquare η' ε n.symm := by
  unfold IsInverseSquare SquareComm at h
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h
  ext
  simp only [mateSquare, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ y ◁ (u ◁ η'.hom ⊗≫ n.hom ▷ y' ⊗≫ 𝟙 (x ≫ v ≫ y')) ⊗≫
          ε.hom ▷ (v ≫ y') ⊗≫ (Z.hom ≫ Z.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ y ◁ (u ◁ η'.hom ⊗≫ n.hom ▷ y' ⊗≫ 𝟙 (x ≫ v ≫ y')) ⊗≫
          (ε.hom ▷ (v ≫ y') ≫ 𝟙 b ◁ Z.hom) ⊗≫ Z.inv := by bicategory
    _ = 𝟙 _ ⊗≫ y ◁ (u ◁ η'.hom ≫ (α_ u x' y').inv ≫ n.hom ▷ y' ≫ (α_ x v y').hom ≫
          x ◁ Z.hom ≫ (α_ x y u).inv) ⊗≫ ε.hom ▷ (y ≫ u) ⊗≫ Z.inv := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag η.hom ε.hom ▷ u ⊗≫ Z.inv := by rw [h]; bicategory
    _ = Z.inv := by rw [hz]; bicategory

end CategoryTheory.Bicategory

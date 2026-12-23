/-
Squares with inverted ends, read backwards.
-/
import Canon.Lemmas.Bicategory.InverseSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.UnitEquation

/-!
# Squares with inverted ends, read backwards

If the square `Z` inverts the ends of the square `n` along two units, then `n` inverts the ends of
`Z` along the inverses of the counits. A modification law between inverses gives one between the
squares.

* `CategoryTheory.Bicategory.IsInverseSquare.swap`: the relation is symmetric.
* `CategoryTheory.Bicategory.IsInverseSquare.of_cube`: modification laws, from the inverses to the
  squares.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.IsInverseSquare

variable {B : Type u} [Bicategory.{w, v} B] {a b p q : B} {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b}
  {v : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'}
  {n : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u}

/-- The relation is symmetric along units and counits that satisfy a triangle identity. -/
theorem swap {ε : y ≫ x ≅ 𝟙 b} {ε' : y' ≫ x' ≅ 𝟙 q} (hx : IsEquivalence x)
    (h₁ : leftZigzag η.hom ε.hom = (λ_ x).hom ≫ (ρ_ x).inv)
    (h₂ : leftZigzag η'.hom ε'.hom = (λ_ x').hom ≫ (ρ_ x').inv) (h : IsInverseSquare η η' n Z) :
    IsInverseSquare ε.symm ε'.symm Z n := by
  refine hx.whiskerLeft_injective ?_
  have e₁ : 𝟙 _ ⊗≫ η.hom ▷ x ⊗≫ 𝟙 _ = (ρ_ x).inv ≫ x ◁ ε.inv := by
    have h : (λ_ x).inv ≫ leftZigzag η.hom ε.hom ≫ x ◁ ε.inv = (ρ_ x).inv ≫ x ◁ ε.inv := by
      rw [h₁]; simp
    rw [← h]
    simp [leftZigzag, bicategoricalComp]
  have e₂ : x' ◁ ε'.inv ⊗≫ η'.inv ▷ x' = (ρ_ x').hom ≫ (λ_ x').inv := by
    have h : (x' ◁ ε'.inv ⊗≫ η'.inv ▷ x') ≫ leftZigzag η'.hom ε'.hom = 𝟙 _ := by
      simp [leftZigzag, bicategoricalComp]
    rw [← cancel_mono (leftZigzag η'.hom ε'.hom), h, h₂]
    simp
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (x ≫ v) ◁ ε'.inv ⊗≫ (x ◁ Z.hom) ▷ x' ⊗≫ (x ≫ y) ◁ n.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((x ≫ v) ◁ ε'.inv ≫ n.inv ▷ (y' ≫ x')) ⊗≫ u ◁ η'.inv ▷ x' ⊗≫
          (η.hom ▷ (u ≫ x') ≫ (x ≫ y) ◁ n.hom) ⊗≫ 𝟙 _ := by
      rw [h.whiskerLeft_hom]
      simp only [idNat, Iso.trans_hom, Iso.symm_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ n.inv ⊗≫ u ◁ (x' ◁ ε'.inv ⊗≫ η'.inv ▷ x') ⊗≫ n.hom ⊗≫ η.hom ▷ (x ≫ v) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange n.inv ε'.inv, ← whisker_exchange η.hom n.hom]
      bicategory
    _ = 𝟙 _ ⊗≫ (n.inv ≫ n.hom) ⊗≫ (𝟙 x ⊗≫ η.hom ▷ x ⊗≫ 𝟙 (x ≫ y ≫ x)) ▷ v ⊗≫ 𝟙 _ := by
      rw [e₂]
      bicategory
    _ = _ := by
      rw [e₁, Iso.inv_hom_id]
      bicategory

/-- The square whiskered by the inverting end. -/
theorem whiskerRight_hom (h : IsInverseSquare η η' n Z) :
    n.hom ▷ y' = (α_ u x' y').hom ≫ u ◁ η'.inv ≫ (idNat u).hom ≫ η.hom ▷ u ≫ (α_ x y u).hom ≫
      x ◁ Z.inv ≫ (α_ x v y').inv := by
  unfold IsInverseSquare SquareComm at h
  rw [← reassoc_of% h]
  simp [pasteNat]

/-- A modification law between the inverses of two squares gives one between the squares. -/
theorem of_cube {a' b' p' q' : B} {u₁ : a' ⟶ p'} {x₁' : p' ⟶ q'} {x₁ : a' ⟶ b'} {v₁ : b' ⟶ q'}
    {y₁ : b' ⟶ a'} {y₁' : q' ⟶ p'} {η₁ : 𝟙 a' ≅ x₁ ≫ y₁} {η₁' : 𝟙 p' ≅ x₁' ≫ y₁'}
    {n₁ : u₁ ≫ x₁' ≅ x₁ ≫ v₁} {Z₁ : v₁ ≫ y₁' ≅ y₁ ≫ u₁} {fa : a ⟶ a'} {fb : b ⟶ b'} {fp : p ⟶ p'}
    {fq : q ⟶ q'} {Nu : fa ≫ u₁ ≅ u ≫ fp} {Nx' : fp ≫ x₁' ≅ x' ≫ fq} {Nx : fa ≫ x₁ ≅ x ≫ fb}
    {Nv : fb ≫ v₁ ≅ v ≫ fq} {My : fb ≫ y₁ ≅ y ≫ fa} {My' : fq ≫ y₁' ≅ y' ≫ fp}
    (hy : IsEquivalence y₁') (hZ : IsInverseSquare η η' n Z) (hZ₁ : IsInverseSquare η₁ η₁' n₁ Z₁)
    (hη : IsInverseSquare η η₁ Nx My) (hη' : IsInverseSquare η' η₁' Nx' My')
    (h : SquareComm (pasteNat Nv My') (pasteNat My Nu) Z.hom Z₁.hom) :
    SquareComm (pasteNat Nu Nx') (pasteNat Nx Nv) n.hom n₁.hom := by
  refine SquareComm.of_isEquivalence_whiskerRight hy My' ?_
  have h₁ := (SquareComm.associator_hom Nu Nx' My').comp <|
    ((SquareComm.inv η' η₁' hη').whiskerLeft Nu).comp <|
    (SquareComm.rightUnitor_hom Nu).comp <| (SquareComm.leftUnitor_inv Nu).comp <|
    (SquareComm.whiskerRight hη Nu).comp <| (SquareComm.associator_hom Nx My Nu).comp <|
    ((SquareComm.inv Z Z₁ h).whiskerLeft Nx).comp (SquareComm.associator_inv Nx Nv My')
  rw [hZ.whiskerRight_hom, hZ₁.whiskerRight_hom]
  simpa [idNat] using h₁

end CategoryTheory.Bicategory.IsInverseSquare

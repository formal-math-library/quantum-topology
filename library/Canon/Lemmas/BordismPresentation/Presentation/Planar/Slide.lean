/-
A torus next to a multiplication slides through it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.AnomalyCylinder

/-!
# Sliding through a seam

A seam turns `m ≫ d` into `d₁ ≫ a₀ ≫ n`.  With the associator it carries `m` followed by `d ≫ m`
to `d₁ ≫ m₁` followed by `m`: a torus slides from the output of `m` to an input.  The slide carries
the cells which open and close the torus, and the loops on its two tubes.

## Main definitions

* `BordismPresentation.Planar.slide`: `m ≫ d ≫ m ≅ (d₁ ≫ m₁) ≫ m`.

## Main results

* `slide_hom_close`, `open_slide_hom`: the cells closing and opening a torus.
* `slide_carry`, `slide_loop`, `slide_outLoop`: cells carried by the slide.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] {a b b₁ b₂ : B} {m : b ⟶ a} {d : a ⟶ b}
  {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b}
  (φ : d₁ ≫ a₀ ≫ n ≅ m ≫ d) (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m)

/-- A torus after `m` slides to the torus `d₁ ≫ m₁` before it. -/
def slide : m ≫ d ≫ m ≅ (d₁ ≫ m₁) ≫ m :=
  (α_ m d m).symm ≪≫ whiskerRightIso φ.symm m ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso d₁ (α_ _ _ _ ≪≫ α.symm) ≪≫ (α_ _ _ _).symm

/-- The slide carries the cell closing the torus to the one closing the torus before `m`. -/
theorem slide_hom_close (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)
    (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv) (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b)
    (hφ : φ.hom = closeSeam η c₁ α.inv) :
    (slide φ α).hom ≫ c₁ ▷ m ≫ (λ_ m).hom = m ◁ ε ≫ (ρ_ m).hom := by
  rw [← Iso.eq_inv_comp]
  symm
  have e := closeSeam_whiskerRight η ε h c₁ α.inv
  rw [← hφ] at e
  calc (slide φ α).inv ≫ m ◁ ε ≫ (ρ_ m).hom
      = 𝟙 _ ⊗≫ d₁ ◁ α.hom ⊗≫
        (𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ φ.hom ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) := by
        simp only [slide, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ d₁ ◁ (α.hom ≫ α.inv) ⊗≫ c₁ ▷ m ⊗≫ 𝟙 m := by rw [e]; bicategory
    _ = c₁ ▷ m ≫ (λ_ m).hom := by rw [α.hom_inv_id]; bicategory

/-- The slide carries the cell opening the torus to the one opening the torus before `m`. -/
theorem open_slide_hom (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b)
    (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv) (u₁ : 𝟙 b ⟶ d₁ ≫ m₁)
    (hφ : φ.inv = openSeam ηd u₁ α.hom) :
    (ρ_ m).inv ≫ m ◁ εd ≫ (slide φ α).hom = (λ_ m).inv ≫ u₁ ▷ m := by
  have e := openSeam_whiskerRight εd ηd hd u₁ α.hom
  rw [← hφ] at e
  calc (ρ_ m).inv ≫ m ◁ εd ≫ (slide φ α).hom
      = (𝟙 m ⊗≫ m ◁ εd ⊗≫ φ.inv ▷ m ⊗≫ 𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m)) ⊗≫ d₁ ◁ α.inv ⊗≫ 𝟙 _ := by
        simp only [slide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 m ⊗≫ u₁ ▷ m ⊗≫ d₁ ◁ (α.hom ≫ α.inv) ⊗≫ 𝟙 _ := by rw [e]; bicategory
    _ = (λ_ m).inv ≫ u₁ ▷ m := by rw [α.hom_inv_id]; bicategory

/-- A cell of the seam, read after `m`, is carried to its conjugate by the associator. -/
theorem slide_carry (Y : a₀ ≫ n ⟶ a₀ ≫ n) :
    (α_ m d m).inv ≫ (φ.inv ≫ d₁ ◁ Y ≫ φ.hom) ▷ m ≫ (α_ m d m).hom ≫ (slide φ α).hom =
      (slide φ α).hom ≫ (α_ d₁ m₁ m).hom ≫
        d₁ ◁ (α.hom ≫ (α_ a₀ n m).inv ≫ Y ▷ m ≫ (α_ a₀ n m).hom ≫ α.inv) ≫
          (α_ d₁ m₁ m).inv := by
  simp only [slide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, comp_whiskerRight,
    whiskerLeft_comp, ← comp_whiskerRight_assoc φ.hom, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, ← whiskerLeft_comp_assoc d₁ α.inv, Iso.inv_hom_id, whiskerLeft_id]
  bicategory

/-- A loop at the middle of the seam is carried to the loop at the middle of the torus. -/
theorem slide_loop (f : 𝟙 b₁ ⟶ 𝟙 b₁) :
    (α_ m d m).inv ≫ (φ.inv ≫ d₁ ◁ inLoop f (a₀ ≫ n) ≫ φ.hom) ▷ m ≫ (α_ m d m).hom ≫
        (slide φ α).hom =
      (slide φ α).hom ≫ (d₁ ◁ inLoop f m₁) ▷ m := by
  have h : α.hom ≫ (α_ a₀ n m).inv ≫ inLoop f (a₀ ≫ n) ▷ m ≫ (α_ a₀ n m).hom ≫ α.inv =
      inLoop f (m₁ ≫ m) := by
    rw [← inLoop_comp₁, ← reassoc_of% inLoop_natural f (α_ a₀ n m).inv, Iso.inv_hom_id_assoc,
      ← reassoc_of% inLoop_natural f α.hom, Iso.hom_inv_id, Category.comp_id]
  rw [slide_carry, h, inLoop_comp₁]
  bicategory

/-- A loop at the middle of the torus after `m` is carried to a loop after the seam. -/
theorem slide_outLoop (e : 𝟙 b ⟶ 𝟙 b) :
    m ◁ (d ◁ inLoop e m) ≫ (slide φ α).hom =
      (slide φ α).hom ≫ (α_ d₁ m₁ m).hom ≫
        d₁ ◁ (α.hom ≫ (α_ a₀ n m).inv ≫ outLoop (a₀ ≫ n) e ▷ m ≫ (α_ a₀ n m).hom ≫ α.inv) ≫
          (α_ d₁ m₁ m).inv := by
  have h : φ.inv ≫ d₁ ◁ outLoop (a₀ ≫ n) e ≫ φ.hom = outLoop (m ≫ d) e := by
    rw [← outLoop_comp₂, outLoop_natural, Iso.inv_hom_id_assoc]
  rw [← slide_carry, h, outLoop_whiskerRight]
  simp

/-- A loop at the middle of the torus which passes the seam is carried to a loop at the middle of
the torus before `m`. -/
theorem slide_outLoop_of_move (e : 𝟙 b ⟶ 𝟙 b) (f : 𝟙 b₁ ⟶ 𝟙 b₁)
    (hmove : outLoop (a₀ ≫ n) e = inLoop f (a₀ ≫ n)) :
    m ◁ (d ◁ inLoop e m) ≫ (slide φ α).hom = (slide φ α).hom ≫ (d₁ ◁ inLoop f m₁) ▷ m := by
  rw [slide_outLoop, hmove, ← slide_loop, slide_carry]

end BordismPresentation.Planar

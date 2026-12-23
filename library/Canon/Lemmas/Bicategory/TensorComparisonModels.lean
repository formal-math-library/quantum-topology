/-
Tensor comparisons with non-zero naturality, unit and counit cells on two small bicategories.
-/
import Canon.Lemmas.Bicategory.DeloopFourTwisted
import Canon.Lemmas.Bicategory.SkeletalZTwo

/-!
# Tensor comparisons with non-zero cells

Homomorphisms with tensor comparisons whose structure cells can be read as numbers.

* `DeloopFour.chiTw k i u`: on the homomorphism `scaleTw k i` of the double delooping of `ℤ/4`,
  naturality cells of value `i` and unit of value `u`.
* `SkeletalZTwo.productTwist`: the identity on cells of the skeletal 2-category on `ℤ/2`, with
  composition cell labelled `f g`; `SkeletalZTwo.chiProductTwist s t` is a tensor comparison on
  it with naturality cell `f₁ f₂ + s f₁ + t f₂` at `(f₁, f₂)`.
* `SkeletalZTwo.chiLinear s t` and `SkeletalZTwo.chiCollapse s t`: naturality cell
  `s f₁ + t f₂`, on the identity homomorphism and on the homomorphism `SkeletalZTwo.collapse`
  with all values identities.

In the skeletal 2-category the 1-cells vary, so a naturality cell can differ from the cell at an
identity 1-cell.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

namespace DeloopFour

/-- The tensor comparison of `scaleTw k i` with naturality cells of value `i` and unit of value
`u`. -/
def chiTw (k i u : ZMod 4) :
    Bicategory.Equivalence (((scaleTw k i).prod (scaleTw k i)).comp tensorAssociator.tensor)
      (tensorAssociator.tensor.comp (scaleTw k i)) :=
  Equivalence.mkOfAdjointifyCounit
    (Pseudofunctor.StrongTrans.isoMk (η := 𝟙 _)
      (θ := (homDataTw k i 0 0 0).χ.hom ≫ (homDataTw k i 0 0 0).χ.inv) (fun _ => isoOf u)
      fun _ => (by decide : ∀ i u : ZMod 4,
        u + (0 + (i + (0 + (-i + 0)))) = (0 + 0) + u) i u)
    (homDataTw k i 0 0 0).χ.counit

end DeloopFour

namespace SkeletalZTwo

/-- The homomorphism of `Pt` that is the identity on cells and has composition cell labelled
`f g`. -/
def productTwist : Pt ⥤ᵖ Pt where
  obj a := a
  map f := f
  map₂ η := η
  mapId _ := isoOfEq rfl
  mapComp f g := isoLbl (val f * val g) rfl
  map₂_whisker_left {a b c} f {g h} η := by
    apply cell_ext
    simp only [lbl_comp', lbl_whiskerLeft, lbl_isoLbl_hom, lbl_isoLbl_inv]
    rw [show val g = val h from η.eq, add_comm η.lbl, ← add_assoc, add_self, zero_add]
  map₂_whisker_right {a b c} {f g} η h := by
    apply cell_ext
    simp only [lbl_comp', lbl_whiskerRight, lbl_isoLbl_hom, lbl_isoLbl_inv]
    rw [show val f = val g from η.eq, add_comm η.lbl, ← add_assoc, add_self, zero_add]
  map₂_associator {a b c d} f g h := by
    cases a; cases b; cases c; cases d
    apply cell_ext
    revert f g h
    show ∀ (_ _ _ : ZMod 2), _
    decide
  map₂_left_unitor {a b} f := by
    cases a; cases b
    apply cell_ext
    revert f
    show ∀ (_ : ZMod 2), _
    decide
  map₂_right_unitor {a b} f := by
    cases a; cases b
    apply cell_ext
    revert f
    show ∀ (_ : ZMod 2), _
    decide

/-- The tensor comparison of the identity homomorphism of `Pt` with naturality cell
`s f₁ + t f₂` at `(f₁, f₂)`. -/
def chiLinear (s t : ZMod 2) :
    Bicategory.Equivalence (((Pseudofunctor.id Pt).prod (Pseudofunctor.id Pt)).comp
        tensorAssociator.tensor)
      (tensorAssociator.tensor.comp (Pseudofunctor.id Pt)) :=
  zEquiv _ _ (fun f => s * val f.1 + t * val f.2) (fun _ => rfl)
    (fun {a b} {f g} η => by
      rw [show val f.1 = val g.1 from η.1.eq, show val f.2 = val g.2 from η.2.eq]
      exact add_comm _ _)
    (fun a => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩
      revert s t
      decide)
    (fun {a b d} f g => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩; rcases b with ⟨⟨⟩, ⟨⟩⟩; rcases d with ⟨⟨⟩, ⟨⟩⟩
      rcases f with ⟨f₁, f₂⟩; rcases g with ⟨g₁, g₂⟩
      revert f₁ f₂ g₁ g₂ s t
      show ∀ (_ _ _ _ _ _ : ZMod 2), _
      decide)

/-- The tensor comparison of `productTwist` with naturality cell `f₁ f₂ + s f₁ + t f₂` at
`(f₁, f₂)`. -/
def chiProductTwist (s t : ZMod 2) :
    Bicategory.Equivalence ((productTwist.prod productTwist).comp tensorAssociator.tensor)
      (tensorAssociator.tensor.comp productTwist) :=
  zEquiv _ _ (fun f => val f.1 * val f.2 + s * val f.1 + t * val f.2) (fun _ => rfl)
    (fun {a b} {f g} η => by
      rw [show val f.1 = val g.1 from η.1.eq, show val f.2 = val g.2 from η.2.eq]
      exact add_comm _ _)
    (fun a => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩
      revert s t
      decide)
    (fun {a b d} f g => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩; rcases b with ⟨⟨⟩, ⟨⟩⟩; rcases d with ⟨⟨⟩, ⟨⟩⟩
      rcases f with ⟨f₁, f₂⟩; rcases g with ⟨g₁, g₂⟩
      revert f₁ f₂ g₁ g₂ s t
      show ∀ (_ _ _ _ _ _ : ZMod 2), _
      decide)

/-- The homomorphism of `Pt` that sends every 1-cell to the identity and every 2-cell to an
identity. -/
def collapse : Pt ⥤ᵖ Pt where
  obj a := a
  map _ := (0 : ZMod 2)
  map₂ _ := ⟨0, rfl⟩
  map₂_id _ := rfl
  map₂_comp _ _ := cell_ext (add_zero 0).symm
  mapId _ := isoOfEq rfl
  mapComp _ _ := isoOfEq (add_zero 0).symm
  map₂_whisker_left _ _ _ _ := cell_ext rfl
  map₂_whisker_right _ _ := cell_ext rfl
  map₂_associator _ _ _ := cell_ext rfl
  map₂_left_unitor _ := cell_ext rfl
  map₂_right_unitor _ := cell_ext rfl

/-- The tensor comparison of `collapse` with naturality cell `s f₁ + t f₂` at `(f₁, f₂)`. -/
def chiCollapse (s t : ZMod 2) :
    Bicategory.Equivalence ((collapse.prod collapse).comp tensorAssociator.tensor)
      (tensorAssociator.tensor.comp collapse) :=
  zEquiv _ _ (fun f => s * val f.1 + t * val f.2) (fun _ => rfl)
    (fun {a b} {f g} η => by
      rw [show val f.1 = val g.1 from η.1.eq, show val f.2 = val g.2 from η.2.eq]
      exact add_comm _ _)
    (fun a => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩
      revert s t
      decide)
    (fun {a b d} f g => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩; rcases b with ⟨⟨⟩, ⟨⟩⟩; rcases d with ⟨⟨⟩, ⟨⟩⟩
      rcases f with ⟨f₁, f₂⟩; rcases g with ⟨g₁, g₂⟩
      revert f₁ f₂ g₁ g₂ s t
      show ∀ (_ _ _ _ _ _ : ZMod 2), _
      decide)

end SkeletalZTwo

end CategoryTheory.Bicategory

/-
Cells over cells along a composite of homomorphisms.
-/
import Canon.Lemmas.Bicategory.OverPasting
import Canon.Lemmas.Bicategory.OverTransformation

/-!
# Cells over cells in two steps

Let `τ` be a transformation from `P` to the composite of `Q` and `F`. A square along `P` lies over
one along `Q` if the two commute with the squares of `τ` and squares along `F`.

* `CategoryTheory.Pseudofunctor.overCell_compOver`: composites of such squares.
* `CategoryTheory.Pseudofunctor.overCell_of_overCell`: 2-morphisms over a common one, along `P` and
  along `Q`, lie over one another along `F`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {E : Type u₃} [Bicategory.{w₃, v₃} E] {F : D ⥤ᵖ E} {P : B ⥤ᵖ E} {Q : B ⥤ᵖ D}
  {τ : P ⟶ Q.comp F} {z w x : E} {Z W X : D} {a b c : B} {i : z ⟶ F.obj Z} {j : w ⟶ F.obj W}
  {k : x ⟶ F.obj X} {e : z ⟶ P.obj a} {e₀ : Z ⟶ Q.obj a} {ne : e ≫ τ.app a ≅ i ≫ F.map e₀}
  {f : w ⟶ P.obj b} {f₀ : W ⟶ Q.obj b} {nf : f ≫ τ.app b ≅ j ≫ F.map f₀} {g : x ⟶ P.obj c}
  {g₀ : X ⟶ Q.obj c} {ng : g ≫ τ.app c ≅ k ≫ F.map g₀} {u : z ⟶ w} {u₀ : Z ⟶ W}
  {nu : u ≫ j ≅ i ≫ F.map u₀} {v : w ⟶ x} {v₀ : W ⟶ X} {nv : v ≫ k ≅ j ≫ F.map v₀} {p : a ⟶ b}
  {q : b ⟶ c} {n : u ≫ f ≅ e ≫ P.map p} {N : u₀ ≫ f₀ ≅ e₀ ≫ Q.map p}

/-- A composite of squares lies over one. -/
theorem overCell_compOver {m : v ≫ g ≅ f ≫ P.map q} {M : v₀ ≫ g₀ ≅ f₀ ≫ Q.map q}
    (h : F.OverCell (F.compOver nu nf) (F.compOver ne (τ.naturality p)) n.hom N.hom)
    (h' : F.OverCell (F.compOver nv ng) (F.compOver nf (τ.naturality q)) m.hom M.hom) :
    F.OverCell (F.compOver (F.compOver nu nv) ng) (F.compOver ne (τ.naturality (p ≫ q)))
      (P.compOver n m).hom (Q.compOver N M).hom := by
  have h₁ := OverCell.whiskerLeft ne (OverCell.inv (overCell_naturality_comp τ p q))
  exact (h.sqVPaste h').comp h₁

/-- 2-morphisms over a common one lie over one another. -/
theorem overCell_of_overCell (hf : Bicategory.IsEquivalence f₀) {u' : z ⟶ w} {u₀' : Z ⟶ W}
    {nu' : u' ≫ j ≅ i ≫ F.map u₀'} {p' : a ⟶ b} {n' : u' ≫ f ≅ e ≫ P.map p'}
    {N' : u₀' ≫ f₀ ≅ e₀ ≫ Q.map p'}
    (h : F.OverCell (F.compOver nu nf) (F.compOver ne (τ.naturality p)) n.hom N.hom)
    (h' : F.OverCell (F.compOver nu' nf) (F.compOver ne (τ.naturality p')) n'.hom N'.hom)
    {t : u ⟶ u'} {t₀ : u₀ ⟶ u₀'} {s : p ⟶ p'} (ht : P.OverCell n n' t s)
    (ht₀ : Q.OverCell N N' t₀ s) : F.OverCell nu nu' t t₀ := by
  have h₁ := OverCell.whiskerLeft (F := F) ne (τ.naturality_naturality s)
  have h₂ : F.OverCell (F.compOver nu nf) (F.compOver nu' nf) (t ▷ f) (t₀ ▷ f₀) :=
    ((h.comp h₁).comp h'.inv).of_eq ((Iso.comp_inv_eq n').2 ht.symm)
      (congrArg F.map₂ ((Iso.comp_inv_eq N').2 ht₀.symm))
  exact h₂.of_whiskerRight hf

end CategoryTheory.Pseudofunctor

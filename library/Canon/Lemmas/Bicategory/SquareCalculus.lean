/-
Squares in a bicategory with their two relations: 2-cells between the ends and 2-cells between
the legs.
-/
import Canon.Lemmas.Bicategory.SquarePaste
import Canon.Lemmas.Bicategory.SplitTensorMod

/-!
# The calculus of squares

A square `n : u ≫ x' ≅ x ≫ v` has the legs `u`, `v` and the ends `x`, `x'`.  Squares are pasted
along a common leg by `pasteNat` and along a common end by `sqVPaste`.  Two squares are compared
by 2-cells between the ends (`SquareComm`, legs fixed) or by 2-cells between the legs
(`LegsComm`, ends fixed).

## Main results

* `LegsComm.sqVPaste`, `SquareComm.sqVPaste`: both relations are closed under pasting along a
  common end.
* `pasteNat_sqVPaste`: the interchange of the two pastings.
* `LegsComm.congr_ends`: a relation between legs transports along invertible 2-cells of the ends.
* `SquareComm.transpose`: a cube read on another pair of opposite faces.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' c' : B}

/-- The 2-cells `s : u ⟶ u₂` and `t : v ⟶ v₂` between the legs of two squares with the same ends
commute with the squares. -/
def LegsComm {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) (m : u₂ ≫ x' ≅ x ≫ v₂) (s : u ⟶ u₂) (t : v ⟶ v₂) : Prop :=
  s ▷ x' ≫ m.hom = n.hom ≫ x ◁ t

namespace LegsComm

variable {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ u₃ : a ⟶ a'} {v v₂ v₃ : b ⟶ b'}

/-- Commuting pairs of 2-cells between legs compose. -/
theorem comp {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {k : u₃ ≫ x' ≅ x ≫ v₃} {s : u ⟶ u₂}
    {t : v ⟶ v₂} {s' : u₂ ⟶ u₃} {t' : v₂ ⟶ v₃} (h : LegsComm n m s t)
    (h' : LegsComm m k s' t') : LegsComm n k (s ≫ s') (t ≫ t') := by
  unfold LegsComm at *
  rw [comp_whiskerRight, Category.assoc, h', ← Category.assoc, h, Category.assoc,
    whiskerLeft_comp]

/-- The inverses of commuting invertible 2-cells between legs commute. -/
theorem inv {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} (s : u ≅ u₂) (t : v ≅ v₂)
    (h : LegsComm n m s.hom t.hom) : LegsComm m n s.inv t.inv := by
  unfold LegsComm at *
  rw [← cancel_epi (s.hom ▷ x'), ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp, ← Category.assoc, h, Category.assoc, ← whiskerLeft_comp,
    Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- Identity 2-cells commute with a square. -/
theorem refl (n : u ≫ x' ≅ x ≫ v) : LegsComm n n (𝟙 u) (𝟙 v) := by
  simp [LegsComm]

/-- Pasting along a common end: the 2-cells between the legs compose horizontally. -/
theorem sqVPaste {x'' : c ⟶ c'} {p p₂ : b ⟶ c} {q q₂ : b' ⟶ c'} {k : a ⟶ a'} {k' : b ⟶ b'}
    {r r₂ : a ⟶ b} {l l₂ : a' ⟶ b'}
    {σ : r ≫ k' ≅ k ≫ l} {σ₂ : r₂ ≫ k' ≅ k ≫ l₂} {τ : p ≫ x'' ≅ k' ≫ q}
    {τ₂ : p₂ ≫ x'' ≅ k' ≫ q₂} {s : r ⟶ r₂} {t : l ⟶ l₂} {s' : p ⟶ p₂} {t' : q ⟶ q₂}
    (h : LegsComm σ σ₂ s t) (h' : LegsComm τ τ₂ s' t') :
    LegsComm (Bicategory.sqVPaste σ τ) (Bicategory.sqVPaste σ₂ τ₂) (s ▷ p ≫ r₂ ◁ s')
      (t ▷ q ≫ l₂ ◁ t') := by
  unfold LegsComm at *
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ s ▷ (p ≫ x'') ⊗≫ r₂ ◁ (s' ▷ x'' ≫ τ₂.hom) ⊗≫ σ₂.hom ▷ q₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (s ▷ (p ≫ x'') ≫ r₂ ◁ τ.hom) ⊗≫ ((r₂ ≫ k') ◁ t' ≫ σ₂.hom ▷ q₂) ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ r ◁ τ.hom ⊗≫ (s ▷ k' ≫ σ₂.hom) ▷ q ⊗≫ (k ≫ l₂) ◁ t' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange σ₂.hom t']; bicategory
    _ = _ := by
      rw [h]; bicategory

/-- A commuting pair of 2-cells between legs is transported along invertible 2-cells between the
ends of the squares. -/
theorem congr_ends {y : a ⟶ b} {y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂}
    {n' : u ≫ y' ≅ y ≫ v} {m' : u₂ ≫ y' ≅ y ≫ v₂} (e : x ≅ y) (e' : x' ≅ y') {s : u ⟶ u₂}
    {t : v ⟶ v₂} (hn : SquareComm n n' e.hom e'.hom) (hm : SquareComm m m' e.hom e'.hom)
    (h : LegsComm n m s t) : LegsComm n' m' s t := by
  unfold LegsComm SquareComm at *
  rw [← cancel_epi (u ◁ e'.hom), reassoc_of% hn, ← whisker_exchange e.hom t, ← reassoc_of% h,
    ← hm, whisker_exchange_assoc s e'.hom]

end LegsComm

/-- The interchange of pasting along legs and pasting along ends. -/
theorem pasteNat_sqVPaste {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {x₁ : a₀ ⟶ a₁}
    {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁)
    (τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂) :
    pasteNat (sqVPaste σ₁ τ₁) (sqVPaste σ₂ τ₂) =
      sqVPaste (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂) :=
  sqPaste2_sqVPaste σ₁ σ₂ τ₁ τ₂

namespace SquareComm

/-- Pasting along a common end. -/
theorem sqVPaste {u : a ⟶ b} {v : b ⟶ c} {u' : a' ⟶ b'} {v' : b' ⟶ c'} {x y : a ⟶ a'}
    {x₂ y₂ : b ⟶ b'} {x₃ y₃ : c ⟶ c'} {n : u ≫ x₂ ≅ x ≫ u'} {n' : u ≫ y₂ ≅ y ≫ u'}
    {m : v ≫ x₃ ≅ x₂ ≫ v'} {m' : v ≫ y₃ ≅ y₂ ≫ v'} {e : x ⟶ y} {e₂ : x₂ ⟶ y₂}
    {e₃ : x₃ ⟶ y₃} (h : SquareComm n n' e e₂) (h' : SquareComm m m' e₂ e₃) :
    SquareComm (Bicategory.sqVPaste n m) (Bicategory.sqVPaste n' m') e e₃ := by
  unfold SquareComm at *
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ u ◁ (v ◁ e₃ ≫ m'.hom) ⊗≫ n'.hom ▷ v' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ u ◁ m.hom ⊗≫ (u ◁ e₂ ≫ n'.hom) ▷ v' ⊗≫ 𝟙 _ := by rw [h']; bicategory
    _ = _ := by rw [h]; bicategory

/-- Identity 2-cells commute with a square. -/
theorem refl {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) :
    SquareComm n n (𝟙 x) (𝟙 x') := by
  simp [SquareComm]

/-- A cube whose front and back faces are `w` and `w'`, read on another pair of opposite
faces. -/
theorem transpose {m : a ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'} {d : B} {d' : B}
    {P : c ⟶ a} {P' : c' ⟶ a'} {Q : a ⟶ b} {Q' : a' ⟶ b'} {k : d ⟶ d'}
    {R : c ⟶ d} {R' : c' ⟶ d'} {S : d ⟶ b} {S' : d' ⟶ b'}
    (L₁ : u ≫ P' ≅ P ≫ m) (L₂ : m ≫ Q' ≅ Q ≫ v) (R₁ : u ≫ R' ≅ R ≫ k) (R₂ : k ≫ S' ≅ S ≫ v)
    (w : P ≫ Q ≅ R ≫ S) (w' : P' ≫ Q' ≅ R' ≫ S')
    (h : SquareComm (pasteNat L₁ L₂) (pasteNat R₁ R₂) w.hom w'.hom) :
    SquareComm (pasteNat w R₂.symm) (pasteNat L₁.symm w') R₁.inv L₂.inv := by
  unfold SquareComm at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ P ◁ L₂.inv ⊗≫ L₁.inv ▷ Q' ⊗≫ (u ◁ w'.hom ≫ (α_ _ _ _).inv ≫ R₁.hom ▷ S' ≫
          (α_ _ _ _).hom ≫ R ◁ R₂.hom ≫ (α_ _ _ _).inv) ⊗≫ R ◁ R₂.inv ⊗≫ R₁.inv ▷ S' ⊗≫
          𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ P ◁ L₂.inv ⊗≫ L₁.inv ▷ Q' ⊗≫ u ◁ w'.hom ⊗≫ (R₁.hom ≫ 𝟙 (R ≫ k) ≫
              R₁.inv) ▷ S' ⊗≫ 𝟙 _ := by
          simp only [Category.id_comp, Iso.hom_inv_id, id_whiskerRight]
          bicategory
        _ = 𝟙 _ ⊗≫ P ◁ L₂.inv ⊗≫ L₁.inv ▷ Q' ⊗≫ u ◁ w'.hom ⊗≫ R₁.hom ▷ S' ⊗≫
              R ◁ (R₂.hom ≫ R₂.inv) ⊗≫ R₁.inv ▷ S' ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ L₂.inv ⊗≫ (L₁.inv ≫ L₁.hom) ▷ Q' ⊗≫ P ◁ L₂.hom ⊗≫ w.hom ▷ v ⊗≫
          R ◁ R₂.inv ⊗≫ R₁.inv ▷ S' ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (L₂.inv ≫ L₂.hom) ⊗≫ w.hom ▷ v ⊗≫ R ◁ R₂.inv ⊗≫ R₁.inv ▷ S' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

/-- Commuting 2-cells between legs commute, between ends, with the inverse squares. -/
theorem of_legsComm {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm n m s t) : SquareComm n.symm m.symm s t := by
  unfold LegsComm at h
  unfold SquareComm
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi n.hom, ← Category.assoc, ← h]
  simp

/-- Invertible 2-cells between ends commute with a square and a second one whose inverse is the
conjugate of the inverse of the first. -/
theorem of_inv_eq {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} (e : x ≅ y) (e' : x' ≅ y')
    (h : m.inv = e.inv ▷ v ≫ n.inv ≫ u ◁ e'.hom) : SquareComm n m e.hom e'.hom := by
  unfold SquareComm
  rw [← cancel_mono m.inv, Category.assoc, Category.assoc, m.hom_inv_id, Category.comp_id, h]
  simp

end SquareComm

/-- The inverse of squares pasted along ends is the pasting of the inverses along legs. -/
theorem sqVPaste_symm {u : a ⟶ b} {v : b ⟶ c} {u' : a' ⟶ b'} {v' : b' ⟶ c'} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') :
    (sqVPaste σ τ).symm = pasteNat σ.symm τ.symm := by
  ext
  simp only [sqVPaste, pasteNat, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]

/-- A square with the same legs and with ends replaced along isomorphisms. -/
def conjSquare {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) (e : x ≅ y) (e' : x' ≅ y') : u ≫ y' ≅ y ≫ v :=
  whiskerLeftIso u e'.symm ≪≫ n ≪≫ whiskerRightIso e v

/-- The isomorphisms commute with a square and its conjugate. -/
theorem conjSquare_squareComm {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) (e : x ≅ y) (e' : x' ≅ y') :
    SquareComm n (conjSquare n e e') e.hom e'.hom := by
  simp [SquareComm, conjSquare]

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The image of a square pasted along ends, against the pasting of the images. -/
theorem mapSquare_sqVPaste (F : B ⥤ᵖ C) {a a' b b' c c' : B} {u : a ⟶ b} {u' : a' ⟶ b'}
    {v : b ⟶ c} {v' : b' ⟶ c'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u')
    (τ : v ≫ z ≅ y ≫ v') :
    LegsComm (sqVPaste (F.mapSquare σ) (F.mapSquare τ)) (F.mapSquare (sqVPaste σ τ))
      (F.mapComp u v).inv (F.mapComp u' v').inv :=
  F.mapSq_sqVPaste σ τ

/-- The image of three squares pasted along ends, against the pasting of the images. -/
theorem mapSquare_sqVPaste₃ (F : B ⥤ᵖ C) {a a' b b' c c' d d' : B} {u : a ⟶ b} {u' : a' ⟶ b'}
    {v : b ⟶ c} {v' : b' ⟶ c'} {w : c ⟶ d} {w' : c' ⟶ d'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {o : d ⟶ d'} (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') (υ : w ≫ o ≅ z ≫ w') :
    LegsComm (sqVPaste (F.mapSquare σ) (sqVPaste (F.mapSquare τ) (F.mapSquare υ)))
      (F.mapSquare (sqVPaste σ (sqVPaste τ υ))) (F.mapComp₃ u v w).inv
      (F.mapComp₃ u' v' w').inv := by
  have h := ((LegsComm.refl (F.mapSquare σ)).sqVPaste (F.mapSquare_sqVPaste τ υ)).comp
    (F.mapSquare_sqVPaste σ (sqVPaste τ υ))
  simpa [Pseudofunctor.mapComp₃] using h

/-- The image of the inverse of a square is the inverse of the image. -/
theorem mapSquare_symm (F : B ⥤ᵖ C) {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {x : a ⟶ a'}
    {y : b ⟶ b'} (σ : u ≫ y ≅ x ≫ u') : F.mapSquare σ.symm = (F.mapSquare σ).symm := by
  ext
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]

/-- The image of commuting 2-cells between legs commutes with the images of the squares. -/
theorem mapSquare_legsComm (F : B ⥤ᵖ C) {a a' b b' : B} {u u₂ : a ⟶ b} {v v₂ : a' ⟶ b'}
    {x : a ⟶ a'} {x' : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂}
    {t : v ⟶ v₂} (h : LegsComm n m s t) :
    LegsComm (F.mapSquare n) (F.mapSquare m) (F.map₂ s) (F.map₂ t) :=
  F.mapSq_legs h

end CategoryTheory.Pseudofunctor

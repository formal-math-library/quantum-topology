/-
Pasted squares of pseudofunctors and of the associator.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LeftNatural
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# Pasted squares for the pentagon at a unit

## Main results

* `BordismPresentation.MappingClass.pentagon_unit`: a pentagon with two inputs contracted by
  triangles, in any bicategory.
* `BordismPresentation.MappingClass.prism_residual`, `middle_residual`: its two residual squares.
* `BordismPresentation.MappingClass.tensorLeftAssoc_square`, `tensorRightAssoc_square`: squares
  under the two bracketings of a triple tensor product.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section General

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {P Q : B ⥤ᵖ C} (θ : P ⟶ Q)
  {x y y' z : B} {f : x ⟶ y} {g : y ⟶ z}

/-- Naturality at a composite merged into one 1-cell. -/
theorem naturality_merge {h : x ⟶ z} (a : f ≫ g ⟶ h) :
    𝟙 (P.map f ≫ P.map g ≫ θ.app z) ⊗≫ P.map f ◁ (θ.naturality g).hom ⊗≫
        (θ.naturality f).hom ▷ Q.map g ⊗≫ θ.app x ◁ ((Q.mapComp f g).inv ≫ Q.map₂ a) =
      𝟙 _ ⊗≫ ((P.mapComp f g).inv ≫ P.map₂ a) ▷ θ.app z ⊗≫ (θ.naturality h).hom := by
  have h' := θ.naturality_naturality a
  rw [Pseudofunctor.StrongTrans.naturality_comp_hom] at h'
  have h'' := congrArg (fun t => (P.mapComp f g).inv ▷ θ.app z ≫ t) h'
  simp [bicategoricalComp] at h'' ⊢
  rw [h'']; simp

/-- Naturality at a square. -/
theorem naturality_square {f' : x ⟶ y'} {g' : y' ⟶ z} (a : f ≫ g ⟶ f' ≫ g') :
    𝟙 (P.map f ≫ P.map g ≫ θ.app z) ⊗≫ P.map f ◁ (θ.naturality g).hom ⊗≫
        (θ.naturality f).hom ▷ Q.map g ⊗≫ θ.app x ◁ mapSquare Q a =
      𝟙 _ ⊗≫ mapSquare P a ▷ θ.app z ⊗≫ P.map f' ◁ (θ.naturality g').hom ⊗≫
        (θ.naturality f').hom ▷ Q.map g' ⊗≫ 𝟙 _ := by
  have h' := θ.naturality_naturality a
  rw [Pseudofunctor.StrongTrans.naturality_comp_hom,
    Pseudofunctor.StrongTrans.naturality_comp_hom] at h'
  have h'' := congrArg (fun t => (P.mapComp f g).inv ▷ θ.app z ≫ t ≫
    θ.app x ◁ (Q.mapComp f' g').hom) h'
  simp [mapSquare, bicategoricalComp] at h'' ⊢
  rw [h'']; simp

/-- A triangle of 2-cells through a pseudofunctor. -/
theorem mapped_triangle (T : B ⥤ᵖ C) {w : B} {J : x ⟶ y} {n : y ⟶ z} {m : z ⟶ w} {a : y ⟶ y'}
    {n' : y' ⟶ z} {r : x ⟶ z} (α : n ≫ m ⟶ a ≫ n' ≫ m) (R : J ≫ n ⟶ r) (M : J ≫ a ≫ n' ⟶ r)
    (h : J ◁ α ≫ J ◁ (α_ a n' m).inv ≫ (α_ J (a ≫ n') m).inv ≫ M ▷ m =
      (α_ J n m).inv ≫ R ▷ m) :
    𝟙 (T.map J ≫ T.map n ≫ T.map m) ⊗≫ T.map J ◁ ((T.mapComp n m).inv ≫ T.map₂ α ≫
        (T.mapComp a (n' ≫ m)).hom ≫ T.map a ◁ (T.mapComp n' m).hom) ⊗≫
        (T.map J ◁ (T.mapComp a n').inv ≫ (T.mapComp J (a ≫ n')).inv ≫ T.map₂ M) ▷ T.map m =
      𝟙 _ ⊗≫ ((T.mapComp J n).inv ≫ T.map₂ R) ▷ T.map m ⊗≫ 𝟙 _ := by
  have h' := congrArg (fun t => T.map J ◁ (T.mapComp n m).inv ≫
    (T.mapComp J (n ≫ m)).inv ≫ T.map₂ t ≫ (T.mapComp r m).hom) h
  simp [bicategoricalComp, T.map₂_iso_inv] at h' ⊢
  simp [h']

/-- A flat pasting of squares through a pseudofunctor. -/
theorem mapped_flat (T : B ⥤ᵖ C) {w p q : B} {H : x ⟶ y} {F : y ⟶ z} {n' : z ⟶ w} {l₁ : y ⟶ w}
    {P' : x ⟶ p} {g₅ : p ⟶ z} {g₆ : p ⟶ q} {n : q ⟶ w} {l₇ : x ⟶ q} (l : F ≫ n' ≅ l₁)
    (s : H ≫ F ⟶ P' ≫ g₅) (c : g₅ ≫ n' ⟶ g₆ ≫ n) (e : P' ≫ g₆ ⟶ l₇) (φ : H ≫ l₁ ⟶ l₇ ≫ n)
    (h : H ◁ l.inv ≫ (α_ H F n').inv ≫ s ▷ n' ≫ (α_ P' g₅ n').hom ≫ P' ◁ c ≫
      (α_ P' g₆ n).inv ≫ e ▷ n = φ) :
    𝟙 (T.map H ≫ T.map l₁) ⊗≫ T.map H ◁ ((T.mapComp F n').symm ≪≫ T.map₂Iso l).inv ⊗≫
        mapSquare T s ▷ T.map n' ⊗≫ T.map P' ◁ mapSquare T c ⊗≫
        ((T.mapComp P' g₆).inv ≫ T.map₂ e) ▷ T.map n =
      mapSquare T φ := by
  subst h
  simp [mapSquare, bicategoricalComp, T.map₂_iso_inv]

/-- A contraction after a square through a pseudofunctor. -/
theorem mapped_contract (T : B ⥤ᵖ C) {z' w : B} {J : x ⟶ y} {a : y ⟶ z} {n : z ⟶ w}
    {a' : x ⟶ z'} {J' : z' ⟶ z} {l₁ : z' ⟶ w} {r : x ⟶ w} (v : J ≫ a ⟶ a' ≫ J')
    (l : J' ≫ n ⟶ l₁) (e : a' ≫ l₁ ⟶ r) :
    T.map J ◁ (T.mapComp a n).inv ≫ (T.mapComp J (a ≫ n)).inv ≫
        T.map₂ ((α_ J a n).inv ≫ v ▷ n ≫ (α_ a' J' n).hom ≫ a' ◁ l ≫ e) =
      (α_ _ _ _).inv ≫ mapSquare T v ▷ T.map n ≫ (α_ _ _ _).hom ≫
        T.map a' ◁ ((T.mapComp J' n).inv ≫ T.map₂ l) ≫ (T.mapComp a' l₁).inv ≫ T.map₂ e := by
  simp [mapSquare, T.map₂_iso_inv]

/-- A square followed by two cells through a pseudofunctor. -/
theorem mapped_leftPath (T : B ⥤ᵖ C) {p q w : B} {P : x ⟶ y} {g₁ : y ⟶ z} {n : z ⟶ w}
    {G : x ⟶ p} {J : p ⟶ z} {r₁ : p ⟶ w} {r₂ : x ⟶ q} {n₂ : q ⟶ w} (σ : P ≫ g₁ ⟶ G ≫ J)
    (R : J ≫ n ⟶ r₁) (N : G ≫ r₁ ⟶ r₂ ≫ n₂) :
    T.map P ◁ (T.mapComp g₁ n).inv ≫ (T.mapComp P (g₁ ≫ n)).inv ≫
        T.map₂ ((α_ P g₁ n).inv ≫ σ ▷ n ≫ (α_ G J n).hom ≫ G ◁ R ≫ N) ≫
          (T.mapComp r₂ n₂).hom =
      (α_ _ _ _).inv ≫ mapSquare T σ ▷ T.map n ≫ (α_ _ _ _).hom ≫
        T.map G ◁ ((T.mapComp J n).inv ≫ T.map₂ R) ≫ mapSquare T N := by
  simp [mapSquare, T.map₂_iso_inv]

/-- An associativity followed by a contraction through a pseudofunctor. -/
theorem mapped_rightPath (T : B ⥤ᵖ C) {p q w : B} {P : x ⟶ y} {g₁ : y ⟶ z} {n : z ⟶ w}
    {a₁ : y ⟶ p} {g₂ : p ⟶ q} {n₂ : q ⟶ w} {r₂ : x ⟶ q} (α : g₁ ≫ n ⟶ a₁ ≫ g₂ ≫ n₂)
    (S : P ≫ a₁ ≫ g₂ ⟶ r₂) :
    T.map P ◁ (T.mapComp g₁ n).inv ≫ (T.mapComp P (g₁ ≫ n)).inv ≫
        T.map₂ (P ◁ α ≫ P ◁ (α_ a₁ g₂ n₂).inv ≫ (α_ P (a₁ ≫ g₂) n₂).inv ≫ S ▷ n₂) ≫
          (T.mapComp r₂ n₂).hom =
      T.map P ◁ ((T.mapComp g₁ n).inv ≫ T.map₂ α ≫ (T.mapComp a₁ (g₂ ≫ n₂)).hom ≫
          T.map a₁ ◁ (T.mapComp g₂ n₂).hom) ≫ T.map P ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (T.map P ◁ (T.mapComp a₁ g₂).inv ≫ (T.mapComp P (a₁ ≫ g₂)).inv ≫ T.map₂ S) ▷
          T.map n₂ := by
  simp [T.map₂_iso_inv]

end General

section Pasting

variable {B : Type*} [Bicategory B] {W₀ W₁ W₂ W₃ W₄ W₅ U V₁ V₂ V₃ Y Y' : B}

/-- A pentagon with two of its inputs contracted by triangles, the rest given by
two residual squares, is an equation of the remaining cells. -/
theorem pentagon_unit {P : W₀ ⟶ W₁} {g₁ : W₁ ⟶ W₂} {a₁ : W₁ ⟶ V₁} {g₂ : V₁ ⟶ W₂} {n : W₂ ⟶ W₃}
    {a : W₂ ⟶ W₅} {n' : W₅ ⟶ W₃} {m : W₃ ⟶ W₄} {b : V₁ ⟶ V₂} {g₃ : V₂ ⟶ W₅} {a₃ : V₂ ⟶ V₃}
    {g₄ : V₃ ⟶ W₅} {aL : W₁ ⟶ U} {g₅ : U ⟶ W₅} {g₆ : U ⟶ W₂} {aR : U ⟶ V₃}
    {J : Y ⟶ W₂} {G : W₀ ⟶ Y} {r₁ : Y ⟶ W₃} {J' : Y' ⟶ V₂} {Q : W₀ ⟶ Y'} {r₃ : Y' ⟶ W₅}
    {r₂ : W₀ ⟶ W₂}
    (α : n ≫ m ≅ a ≫ n' ≫ m) (α₁ : g₁ ≫ n ≅ a₁ ≫ g₂ ≫ n) (nm : g₂ ≫ a ≅ b ≫ g₃)
    (α₃ : g₃ ≫ n' ≅ a₃ ≫ g₄ ≫ n') (π : a₁ ≫ b ≫ a₃ ≅ aL ≫ aR) (nL : g₁ ≫ a ≅ aL ≫ g₅)
    (c : g₅ ≫ n' ≅ g₆ ≫ n) (nR : g₆ ≫ a ≅ aR ≫ g₄)
    (R : J ≫ n ≅ r₁) (M : J ≫ a ≫ n' ≅ r₁) (R' : J' ≫ g₃ ≅ r₃) (M' : J' ≫ a₃ ≫ g₄ ≅ r₃)
    (σ₁ : P ≫ g₁ ≅ G ≫ J) (σ₃ : P ≫ a₁ ≫ b ≅ Q ≫ J') (M₂ : P ≫ aL ≫ g₆ ≅ r₂)
    (S₂ : P ≫ a₁ ≫ g₂ ⟶ r₂) (N : G ≫ r₁ ⟶ r₂ ≫ n)
    (hpen : 𝟙 (g₁ ≫ n ≫ m) ⊗≫ α₁.hom ▷ m ⊗≫ (a₁ ≫ g₂) ◁ α.hom ⊗≫
        a₁ ◁ nm.hom ▷ (n' ≫ m) ⊗≫ (a₁ ≫ b) ◁ α₃.hom ▷ m ⊗≫ π.hom ▷ (g₄ ≫ n' ≫ m) ⊗≫
        𝟙 (aL ≫ aR ≫ g₄ ≫ n' ≫ m) =
      g₁ ◁ α.hom ⊗≫ nL.hom ▷ (n' ≫ m) ⊗≫ aL ◁ c.hom ▷ m ⊗≫ (aL ≫ g₆) ◁ α.hom ⊗≫
        aL ◁ nR.hom ▷ (n' ≫ m) ⊗≫ 𝟙 _)
    (ht : J ◁ α.hom ⊗≫ M.hom ▷ m = 𝟙 _ ⊗≫ R.hom ▷ m)
    (ht' : J' ◁ α₃.hom ⊗≫ M'.hom ▷ n' = 𝟙 _ ⊗≫ R'.hom ▷ n')
    (he : 𝟙 (G ≫ r₁) ⊗≫ G ◁ M.inv ⊗≫ σ₁.inv ▷ (a ≫ n') ⊗≫ P ◁ nL.hom ▷ n' ⊗≫
      (P ≫ aL) ◁ c.hom ⊗≫ M₂.hom ▷ n ⊗≫ 𝟙 (r₂ ≫ n) = N)
    (hx : 𝟙 (r₂ ≫ a) ⊗≫ M₂.inv ▷ a ⊗≫ (P ≫ aL) ◁ nR.hom ⊗≫ P ◁ π.inv ▷ g₄ ⊗≫
      σ₃.hom ▷ (a₃ ≫ g₄) ⊗≫ Q ◁ M'.hom ⊗≫ Q ◁ R'.inv ⊗≫ σ₃.inv ▷ g₃ ⊗≫
      (P ≫ a₁) ◁ nm.inv ⊗≫ S₂ ▷ a ⊗≫ 𝟙 (r₂ ≫ a) = 𝟙 _) :
    𝟙 (P ≫ g₁ ≫ n ≫ m) ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ S₂ ▷ (n ≫ m) ⊗≫ 𝟙 (r₂ ≫ n ≫ m) =
      𝟙 _ ⊗≫ σ₁.hom ▷ (n ≫ m) ⊗≫ G ◁ R.hom ▷ m ⊗≫ N ▷ m ⊗≫ 𝟙 _ := by
  have ht₁ : J ◁ α.hom = 𝟙 _ ⊗≫ (R.hom ≫ M.inv) ▷ m ⊗≫ 𝟙 _ := by
    calc J ◁ α.hom = J ◁ α.hom ⊗≫ (M.hom ≫ M.inv) ▷ m ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = (J ◁ α.hom ⊗≫ M.hom ▷ m) ⊗≫ M.inv ▷ m ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [ht]; bicategory
  have ht₃ : J' ◁ α₃.hom = 𝟙 _ ⊗≫ (R'.hom ≫ M'.inv) ▷ n' ⊗≫ 𝟙 _ := by
    calc J' ◁ α₃.hom = J' ◁ α₃.hom ⊗≫ (M'.hom ≫ M'.inv) ▷ n' ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = (J' ◁ α₃.hom ⊗≫ M'.hom ▷ n') ⊗≫ M'.inv ▷ n' ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [ht']; bicategory
  let T : P ≫ aL ≫ aR ≫ g₄ ≫ n' ≫ m ⟶ r₂ ≫ n ≫ m :=
    𝟙 _ ⊗≫ P ◁ π.inv ▷ (g₄ ≫ n' ≫ m) ⊗≫ σ₃.hom ▷ (a₃ ≫ g₄ ≫ n' ≫ m) ⊗≫
      Q ◁ M'.hom ▷ (n' ≫ m) ⊗≫ Q ◁ R'.inv ▷ (n' ≫ m) ⊗≫ σ₃.inv ▷ (g₃ ≫ n' ≫ m) ⊗≫
      (P ≫ a₁) ◁ nm.inv ▷ (n' ≫ m) ⊗≫ S₂ ▷ (a ≫ n' ≫ m) ⊗≫ r₂ ◁ α.inv ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ ((P ≫ a₁ ≫ g₂) ◁ α.hom ≫ S₂ ▷ (a ≫ n' ≫ m)) ⊗≫
        r₂ ◁ α.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        calc _ = 𝟙 _ ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ S₂ ▷ (n ≫ m) ⊗≫
              r₂ ◁ (α.hom ≫ α.inv) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
          _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ (P ≫ a₁ ≫ g₂) ◁ α.hom ⊗≫
        (P ≫ a₁) ◁ (nm.hom ≫ nm.inv) ▷ (n' ≫ m) ⊗≫
        S₂ ▷ (a ≫ n' ≫ m) ⊗≫ r₂ ◁ α.inv ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ (P ≫ a₁ ≫ g₂) ◁ α.hom ⊗≫
        (P ≫ a₁) ◁ nm.hom ▷ (n' ≫ m) ⊗≫
        (σ₃.hom ≫ σ₃.inv) ▷ (g₃ ≫ n' ≫ m) ⊗≫ (P ≫ a₁) ◁ nm.inv ▷ (n' ≫ m) ⊗≫
        S₂ ▷ (a ≫ n' ≫ m) ⊗≫ r₂ ◁ α.inv ⊗≫ 𝟙 _ := by
        rw [σ₃.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ (P ≫ a₁ ≫ g₂) ◁ α.hom ⊗≫
        (P ≫ a₁) ◁ nm.hom ▷ (n' ≫ m) ⊗≫ σ₃.hom ▷ (g₃ ≫ n' ≫ m) ⊗≫
        Q ◁ R'.hom ▷ (n' ≫ m) ⊗≫ Q ◁ (M'.inv ≫ M'.hom) ▷ (n' ≫ m) ⊗≫
        Q ◁ R'.inv ▷ (n' ≫ m) ⊗≫ σ₃.inv ▷ (g₃ ≫ n' ≫ m) ⊗≫
        (P ≫ a₁) ◁ nm.inv ▷ (n' ≫ m) ⊗≫
        S₂ ▷ (a ≫ n' ≫ m) ⊗≫ r₂ ◁ α.inv ⊗≫ 𝟙 _ := by
        rw [M'.inv_hom_id]
        calc _ = 𝟙 _ ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ (P ≫ a₁ ≫ g₂) ◁ α.hom ⊗≫
              (P ≫ a₁) ◁ nm.hom ▷ (n' ≫ m) ⊗≫ σ₃.hom ▷ (g₃ ≫ n' ≫ m) ⊗≫
              Q ◁ (R'.hom ≫ R'.inv) ▷ (n' ≫ m) ⊗≫ σ₃.inv ▷ (g₃ ≫ n' ≫ m) ⊗≫
              (P ≫ a₁) ◁ nm.inv ▷ (n' ≫ m) ⊗≫
              S₂ ▷ (a ≫ n' ≫ m) ⊗≫ r₂ ◁ α.inv ⊗≫ 𝟙 _ := by
              rw [R'.hom_inv_id]; bicategory
          _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ (P ≫ a₁ ≫ g₂) ◁ α.hom ⊗≫
        (P ≫ a₁) ◁ nm.hom ▷ (n' ≫ m) ⊗≫
        (σ₃.hom ▷ (g₃ ≫ n') ≫ (Q ≫ J') ◁ α₃.hom) ▷ m ⊗≫
        Q ◁ M'.hom ▷ (n' ≫ m) ⊗≫
        Q ◁ R'.inv ▷ (n' ≫ m) ⊗≫ σ₃.inv ▷ (g₃ ≫ n' ≫ m) ⊗≫
        (P ≫ a₁) ◁ nm.inv ▷ (n' ≫ m) ⊗≫
        S₂ ▷ (a ≫ n' ≫ m) ⊗≫ r₂ ◁ α.inv ⊗≫ 𝟙 _ := by
        rw [comp_whiskerLeft Q J' α₃.hom, ht₃]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ α₁.hom ▷ m ⊗≫ (P ≫ a₁ ≫ g₂) ◁ α.hom ⊗≫
        (P ≫ a₁) ◁ nm.hom ▷ (n' ≫ m) ⊗≫ (P ≫ a₁ ≫ b) ◁ α₃.hom ▷ m ⊗≫
        P ◁ (π.hom ≫ π.inv) ▷ (g₄ ≫ n' ≫ m) ⊗≫
        σ₃.hom ▷ (a₃ ≫ g₄ ≫ n' ≫ m) ⊗≫ Q ◁ M'.hom ▷ (n' ≫ m) ⊗≫
        Q ◁ R'.inv ▷ (n' ≫ m) ⊗≫ σ₃.inv ▷ (g₃ ≫ n' ≫ m) ⊗≫
        (P ≫ a₁) ◁ nm.inv ▷ (n' ≫ m) ⊗≫
        S₂ ▷ (a ≫ n' ≫ m) ⊗≫ r₂ ◁ α.inv ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (𝟙 (g₁ ≫ n ≫ m) ⊗≫ α₁.hom ▷ m ⊗≫ (a₁ ≫ g₂) ◁ α.hom ⊗≫
        a₁ ◁ nm.hom ▷ (n' ≫ m) ⊗≫ (a₁ ≫ b) ◁ α₃.hom ▷ m ⊗≫ π.hom ▷ (g₄ ≫ n' ≫ m) ⊗≫
        𝟙 (aL ≫ aR ≫ g₄ ≫ n' ≫ m)) ⊗≫ T := by
        simp only [T]; bicategory
    _ = 𝟙 _ ⊗≫ (σ₁.hom ≫ σ₁.inv) ▷ (n ≫ m) ⊗≫ (P ≫ g₁) ◁ α.hom ⊗≫
        P ◁ nL.hom ▷ (n' ≫ m) ⊗≫
        (P ≫ aL) ◁ c.hom ▷ m ⊗≫ (M₂.hom ≫ M₂.inv) ▷ (n ≫ m) ⊗≫
        (P ≫ aL ≫ g₆) ◁ α.hom ⊗≫ (P ≫ aL) ◁ nR.hom ▷ (n' ≫ m) ⊗≫ T := by
        rw [hpen, Iso.hom_inv_id, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ σ₁.hom ▷ (n ≫ m) ⊗≫ (σ₁.inv ▷ (n ≫ m) ≫ (P ≫ g₁) ◁ α.hom) ⊗≫
        P ◁ nL.hom ▷ (n' ≫ m) ⊗≫ (P ≫ aL) ◁ c.hom ▷ m ⊗≫ M₂.hom ▷ (n ≫ m) ⊗≫
        (M₂.inv ▷ (n ≫ m) ≫ (P ≫ aL ≫ g₆) ◁ α.hom) ⊗≫
        (P ≫ aL) ◁ nR.hom ▷ (n' ≫ m) ⊗≫ T := by bicategory
    _ = 𝟙 _ ⊗≫ σ₁.hom ▷ (n ≫ m) ⊗≫ G ◁ (J ◁ α.hom) ⊗≫
        σ₁.inv ▷ (a ≫ n' ≫ m) ⊗≫
        P ◁ nL.hom ▷ (n' ≫ m) ⊗≫ (P ≫ aL) ◁ c.hom ▷ m ⊗≫ M₂.hom ▷ (n ≫ m) ⊗≫
        r₂ ◁ α.hom ⊗≫
        (𝟙 (r₂ ≫ a) ⊗≫ M₂.inv ▷ a ⊗≫ (P ≫ aL) ◁ nR.hom ⊗≫ P ◁ π.inv ▷ g₄ ⊗≫
          σ₃.hom ▷ (a₃ ≫ g₄) ⊗≫ Q ◁ M'.hom ⊗≫ Q ◁ R'.inv ⊗≫ σ₃.inv ▷ g₃ ⊗≫
          (P ≫ a₁) ◁ nm.inv ⊗≫ S₂ ▷ a ⊗≫ 𝟙 (r₂ ≫ a)) ▷ (n' ≫ m) ⊗≫
        r₂ ◁ α.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]; simp only [T]; bicategory
    _ = 𝟙 _ ⊗≫ σ₁.hom ▷ (n ≫ m) ⊗≫ G ◁ R.hom ▷ m ⊗≫
        (𝟙 (G ≫ r₁) ⊗≫ G ◁ M.inv ⊗≫ σ₁.inv ▷ (a ≫ n') ⊗≫ P ◁ nL.hom ▷ n' ⊗≫
          (P ≫ aL) ◁ c.hom ⊗≫ M₂.hom ▷ n ⊗≫ 𝟙 (r₂ ≫ n)) ▷ m ⊗≫
        r₂ ◁ (α.hom ≫ α.inv) ⊗≫ 𝟙 _ := by
        rw [hx, ht₁]; bicategory
    _ = _ := by rw [he, Iso.hom_inv_id]; bicategory

/-- The residual square of the pentagonator, from its naturality, two squares of
the associator and a prism. -/
theorem prism_residual {X₁ X₂ X₃ U' : B} {P : W₀ ⟶ W₁} {a₁ : W₁ ⟶ V₁} {b : V₁ ⟶ V₂}
    {a₃ : V₂ ⟶ V₃} {g₂ : V₁ ⟶ W₂} {g₃ : V₂ ⟶ W₅} {g₄ : V₃ ⟶ W₅} {aL : W₁ ⟶ U} {aR : U ⟶ V₃}
    {g₆ : U ⟶ W₂} {a : W₂ ⟶ W₅} {a₁' : W₀ ⟶ X₁} {b' : X₁ ⟶ X₂} {a₃' : X₂ ⟶ X₃}
    {aL' : W₀ ⟶ U'} {aR' : U' ⟶ X₃} {J₁ : X₁ ⟶ V₁} {J : X₂ ⟶ V₂} {F : X₃ ⟶ V₃} {P' : U' ⟶ U}
    {l₆ l₇ : U' ⟶ W₂} {l₄ : X₃ ⟶ W₅} {r₂ : W₀ ⟶ W₂} {r₁ : X₁ ⟶ W₂} {r₃ : X₂ ⟶ W₅}
    (t₁ : P ≫ a₁ ≅ a₁' ≫ J₁) (t₂ : J₁ ≫ b ≅ b' ≫ J) (t₃ : J ≫ a₃ ≅ a₃' ≫ F)
    (v₁ : P ≫ aL ≅ aL' ≫ P') (v₂ : P' ≫ aR ≅ aR' ≫ F) (π : a₁ ≫ b ≫ a₃ ≅ aL ≫ aR)
    (π' : a₁' ≫ b' ≫ a₃' ≅ aL' ≫ aR') (q₆ : P' ≫ g₆ ≅ l₆) (q₄ : F ≫ g₄ ≅ l₄) (ι : l₆ ≅ l₇)
    (mid₂ : aL' ≫ l₇ ≅ r₂) (nR : g₆ ≫ a ≅ aR ≫ g₄) (nl : l₆ ≫ a ≅ aR' ≫ l₄)
    (q₂ : J₁ ≫ g₂ ≅ r₁) (q₃ : J ≫ g₃ ≅ r₃) (nm : g₂ ≫ a ≅ b ≫ g₃) (nr : r₁ ≫ a ≅ b' ≫ r₃)
    (mid₁ : a₃' ≫ l₄ ≅ r₃) (rho₁ : a₁' ≫ r₁ ≅ r₂)
    (hπ : 𝟙 (P ≫ a₁ ≫ b ≫ a₃) ⊗≫ P ◁ π.hom ⊗≫ v₁.hom ▷ aR ⊗≫ aL' ◁ v₂.hom ⊗≫
        𝟙 (aL' ≫ aR' ≫ F) =
      𝟙 _ ⊗≫ t₁.hom ▷ (b ≫ a₃) ⊗≫ a₁' ◁ t₂.hom ▷ a₃ ⊗≫ (a₁' ≫ b') ◁ t₃.hom ⊗≫
        π'.hom ▷ F ⊗≫ 𝟙 _)
    (hl : 𝟙 (P' ≫ g₆ ≫ a) ⊗≫ P' ◁ nR.hom ⊗≫ v₂.hom ▷ g₄ ⊗≫ aR' ◁ q₄.hom =
      𝟙 _ ⊗≫ q₆.hom ▷ a ⊗≫ nl.hom)
    (hr : 𝟙 (J₁ ≫ g₂ ≫ a) ⊗≫ J₁ ◁ nm.hom ⊗≫ t₂.hom ▷ g₃ ⊗≫ b' ◁ q₃.hom =
      𝟙 _ ⊗≫ q₂.hom ▷ a ⊗≫ nr.hom)
    (hprism : (a₁' ≫ b') ◁ mid₁.inv ⊗≫ π'.hom ▷ l₄ =
      𝟙 _ ⊗≫ a₁' ◁ nr.inv ⊗≫ rho₁.hom ▷ a ⊗≫ mid₂.inv ▷ a ⊗≫
        aL' ◁ (ι.inv ▷ a ≫ nl.hom) ⊗≫ 𝟙 _) :
    𝟙 (r₂ ≫ a) ⊗≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso v₁ g₆ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso aL' (q₆ ≪≫ ι) ≪≫ mid₂).inv ▷ a ⊗≫
      (P ≫ aL) ◁ nR.hom ⊗≫ P ◁ π.inv ▷ g₄ ⊗≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso t₁ b ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso a₁' t₂ ≪≫
        (α_ _ _ _).symm).hom ▷ (a₃ ≫ g₄) ⊗≫
      (a₁' ≫ b') ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso t₃ g₄ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso a₃' q₄ ≪≫ mid₁).hom ⊗≫
      (a₁' ≫ b') ◁ q₃.inv ⊗≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso t₁ b ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso a₁' t₂ ≪≫
        (α_ _ _ _).symm).inv ▷ g₃ ⊗≫
      (P ≫ a₁) ◁ nm.inv ⊗≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso t₁ g₂ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso a₁' q₂ ≪≫ rho₁).hom ▷ a ⊗≫ 𝟙 (r₂ ≫ a) = 𝟙 _ := by
  have hr' : 𝟙 (b' ≫ r₃) ⊗≫ b' ◁ q₃.inv ⊗≫ t₂.inv ▷ g₃ ⊗≫ J₁ ◁ nm.inv ⊗≫ q₂.hom ▷ a =
      𝟙 _ ⊗≫ nr.inv := by
    calc _ = 𝟙 _ ⊗≫ b' ◁ q₃.inv ⊗≫ t₂.inv ▷ g₃ ⊗≫ J₁ ◁ nm.inv ⊗≫
          (𝟙 (J₁ ≫ g₂ ≫ a) ⊗≫ q₂.hom ▷ a ⊗≫ nr.hom) ⊗≫ nr.inv := by
          calc _ = 𝟙 _ ⊗≫ b' ◁ q₃.inv ⊗≫ t₂.inv ▷ g₃ ⊗≫ J₁ ◁ nm.inv ⊗≫ q₂.hom ▷ a ⊗≫
                (nr.hom ≫ nr.inv) := by rw [nr.hom_inv_id]; bicategory
            _ = _ := by bicategory
      _ = 𝟙 _ ⊗≫ b' ◁ q₃.inv ⊗≫ t₂.inv ▷ g₃ ⊗≫ J₁ ◁ (nm.inv ≫ nm.hom) ⊗≫
          t₂.hom ▷ g₃ ⊗≫ b' ◁ q₃.hom ⊗≫ nr.inv := by rw [← hr]; bicategory
      _ = 𝟙 _ ⊗≫ b' ◁ q₃.inv ⊗≫ (t₂.inv ≫ t₂.hom) ▷ g₃ ⊗≫ b' ◁ q₃.hom ⊗≫ nr.inv := by
          rw [nm.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ b' ◁ (q₃.inv ≫ q₃.hom) ⊗≫ nr.inv := by rw [t₂.inv_hom_id]; bicategory
      _ = _ := by rw [q₃.inv_hom_id]; bicategory
  have hπ' : 𝟙 (P ≫ aL ≫ aR) ⊗≫ P ◁ π.inv ⊗≫ t₁.hom ▷ (b ≫ a₃) ⊗≫ a₁' ◁ t₂.hom ▷ a₃ ⊗≫
      (a₁' ≫ b') ◁ t₃.hom = 𝟙 _ ⊗≫ v₁.hom ▷ aR ⊗≫ aL' ◁ v₂.hom ⊗≫ π'.inv ▷ F ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ P ◁ π.inv ⊗≫ (𝟙 (P ≫ a₁ ≫ b ≫ a₃) ⊗≫ t₁.hom ▷ (b ≫ a₃) ⊗≫
          a₁' ◁ t₂.hom ▷ a₃ ⊗≫ (a₁' ≫ b') ◁ t₃.hom ⊗≫ π'.hom ▷ F ⊗≫
            𝟙 (aL' ≫ aR' ≫ F)) ⊗≫ π'.inv ▷ F ⊗≫ 𝟙 _ := by
          calc _ = 𝟙 _ ⊗≫ P ◁ π.inv ⊗≫ t₁.hom ▷ (b ≫ a₃) ⊗≫ a₁' ◁ t₂.hom ▷ a₃ ⊗≫
                (a₁' ≫ b') ◁ t₃.hom ⊗≫ (π'.hom ≫ π'.inv) ▷ F ⊗≫ 𝟙 _ := by
                rw [π'.hom_inv_id]; bicategory
            _ = _ := by bicategory
      _ = 𝟙 _ ⊗≫ P ◁ (π.inv ≫ π.hom) ⊗≫ v₁.hom ▷ aR ⊗≫ aL' ◁ v₂.hom ⊗≫
          π'.inv ▷ F ⊗≫ 𝟙 _ := by rw [← hπ]; bicategory
      _ = _ := by rw [π.inv_hom_id]; bicategory
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ mid₂.inv ▷ a ⊗≫ aL' ◁ ι.inv ▷ a ⊗≫ aL' ◁ q₆.inv ▷ a ⊗≫
        v₁.inv ▷ (g₆ ≫ a) ⊗≫ (P ≫ aL) ◁ nR.hom ⊗≫
        (𝟙 (P ≫ aL ≫ aR) ⊗≫ P ◁ π.inv ⊗≫ t₁.hom ▷ (b ≫ a₃) ⊗≫ a₁' ◁ t₂.hom ▷ a₃ ⊗≫
          (a₁' ≫ b') ◁ t₃.hom) ▷ g₄ ⊗≫
        (a₁' ≫ b' ≫ a₃') ◁ q₄.hom ⊗≫ (a₁' ≫ b') ◁ mid₁.hom ⊗≫
        a₁' ◁ b' ◁ q₃.inv ⊗≫ a₁' ◁ t₂.inv ▷ g₃ ⊗≫
        (t₁.inv ▷ (b ≫ g₃) ≫ (P ≫ a₁) ◁ nm.inv) ⊗≫ t₁.hom ▷ (g₂ ≫ a) ⊗≫
        a₁' ◁ q₂.hom ▷ a ⊗≫ rho₁.hom ▷ a ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ mid₂.inv ▷ a ⊗≫ aL' ◁ ι.inv ▷ a ⊗≫ aL' ◁ q₆.inv ▷ a ⊗≫
        (v₁.inv ▷ (g₆ ≫ a) ≫ (P ≫ aL) ◁ nR.hom) ⊗≫ v₁.hom ▷ (aR ≫ g₄) ⊗≫
        aL' ◁ v₂.hom ▷ g₄ ⊗≫
        (π'.inv ▷ (F ≫ g₄) ≫ (a₁' ≫ b' ≫ a₃') ◁ q₄.hom) ⊗≫
        (a₁' ≫ b') ◁ mid₁.hom ⊗≫
        a₁' ◁ b' ◁ q₃.inv ⊗≫ a₁' ◁ t₂.inv ▷ g₃ ⊗≫
        (a₁' ≫ J₁) ◁ nm.inv ⊗≫ (t₁.inv ≫ t₁.hom) ▷ (g₂ ≫ a) ⊗≫
        a₁' ◁ q₂.hom ▷ a ⊗≫ rho₁.hom ▷ a ⊗≫ 𝟙 _ := by
        rw [hπ', ← whisker_exchange t₁.inv]; bicategory
    _ = 𝟙 _ ⊗≫ mid₂.inv ▷ a ⊗≫ aL' ◁ ι.inv ▷ a ⊗≫ aL' ◁ q₆.inv ▷ a ⊗≫
        (aL' ≫ P') ◁ nR.hom ⊗≫ (v₁.inv ≫ v₁.hom) ▷ (aR ≫ g₄) ⊗≫
        aL' ◁ v₂.hom ▷ g₄ ⊗≫
        (aL' ≫ aR') ◁ q₄.hom ⊗≫ π'.inv ▷ l₄ ⊗≫
        (a₁' ≫ b') ◁ mid₁.hom ⊗≫
        a₁' ◁ (𝟙 (b' ≫ r₃) ⊗≫ b' ◁ q₃.inv ⊗≫ t₂.inv ▷ g₃ ⊗≫ J₁ ◁ nm.inv ⊗≫
          q₂.hom ▷ a) ⊗≫ rho₁.hom ▷ a ⊗≫ 𝟙 _ := by
        rw [t₁.inv_hom_id, ← whisker_exchange, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ mid₂.inv ▷ a ⊗≫ aL' ◁ ι.inv ▷ a ⊗≫ aL' ◁ q₆.inv ▷ a ⊗≫
        aL' ◁ (𝟙 (P' ≫ g₆ ≫ a) ⊗≫ P' ◁ nR.hom ⊗≫ v₂.hom ▷ g₄ ⊗≫ aR' ◁ q₄.hom) ⊗≫
        π'.inv ▷ l₄ ⊗≫ (a₁' ≫ b') ◁ mid₁.hom ⊗≫ a₁' ◁ nr.inv ⊗≫
        rho₁.hom ▷ a ⊗≫ 𝟙 _ := by
        rw [hr', v₁.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ mid₂.inv ▷ a ⊗≫ aL' ◁ ι.inv ▷ a ⊗≫ aL' ◁ (q₆.inv ≫ q₆.hom) ▷ a ⊗≫
        aL' ◁ nl.hom ⊗≫
        π'.inv ▷ l₄ ⊗≫ (a₁' ≫ b') ◁ mid₁.hom ⊗≫ a₁' ◁ nr.inv ⊗≫
        rho₁.hom ▷ a ⊗≫ 𝟙 _ := by
        rw [hl]; bicategory
    _ = 𝟙 _ ⊗≫ (rho₁.inv ≫ rho₁.hom) ▷ a ⊗≫ mid₂.inv ▷ a ⊗≫ aL' ◁ (ι.inv ▷ a ≫ nl.hom) ⊗≫
        π'.inv ▷ l₄ ⊗≫ (a₁' ≫ b') ◁ mid₁.hom ⊗≫ a₁' ◁ nr.inv ⊗≫
        rho₁.hom ▷ a ⊗≫ 𝟙 _ := by
        rw [q₆.inv_hom_id, rho₁.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ rho₁.inv ▷ a ⊗≫ a₁' ◁ (nr.hom ≫ nr.inv) ⊗≫ rho₁.hom ▷ a ⊗≫ mid₂.inv ▷ a ⊗≫
        aL' ◁ (ι.inv ▷ a ≫ nl.hom) ⊗≫
        π'.inv ▷ l₄ ⊗≫ (a₁' ≫ b') ◁ mid₁.hom ⊗≫ a₁' ◁ nr.inv ⊗≫
        rho₁.hom ▷ a ⊗≫ 𝟙 _ := by
        rw [nr.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ rho₁.inv ▷ a ⊗≫ a₁' ◁ nr.hom ⊗≫
        (𝟙 _ ⊗≫ a₁' ◁ nr.inv ⊗≫ rho₁.hom ▷ a ⊗≫ mid₂.inv ▷ a ⊗≫
          aL' ◁ (ι.inv ▷ a ≫ nl.hom) ⊗≫ 𝟙 _ :
            (a₁' ≫ b') ≫ r₃ ⟶ (aL' ≫ aR') ≫ l₄) ⊗≫
        π'.inv ▷ l₄ ⊗≫ (a₁' ≫ b') ◁ mid₁.hom ⊗≫ a₁' ◁ nr.inv ⊗≫
        rho₁.hom ▷ a ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rho₁.inv ▷ a ⊗≫ a₁' ◁ nr.hom ⊗≫ (a₁' ≫ b') ◁ mid₁.inv ⊗≫
        (π'.hom ≫ π'.inv) ▷ l₄ ⊗≫ (a₁' ≫ b') ◁ mid₁.hom ⊗≫ a₁' ◁ nr.inv ⊗≫
        rho₁.hom ▷ a ⊗≫ 𝟙 _ := by rw [← hprism]; bicategory
    _ = 𝟙 _ ⊗≫ rho₁.inv ▷ a ⊗≫ a₁' ◁ nr.hom ⊗≫ (a₁' ≫ b') ◁ (mid₁.inv ≫ mid₁.hom) ⊗≫
        a₁' ◁ nr.inv ⊗≫ rho₁.hom ▷ a ⊗≫ 𝟙 _ := by rw [π'.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ rho₁.inv ▷ a ⊗≫ a₁' ◁ (nr.hom ≫ nr.inv) ⊗≫ rho₁.hom ▷ a ⊗≫ 𝟙 _ := by
        rw [mid₁.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (rho₁.inv ≫ rho₁.hom) ▷ a ⊗≫ 𝟙 _ := by rw [nr.hom_inv_id]; bicategory
    _ = _ := by rw [rho₁.inv_hom_id]; bicategory

/-- The residual square of the middle 2-unitor, from a square of the associator,
a flat pasting and the naturality of the 2-unitor. -/
theorem middle_residual {U' X : B} {P : W₀ ⟶ W₁} {g₁ : W₁ ⟶ W₂} {a : W₂ ⟶ W₅} {n' : W₅ ⟶ W₃}
    {n : W₂ ⟶ W₃} {aL : W₁ ⟶ U} {g₅ : U ⟶ W₅} {g₆ : U ⟶ W₂} {J : Y ⟶ W₂} {G : W₀ ⟶ Y}
    {r₁ : Y ⟶ W₃} {r₂ : W₀ ⟶ W₂} {aJ : Y ⟶ X} {F : X ⟶ W₅} {l₁ : X ⟶ W₃} {aL' : W₀ ⟶ U'}
    {H : U' ⟶ X} {P' : U' ⟶ U} {l₆ l₇ : U' ⟶ W₂}
    (nL : g₁ ≫ a ≅ aL ≫ g₅) (c : g₅ ≫ n' ≅ g₆ ≫ n) (σ₁ : P ≫ g₁ ≅ G ≫ J)
    (vJ : J ≫ a ≅ aJ ≫ F) (l : F ≫ n' ≅ l₁) (mid₁ : aJ ≫ l₁ ≅ r₁) (v₁ : P ≫ aL ≅ aL' ≫ P')
    (q₆ : P' ≫ g₆ ≅ l₆) (ι : l₆ ≅ l₇) (mid₂ : aL' ≫ l₇ ≅ r₂) (nG : G ≫ aJ ≅ aL' ≫ H)
    (σ' : H ≫ F ⟶ P' ≫ g₅) (φ : H ≫ l₁ ⟶ l₇ ≫ n) (N : G ≫ r₁ ⟶ r₂ ≫ n)
    (hsq : 𝟙 (G ≫ J ≫ a) ⊗≫ G ◁ vJ.hom ⊗≫ nG.hom ▷ F ⊗≫ aL' ◁ σ' =
      𝟙 _ ⊗≫ σ₁.inv ▷ a ⊗≫ P ◁ nL.hom ⊗≫ v₁.hom ▷ g₅ ⊗≫ 𝟙 _)
    (hflat : 𝟙 (H ≫ l₁) ⊗≫ H ◁ l.inv ⊗≫ σ' ▷ n' ⊗≫ P' ◁ c.hom ⊗≫ q₆.hom ▷ n ⊗≫ ι.hom ▷ n = φ)
    (hmid : 𝟙 (G ≫ aJ ≫ l₁) ⊗≫ G ◁ mid₁.hom ⊗≫ N =
      𝟙 _ ⊗≫ nG.hom ▷ l₁ ⊗≫ aL' ◁ φ ⊗≫ mid₂.hom ▷ n ⊗≫ 𝟙 _) :
    𝟙 (G ≫ r₁) ⊗≫ G ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso vJ n' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso aJ l ≪≫ mid₁).inv ⊗≫
      σ₁.inv ▷ (a ≫ n') ⊗≫ P ◁ nL.hom ▷ n' ⊗≫ (P ≫ aL) ◁ c.hom ⊗≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso v₁ g₆ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso aL' (q₆ ≪≫ ι) ≪≫ mid₂).hom ▷ n ⊗≫ 𝟙 (r₂ ≫ n) = N := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ G ◁ mid₁.inv ⊗≫ G ◁ aJ ◁ l.inv ⊗≫ G ◁ vJ.inv ▷ n' ⊗≫
        σ₁.inv ▷ (a ≫ n') ⊗≫ P ◁ nL.hom ▷ n' ⊗≫
        ((P ≫ aL) ◁ c.hom ≫ v₁.hom ▷ (g₆ ≫ n)) ⊗≫
        aL' ◁ q₆.hom ▷ n ⊗≫ aL' ◁ ι.hom ▷ n ⊗≫ mid₂.hom ▷ n ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G ◁ mid₁.inv ⊗≫ G ◁ aJ ◁ l.inv ⊗≫ G ◁ vJ.inv ▷ n' ⊗≫
        (𝟙 _ ⊗≫ σ₁.inv ▷ a ⊗≫ P ◁ nL.hom ⊗≫ v₁.hom ▷ g₅ ⊗≫ 𝟙 _ :
          G ≫ J ≫ a ⟶ aL' ≫ P' ≫ g₅) ▷ n' ⊗≫
        (aL' ≫ P') ◁ c.hom ⊗≫
        aL' ◁ q₆.hom ▷ n ⊗≫ aL' ◁ ι.hom ▷ n ⊗≫ mid₂.hom ▷ n ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ mid₁.inv ⊗≫ G ◁ aJ ◁ l.inv ⊗≫ G ◁ (vJ.inv ≫ vJ.hom) ▷ n' ⊗≫
        nG.hom ▷ (F ≫ n') ⊗≫ aL' ◁ σ' ▷ n' ⊗≫ (aL' ≫ P') ◁ c.hom ⊗≫
        aL' ◁ q₆.hom ▷ n ⊗≫ aL' ◁ ι.hom ▷ n ⊗≫ mid₂.hom ▷ n ⊗≫ 𝟙 _ := by
        rw [← hsq]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ mid₁.inv ⊗≫ ((G ≫ aJ) ◁ l.inv ≫ nG.hom ▷ (F ≫ n')) ⊗≫
        aL' ◁ σ' ▷ n' ⊗≫ (aL' ≫ P') ◁ c.hom ⊗≫
        aL' ◁ q₆.hom ▷ n ⊗≫ aL' ◁ ι.hom ▷ n ⊗≫ mid₂.hom ▷ n ⊗≫ 𝟙 _ := by
        rw [vJ.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ mid₁.inv ⊗≫ nG.hom ▷ l₁ ⊗≫
        aL' ◁ (𝟙 (H ≫ l₁) ⊗≫ H ◁ l.inv ⊗≫ σ' ▷ n' ⊗≫ P' ◁ c.hom ⊗≫ q₆.hom ▷ n ⊗≫
          ι.hom ▷ n) ⊗≫ mid₂.hom ▷ n ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ mid₁.inv ⊗≫
        (𝟙 _ ⊗≫ nG.hom ▷ l₁ ⊗≫ aL' ◁ φ ⊗≫ mid₂.hom ▷ n ⊗≫ 𝟙 _ :
          G ≫ aJ ≫ l₁ ⟶ r₂ ≫ n) ⊗≫ 𝟙 _ := by
        rw [hflat]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ (mid₁.inv ≫ mid₁.hom) ⊗≫ N := by rw [← hmid]; bicategory
    _ = N := by rw [mid₁.inv_hom_id]; simp [bicategoricalComp]

end Pasting

/-- The unit constraints of a pseudofunctor on a change of side. -/
theorem map₂_unitors {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] (T : B ⥤ᵖ C)
    {x y : B} (f : x ⟶ y) :
    (T.mapComp (𝟙 x) f).inv ≫ T.map₂ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (T.mapComp f (𝟙 y)).hom =
      (T.mapId x).hom ▷ T.map f ≫ (λ_ (T.map f)).hom ≫ (ρ_ (T.map f)).inv ≫
        T.map f ◁ (T.mapId y).inv := by
  simp [T.map₂_iso_inv]

section Tensor

variable {M : Type*} [Bicategory M] (S : TensorAssociator M)

/-- A merged cell under `(- ⊗ -) ⊗ -`. -/
theorem tensorLeftAssoc_merge {X Y Z : (M × M) × M} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (a : f ≫ g ⟶ k) :
    ((tensorLeftAssoc S.tensor).mapComp f g).inv ≫ (tensorLeftAssoc S.tensor).map₂ a =
      (S.tensor.mapComp (S.tensor.map f.1 ×ₘ f.2) (S.tensor.map g.1 ×ₘ g.2)).inv ≫
        S.tensor.map₂ (((S.tensor.mapComp f.1 g.1).inv ≫ S.tensor.map₂ a.1) ×ₘ a.2) := by
  change ((S.tensor.mapComp _ _).inv ≫ S.tensor.map₂ _) ≫ S.tensor.map₂ _ = _
  rw [Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext rfl (Category.id_comp _)

/-- A merged cell under `- ⊗ (- ⊗ -)`. -/
theorem tensorRightAssoc_merge {X Y Z : (M × M) × M} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (a : f ≫ g ⟶ k) :
    ((tensorRightAssoc S.tensor).mapComp f g).inv ≫ (tensorRightAssoc S.tensor).map₂ a =
      (S.tensor.mapComp (f.1.1 ×ₘ S.tensor.map (f.1.2 ×ₘ f.2))
          (g.1.1 ×ₘ S.tensor.map (g.1.2 ×ₘ g.2))).inv ≫
        S.tensor.map₂ (a.1.1 ×ₘ ((S.tensor.mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)).inv ≫
          S.tensor.map₂ (a.1.2 ×ₘ a.2))) := by
  change (((S.tensor.mapComp _ _).inv ≫ S.tensor.map₂ _) ≫ S.tensor.map₂ _) ≫ S.tensor.map₂ _ = _
  rw [Category.assoc, Category.assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  refine congrArg ((S.tensor.mapComp _ _).inv ≫ ·) (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))
  · change 𝟙 _ ≫ 𝟙 _ ≫ a.1.1 = a.1.1
    simp
  · change (S.tensor.mapComp _ _).inv ≫ S.tensor.map₂ _ ≫ S.tensor.map₂ _ = _
    erw [← PrelaxFunctor.map₂_comp]
    exact congrArg (_ ≫ S.tensor.map₂ ·) (Category.id_comp _)

/-- The inverse of a tensored square is the image of the inverse squares. -/
theorem tensorNat_inv {a b a' b' c d c' d' : M} {p : a ⟶ a'} {p' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {r : c ⟶ c'} {r' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : p ≫ x' ≅ x ≫ p') (τ : r ≫ y' ≅ y ≫ r') :
    (S.tensorNat σ τ).inv = mapSquare S.tensor
      (show (x ×ₘ y) ≫ (p' ×ₘ r') ⟶ (p ×ₘ r) ≫ (x' ×ₘ y') from σ.inv ×ₘ τ.inv) := by
  simp only [mapSquare, TensorAssociator.tensorNat, tensorator, TensorAssociator.tensorHomIso,
    Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

/-- A square under `(- ⊗ -) ⊗ -`. -/
theorem tensorLeftAssoc_square {X Y Y' Z : (M × M) × M} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'}
    {g' : Y' ⟶ Z} (a : f ≫ g ⟶ f' ≫ g') :
    mapSquare (tensorLeftAssoc S.tensor) a = mapSquare S.tensor
      (show (S.tensor.map f.1 ×ₘ f.2) ≫ (S.tensor.map g.1 ×ₘ g.2) ⟶
          (S.tensor.map f'.1 ×ₘ f'.2) ≫ (S.tensor.map g'.1 ×ₘ g'.2) from
        mapSquare S.tensor a.1 ×ₘ a.2) := by
  change ((S.tensor.mapComp _ _).inv ≫ S.tensor.map₂ _) ≫ S.tensor.map₂ _ ≫
    (S.tensor.map₂ _ ≫ (S.tensor.mapComp _ _).hom) = _
  simp only [Category.assoc, mapSquare, ← PrelaxFunctor.map₂_comp_assoc]
  refine congrArg (fun t => _ ≫ S.tensor.map₂ t ≫ _) (Prod.ext rfl ?_)
  change 𝟙 _ ≫ a.2 ≫ 𝟙 _ = a.2
  simp

/-- A square under `- ⊗ (- ⊗ -)`. -/
theorem tensorRightAssoc_square {X Y Y' Z : (M × M) × M} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'}
    {g' : Y' ⟶ Z} (a : f ≫ g ⟶ f' ≫ g') :
    mapSquare (tensorRightAssoc S.tensor) a = mapSquare S.tensor
      (show (f.1.1 ×ₘ S.tensor.map (f.1.2 ×ₘ f.2)) ≫ (g.1.1 ×ₘ S.tensor.map (g.1.2 ×ₘ g.2)) ⟶
          (f'.1.1 ×ₘ S.tensor.map (f'.1.2 ×ₘ f'.2)) ≫
            (g'.1.1 ×ₘ S.tensor.map (g'.1.2 ×ₘ g'.2)) from
        a.1.1 ×ₘ mapSquare S.tensor (show (f.1.2 ×ₘ f.2) ≫ (g.1.2 ×ₘ g.2) ⟶
          (f'.1.2 ×ₘ f'.2) ≫ (g'.1.2 ×ₘ g'.2) from a.1.2 ×ₘ a.2)) := by
  change (((S.tensor.mapComp _ _).inv ≫ S.tensor.map₂ _) ≫ S.tensor.map₂ _) ≫ S.tensor.map₂ _ ≫
    (S.tensor.map₂ _ ≫ (S.tensor.map₂ _ ≫ (S.tensor.mapComp _ _).hom)) = _
  simp only [Category.assoc, mapSquare, ← PrelaxFunctor.map₂_comp_assoc]
  refine congrArg (fun t => _ ≫ S.tensor.map₂ t ≫ _) (Prod.ext ?_ ?_)
  · change 𝟙 _ ≫ (𝟙 _ ≫ a.1.1 ≫ 𝟙 _) ≫ 𝟙 _ = a.1.1
    simp
  · change (S.tensor.mapComp _ _).inv ≫ S.tensor.map₂ _ ≫ (S.tensor.mapComp _ _).hom = _
    exact congrArg (fun t => _ ≫ S.tensor.map₂ t ≫ _)
      ((Category.id_comp _).trans (Category.comp_id _))

end Tensor

end BordismPresentation.MappingClass

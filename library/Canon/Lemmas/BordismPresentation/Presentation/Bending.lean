/-
Reduction of faithfulness on 2-cells to closed 2-cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Mate
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.WhiskerCancel
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Bending 2-cells to closed 2-cells

Let `H` be a symmetric monoidal homomorphism out of a symmetric monoidal bicategory `N`.  The
objects `a` of `N` such that `H` is injective on all 2-cells between 1-cells out of `a` are closed
under three operations, which together reduce faithfulness of `H` on 2-cells to closed 2-cells.

* `BordismPresentation.map₂_injective_of_identity`: if every 1-cell has a right adjoint, it is
  enough that `H` is injective on the 2-cells out of the identity of `a`, since a 2-cell
  `x : f ⟶ g` is determined by its mate `η ≫ x ▷ r` along an adjunction `f ⊣ r`.
* `BordismPresentation.map₂_injective_of_retraction`: retracts.
* `BordismPresentation.map₂_injective_of_bend`: from `a` to `a ⊗ B`, when a factor `B` may be
  bent away by a cup `u : a ⟶ (a ⊗ B) ⊗ A` and a cap `e : A ⊗ B ⟶ 𝟙`.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation

section Mate

variable {C : Type u} [Bicategory.{w, v} C] {a b : C} {f g : a ⟶ b} {r : b ⟶ a}

/-- A 2-cell out of a left adjoint is determined by its mate. -/
theorem eq_of_unit_whiskerRight_eq (adj : f ⊣ r) {x y : f ⟶ g}
    (h : adj.unit ≫ x ▷ r = adj.unit ≫ y ▷ r) : x = y := by
  refine (cancel_epi (λ_ f).hom).1 (adj.homEquiv₂.injective ?_)
  have key : ∀ z : f ⟶ g, adj.homEquiv₂ ((λ_ f).hom ≫ z) = adj.unit ≫ z ▷ r := by
    intro z
    rw [Bicategory.Adjunction.homEquiv₂_apply]
    bicategory
  rw [key, key, h]

end Mate

variable {N : SymMonBicat.{w, v, u}} {N' : SymMonBicat.{w', v', u'}}
  (H : SymmetricMonoidalHomomorphism N N')

/-- If every 1-cell of `N` has a right adjoint, then injectivity of `H` on 2-cells out of the
identity of `a` gives injectivity on 2-cells between 1-cells out of `a`. -/
theorem map₂_injective_of_identity (hadj : ∀ {X Y : N.carrier} (f : X ⟶ Y), IsLeftAdjoint f)
    {a : N.carrier}
    (hid : ∀ (h : a ⟶ a), Function.Injective (H.map₂ : (𝟙 a ⟶ h) → _))
    {b : N.carrier} (f g : a ⟶ b) : Function.Injective (H.map₂ : (f ⟶ g) → _) := by
  intro x y h
  have := hadj f
  let adj := Bicategory.Adjunction.ofIsLeftAdjoint f
  refine eq_of_unit_whiskerRight_eq adj (hid _ ?_)
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, h]

/-- Injectivity on 2-cells between 1-cells out of an object passes to retracts. -/
theorem map₂_injective_of_retraction {a a' : N.carrier} (l : a ⟶ a') (k : a' ⟶ a)
    (i : l ≫ k ≅ 𝟙 a)
    (h : ∀ (b : N.carrier) (f g : a' ⟶ b), Function.Injective (H.map₂ : (f ⟶ g) → _))
    {b : N.carrier} (f g : a ⟶ b) : Function.Injective (H.map₂ : (f ⟶ g) → _) := by
  intro x y hxy
  have hk : k ◁ x = k ◁ y := h b _ _ (by simp only [Pseudofunctor.map₂_whisker_left, hxy])
  exact eq_of_whiskerLeft_eq_of_iso i
    (comp_whiskerLeft_congr l k (congrArg (fun t => l ◁ t) hk))

/-- The image of a tensor product of 2-cells depends only on the images of the factors. -/
theorem map₂_tensorMap₂_congr {X Y X' Y' : N.carrier} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    {x y : f ⟶ g} {x' y' : f' ⟶ g'} (h : H.map₂ x = H.map₂ y) (h' : H.map₂ x' = H.map₂ y') :
    H.map₂ (tensorMap₂ N.monoidal.tensor x x') = H.map₂ (tensorMap₂ N.monoidal.tensor y y') := by
  have key : ∀ (z : f ⟶ g) (z' : f' ⟶ g'),
      H.χ.hom.app (X, X') ◁ H.map₂ (tensorMap₂ N.monoidal.tensor z z') =
        (H.χ.hom.naturality (f ×ₘ f')).inv ≫
          tensorMap₂ N'.monoidal.tensor (H.map₂ z) (H.map₂ z') ▷ H.χ.hom.app (Y, Y') ≫
          (H.χ.hom.naturality (g ×ₘ g')).hom := fun z z' => by
    refine (Iso.eq_inv_comp _).2 ?_
    exact (H.χ.hom.naturality_naturality
      (show (f ×ₘ f' : (X, X') ⟶ (Y, Y')) ⟶ (g ×ₘ g') from z ×ₘ z')).symm
  have hχ : H.χ.hom.app (X, X') ◁ H.map₂ (tensorMap₂ N.monoidal.tensor x x') =
      H.χ.hom.app (X, X') ◁ H.map₂ (tensorMap₂ N.monoidal.tensor y y') := by
    rw [key, key, h, h']
  exact eq_of_whiskerLeft_eq_of_iso (H.χ.counitAppIso (X, X'))
    (comp_whiskerLeft_congr _ _ (congrArg (fun t => H.χ.inv.app (X, X') ◁ t) hχ))

/-- If `X ⊗ 𝟙` and `X' ⊗ 𝟙` on `Y ⊗ A` agree after whiskering by `u : a ⟶ Y ⊗ A`, then `X` and
`X'` agree after whiskering by the composite `r ∘ (𝟙 ⊗ e) ∘ a ∘ (u ⊗ 𝟙) : a ⊗ B ⟶ Y`.  This is
`SymMonBicat.whiskerLeft_eq_of_whiskerLeft_tensor_right_eq` for a cup with any source. -/
theorem whiskerLeft_eq_of_cup_last {a A B Y Z : N.carrier} (u : a ⟶ N.monoidal.tensorObj Y A)
    (e : N.monoidal.tensorObj A B ⟶ N.monoidal.tensorUnit.unit) {h h' : Y ⟶ Z} {X X' : h ⟶ h'}
    (H : u ◁ tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 A)) =
      u ◁ tensorMap₂ N.monoidal.tensor X' (𝟙 (𝟙 A))) :
    (((N.monoidal.tensorHom u (𝟙 B) ≫ N.monoidal.assocApp Y A B) ≫
        N.monoidal.tensorHom (𝟙 Y) e) ≫ N.monoidal.tensorUnit.rApp Y) ◁ X =
      (((N.monoidal.tensorHom u (𝟙 B) ≫ N.monoidal.assocApp Y A B) ≫
        N.monoidal.tensorHom (𝟙 Y) e) ≫ N.monoidal.tensorUnit.rApp Y) ◁ X' := by
  have key : ∀ V : h ⟶ h', N.monoidal.tensorHom u (𝟙 B) ◁ tensorMap₂ N.monoidal.tensor
        (tensorMap₂ N.monoidal.tensor V (𝟙 (𝟙 A))) (𝟙 (𝟙 B)) =
      (N.monoidal.tensor.mapComp (u ×ₘ 𝟙 B) (N.monoidal.tensorHom h (𝟙 A) ×ₘ 𝟙 B)).inv ≫
        N.monoidal.tensor.map₂
          ((u ◁ tensorMap₂ N.monoidal.tensor V (𝟙 (𝟙 A))) ×ₘ (𝟙 B ◁ 𝟙 (𝟙 B))) ≫
        (N.monoidal.tensor.mapComp (u ×ₘ 𝟙 B) (N.monoidal.tensorHom h' (𝟙 A) ×ₘ 𝟙 B)).hom := by
    intro V
    have k := N.monoidal.tensor.map₂_whisker_left (u ×ₘ 𝟙 B)
      (show (N.monoidal.tensorHom h (𝟙 A) ×ₘ 𝟙 B) ⟶ (N.monoidal.tensorHom h' (𝟙 A) ×ₘ 𝟙 B) from
        tensorMap₂ N.monoidal.tensor V (𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 B))
    rw [show ((u ◁ tensorMap₂ N.monoidal.tensor V (𝟙 (𝟙 A))) ×ₘ (𝟙 B ◁ 𝟙 (𝟙 B))) =
      (u ×ₘ 𝟙 B) ◁ (show (N.monoidal.tensorHom h (𝟙 A) ×ₘ 𝟙 B) ⟶
        (N.monoidal.tensorHom h' (𝟙 A) ×ₘ 𝟙 B) from
          tensorMap₂ N.monoidal.tensor V (𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 B)) from rfl, k]
    simp
  have s₁ : N.monoidal.tensorHom u (𝟙 B) ◁ tensorMap₂ N.monoidal.tensor
        (tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 A))) (𝟙 (𝟙 B)) =
      N.monoidal.tensorHom u (𝟙 B) ◁ tensorMap₂ N.monoidal.tensor
        (tensorMap₂ N.monoidal.tensor X' (𝟙 (𝟙 A))) (𝟙 (𝟙 B)) := by
    rw [key, key, H]
  have s₂ := whiskerLeft_whiskerRight_congr _ (N.monoidal.assocApp Z A B) s₁
  have s₃ := comp_whiskerLeft_congr _ _ (whiskerLeft_eq_of_squares _
    (N.monoidal.assocNat h (𝟙 A) (𝟙 B)) (N.monoidal.assocNat h' (𝟙 A) (𝟙 B))
    (N.assocNat_naturality_left X) (N.assocNat_naturality_left X') s₂)
  have s₄ := whiskerLeft_whiskerRight_congr _ (N.monoidal.tensorHom (𝟙 Z) e) s₃
  have s₅ := comp_whiskerLeft_congr _ _ (whiskerLeft_eq_of_squares _
    (N.monoidal.tensorNat (idNat h) (N.tensorIdSquare e))
    (N.monoidal.tensorNat (idNat h') (N.tensorIdSquare e))
    (N.tensorNat_idNat_tensorIdSquare_naturality e X)
    (N.tensorNat_idNat_tensorIdSquare_naturality e X') s₄)
  have s₆ := whiskerLeft_whiskerRight_congr _ (N.monoidal.tensorUnit.rApp Z) s₅
  exact comp_whiskerLeft_congr _ _ (whiskerLeft_eq_of_squares _
    (N.monoidal.tensorUnit.rNat h) (N.monoidal.tensorUnit.rNat h')
    (N.rNat_naturality X) (N.rNat_naturality X') s₆)

/-- A factor `B` with a cup and a cap whose zigzag is isomorphic to the identity may be bent
away: injectivity on 2-cells between 1-cells out of `a` gives it out of `a ⊗ B`. -/
theorem map₂_injective_of_bend {a A B : N.carrier}
    (u : a ⟶ N.monoidal.tensorObj (N.monoidal.tensorObj a B) A)
    (e : N.monoidal.tensorObj A B ⟶ N.monoidal.tensorUnit.unit)
    (i : ((N.monoidal.tensorHom u (𝟙 B) ≫ N.monoidal.assocApp (N.monoidal.tensorObj a B) A B) ≫
        N.monoidal.tensorHom (𝟙 (N.monoidal.tensorObj a B)) e) ≫
          N.monoidal.tensorUnit.rApp (N.monoidal.tensorObj a B) ≅ 𝟙 _)
    (h : ∀ (b : N.carrier) (f g : a ⟶ b), Function.Injective (H.map₂ : (f ⟶ g) → _))
    {b : N.carrier} (f g : N.monoidal.tensorObj a B ⟶ b) :
    Function.Injective (H.map₂ : (f ⟶ g) → _) := by
  intro x y hxy
  have hu : u ◁ tensorMap₂ N.monoidal.tensor x (𝟙 (𝟙 A)) =
      u ◁ tensorMap₂ N.monoidal.tensor y (𝟙 (𝟙 A)) :=
    h _ _ _ (by simp only [Pseudofunctor.map₂_whisker_left, map₂_tensorMap₂_congr H hxy rfl])
  exact eq_of_whiskerLeft_eq_of_iso i
    (whiskerLeft_eq_of_cup_last u e hu)

end BordismPresentation

/-
Cells of a bicategory of bordisms compared with cells of the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.Cells

/-!
# Comparing cells with cells of the bordism bicategory

Let `c` and `d` compare the bordisms of the 1-cells `f` and `g` of a bicategory of bordisms with
the 1-cells `f'` and `g'` of `BordismB.BordismBicat m`.  A 2-cell from `f` to `g` is forwarded to a
2-cell from `f'` to `g'` when the square commutes.  Forwarding respects identities, inverses,
vertical and horizontal composition and the tensor product.

## Main definitions

* `BordismB.MonoidalCells.Forwards`: the square.
* `BordismB.MonoidalCells.compCmp`, `BordismB.MonoidalCells.tensorCmp`: comparisons of composites
  and of tensor products.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace BordismB

namespace MonoidalCells

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c : M.carrier}
  {X X' Y Y' Z : (BordismBicat m).carrier} {hx : obj a = X} {hy : obj b = Y} {hz : obj c = Z}
  {hx' : obj a' = X'} {hy' : obj b' = Y'}

/-- The class of `η`, between bordisms compared with `f'` and `g'` by `i` and `j`, is `η'`. -/
def Forwards (hx : obj a = X) (hy : obj b = Y) {f g : a ⟶ b} {f' g' : X ⟶ Y}
    (i : K.bord hx hy f ≅ f') (j : K.bord hx hy g ≅ g') (η : f ⟶ g) (η' : f' ⟶ g') : Prop :=
  K.forget hx hy η ≫ j.hom = i.hom ≫ η'

/-- The comparison of a composite made of comparisons of the two factors. -/
def compCmp {f : a ⟶ b} {g : b ⟶ c} {f' : X ⟶ Y} {g' : Y ⟶ Z} (i : K.bord hx hy f ≅ f')
    (j : K.bord hy hz g ≅ g') : K.bord hx hz (f ≫ g) ≅ f' ≫ g' :=
  K.compIso hx hy hz f g ≪≫ whiskerRightIso i _ ≪≫ whiskerLeftIso f' j

/-- The comparison of a tensor product made of comparisons of the two factors. -/
def tensorCmp {f : a ⟶ b} {g : a' ⟶ b'} {f' : X ⟶ Y} {g' : X' ⟶ Y'} (i : K.bord hx hy f ≅ f')
    (j : K.bord hx' hy' g ≅ g') :
    K.bord (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') (M.monoidal.tensorHom f g) ≅
      (BordismBicat m).monoidal.tensorHom f' g' :=
  K.tensorIso hx hx' hy hy' f g ≪≫ (BordismBicat m).monoidal.tensorHomIso i j

namespace Forwards

variable {K} {f g h : a ⟶ b} {f' g' h' : X ⟶ Y} {i : K.bord hx hy f ≅ f'}
  {j : K.bord hx hy g ≅ g'} {k : K.bord hx hy h ≅ h'}

/-- Identities are forwarded to identities. -/
theorem id (i : K.bord hx hy f ≅ f') : K.Forwards hx hy i i (𝟙 f) (𝟙 f') := by
  simp [Forwards, K.forget_id]

/-- Forwarding respects vertical composition. -/
theorem comp {η : f ⟶ g} {θ : g ⟶ h} {η' : f' ⟶ g'} {θ' : g' ⟶ h'}
    (h₁ : K.Forwards hx hy i j η η') (h₂ : K.Forwards hx hy j k θ θ') :
    K.Forwards hx hy i k (η ≫ θ) (η' ≫ θ') := by
  unfold Forwards at *
  rw [K.forget_comp, Category.assoc, h₂, reassoc_of% h₁]

/-- The inverse of a forwarded isomorphism is forwarded to the inverse. -/
theorem inv {e : f ≅ g} {e' : f' ≅ g'} (h₁ : K.Forwards hx hy i j e.hom e'.hom) :
    K.Forwards hx hy j i e.inv e'.inv := by
  unfold Forwards at *
  rw [← cancel_epi (K.forgetIso hx hy e).hom, forgetIso_hom, ← Category.assoc, ← K.forget_comp,
    e.hom_inv_id, K.forget_id, Category.id_comp, reassoc_of% h₁, e'.hom_inv_id, Category.comp_id]

/-- The forward image of a 2-cell is unique. -/
theorem unique {η : f ⟶ g} {η' η'' : f' ⟶ g'} (h₁ : K.Forwards hx hy i j η η')
    (h₂ : K.Forwards hx hy i j η η'') : η' = η'' :=
  (cancel_epi i.hom).1 (h₁.symm.trans h₂)

/-- 2-cells forwarded to one 2-cell have one class. -/
theorem forget_eq {η θ : f ⟶ g} {η' : f' ⟶ g'} (h₁ : K.Forwards hx hy i j η η')
    (h₂ : K.Forwards hx hy i j θ η') : K.forget hx hy η = K.forget hx hy θ :=
  (cancel_mono j.hom).1 (h₁.trans h₂.symm)

/-- Forwarding respects horizontal composition. -/
theorem hcomp {p q : b ⟶ c} {p' q' : Y ⟶ Z} {u : K.bord hy hz p ≅ p'}
    {v : K.bord hy hz q ≅ q'} {η : f ⟶ g} {θ : p ⟶ q} {η' : f' ⟶ g'} {θ' : p' ⟶ q'}
    (h₁ : K.Forwards hx hy i j η η') (h₂ : K.Forwards hy hz u v θ θ') :
    K.Forwards hx hz (K.compCmp i u) (K.compCmp j v) ((η ▷ p) ≫ (g ◁ θ))
      ((η' ▷ p') ≫ (g' ◁ θ')) := by
  unfold Forwards at *
  simp only [compCmp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, K.forget_hcomp hx hy hz η θ]
  simp only [Category.assoc]
  congr 1
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    ← whiskerLeft_comp, h₂, whiskerLeft_comp, ← whisker_exchange_assoc]

/-- Forwarding respects whiskering on the left. -/
theorem whiskerLeft {p q : b ⟶ c} {p' q' : Y ⟶ Z} {u : K.bord hy hz p ≅ p'}
    {v : K.bord hy hz q ≅ q'} {θ : p ⟶ q} {θ' : p' ⟶ q'} (i : K.bord hx hy f ≅ f')
    (h₂ : K.Forwards hy hz u v θ θ') :
    K.Forwards hx hz (K.compCmp i u) (K.compCmp i v) (f ◁ θ) (f' ◁ θ') := by
  simpa using (Forwards.id i).hcomp h₂

/-- Forwarding respects whiskering on the right. -/
theorem whiskerRight {p : b ⟶ c} {p' : Y ⟶ Z} {η : f ⟶ g} {η' : f' ⟶ g'}
    (h₁ : K.Forwards hx hy i j η η') (u : K.bord hy hz p ≅ p') :
    K.Forwards hx hz (K.compCmp i u) (K.compCmp j u) (η ▷ p) (η' ▷ p') := by
  simpa using h₁.hcomp (Forwards.id u)

/-- Forwarding respects the tensor product. -/
theorem tensor {p q : a' ⟶ b'} {p' q' : X' ⟶ Y'} {u : K.bord hx' hy' p ≅ p'}
    {v : K.bord hx' hy' q ≅ q'} {η : f ⟶ g} {θ : p ⟶ q} {η' : f' ⟶ g'} {θ' : p' ⟶ q'}
    (h₁ : K.Forwards hx hy i j η η') (h₂ : K.Forwards hx' hy' u v θ θ') :
    K.Forwards (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') (K.tensorCmp i u)
      (K.tensorCmp j v) (tensorMap₂ M.monoidal.tensor η θ)
      (tensorMap₂ (BordismBicat m).monoidal.tensor η' θ') := by
  unfold Forwards at *
  simp only [tensorCmp, Iso.trans_hom]
  rw [← Category.assoc, K.forget_tensor hx hx' hy hy' η θ, Category.assoc, Category.assoc]
  refine congrArg ((K.tensorIso hx hx' hy hy' _ _).hom ≫ ·) ?_
  refine ((BordismBicat m).monoidal.tensor.map₂_comp _ _).symm.trans
    (Eq.trans ?_ ((BordismBicat m).monoidal.tensor.map₂_comp _ _))
  exact congrArg _ (Prod.ext h₁ h₂)

end Forwards

end MonoidalCells

end BordismB

/-
Moment maps that are maps of algebras.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.TensorCat.BraidedPairing
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Which automorphisms of an action have a multiplicative moment map

Let `Γ` be an automorphism of the action functor of a right module category over a braided
category, and `ρ` its moment map at an object `N`.  The map `ρ` is a map of algebras, from the
coend algebra to the braided opposite of the internal endomorphisms of `N`, exactly when the value
of `Γ` at a tensor product of two duals is composed of its values at the two factors, as in a
braided module category.

* `Checks.MomentMap.exists_algebraMap_iff`: the equivalence.
* `Checks.MomentMap.exists_algebraMap`: so the moment maps of a braided module category are maps
  of algebras.
* `Checks.MomentMap.product_contraction`: two contractions of pairs, one after the other, as one
  contraction of the pairs braided into each other.
-/

universe v u u'

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj BraidedCategory

namespace Checks.MomentMap

section Braids

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The braid of the coend product, followed by the crossing of the first pair with the last
strand, is the crossing of the two pairs. -/
theorem braiding_pairs (a b c d : A) : (β_ (a ⊗ b) (c ⊗ d)).hom ≫ (α_ c d (a ⊗ b)).hom =
    coendBraid a b c d ≫ (α_ c a (b ⊗ d)).hom ≫ c ◁ ((α_ a b d).inv ≫ (β_ (a ⊗ b) d).hom) := by
  rw [braiding_tensor_right_hom, coendBraid]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, whiskerLeft_hom_inv_assoc]

/-- Two nested pairings after a crossing of their first strands: the inner pair can be carried
out of the outer one first. -/
theorem crossing_nested {a b c d : A} (e : a ⊗ b ⟶ 𝟙_ A) (e' : c ⊗ d ⟶ 𝟙_ A) :
    (α_ a c (b ⊗ d)).inv ≫ (β_ a c).hom ▷ (b ⊗ d) ≫
      (α_ c a (b ⊗ d)).hom ≫ c ◁ ((α_ a b d).inv ≫ e ▷ d ≫ (λ_ d).hom) ≫ e' =
    a ◁ ((α_ c b d).inv ≫ (β_ b c).inv ▷ d ≫ (α_ b c d).hom ≫ b ◁ e' ≫ (ρ_ b).hom) ≫ e := by
  have h := congrArg (· ≫ (ρ_ c).hom) (braiding_naturality_left e c)
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  have h' : (α_ a c b).inv ≫ (β_ a c).hom ▷ b ≫ (α_ c a b).hom ≫ c ◁ e ≫ (ρ_ c).hom =
      a ◁ (β_ b c).inv ≫ (α_ a b c).inv ≫ e ▷ c ≫ (λ_ c).hom := by
    rw [← cancel_epi (a ◁ (β_ b c).hom), ← cancel_epi (α_ a b c).hom]
    simpa using h.symm
  calc _ = 𝟙 _ ⊗≫ ((α_ a c b).inv ≫ (β_ a c).hom ▷ b ≫ (α_ c a b).hom ≫ c ◁ e ≫
        (ρ_ c).hom) ▷ d ⊗≫ e' := by monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b c).inv ▷ d ⊗≫ (e ▷ (c ⊗ d) ≫ 𝟙_ A ◁ e') ⊗≫ 𝟙 _ := by rw [h']; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A pair that crosses the last strand and then loses its neighbours to a pairing has crossed
the first strand backwards. -/
theorem crossing_paired {a b c d : A} (e' : c ⊗ d ⟶ 𝟙_ A) :
    c ◁ ((α_ a b d).inv ≫ (β_ (a ⊗ b) d).hom) ≫ (α_ c d (a ⊗ b)).inv ≫ e' ▷ (a ⊗ b) ≫
        (λ_ (a ⊗ b)).hom =
      (α_ c a (b ⊗ d)).inv ≫ (β_ a c).inv ▷ (b ⊗ d) ≫ (α_ a c (b ⊗ d)).hom ≫
        a ◁ ((α_ c b d).inv ≫ (β_ b c).inv ▷ d ≫ (α_ b c d).hom ≫ b ◁ e' ≫ (ρ_ b).hom) := by
  have h := congrArg (· ≫ (λ_ _).hom) (braiding_naturality_right (a ⊗ b) e')
  have hi : IsIso (coendBraid a b c d ≫ (α_ c a (b ⊗ d)).hom) := by
    unfold coendBraid; infer_instance
  rw [← cancel_epi (coendBraid a b c d ≫ (α_ c a (b ⊗ d)).hom)]
  simp only [Category.assoc]
  rw [← reassoc_of% braiding_pairs a b c d, Iso.hom_inv_id_assoc]
  refine Eq.trans (b := (a ⊗ b) ◁ e' ≫ (ρ_ (a ⊗ b)).hom) (by simpa using h.symm) ?_
  rw [Iso.hom_inv_id_assoc, coendBraid, braiding_tensor_left_hom]
  calc _ = (a ⊗ b) ◁ e' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ a ◁ ((β_ b c).hom ≫ (β_ b c).inv) ▷ d ⊗≫ (a ⊗ b) ◁ e' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b c).hom ▷ d ⊗≫ ((β_ a c).hom ≫ (β_ a c).inv) ▷ (b ⊗ d) ⊗≫
        a ◁ (β_ b c).inv ▷ d ⊗≫ (a ⊗ b) ◁ e' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id (β_ a c)]; monoidal
    _ = _ := by monoidal

end Braids

section Action

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M] {N : M}

/-- An endomorphism of `N ⊙ᵣ x`, applied beside `y`, commutes with the maps of `y`. -/
theorem beside_natural {x : A} (f : N ⊙ᵣ x ⟶ N ⊙ᵣ x) {y y' : A} (g : y ⟶ y') :
    (αᵣ N x y).hom ≫ f ⊵ᵣ y ≫ (αᵣ N x y).inv ≫ N ⊴ᵣ (x ◁ g) =
      N ⊴ᵣ (x ◁ g) ≫ (αᵣ N x y').hom ≫ f ⊵ᵣ y' ≫ (αᵣ N x y').inv := by
  simp only [whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [action_exchange_assoc]

/-- An endomorphism of `N ⊙ᵣ x` beside `y` and then beside `z` stands beside `y ⊗ z`. -/
theorem beside_beside {x : A} (f : N ⊙ᵣ x ⟶ N ⊙ᵣ x) (y z : A) :
    (αᵣ N (x ⊗ y) z).hom ≫ ((αᵣ N x y).hom ≫ f ⊵ᵣ y ≫ (αᵣ N x y).inv) ⊵ᵣ z =
      N ⊴ᵣ (α_ x y z).hom ≫ (αᵣ N x (y ⊗ z)).hom ≫ f ⊵ᵣ (y ⊗ z) ≫ (αᵣ N x (y ⊗ z)).inv ≫
        N ⊴ᵣ (α_ x y z).inv ≫ (αᵣ N (x ⊗ y) z).hom := by
  have h : (αᵣ (N ⊙ᵣ x) y z).inv ≫ (αᵣ N x (y ⊗ z)).inv ≫ N ⊴ᵣ (α_ x y z).inv ≫
      (αᵣ N (x ⊗ y) z).hom = (αᵣ N x y).inv ⊵ᵣ z := by
    rw [← cancel_mono ((αᵣ N x y).hom ⊵ᵣ z)]
    simp [← actionHom_associator]
  simp only [comp_actionHomLeft, actionHomLeft_tensor, Category.assoc, h]
  rw [← actionHom_associator_assoc]

/-- An endomorphism of `N ⊙ᵣ x` beside the unit object is the endomorphism. -/
theorem beside_unit {x : A} (f : N ⊙ᵣ x ⟶ N ⊙ᵣ x) :
    (αᵣ N x (𝟙_ A)).hom ≫ f ⊵ᵣ 𝟙_ A ≫ (αᵣ N x (𝟙_ A)).inv =
      N ⊴ᵣ (ρ_ x).hom ≫ f ≫ N ⊴ᵣ (ρ_ x).inv := by
  rw [← cancel_mono (N ⊴ᵣ (ρ_ x).hom)]
  simp only [Category.assoc, ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id]
  simp [actionHom_rightUnitor]

/-- The contraction of `c ⊗ d` with an endomorphism of `N ⊙ᵣ c`, beside `x`. -/
theorem contraction_beside {c d : A} (H : N ⊙ᵣ c ⟶ N ⊙ᵣ c) (e : c ⊗ d ⟶ 𝟙_ A) (x : A) :
    (αᵣ N (c ⊗ d) x).hom ≫
      ((αᵣ N c d).hom ≫ H ⊵ᵣ d ≫ (αᵣ N c d).inv ≫ N ⊴ᵣ e ≫ (ρᵣ N).hom) ⊵ᵣ x =
      N ⊴ᵣ (α_ c d x).hom ≫ (αᵣ N c (d ⊗ x)).hom ≫ H ⊵ᵣ (d ⊗ x) ≫ (αᵣ N c (d ⊗ x)).inv ≫
        N ⊴ᵣ ((α_ c d x).inv ≫ e ▷ x ≫ (λ_ x).hom) := by
  have h : (αᵣ N c d).hom ≫ H ⊵ᵣ d ≫ (αᵣ N c d).inv ≫ N ⊴ᵣ e ≫ (ρᵣ N).hom =
      ((αᵣ N c d).hom ≫ H ⊵ᵣ d ≫ (αᵣ N c d).inv) ≫ N ⊴ᵣ e ≫ (ρᵣ N).hom := by
    simp only [Category.assoc]
  rw [h, comp_actionHomLeft, reassoc_of% beside_beside H d x]
  simp [actionHom_leftUnitor]

/-- An endomorphism of `N ⊙ᵣ a`, for `a` the dual of `b`, is fixed by its contraction with `b`. -/
theorem eq_of_contraction_eq {a b : A} [ExactPairing b a] {f g : N ⊙ᵣ a ⟶ N ⊙ᵣ a}
    (h : (αᵣ N a b).hom ≫ f ⊵ᵣ b ≫ (αᵣ N a b).inv ≫ N ⊴ᵣ ε_ b a ≫ (ρᵣ N).hom =
      (αᵣ N a b).hom ≫ g ⊵ᵣ b ≫ (αᵣ N a b).inv ≫ N ⊴ᵣ ε_ b a ≫ (ρᵣ N).hom) : f = g := by
  have hz : a ◁ η_ b a ≫ (α_ a b a).inv ≫ ε_ b a ▷ a ≫ (λ_ a).hom = (ρ_ a).hom := by
    rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  have key : ∀ q : N ⊙ᵣ a ⟶ N ⊙ᵣ a,
      N ⊴ᵣ ((ρ_ a).inv ≫ a ◁ η_ b a ≫ (α_ a b a).inv) ≫ (αᵣ N (a ⊗ b) a).hom ≫
        ((αᵣ N a b).hom ≫ q ⊵ᵣ b ≫ (αᵣ N a b).inv ≫ N ⊴ᵣ ε_ b a ≫ (ρᵣ N).hom) ⊵ᵣ a = q := by
    intro q
    rw [contraction_beside, ← actionHomRight_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, actionHomRight_comp N (ρ_ _).inv]
    rw [← reassoc_of% beside_natural q, ← actionHomRight_comp, hz, reassoc_of% beside_unit q,
      actionHomRight_inv_hom, Category.comp_id, actionHomRight_inv_hom_assoc]
  rw [← key f, ← key g, h]

variable [BraidedCategory A]

/-- The pair `c ⊗ d`, carried to `N` past `a ⊗ b` and contracted with `H`, and then `a ⊗ b`
contracted with `G`: this is one contraction of the pairs braided into each other, with `H` and
then `G`, conjugated by the crossing of `a` and `c`. -/
theorem product_contraction {a b c d : A} (G : N ⊙ᵣ a ⟶ N ⊙ᵣ a) (H : N ⊙ᵣ c ⟶ N ⊙ᵣ c)
    (e : a ⊗ b ⟶ 𝟙_ A) (e' : c ⊗ d ⟶ 𝟙_ A) :
    N ⊴ᵣ (β_ (a ⊗ b) (c ⊗ d)).hom ≫ (αᵣ N (c ⊗ d) (a ⊗ b)).hom ≫
        ((αᵣ N c d).hom ≫ H ⊵ᵣ d ≫ (αᵣ N c d).inv ≫ N ⊴ᵣ e' ≫ (ρᵣ N).hom) ⊵ᵣ (a ⊗ b) ≫
        (αᵣ N a b).hom ≫ G ⊵ᵣ b ≫ (αᵣ N a b).inv ≫ N ⊴ᵣ e ≫ (ρᵣ N).hom =
      N ⊴ᵣ coendBraid a b c d ≫ (αᵣ N (c ⊗ a) (b ⊗ d)).hom ≫
        ((αᵣ N c a).hom ≫ H ⊵ᵣ a ≫ (αᵣ N c a).inv ≫ N ⊴ᵣ (β_ a c).inv ≫ (αᵣ N a c).hom ≫
          G ⊵ᵣ c ≫ (αᵣ N a c).inv ≫ N ⊴ᵣ (β_ a c).hom) ⊵ᵣ (b ⊗ d) ≫
        (αᵣ N (c ⊗ a) (b ⊗ d)).inv ≫
        N ⊴ᵣ ((α_ c a (b ⊗ d)).hom ≫ c ◁ ((α_ a b d).inv ≫ e ▷ d ≫ (λ_ d).hom) ≫ e') ≫
          (ρᵣ N).hom := by
  have hmove : ∀ {x x' : A} (g : x ⟶ x') (y : A), (αᵣ N x y).hom ≫ (N ⊴ᵣ g) ⊵ᵣ y =
      N ⊴ᵣ (g ▷ y) ≫ (αᵣ N x' y).hom := fun g y => by
    simp [actionHomRight_whiskerRight]
  have hR : (αᵣ N (c ⊗ a) (b ⊗ d)).hom ≫
        ((αᵣ N c a).hom ≫ H ⊵ᵣ a ≫ (αᵣ N c a).inv ≫ N ⊴ᵣ (β_ a c).inv ≫ (αᵣ N a c).hom ≫
          G ⊵ᵣ c ≫ (αᵣ N a c).inv ≫ N ⊴ᵣ (β_ a c).hom) ⊵ᵣ (b ⊗ d) =
      N ⊴ᵣ (α_ c a (b ⊗ d)).hom ≫ (αᵣ N c (a ⊗ (b ⊗ d))).hom ≫ H ⊵ᵣ (a ⊗ (b ⊗ d)) ≫
        (αᵣ N c (a ⊗ (b ⊗ d))).inv ≫ N ⊴ᵣ ((α_ c a (b ⊗ d)).inv ≫ (β_ a c).inv ▷ (b ⊗ d) ≫
          (α_ a c (b ⊗ d)).hom) ≫ (αᵣ N a (c ⊗ (b ⊗ d))).hom ≫ G ⊵ᵣ (c ⊗ (b ⊗ d)) ≫
            (αᵣ N a (c ⊗ (b ⊗ d))).inv ≫ N ⊴ᵣ ((α_ a c (b ⊗ d)).inv ≫ (β_ a c).hom ▷ (b ⊗ d)) ≫
              (αᵣ N (c ⊗ a) (b ⊗ d)).hom := by
    have e₁ : (αᵣ N c a).hom ≫ H ⊵ᵣ a ≫ (αᵣ N c a).inv ≫ N ⊴ᵣ (β_ a c).inv ≫ (αᵣ N a c).hom ≫
          G ⊵ᵣ c ≫ (αᵣ N a c).inv ≫ N ⊴ᵣ (β_ a c).hom =
        ((αᵣ N c a).hom ≫ H ⊵ᵣ a ≫ (αᵣ N c a).inv) ≫ N ⊴ᵣ (β_ a c).inv ≫ ((αᵣ N a c).hom ≫
          G ⊵ᵣ c ≫ (αᵣ N a c).inv) ≫ N ⊴ᵣ (β_ a c).hom := by
      simp only [Category.assoc]
    rw [e₁, comp_actionHomLeft, reassoc_of% beside_beside H a (b ⊗ d), comp_actionHomLeft,
      reassoc_of% hmove, comp_actionHomLeft, reassoc_of% beside_beside G c (b ⊗ d), hmove]
    simp only [actionHomRight_comp, Category.assoc]
  have hT : N ⊴ᵣ ((α_ a c (b ⊗ d)).inv ≫ (β_ a c).hom ▷ (b ⊗ d)) ≫
      N ⊴ᵣ ((α_ c a (b ⊗ d)).hom ≫ c ◁ ((α_ a b d).inv ≫ e ▷ d ≫ (λ_ d).hom) ≫ e') =
      N ⊴ᵣ (a ◁ ((α_ c b d).inv ≫ (β_ b c).inv ▷ d ≫ (α_ b c d).hom ≫ b ◁ e' ≫ (ρ_ b).hom)) ≫
        N ⊴ᵣ e := by
    rw [← actionHomRight_comp, ← actionHomRight_comp, ← crossing_nested e e', Category.assoc]
  have h3 := congrArg (N ⊴ᵣ ·) (crossing_paired (a := a) (b := b) e')
  simp only [actionHomRight_comp] at h3
  rw [reassoc_of% contraction_beside H e' (a ⊗ b), reassoc_of% hR, ← actionHomRight_comp_assoc,
    braiding_pairs, Iso.hom_inv_id_assoc, reassoc_of% hT, reassoc_of% beside_natural G]
  simp only [actionHomRight_comp, Category.assoc]
  rw [← reassoc_of% beside_natural H, reassoc_of% h3]

/-- In a product that evaluates the first factor first, taken in the braided opposite order, the
second factor is evaluated first. -/
theorem product_ev {Z : A} (ev : N ⊙ᵣ Z ⟶ N) (m : Z ⊗ Z ⟶ Z)
    (hm : N ⊴ᵣ m ≫ ev = (αᵣ N Z Z).hom ≫ ev ⊵ᵣ Z ≫ ev) {X Y : A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    N ⊴ᵣ ((f ⊗ₘ g) ≫ (β_ Z Z).hom ≫ m) ≫ ev =
      N ⊴ᵣ (β_ X Y).hom ≫ (αᵣ N Y X).hom ≫ (N ⊴ᵣ g ≫ ev) ⊵ᵣ X ≫ N ⊴ᵣ f ≫ ev := by
  rw [braiding_naturality_assoc, actionHomRight_comp_assoc, actionHomRight_comp_assoc, hm,
    MonoidalCategory.tensorHom_def, comp_actionHomLeft]
  simp only [actionHomRight_comp, actionHomRight_whiskerRight, whiskerRight_actionHomLeft,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [action_exchange_assoc]

/-- Let `f`, `g` and `k` evaluate to the contractions of `a ⊗ b` with `G`, of `c ⊗ d` with `H` and
of the nested pair with `K`.  The product of `f` and `g` is `k` after the braid of the coend product
exactly when `K` is `H` and then `G`, conjugated by the crossing of `a` and `c`. -/
theorem mul_eq_iff {Z : A} (ev : N ⊙ᵣ Z ⟶ N) (m : Z ⊗ Z ⟶ Z)
    (hm : N ⊴ᵣ m ≫ ev = (αᵣ N Z Z).hom ≫ ev ⊵ᵣ Z ≫ ev)
    (hext : ∀ {X : A} {f g : X ⟶ Z}, N ⊴ᵣ f ≫ ev = N ⊴ᵣ g ≫ ev → f = g)
    {a b c d : A} [ExactPairing b a] [ExactPairing d c] {G : N ⊙ᵣ a ⟶ N ⊙ᵣ a}
    {H : N ⊙ᵣ c ⟶ N ⊙ᵣ c} {K : N ⊙ᵣ (c ⊗ a) ⟶ N ⊙ᵣ (c ⊗ a)} {f : a ⊗ b ⟶ Z} {g : c ⊗ d ⟶ Z}
    {k : (c ⊗ a) ⊗ (b ⊗ d) ⟶ Z}
    (hf : N ⊴ᵣ f ≫ ev = (αᵣ N a b).hom ≫ G ⊵ᵣ b ≫ (αᵣ N a b).inv ≫ N ⊴ᵣ ε_ b a ≫ (ρᵣ N).hom)
    (hg : N ⊴ᵣ g ≫ ev = (αᵣ N c d).hom ≫ H ⊵ᵣ d ≫ (αᵣ N c d).inv ≫ N ⊴ᵣ ε_ d c ≫ (ρᵣ N).hom)
    (hk : N ⊴ᵣ k ≫ ev = (αᵣ N (c ⊗ a) (b ⊗ d)).hom ≫ K ⊵ᵣ (b ⊗ d) ≫
      (αᵣ N (c ⊗ a) (b ⊗ d)).inv ≫ N ⊴ᵣ ε_ (b ⊗ d) (c ⊗ a) ≫ (ρᵣ N).hom) :
    coendBraid a b c d ≫ k = (f ⊗ₘ g) ≫ (β_ Z Z).hom ≫ m ↔
      K = (αᵣ N c a).hom ≫ H ⊵ᵣ a ≫ (αᵣ N c a).inv ≫ N ⊴ᵣ (β_ a c).inv ≫ (αᵣ N a c).hom ≫
        G ⊵ᵣ c ≫ (αᵣ N a c).inv ≫ N ⊴ᵣ (β_ a c).hom := by
  have hε : (α_ c a (b ⊗ d)).hom ≫ c ◁ ((α_ a b d).inv ≫ ε_ b a ▷ d ≫ (λ_ d).hom) ≫ ε_ d c =
      ε_ (b ⊗ d) (c ⊗ a) := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  have hβ : IsIso (coendBraid a b c d) := by
    unfold coendBraid
    infer_instance
  have hL := actionHomRight_comp_assoc N (coendBraid a b c d) k ev
  have hR := product_ev ev m hm f g
  rw [hk] at hL
  rw [hf, hg, product_contraction, hε] at hR
  refine ⟨fun h => ?_, fun h => hext (by rw [hL, hR, h])⟩
  exact eq_of_contraction_eq ((cancel_epi (N ⊴ᵣ coendBraid a b c d)).1 (by rw [← hL, h, hR]))

end Action

section Main

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- The moment map `ρ` at `N` of an automorphism `Γ` of the action is a map of algebras, from the
coend algebra to the braided opposite of the internal endomorphisms of `N`, exactly when
`Γ_{N, X ⊗ Y} = Γ_{N,X} ∘ σ_{X,Y}⁻¹ ∘ Γ_{N,Y} ∘ σ_{X,Y}` for all duals `X` and `Y`. -/
theorem exists_algebraMap_iff (F : CoendAlgebra A) (N : M) [(actionLeft A N).IsLeftAdjoint]
    (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (ρ : F.X ⟶ (internalEnd N).X)
    (h : IsMomentMap F N Γ ρ) :
    (∃ m : F.toMon ⟶ Mon.braidedOpposite (internalEnd N), m.hom = ρ) ↔
      ∀ (V W : A) [HasRightDual V] [HasRightDual W],
        (Γ N ((Vᘁ : A) ⊗ (Wᘁ : A))).hom =
          N ⊴ᵣ (β_ (Vᘁ : A) (Wᘁ : A)).hom ≫ (αᵣ N (Wᘁ : A) (Vᘁ : A)).hom ≫
            (Γ N (Wᘁ : A)).hom ⊵ᵣ (Vᘁ : A) ≫ (αᵣ N (Wᘁ : A) (Vᘁ : A)).inv ≫
              N ⊴ᵣ (β_ (Vᘁ : A) (Wᘁ : A)).inv ≫ (αᵣ N (Vᘁ : A) (Wᘁ : A)).hom ≫
                (Γ N (Vᘁ : A)).hom ⊵ᵣ (Wᘁ : A) ≫ (αᵣ N (Vᘁ : A) (Wᘁ : A)).inv := by
  have hnat : ∀ {a a' : A} (g : a ⟶ a'), N ⊴ᵣ g ≫ (Γ N a').hom = (Γ N a).hom ≫ N ⊴ᵣ g :=
    fun g => by simpa only [id_actionHom] using h.1 (𝟙 N) g
  have hext : ∀ {X : A} {f g : X ⟶ (internalEnd N).X},
      N ⊴ᵣ f ≫ internalHomEv N N = N ⊴ᵣ g ≫ internalHomEv N N → f = g := fun {X f g} hfg =>
    ((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv X N).symm.injective
      (((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv_counit _ _ _).trans
        (hfg.trans ((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv_counit _ _ _).symm))
  have hev : ∀ {X : A} (f : N ⊙ᵣ X ⟶ N),
      N ⊴ᵣ (Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv X N f ≫ internalHomEv N N = f :=
    fun f => ((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv_counit _ _ _).symm.trans
      (((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv _ _).symm_apply_apply f)
  have hlaw : ∀ (V W : A) [HasRightDual V] [HasRightDual W],
      (F.ι V ⊗ₘ F.ι W) ≫ F.mul ≫ ρ =
        (F.ι V ≫ ρ ⊗ₘ F.ι W ≫ ρ) ≫ μ[(Mon.braidedOpposite (internalEnd N)).X] ↔
      (Γ N ((Vᘁ : A) ⊗ (Wᘁ : A))).hom =
          N ⊴ᵣ (β_ (Vᘁ : A) (Wᘁ : A)).hom ≫ (αᵣ N (Wᘁ : A) (Vᘁ : A)).hom ≫
            (Γ N (Wᘁ : A)).hom ⊵ᵣ (Vᘁ : A) ≫ (αᵣ N (Wᘁ : A) (Vᘁ : A)).inv ≫
              N ⊴ᵣ (β_ (Vᘁ : A) (Wᘁ : A)).inv ≫ (αᵣ N (Vᘁ : A) (Wᘁ : A)).hom ≫
                (Γ N (Vᘁ : A)).hom ⊵ᵣ (Wᘁ : A) ≫ (αᵣ N (Vᘁ : A) (Wᘁ : A)).inv := by
    intro V W _ _
    let _ : HasRightDual (V ⊗ W) := hasRightDualTensor
    have e : (F.ι V ⊗ₘ F.ι W) ≫ F.mul ≫ ρ = coendBraid (Vᘁ : A) V (Wᘁ : A) W ≫ F.ι (V ⊗ W) ≫ ρ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ρ) (F.mul_ι V W)).trans (Category.assoc _ _ _))
    refine (Eq.congr_left e).trans ((mul_eq_iff (internalHomEv N N) _ (hev _) hext (h.2 V) (h.2 W)
      (h.2 (V ⊗ W))).trans ?_)
    change (Γ N ((Wᘁ : A) ⊗ (Vᘁ : A))).hom = _ ↔ _
    rw [← cancel_epi (N ⊴ᵣ (β_ (Vᘁ : A) (Wᘁ : A)).hom), hnat,
      ← cancel_mono (N ⊴ᵣ (β_ (Vᘁ : A) (Wᘁ : A)).hom)]
    simp only [Category.assoc]
  constructor
  · rintro ⟨m, rfl⟩ V W _ _
    refine (hlaw V W).1 ((congrArg (_ ≫ ·) (IsMonHom.mul_hom m.hom)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _))
  · intro hΓ
    have hone : (Γ N (𝟙_ A)).hom = 𝟙 _ := by
      have h₁ : (Γ N (𝟙_ A ⊗ 𝟙_ A)).hom = N ⊴ᵣ (β_ (𝟙_ A) (𝟙_ A)).hom ≫ (αᵣ N (𝟙_ A) (𝟙_ A)).hom ≫
          (Γ N (𝟙_ A)).hom ⊵ᵣ 𝟙_ A ≫ (αᵣ N (𝟙_ A) (𝟙_ A)).inv ≫ N ⊴ᵣ (β_ (𝟙_ A) (𝟙_ A)).inv ≫
            (αᵣ N (𝟙_ A) (𝟙_ A)).hom ≫ (Γ N (𝟙_ A)).hom ⊵ᵣ 𝟙_ A ≫ (αᵣ N (𝟙_ A) (𝟙_ A)).inv :=
        hΓ (𝟙_ A) (𝟙_ A)
      have hβ : (β_ (𝟙_ A) (𝟙_ A)).hom = 𝟙 _ := by
        rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
      have hβ' : (β_ (𝟙_ A) (𝟙_ A)).inv = 𝟙 _ := by
        rw [braiding_inv_tensorUnit_left, unitors_inv_equal, Iso.hom_inv_id]
      have h₂ := hnat (ρ_ (𝟙_ A)).hom
      rw [h₁, hβ, hβ', actionHomRight_id, Category.id_comp, Category.id_comp,
        beside_unit (Γ N (𝟙_ A)).hom, reassoc_of% beside_unit (Γ N (𝟙_ A)).hom] at h₂
      simp only [Category.assoc, actionHomRight_inv_hom, actionHomRight_inv_hom_assoc,
        Category.comp_id] at h₂
      have h₃ := (cancel_epi (N ⊴ᵣ (ρ_ (𝟙_ A)).hom)).1 h₂
      exact (cancel_epi (Γ N (𝟙_ A)).hom).1 (h₃.symm.trans (Category.comp_id _).symm)
    refine ⟨Mon.Hom.mk' ρ ?_ ?_, rfl⟩
    · have h₁ : N ⊴ᵣ (F.ι (𝟙_ A) ≫ ρ) ≫ internalHomEv N N = N ⊴ᵣ (ρ_ (𝟙_ A)).hom ≫ (ρᵣ N).hom := by
        refine (h.2 (𝟙_ A)).trans ?_
        change (αᵣ N (𝟙_ A) (𝟙_ A)).hom ≫ (Γ N (𝟙_ A)).hom ⊵ᵣ 𝟙_ A ≫ (αᵣ N (𝟙_ A) (𝟙_ A)).inv ≫
          N ⊴ᵣ (ρ_ (𝟙_ A)).hom ≫ (ρᵣ N).hom = _
        rw [hone, id_actionHomLeft, Category.id_comp, Iso.hom_inv_id_assoc]
      have e : F.one ≫ ρ = (λ_ (𝟙_ A)).inv ≫ F.ι (𝟙_ A) ≫ ρ := by
        rw [F.one_eq, Category.assoc]
      refine hext (((congrArg (fun t => N ⊴ᵣ t ≫ internalHomEv N N) e).trans ?_).trans (hev _).symm)
      refine ((congrArg (· ≫ internalHomEv (A := A) N N) (actionHomRight_comp N _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (N ⊴ᵣ (λ_ (𝟙_ A)).inv ≫ ·) h₁))).trans ?_
      rw [unitors_inv_equal, actionHomRight_inv_hom_assoc]
    · refine F.tensor_ext fun V W _ _ => ((hlaw V W).2 (hΓ V W)).trans ?_
      exact (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _)).symm.trans (Category.assoc _ _ _)

/-- The moment maps of a braided module category are maps of algebras. -/
theorem exists_algebraMap (E : TensorCat.BraidedModuleCategory A M) (F : CoendAlgebra A) (N : M)
    [(actionLeft A N).IsLeftAdjoint] (ρ : F.X ⟶ (internalEnd N).X) (h : IsMomentMap F N E.aut ρ) :
    ∃ m : F.toMon ⟶ Mon.braidedOpposite (internalEnd N), m.hom = ρ :=
  (exists_algebraMap_iff F N E.aut ρ h).2 fun V W _ _ =>
    E.aut_tensor_eq_conj N (Vᘁ : A) (Wᘁ : A)

end Main

end Checks.MomentMap

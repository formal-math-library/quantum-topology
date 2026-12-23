/-
Bubbles on the cylinder, and the anomaly on the cylinder.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Loops
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The anomaly on the cylinder

Making a hole is local: in the presence of the Rigidity and Biadjoint relations a bubble with a
cell on its first factor commutes with the multiplication on the other side.  With a unitor, such
a bubble is then determined by its value on the cup, and that of the twist is the anomaly on the
sphere.  So in an anomaly-free modular object the anomaly on the cylinder is the identity
(Lemma 14 and Corollary 43 of Bartlett, Douglas, Schommer-Pries and Vicary).

## Main results

* `BordismPresentation.bubble_mul`, `bubble_mul'`: a bubble with a cell on one factor passes the
  multiplication on the other side.
* `BordismPresentation.bubble_eq_id_of_unit`, `bubble_eq_id_of_unit'`: it is trivial as soon as
  it is trivial on the cup.
* `BordismPresentation.bubble_twist_eq_id`, `bubble_twist_eq_id'`: the anomaly on the cylinder is
  the identity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation

open Planar

section Loop

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- On an identity a loop acts as itself. -/
theorem inLoop_one (x : 𝟙 a ⟶ 𝟙 a) : inLoop x (𝟙 a) = x := by
  rw [inLoop, unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- A loop acting trivially on an equivalence is trivial. -/
theorem eq_id_of_outLoop_eq_id (f : a ⟶ b) (g : b ⟶ a) (k : g ≫ f ≅ 𝟙 b) {e : 𝟙 b ⟶ 𝟙 b}
    (h : outLoop f e = 𝟙 f) : e = 𝟙 _ := by
  have h' := outLoop_natural k.inv e
  rw [outLoop_one, inLoop_one, outLoop_comp₂, h, whiskerLeft_id, Category.comp_id] at h'
  rwa [← cancel_mono k.inv, Category.id_comp]

/-- Whiskering by an equivalence is injective. -/
theorem whiskerRight_injective {c : B} (f : a ⟶ b) (g : b ⟶ a) (k : 𝟙 a ≅ f ≫ g) {p q : c ⟶ a}
    {x y : p ⟶ q} (h : x ▷ f = y ▷ f) : x = y := by
  have e : ∀ z : p ⟶ q, z = 𝟙 p ⊗≫ p ◁ k.hom ⊗≫ z ▷ f ▷ g ⊗≫ q ◁ k.inv ⊗≫ 𝟙 q := fun z => by
    calc z = z ≫ (ρ_ q).inv ≫ q ◁ (k.hom ≫ k.inv) ≫ (ρ_ q).hom := by simp
      _ = 𝟙 p ⊗≫ (z ▷ 𝟙 a ≫ q ◁ k.hom) ⊗≫ q ◁ k.inv ⊗≫ 𝟙 q := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [e x, e y, h]

end Loop

section Paste

variable {B : Type u} [Bicategory.{w, v} B] {a b b₁ b₂ : B} {m : b ⟶ a} {d : a ⟶ b}

/-- The pasting of the cell which opens a hole, the associator and the counit of `m`, as the
inverse of a Frobeniusator is made. -/
def openSeam {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b} (ηd : m ≫ d ⟶ 𝟙 b)
    (u₁ : 𝟙 b ⟶ d₁ ≫ m₁) (α : m₁ ≫ m ⟶ a₀ ≫ n ≫ m) : m ≫ d ⟶ d₁ ≫ a₀ ≫ n :=
  𝟙 _ ⊗≫ u₁ ▷ (m ≫ d) ⊗≫ d₁ ◁ α ▷ d ⊗≫ (d₁ ≫ a₀ ≫ n) ◁ ηd ⊗≫ 𝟙 _

/-- The pasting of the unit of `m`, the inverse associator and the cell which closes a hole, as a
Frobeniusator is made. -/
def closeSeam {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b} (η : 𝟙 b ⟶ m ≫ d)
    (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b) (α : a₀ ≫ n ≫ m ⟶ m₁ ≫ m) : d₁ ≫ a₀ ≫ n ⟶ m ≫ d :=
  𝟙 _ ⊗≫ (d₁ ≫ a₀ ≫ n) ◁ η ⊗≫ d₁ ◁ α ▷ d ⊗≫ c₁ ▷ (m ≫ d) ⊗≫ 𝟙 _

/-- An open seam after `m` absorbs the cell which opens a hole after `m`. -/
theorem openSeam_whiskerRight {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b}
    (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b)
    (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv) (u₁ : 𝟙 b ⟶ d₁ ≫ m₁)
    (α : m₁ ≫ m ⟶ a₀ ≫ n ≫ m) :
    (𝟙 m ⊗≫ m ◁ εd ⊗≫ openSeam ηd u₁ α ▷ m ⊗≫ 𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m)) =
      𝟙 m ⊗≫ u₁ ▷ m ⊗≫ d₁ ◁ α ⊗≫ 𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) := by
  calc _ = 𝟙 m ⊗≫ (𝟙 b ◁ (m ◁ εd) ≫ u₁ ▷ (m ≫ d ≫ m)) ⊗≫ d₁ ◁ α ▷ (d ≫ m) ⊗≫
        (d₁ ≫ a₀ ≫ n) ◁ ηd ▷ m ⊗≫ 𝟙 _ := by simp only [openSeam]; bicategory
    _ = 𝟙 m ⊗≫ u₁ ▷ m ⊗≫ d₁ ◁ ((m₁ ≫ m) ◁ εd ≫ α ▷ (d ≫ m)) ⊗≫
        (d₁ ≫ a₀ ≫ n) ◁ ηd ▷ m ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 m ⊗≫ u₁ ▷ m ⊗≫ d₁ ◁ α ⊗≫ (d₁ ≫ a₀ ≫ n) ◁ rightZigzag εd ηd ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [rightZigzag]; bicategory
    _ = _ := by rw [hd]; bicategory

/-- A closed seam after `m` absorbs the cell which closes a hole after `m`. -/
theorem closeSeam_whiskerRight {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b}
    (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a) (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b) (α : a₀ ≫ n ≫ m ⟶ m₁ ≫ m) :
    (𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ closeSeam η c₁ α ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) =
      𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ d₁ ◁ α ⊗≫ c₁ ▷ m ⊗≫ 𝟙 m := by
  calc _ = 𝟙 _ ⊗≫ (d₁ ≫ a₀ ≫ n) ◁ η ▷ m ⊗≫ d₁ ◁ α ▷ (d ≫ m) ⊗≫
        (c₁ ▷ (m ≫ d ≫ m) ≫ 𝟙 b ◁ (m ◁ ε)) ⊗≫ 𝟙 m := by simp only [closeSeam]; bicategory
    _ = 𝟙 _ ⊗≫ (d₁ ≫ a₀ ≫ n) ◁ η ▷ m ⊗≫
        d₁ ◁ (α ▷ (d ≫ m) ≫ (m₁ ≫ m) ◁ ε) ⊗≫ c₁ ▷ m ⊗≫ 𝟙 m := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (d₁ ≫ a₀ ≫ n) ◁ leftZigzag η ε ⊗≫ d₁ ◁ α ⊗≫ c₁ ▷ m ⊗≫ 𝟙 m := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = _ := by rw [h]; bicategory

/-- The two seams, with a loop between them, absorb the cells which open and close a hole next
to `m`. -/
theorem paste_middle {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b}
    (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)
    (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (u₁ : 𝟙 b ⟶ d₁ ≫ m₁) (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b) (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m)
    (f : 𝟙 b₁ ⟶ 𝟙 b₁) :
    𝟙 m ⊗≫ m ◁ εd ⊗≫
      (openSeam ηd u₁ α.hom ≫ d₁ ◁ inLoop f (a₀ ≫ n) ≫ closeSeam η c₁ α.inv) ▷ m ⊗≫
        m ◁ ε ⊗≫ 𝟙 m =
      inLoop (u₁ ≫ d₁ ◁ inLoop f m₁ ≫ c₁) m := by
  calc _ = (𝟙 m ⊗≫ m ◁ εd ⊗≫ openSeam ηd u₁ α.hom ▷ m ⊗≫ 𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m)) ⊗≫
        (d₁ ◁ inLoop f (a₀ ≫ n)) ▷ m ⊗≫
          (𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ closeSeam η c₁ α.inv ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) := by
        bicategory
    _ = 𝟙 m ⊗≫ u₁ ▷ m ⊗≫ d₁ ◁ (α.hom ≫ inLoop f (a₀ ≫ n ≫ m) ≫ α.inv) ⊗≫
        c₁ ▷ m ⊗≫ 𝟙 m := by
        rw [openSeam_whiskerRight εd ηd hd, closeSeam_whiskerRight η ε h]
        simp only [inLoop]
        bicategory
    _ = 𝟙 m ⊗≫ u₁ ▷ m ⊗≫ d₁ ◁ inLoop f (m₁ ≫ m) ⊗≫ c₁ ▷ m ⊗≫ 𝟙 m := by
        rw [← Category.assoc α.hom, ← inLoop_natural, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
    _ = _ := by simp only [inLoop]; bicategory

/-- Closing a hole next to `m`: the two seams absorb the cells which open and close the hole. -/
theorem outLoop_paste {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b}
    (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)
    (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (u₁ : 𝟙 b ⟶ d₁ ≫ m₁) (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b) (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m)
    (hinv : openSeam ηd u₁ α.hom ≫ closeSeam η c₁ α.inv = 𝟙 (m ≫ d))
    {e : 𝟙 b ⟶ 𝟙 b} {e₁ : 𝟙 b₁ ⟶ 𝟙 b₁} (hmove : outLoop (a₀ ≫ n) e = inLoop e₁ (a₀ ≫ n)) :
    outLoop m (εd ≫ d ◁ inLoop e m ≫ ε) =
      inLoop (u₁ ≫ d₁ ◁ inLoop e₁ m₁ ≫ c₁) m := by
  have hmid : outLoop (m ≫ d) e =
      openSeam ηd u₁ α.hom ≫ outLoop (d₁ ≫ a₀ ≫ n) e ≫ closeSeam η c₁ α.inv := by
    rw [← Category.assoc, ← outLoop_natural _ e, Category.assoc, hinv, Category.comp_id]
  refine Eq.trans ?_ (paste_middle εd ηd η ε hd h u₁ c₁ α e₁)
  rw [← outLoop_whiskerRight, show d₁ ◁ inLoop e₁ (a₀ ≫ n) = outLoop (d₁ ≫ a₀ ≫ n) e by
    rw [← hmove]; exact (outLoop_comp₂ d₁ _ e).symm]
  calc _ = 𝟙 m ⊗≫ m ◁ εd ⊗≫ outLoop (m ≫ d) e ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m := by
        rw [outLoop_comp₂]
        simp only [outLoop]
        bicategory
    _ = _ := by rw [hmid]

/-- A cell on the identity of `a` which is trivial between `u` and `c` is trivial on `u`, for
`u` left adjoint to `c`. -/
theorem outLoop_eq_id_of_sandwich {o : B} {u : o ⟶ a} {c : a ⟶ o} (ν : 𝟙 o ⟶ u ≫ c)
    (μ : c ≫ u ⟶ 𝟙 a) (hz : leftZigzag ν μ = (λ_ u).hom ≫ (ρ_ u).inv) (X : 𝟙 a ⟶ 𝟙 a)
    (hX : u ◁ inLoop X c = 𝟙 (u ≫ c)) : outLoop u X = 𝟙 u := by
  have hμ : μ ≫ X = inLoop X (c ≫ u) ≫ μ := by
    have h := inLoop_natural X μ
    rw [inLoop_one] at h
    exact h.symm
  calc outLoop u X = (λ_ u).inv ≫ leftZigzag ν μ ≫ u ◁ X ≫ (ρ_ u).hom := by
        rw [hz]; simp [outLoop]
    _ = 𝟙 u ⊗≫ ν ▷ u ⊗≫ u ◁ (μ ≫ X) ⊗≫ 𝟙 u := by simp only [leftZigzag]; bicategory
    _ = 𝟙 u ⊗≫ ν ▷ u ⊗≫ (u ◁ inLoop X c) ▷ u ⊗≫ u ◁ μ ⊗≫ 𝟙 u := by
        rw [hμ, inLoop_comp₁]; bicategory
    _ = (λ_ u).inv ≫ leftZigzag ν μ ≫ (ρ_ u).hom := by
        rw [hX]; simp only [leftZigzag]; bicategory
    _ = 𝟙 u := by rw [hz]; simp

end Paste

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {X Y Z X' Y' : B}

/-- Loops of three factors pass through the inverse associativity equivalence. -/
theorem inLoop_assocInvApp (x : 𝟙 X ⟶ 𝟙 X) (y : 𝟙 Y ⟶ 𝟙 Y) (z : 𝟙 Z ⟶ 𝟙 Z) :
    inLoop (pairLoop S x (pairLoop S y z)) (S.assocInvApp X Y Z) =
      outLoop (S.assocInvApp X Y Z) (pairLoop S (pairLoop S x y) z) := by
  refine whiskerRight_injective _ _ (S.assocUnitIso X Y Z) ?_
  rw [← inLoop_comp₁, outLoop_whiskerRight, inLoop_assocApp, ← outLoop_comp₂]
  have h := inLoop_natural (pairLoop S x (pairLoop S y z)) (S.assocCounitIso X Y Z).hom
  have h' := outLoop_natural (S.assocCounitIso X Y Z).hom (pairLoop S x (pairLoop S y z))
  rw [outLoop_one] at h'
  rwa [← h', cancel_mono] at h

/-- A hole next to an identity is the hole tensored with it. -/
theorem rightTensor_hole {f : Y ⟶ Y'} {g : Y' ⟶ Y} (p : 𝟙 Y ⟶ f ≫ g) (q : f ≫ g ⟶ 𝟙 Y)
    (e : 𝟙 Y' ⟶ 𝟙 Y') (Z : B) :
    S.rightTensorUnit p Z ≫
        S.tensorHom f (𝟙 Z) ◁ inLoop (pairLoop S e (𝟙 _)) (S.tensorHom g (𝟙 Z)) ≫
          S.rightTensorCounit q Z =
      pairLoop S (p ≫ f ◁ inLoop e g ≫ q) (𝟙 _) := by
  have hc : (S.tensorCompRight f g Z).hom ≫
      S.tensorHom f (𝟙 Z) ◁ inLoop (pairLoop S e (𝟙 _)) (S.tensorHom g (𝟙 Z)) ≫
        (S.tensorCompRight f g Z).inv = tensorMap₂ S.tensor (f ◁ inLoop e g) (𝟙 (𝟙 Z)) := by
    rw [← tensorMap₂_inLoop, inLoop_id]
    change (tensorMap₂ S.tensor (𝟙 (f ≫ g)) (λ_ (𝟙 Z)).inv ≫
      (tensorator S.tensor f g (𝟙 Z) (𝟙 Z)).inv) ≫ _ ≫
      ((tensorator S.tensor f g (𝟙 Z) (𝟙 Z)).hom ≫
        tensorMap₂ S.tensor (𝟙 (f ≫ g)) (λ_ (𝟙 Z)).hom) = _
    have hw := tensorMap₂_whiskerLeft S.tensor f (𝟙 Z) (inLoop e g) (𝟙 (𝟙 Z))
    simp only [Category.assoc]
    rw [← reassoc_of% hw, ← tensorMap₂_comp, ← tensorMap₂_comp]
    simp
  simp only [TensorAssociator.rightTensorUnit, TensorAssociator.rightTensorCounit, Category.assoc]
  rw [reassoc_of% hc, pairLoop]
  conv_rhs => rw [← Category.id_comp (𝟙 (𝟙 Z)), tensorMap₂_comp]
  rw [show tensorMap₂ S.tensor (f ◁ inLoop e g ≫ q) (𝟙 (𝟙 Z)) =
    tensorMap₂ S.tensor (f ◁ inLoop e g ≫ q) (𝟙 (𝟙 Z) ≫ 𝟙 (𝟙 Z)) by rw [Category.id_comp],
    tensorMap₂_comp]
  simp only [Category.assoc]

/-- An identity next to a hole is the identity tensored with the hole. -/
theorem leftTensor_hole {f : Y ⟶ Y'} {g : Y' ⟶ Y} (p : 𝟙 Y ⟶ f ≫ g) (q : f ≫ g ⟶ 𝟙 Y)
    (e : 𝟙 Y' ⟶ 𝟙 Y') (Z : B) :
    S.leftTensorUnit Z p ≫
        S.tensorHom (𝟙 Z) f ◁ inLoop (pairLoop S (𝟙 _) e) (S.tensorHom (𝟙 Z) g) ≫
          S.leftTensorCounit Z q =
      pairLoop S (𝟙 _) (p ≫ f ◁ inLoop e g ≫ q) := by
  have hc : (S.tensorCompLeft Z f g).hom ≫
      S.tensorHom (𝟙 Z) f ◁ inLoop (pairLoop S (𝟙 _) e) (S.tensorHom (𝟙 Z) g) ≫
        (S.tensorCompLeft Z f g).inv = tensorMap₂ S.tensor (𝟙 (𝟙 Z)) (f ◁ inLoop e g) := by
    rw [← tensorMap₂_inLoop, inLoop_id]
    change (tensorMap₂ S.tensor (λ_ (𝟙 Z)).inv (𝟙 (f ≫ g)) ≫
      (tensorator S.tensor (𝟙 Z) (𝟙 Z) f g).inv) ≫ _ ≫
      ((tensorator S.tensor (𝟙 Z) (𝟙 Z) f g).hom ≫
        tensorMap₂ S.tensor (λ_ (𝟙 Z)).hom (𝟙 (f ≫ g))) = _
    have hw := tensorMap₂_whiskerLeft S.tensor (𝟙 Z) f (𝟙 (𝟙 Z)) (inLoop e g)
    simp only [Category.assoc]
    rw [← reassoc_of% hw, ← tensorMap₂_comp, ← tensorMap₂_comp]
    simp
  simp only [TensorAssociator.leftTensorUnit, TensorAssociator.leftTensorCounit, Category.assoc]
  rw [reassoc_of% hc, pairLoop]
  conv_rhs => rw [← Category.id_comp (𝟙 (𝟙 Z)), tensorMap₂_comp]
  rw [show tensorMap₂ S.tensor (𝟙 (𝟙 Z)) (f ◁ inLoop e g ≫ q) =
    tensorMap₂ S.tensor (𝟙 (𝟙 Z) ≫ 𝟙 (𝟙 Z)) (f ◁ inLoop e g ≫ q) by rw [Category.id_comp],
    tensorMap₂_comp]
  simp only [Category.assoc]

end Tensor

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The bubble, written with the action of its cell on the multiplication. -/
theorem bubble_eq_inLoop (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.bubble x y =
      D.epsilonDagger ≫ D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator x y) D.mul ≫
        D.epsilon := by
  simp only [ModularObjectData.bubble, inLoop, pairLoop]
  bicategory

/-- The inverse of the right Frobeniusator is an open seam. -/
theorem frobeniusatorRightInv_eq_openSeam :
    D.frobeniusatorRightInv =
      openSeam D.etaDagger (N.monoidal.rightTensorUnit D.epsilonDagger D.obj) D.assoc.hom :=
  rfl

/-- The right Frobeniusator is a closed seam. -/
theorem frobeniusatorRight_eq_closeSeam :
    D.frobeniusatorRight =
      closeSeam D.eta (N.monoidal.rightTensorCounit D.epsilon D.obj) D.assoc.inv :=
  rfl

/-- The inverse of the left Frobeniusator is an open seam. -/
theorem frobeniusatorLeftInv_eq_openSeam :
    D.frobeniusatorLeftInv = openSeam D.etaDagger
      (N.monoidal.leftTensorUnit D.obj D.epsilonDagger)
      (Pseudomonoid.assocInv D.mul D.assoc).hom := by
  simp only [openSeam, Pseudomonoid.assocInv, ModularObjectData.frobeniusatorLeftInv,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The left Frobeniusator is a closed seam. -/
theorem frobeniusatorLeft_eq_closeSeam :
    D.frobeniusatorLeft = closeSeam D.eta
      (N.monoidal.leftTensorCounit D.obj D.epsilon)
      (Pseudomonoid.assocInv D.mul D.assoc).inv := by
  simp only [closeSeam, Pseudomonoid.assocInv, ModularObjectData.frobeniusatorLeft,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **Making a hole is local**: a bubble with a cell on the first factor passes the
multiplication, acting on the first factor. -/
theorem bubble_mul (hR : D.RigidityLaw) (hB : D.BiadjointLaw) (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    outLoop D.mul (D.bubble x (𝟙 _)) =
      inLoop (pairLoop N.monoidal.toTensorAssociator (D.bubble x (𝟙 _)) (𝟙 _)) D.mul := by
  obtain ⟨⟨hl, -⟩, -, ⟨-, hr⟩, -, -⟩ := hB
  rw [bubble_eq_inLoop]
  refine (outLoop_paste D.epsilonDagger D.etaDagger D.eta D.epsilon hr hl
    (N.monoidal.rightTensorUnit D.epsilonDagger D.obj)
    (N.monoidal.rightTensorCounit D.epsilon D.obj) D.assoc hR.2.2
    (e₁ := pairLoop _ (pairLoop _ x (𝟙 _)) (𝟙 _)) ?_).trans ?_
  · rw [outLoop_comp₂, outLoop_tensor_first, ← outLoop_whiskerRight, inLoop_comp₁,
      inLoop_assocApp, pairLoop_id]
  · rw [rightTensor_hole]

/-- A bubble with a cell on the first factor is trivial as soon as it is trivial on the cup. -/
theorem bubble_eq_id_of_unit (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (x : 𝟙 D.obj ⟶ 𝟙 D.obj) (h : outLoop D.unit (D.bubble x (𝟙 _)) = 𝟙 _) :
    D.bubble x (𝟙 _) = 𝟙 _ := by
  have hl : outLoop (N.monoidal.tensorHom D.unit (𝟙 D.obj) ≫ D.mul) (D.bubble x (𝟙 _)) =
      𝟙 _ := by
    rw [outLoop_comp₂, bubble_mul D hR hB, ← outLoop_whiskerRight, ← tensorMap₂_outLoop, h,
      outLoop_one, inLoop_one, tensorMap₂_id, id_whiskerRight]
  have hl' : outLoop (N.monoidal.tensorUnit.lApp D.obj) (D.bubble x (𝟙 _)) = 𝟙 _ := by
    have e := outLoop_natural D.leftUnit.hom (D.bubble x (𝟙 _))
    rw [hl, Category.id_comp] at e
    rw [← cancel_epi D.leftUnit.hom, Category.comp_id]
    exact e.symm
  exact eq_id_of_outLoop_eq_id _ (N.monoidal.tensorUnit.leftUnitor.inv.app D.obj)
    ⟨N.monoidal.tensorUnit.leftUnitor.counit.hom.as.app D.obj,
      N.monoidal.tensorUnit.leftUnitor.counit.inv.as.app D.obj,
      congrArg (fun t => t.as.app D.obj) N.monoidal.tensorUnit.leftUnitor.counit.hom_inv_id,
      congrArg (fun t => t.as.app D.obj) N.monoidal.tensorUnit.leftUnitor.counit.inv_hom_id⟩ hl'

/-- **The anomaly on the cylinder is the identity** in an anomaly-free modular object. -/
theorem bubble_twist_eq_id (h : D.IsAnomalyFree) : D.bubble D.twist.hom (𝟙 _) = 𝟙 _ := by
  obtain ⟨⟨hrbn, -⟩, hanom⟩ := h
  have hR := rigidityLaw_of_isRibbon hrbn
  have hB := biadjointLaw_of_isRibbon hrbn
  refine bubble_eq_id_of_unit D hR hB _
    (outLoop_eq_id_of_sandwich D.nu D.mu hB.2.1.1 _ ?_)
  refine Eq.trans ?_ hanom
  simp only [ModularObjectData.anomaly, inLoop]
  bicategory

/-- **Making a hole is local**, mirrored: a bubble with a cell on the second factor passes the
multiplication, acting on the second factor. -/
theorem bubble_mul' (hR : D.RigidityLaw) (hB : D.BiadjointLaw) (y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    outLoop D.mul (D.bubble (𝟙 _) y) =
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.bubble (𝟙 _) y)) D.mul := by
  obtain ⟨⟨hl, -⟩, -, ⟨-, hr⟩, -, -⟩ := hB
  rw [bubble_eq_inLoop]
  refine (outLoop_paste D.epsilonDagger D.etaDagger D.eta D.epsilon hr hl
    (N.monoidal.leftTensorUnit D.obj D.epsilonDagger)
    (N.monoidal.leftTensorCounit D.obj D.epsilon) (Pseudomonoid.assocInv D.mul D.assoc) ?_
    (e₁ := pairLoop _ (𝟙 _) (pairLoop _ (𝟙 _) y)) ?_).trans ?_
  · rw [← frobeniusatorLeftInv_eq_openSeam, ← frobeniusatorLeft_eq_closeSeam]
    exact hR.1.2
  · rw [outLoop_comp₂, outLoop_tensor_second, ← outLoop_whiskerRight, inLoop_comp₁,
      inLoop_assocInvApp, pairLoop_id]
  · rw [leftTensor_hole]

/-- A bubble with a cell on the second factor is trivial as soon as it is trivial on the cup. -/
theorem bubble_eq_id_of_unit' (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (y : 𝟙 D.obj ⟶ 𝟙 D.obj) (h : outLoop D.unit (D.bubble (𝟙 _) y) = 𝟙 _) :
    D.bubble (𝟙 _) y = 𝟙 _ := by
  have hl : outLoop (N.monoidal.tensorHom (𝟙 D.obj) D.unit ≫ D.mul) (D.bubble (𝟙 _) y) =
      𝟙 _ := by
    rw [outLoop_comp₂, bubble_mul' D hR hB, ← outLoop_whiskerRight, ← tensorMap₂_outLoop, h,
      outLoop_one, inLoop_one, tensorMap₂_id, id_whiskerRight]
  have hl' : outLoop (N.monoidal.tensorUnit.rApp D.obj) (D.bubble (𝟙 _) y) = 𝟙 _ := by
    have e := outLoop_natural D.rightUnit.hom (D.bubble (𝟙 _) y)
    rw [hl, Category.id_comp] at e
    rw [← cancel_epi D.rightUnit.hom, Category.comp_id]
    exact e.symm
  exact eq_id_of_outLoop_eq_id _ (N.monoidal.tensorUnit.rightUnitor.inv.app D.obj)
    ⟨N.monoidal.tensorUnit.rightUnitor.counit.hom.as.app D.obj,
      N.monoidal.tensorUnit.rightUnitor.counit.inv.as.app D.obj,
      congrArg (fun t => t.as.app D.obj) N.monoidal.tensorUnit.rightUnitor.counit.hom_inv_id,
      congrArg (fun t => t.as.app D.obj) N.monoidal.tensorUnit.rightUnitor.counit.inv_hom_id⟩ hl'

/-- On the cap the twist of a bubble may be put on either factor. -/
theorem inLoop_bubble_counit (hL : D.RibbonLaw) :
    inLoop (D.bubble D.twist.hom (𝟙 _)) D.counit =
      inLoop (D.bubble (𝟙 _) D.twist.hom) D.counit := by
  have h : inLoop (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _))
      (D.mul ≫ D.counit) =
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom)
          (D.mul ≫ D.counit) := by
    simp only [inLoop, pairLoop, comp_whiskerRight]
    rw [hL]
  have e : ∀ x y : 𝟙 D.obj ⟶ 𝟙 D.obj, inLoop (D.bubble x y) D.counit =
      𝟙 _ ⊗≫ D.epsilonDagger ▷ D.counit ⊗≫ D.comul ◁
        inLoop (pairLoop N.monoidal.toTensorAssociator x y) (D.mul ≫ D.counit) ⊗≫
          D.epsilon ▷ D.counit ⊗≫ 𝟙 _ := fun x y => by
    rw [bubble_eq_inLoop]
    simp only [inLoop]
    bicategory
  rw [e, e, h]

/-- **The anomaly on the cylinder is the identity**, with the twist on the second factor. -/
theorem bubble_twist_eq_id' (h : D.IsAnomalyFree) : D.bubble (𝟙 _) D.twist.hom = 𝟙 _ := by
  obtain ⟨⟨hrbn, -⟩, hanom⟩ := h
  have hR := rigidityLaw_of_isRibbon hrbn
  have hL := ribbonLaw_of_isRibbon hrbn
  have hB := biadjointLaw_of_isRibbon hrbn
  refine bubble_eq_id_of_unit' D hR hB _
    (outLoop_eq_id_of_sandwich D.nu D.mu hB.2.1.1 _ ?_)
  rw [← inLoop_bubble_counit D hL]
  refine Eq.trans ?_ hanom
  simp only [ModularObjectData.anomaly, inLoop]
  bicategory

end BordismPresentation

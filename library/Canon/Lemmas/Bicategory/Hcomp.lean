/-
Horizontal composition on the completed categories of 1-morphisms of a bicategory.
-/
import Canon.Bicategory.Preadditive
import Canon.KTheory.SplitK0
import Canon.Lemmas.KTheory.SplitK0
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Horizontal composition on completed categories of 1-morphisms

For a locally preadditive bicategory `B`, horizontal composition extends to the categories
`Mat_ (a ⟶ b)` of formal direct sums of 1-morphisms and to their idempotent completions
`Karoubi (Mat_ (a ⟶ b))`, compatibly with the associativity and unit constraints.

* `hcomp₂B`, `matComp`, `karComp`, `karOne`: horizontal composition of 2-morphisms, of formal
  direct sums and of objects of the idempotent completion, and the unit object; the
  constraints `karAssoc`, `karLeftUnitor`, `karRightUnitor`.
* `matOf`, `karOfIdem`: a 1-morphism as a formal direct sum, and the image of an idempotent
  2-endomorphism; `karCentral`: a central family of 1-endomorphisms is central on the
  completion.
* `KTheory.SplitK0.traceHom`, `KTheory.SplitK0.matTraceHom`: a trace on a preadditive category
  gives a homomorphism from the split Grothendieck group of the completed category.
-/

namespace CategoryTheory.Bicategory

open Bicategory Idempotents

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section Hcomp

variable {a b c d : B}

/-- The horizontal composite of two 2-morphisms `η : f ⟶ f'` and `θ : g ⟶ g'`, a 2-morphism
`f ≫ g ⟶ f' ≫ g'`. -/
def hcomp₂B {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') : f ≫ g ⟶ f' ≫ g' :=
  η ▷ g ≫ f' ◁ θ

/-- Horizontal composition of identities is the identity. -/
theorem hcomp₂_idB (f : a ⟶ b) (g : b ⟶ c) : hcomp₂B (𝟙 f) (𝟙 g) = 𝟙 (f ≫ g) := by
  simp [hcomp₂B]

/-- The interchange law. -/
theorem hcomp₂_comp {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} (η : f ⟶ f') (η' : f' ⟶ f'')
    (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    hcomp₂B (η ≫ η') (θ ≫ θ') = hcomp₂B η θ ≫ hcomp₂B η' θ' := by
  simp only [hcomp₂B, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]

/-- Naturality of the associator with respect to horizontal composition. -/
theorem hcomp₂_associator {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (η : f ⟶ f')
    (θ : g ⟶ g') (κ : h ⟶ h') :
    hcomp₂B (hcomp₂B η θ) κ ≫ (α_ f' g' h').hom = (α_ f g h).hom ≫ hcomp₂B η (hcomp₂B θ κ) := by
  simp [hcomp₂B]

/-- Naturality of the inverse associator with respect to horizontal composition. -/
theorem hcomp₂_associator_inv {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (η : f ⟶ f')
    (θ : g ⟶ g') (κ : h ⟶ h') :
    hcomp₂B η (hcomp₂B θ κ) ≫ (α_ f' g' h').inv = (α_ f g h).inv ≫ hcomp₂B (hcomp₂B η θ) κ := by
  simp [hcomp₂B]

/-- Naturality of the left unitor. -/
theorem hcomp₂_leftUnitor {g g' : a ⟶ b} (θ : g ⟶ g') :
    hcomp₂B (𝟙 (𝟙 a)) θ ≫ (λ_ g').hom = (λ_ g).hom ≫ θ := by
  simp [hcomp₂B]

/-- Naturality of the inverse of the left unitor. -/
theorem leftUnitor_inv_hcomp₂ {g g' : a ⟶ b} (θ : g ⟶ g') :
    (λ_ g).inv ≫ hcomp₂B (𝟙 (𝟙 a)) θ = θ ≫ (λ_ g').inv := by
  simp [hcomp₂B]

/-- Naturality of the right unitor. -/
theorem hcomp₂_rightUnitor {f f' : a ⟶ b} (η : f ⟶ f') :
    hcomp₂B η (𝟙 (𝟙 b)) ≫ (ρ_ f').hom = (ρ_ f).hom ≫ η := by
  simp [hcomp₂B]

/-- Naturality of the inverse of the right unitor. -/
theorem rightUnitor_inv_hcomp₂ {f f' : a ⟶ b} (η : f ⟶ f') :
    (ρ_ f).inv ≫ hcomp₂B η (𝟙 (𝟙 b)) = η ≫ (ρ_ f').inv := by
  simp [hcomp₂B]

/-- Horizontal composition with the identity of an identity 1-morphism on the left. -/
theorem hcomp₂_id_left {g g' : a ⟶ b} (θ : g ⟶ g') :
    hcomp₂B (𝟙 (𝟙 a)) θ = (λ_ g).hom ≫ θ ≫ (λ_ g').inv := by
  simp [hcomp₂B]

/-- Horizontal composition with the identity of an identity 1-morphism on the right. -/
theorem hcomp₂_id_right {f f' : a ⟶ b} (η : f ⟶ f') :
    hcomp₂B η (𝟙 (𝟙 b)) = (ρ_ f).hom ≫ η ≫ (ρ_ f').inv := by
  simp [hcomp₂B]

end Hcomp

section Additive

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b c d : B}

/-- Left whiskering as an additive map. -/
def whiskerLeftAddHom (f : a ⟶ b) (g h : b ⟶ c) : (g ⟶ h) →+ (f ≫ g ⟶ f ≫ h) :=
  AddMonoidHom.mk' (fun η => f ◁ η) (LocallyPreadditive.whiskerLeft_add f)

/-- Right whiskering as an additive map. -/
def whiskerRightAddHom (f g : a ⟶ b) (h : b ⟶ c) : (f ⟶ g) →+ (f ≫ h ⟶ g ≫ h) :=
  AddMonoidHom.mk' (fun η => η ▷ h) (fun η θ => LocallyPreadditive.add_whiskerRight η θ h)

/-- Whiskering the zero 2-morphism on the left gives zero. -/
theorem whiskerLeft_zero (f : a ⟶ b) (g h : b ⟶ c) : f ◁ (0 : g ⟶ h) = 0 :=
  (whiskerLeftAddHom f g h).map_zero

/-- Whiskering the zero 2-morphism on the right gives zero. -/
theorem zero_whiskerRight (f g : a ⟶ b) (h : b ⟶ c) : (0 : f ⟶ g) ▷ h = 0 :=
  (whiskerRightAddHom f g h).map_zero

/-- Left whiskering commutes with finite sums. -/
theorem whiskerLeft_sum {ι : Type*} (s : Finset ι) (f : a ⟶ b) {g h : b ⟶ c}
    (η : ι → (g ⟶ h)) : f ◁ (∑ i ∈ s, η i) = ∑ i ∈ s, f ◁ η i :=
  map_sum (whiskerLeftAddHom f g h) η s

/-- Right whiskering commutes with finite sums. -/
theorem sum_whiskerRight {ι : Type*} (s : Finset ι) {f g : a ⟶ b} (η : ι → (f ⟶ g))
    (h : b ⟶ c) : (∑ i ∈ s, η i) ▷ h = ∑ i ∈ s, η i ▷ h :=
  map_sum (whiskerRightAddHom f g h) η s

/-- Horizontal composition is additive in the first variable. -/
theorem hcomp₂_add_left {f f' : a ⟶ b} {g g' : b ⟶ c} (η η' : f ⟶ f') (θ : g ⟶ g') :
    hcomp₂B (η + η') θ = hcomp₂B η θ + hcomp₂B η' θ := by
  simp [hcomp₂B, LocallyPreadditive.add_whiskerRight, Preadditive.add_comp]

/-- Horizontal composition is additive in the second variable. -/
theorem hcomp₂_add_right {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ θ' : g ⟶ g') :
    hcomp₂B η (θ + θ') = hcomp₂B η θ + hcomp₂B η θ' := by
  simp [hcomp₂B, LocallyPreadditive.whiskerLeft_add, Preadditive.comp_add]

/-- Horizontal composition with zero on the left is zero. -/
theorem hcomp₂_zero_left {f f' : a ⟶ b} {g g' : b ⟶ c} (θ : g ⟶ g') :
    hcomp₂B (0 : f ⟶ f') θ = 0 := by
  simp [hcomp₂B, zero_whiskerRight]

/-- Horizontal composition with zero on the right is zero. -/
theorem hcomp₂_zero_right {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') :
    hcomp₂B η (0 : g ⟶ g') = 0 := by
  simp [hcomp₂B, whiskerLeft_zero]

/-- Horizontal composition commutes with finite sums in the first variable. -/
theorem hcomp₂_sum_left {ι : Type*} (s : Finset ι) {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : ι → (f ⟶ f')) (θ : g ⟶ g') :
    hcomp₂B (∑ i ∈ s, η i) θ = ∑ i ∈ s, hcomp₂B (η i) θ := by
  simp [hcomp₂B, sum_whiskerRight, Preadditive.sum_comp]

/-- Horizontal composition commutes with finite sums in the second variable. -/
theorem hcomp₂_sum_right {ι : Type*} (s : Finset ι) {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : ι → (g ⟶ g')) :
    hcomp₂B η (∑ i ∈ s, θ i) = ∑ i ∈ s, hcomp₂B η (θ i) := by
  simp [hcomp₂B, whiskerLeft_sum, Preadditive.comp_sum]

end Additive

section Mat

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b c d : B}

/-- The composite of two formal direct sums of 1-morphisms: the formal direct sum, indexed by
pairs, of the composites of the summands. -/
abbrev matComp (M : Mat_ (a ⟶ b)) (N : Mat_ (b ⟶ c)) : Mat_ (a ⟶ c) :=
  ⟨M.ι × N.ι, fun p => M.X p.1 ≫ N.X p.2⟩

/-- The horizontal composite of two matrices of 2-morphisms: the matrix, indexed by pairs, of
the horizontal composites of the entries. -/
def matCompMap {M M' : Mat_ (a ⟶ b)} {N N' : Mat_ (b ⟶ c)} (f : M ⟶ M') (g : N ⟶ N') :
    matComp M N ⟶ matComp M' N' :=
  fun p q => hcomp₂B (f p.1 q.1) (g p.2 q.2)

/-- The interchange law for matrices of 2-morphisms. -/
theorem matCompMap_comp {M M' M'' : Mat_ (a ⟶ b)} {N N' N'' : Mat_ (b ⟶ c)} (f : M ⟶ M')
    (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    matCompMap (f ≫ f') (g ≫ g') = matCompMap f g ≫ matCompMap f' g' := by
  ext p q
  simp only [matCompMap, Mat_.comp_apply]
  rw [hcomp₂_sum_left]
  simp only [hcomp₂_sum_right, hcomp₂_comp]
  exact (Fintype.sum_prod_type (fun x : M'.ι × N'.ι =>
    hcomp₂B (f p.1 x.1) (g p.2 x.2) ≫ hcomp₂B (f' x.1 q.1) (g' x.2 q.2))).symm

/-- Horizontal composition of matrices is additive in the first variable. -/
theorem matCompMap_add_left {M M' : Mat_ (a ⟶ b)} {N N' : Mat_ (b ⟶ c)} (f f' : M ⟶ M')
    (g : N ⟶ N') : matCompMap (f + f') g = matCompMap f g + matCompMap f' g := by
  ext p q
  show hcomp₂B ((f + f') p.1 q.1) (g p.2 q.2) = _
  rw [Mat_.add_apply, hcomp₂_add_left]
  rfl

/-- Horizontal composition of matrices is additive in the second variable. -/
theorem matCompMap_add_right {M M' : Mat_ (a ⟶ b)} {N N' : Mat_ (b ⟶ c)} (f : M ⟶ M')
    (g g' : N ⟶ N') : matCompMap f (g + g') = matCompMap f g + matCompMap f g' := by
  ext p q
  show hcomp₂B (f p.1 q.1) ((g + g') p.2 q.2) = _
  rw [Mat_.add_apply, hcomp₂_add_right]
  rfl


theorem hcomp₂_sum₃_left {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {f f'' : a ⟶ b} {f' : ι → (a ⟶ b)} {g g'' : b ⟶ c} {g' : κ → (b ⟶ c)}
    {h h'' : c ⟶ d} {h' : μ → (c ⟶ d)}
    (x : ∀ i, f ⟶ f' i) (x' : ∀ i, f' i ⟶ f'') (y : ∀ j, g ⟶ g' j) (y' : ∀ j, g' j ⟶ g'')
    (z : ∀ k, h ⟶ h' k) (z' : ∀ k, h' k ⟶ h'') :
    hcomp₂B (hcomp₂B (∑ i, x i ≫ x' i) (∑ j, y j ≫ y' j)) (∑ k, z k ≫ z' k) =
      ∑ i, ∑ j, ∑ k, hcomp₂B (hcomp₂B (x i) (y j)) (z k) ≫
        hcomp₂B (hcomp₂B (x' i) (y' j)) (z' k) := by
  rw [hcomp₂_sum_left, hcomp₂_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcomp₂_sum_right (η := x i ≫ x' i), hcomp₂_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcomp₂_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcomp₂_comp, hcomp₂_comp]

theorem hcomp₂_sum₃_right {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {f f'' : a ⟶ b} {f' : ι → (a ⟶ b)} {g g'' : b ⟶ c} {g' : κ → (b ⟶ c)}
    {h h'' : c ⟶ d} {h' : μ → (c ⟶ d)}
    (x : ∀ i, f ⟶ f' i) (x' : ∀ i, f' i ⟶ f'') (y : ∀ j, g ⟶ g' j) (y' : ∀ j, g' j ⟶ g'')
    (z : ∀ k, h ⟶ h' k) (z' : ∀ k, h' k ⟶ h'') :
    hcomp₂B (∑ i, x i ≫ x' i) (hcomp₂B (∑ j, y j ≫ y' j) (∑ k, z k ≫ z' k)) =
      ∑ i, ∑ j, ∑ k, hcomp₂B (x i) (hcomp₂B (y j) (z k)) ≫
        hcomp₂B (x' i) (hcomp₂B (y' j) (z' k)) := by
  rw [hcomp₂_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcomp₂_sum_left, hcomp₂_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcomp₂_sum_right, hcomp₂_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcomp₂_comp, hcomp₂_comp]

/-- The matrix `matCompMap (matCompMap f g) h` followed by the associators. -/
def matAssocMap {M M' : Mat_ (a ⟶ b)} {N N' : Mat_ (b ⟶ c)} {K K' : Mat_ (c ⟶ d)}
    (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') :
    matComp (matComp M N) K ⟶ matComp M' (matComp N' K') :=
  fun x y => hcomp₂B (hcomp₂B (f x.1.1 y.1) (g x.1.2 y.2.1)) (h x.2 y.2.2) ≫ (α_ _ _ _).hom

/-- The matrix `matCompMap f (matCompMap g h)` followed by the inverse associators. -/
def matAssocInvMap {M M' : Mat_ (a ⟶ b)} {N N' : Mat_ (b ⟶ c)} {K K' : Mat_ (c ⟶ d)}
    (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') :
    matComp M (matComp N K) ⟶ matComp (matComp M' N') K' :=
  fun x y => hcomp₂B (f x.1 y.1.1) (hcomp₂B (g x.2.1 y.1.2) (h x.2.2 y.2)) ≫ (α_ _ _ _).inv

variable {M M' M'' : Mat_ (a ⟶ b)} {N N' N'' : Mat_ (b ⟶ c)} {K K' K'' : Mat_ (c ⟶ d)}

theorem sum_prod₃_left {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] {A : Type*}
    [AddCommMonoid A] (F : (ι × κ) × μ → A) :
    ∑ z, F z = ∑ i, ∑ j, ∑ k, F ((i, j), k) :=
  (Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _)

theorem sum_prod₃_right {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] {A : Type*}
    [AddCommMonoid A] (F : ι × (κ × μ) → A) :
    ∑ z, F z = ∑ i, ∑ j, ∑ k, F (i, (j, k)) :=
  (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _)

theorem matCompMap_matAssocMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (f' : M' ⟶ M'')
    (g' : N' ⟶ N'') (h' : K' ⟶ K'') :
    matCompMap (matCompMap f g) h ≫ matAssocMap f' g' h' =
      matAssocMap (f ≫ f') (g ≫ g') (h ≫ h') := by
  ext x y
  show ∑ z : (M'.ι × N'.ι) × K'.ι, hcomp₂B (hcomp₂B (f x.1.1 z.1.1) (g x.1.2 z.1.2)) (h x.2 z.2) ≫
      (hcomp₂B (hcomp₂B (f' z.1.1 y.1) (g' z.1.2 y.2.1)) (h' z.2 y.2.2) ≫ (α_ _ _ _).hom) =
    hcomp₂B (hcomp₂B (∑ i, f x.1.1 i ≫ f' i y.1) (∑ j, g x.1.2 j ≫ g' j y.2.1))
      (∑ k, h x.2 k ≫ h' k y.2.2) ≫ (α_ _ _ _).hom
  rw [hcomp₂_sum₃_left, sum_prod₃_left]
  simp only [Preadditive.sum_comp, Category.assoc]

theorem matAssocMap_matCompMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (f' : M' ⟶ M'')
    (g' : N' ⟶ N'') (h' : K' ⟶ K'') :
    matAssocMap f g h ≫ matCompMap f' (matCompMap g' h') =
      matAssocMap (f ≫ f') (g ≫ g') (h ≫ h') := by
  ext x y
  show ∑ z : M'.ι × (N'.ι × K'.ι),
      (hcomp₂B (hcomp₂B (f x.1.1 z.1) (g x.1.2 z.2.1)) (h x.2 z.2.2) ≫ (α_ _ _ _).hom) ≫
        hcomp₂B (f' z.1 y.1) (hcomp₂B (g' z.2.1 y.2.1) (h' z.2.2 y.2.2)) =
    hcomp₂B (hcomp₂B (∑ i, f x.1.1 i ≫ f' i y.1) (∑ j, g x.1.2 j ≫ g' j y.2.1))
      (∑ k, h x.2 k ≫ h' k y.2.2) ≫ (α_ _ _ _).hom
  rw [hcomp₂_sum₃_left, sum_prod₃_right]
  simp only [Preadditive.sum_comp, Category.assoc]
  simp only [hcomp₂_associator]

theorem matCompMap_matAssocInvMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (f' : M' ⟶ M'')
    (g' : N' ⟶ N'') (h' : K' ⟶ K'') :
    matCompMap f (matCompMap g h) ≫ matAssocInvMap f' g' h' =
      matAssocInvMap (f ≫ f') (g ≫ g') (h ≫ h') := by
  ext x y
  show ∑ z : M'.ι × (N'.ι × K'.ι), hcomp₂B (f x.1 z.1) (hcomp₂B (g x.2.1 z.2.1) (h x.2.2 z.2.2)) ≫
      (hcomp₂B (f' z.1 y.1.1) (hcomp₂B (g' z.2.1 y.1.2) (h' z.2.2 y.2)) ≫ (α_ _ _ _).inv) =
    hcomp₂B (∑ i, f x.1 i ≫ f' i y.1.1) (hcomp₂B (∑ j, g x.2.1 j ≫ g' j y.1.2)
      (∑ k, h x.2.2 k ≫ h' k y.2)) ≫ (α_ _ _ _).inv
  rw [hcomp₂_sum₃_right, sum_prod₃_right]
  simp only [Preadditive.sum_comp, Category.assoc]

theorem matAssocInvMap_matCompMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (f' : M' ⟶ M'')
    (g' : N' ⟶ N'') (h' : K' ⟶ K'') :
    matAssocInvMap f g h ≫ matCompMap (matCompMap f' g') h' =
      matAssocInvMap (f ≫ f') (g ≫ g') (h ≫ h') := by
  ext x y
  show ∑ z : (M'.ι × N'.ι) × K'.ι,
      (hcomp₂B (f x.1 z.1.1) (hcomp₂B (g x.2.1 z.1.2) (h x.2.2 z.2)) ≫ (α_ _ _ _).inv) ≫
        hcomp₂B (hcomp₂B (f' z.1.1 y.1.1) (g' z.1.2 y.1.2)) (h' z.2 y.2) =
    hcomp₂B (∑ i, f x.1 i ≫ f' i y.1.1) (hcomp₂B (∑ j, g x.2.1 j ≫ g' j y.1.2)
      (∑ k, h x.2.2 k ≫ h' k y.2)) ≫ (α_ _ _ _).inv
  rw [hcomp₂_sum₃_right, sum_prod₃_left]
  simp only [Preadditive.sum_comp, Category.assoc]
  simp only [hcomp₂_associator_inv]

theorem matAssocMap_matAssocInvMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (f' : M' ⟶ M'')
    (g' : N' ⟶ N'') (h' : K' ⟶ K'') :
    matAssocMap f g h ≫ matAssocInvMap f' g' h' =
      matCompMap (matCompMap (f ≫ f') (g ≫ g')) (h ≫ h') := by
  ext x y
  show ∑ z : M'.ι × (N'.ι × K'.ι),
      (hcomp₂B (hcomp₂B (f x.1.1 z.1) (g x.1.2 z.2.1)) (h x.2 z.2.2) ≫ (α_ _ _ _).hom) ≫
        (hcomp₂B (f' z.1 y.1.1) (hcomp₂B (g' z.2.1 y.1.2) (h' z.2.2 y.2)) ≫ (α_ _ _ _).inv) =
    hcomp₂B (hcomp₂B (∑ i, f x.1.1 i ≫ f' i y.1.1) (∑ j, g x.1.2 j ≫ g' j y.1.2))
      (∑ k, h x.2 k ≫ h' k y.2)
  rw [hcomp₂_sum₃_left, sum_prod₃_right]
  simp only [Category.assoc]
  simp only [hcomp₂_associator_inv, Iso.hom_inv_id_assoc]

theorem matAssocInvMap_matAssocMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (f' : M' ⟶ M'')
    (g' : N' ⟶ N'') (h' : K' ⟶ K'') :
    matAssocInvMap f g h ≫ matAssocMap f' g' h' =
      matCompMap (f ≫ f') (matCompMap (g ≫ g') (h ≫ h')) := by
  ext x y
  show ∑ z : (M'.ι × N'.ι) × K'.ι,
      (hcomp₂B (f x.1 z.1.1) (hcomp₂B (g x.2.1 z.1.2) (h x.2.2 z.2)) ≫ (α_ _ _ _).inv) ≫
        (hcomp₂B (hcomp₂B (f' z.1.1 y.1) (g' z.1.2 y.2.1)) (h' z.2 y.2.2) ≫ (α_ _ _ _).hom) =
    hcomp₂B (∑ i, f x.1 i ≫ f' i y.1) (hcomp₂B (∑ j, g x.2.1 j ≫ g' j y.2.1)
      (∑ k, h x.2.2 k ≫ h' k y.2.2))
  rw [hcomp₂_sum₃_right, sum_prod₃_left]
  simp only [Category.assoc]
  simp only [hcomp₂_associator, Iso.inv_hom_id_assoc]



/-- The identity 1-morphism as a formal direct sum with one summand. -/
abbrev matOne (a : B) : Mat_ (a ⟶ a) := ⟨PUnit, fun _ => 𝟙 a⟩

omit [LocallyPreadditive B] in
theorem matOne_id_apply (a : B) (u u' : (matOne a).ι) :
    (𝟙 (matOne a) : matOne a ⟶ matOne a) u u' = 𝟙 (𝟙 a) := by
  cases u; cases u'
  exact Mat_.id_apply_self (matOne a) PUnit.unit

variable {N N' N'' : Mat_ (a ⟶ b)}

/-- A matrix of 2-morphisms, preceded by the left unitors. -/
def matLeftUnitMap (g : N ⟶ N') : matComp (matOne a) N ⟶ N' :=
  fun x y => (λ_ _).hom ≫ g x.2 y

/-- A matrix of 2-morphisms, followed by the inverse left unitors. -/
def matLeftUnitInvMap (g : N ⟶ N') : N ⟶ matComp (matOne a) N' :=
  fun x y => g x y.2 ≫ (λ_ _).inv

omit [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] in
theorem sum_matOne_prod {κ : Type*} [Fintype κ] {A : Type*} [AddCommMonoid A] (a : B)
    (F : (matOne a).ι × κ → A) : ∑ z, F z = ∑ j, F (PUnit.unit, j) := by
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_unique _

omit [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] in
theorem sum_prod_matOne {κ : Type*} [Fintype κ] {A : Type*} [AddCommMonoid A] (a : B)
    (F : κ × (matOne a).ι → A) : ∑ z, F z = ∑ j, F (j, PUnit.unit) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _

omit [LocallyPreadditive B] in
theorem matCompMap_matLeftUnitMap (g : N ⟶ N') (g' : N' ⟶ N'') :
    matCompMap (𝟙 (matOne a)) g ≫ matLeftUnitMap g' = matLeftUnitMap (g ≫ g') := by
  ext x y
  show ∑ z : (matOne a).ι × N'.ι,
      hcomp₂B ((𝟙 (matOne a) : matOne a ⟶ matOne a) x.1 z.1) (g x.2 z.2) ≫
      ((λ_ _).hom ≫ g' z.2 y) = (λ_ _).hom ≫ ∑ j, g x.2 j ≫ g' j y
  rw [sum_matOne_prod, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOne_id_apply, ← Category.assoc, hcomp₂_leftUnitor, Category.assoc]

omit [LocallyPreadditive B] in
theorem matLeftUnitMap_comp (g : N ⟶ N') (g' : N' ⟶ N'') :
    matLeftUnitMap g ≫ g' = matLeftUnitMap (g ≫ g') := by
  ext x y
  show ∑ z : N'.ι, ((λ_ _).hom ≫ g x.2 z) ≫ g' z y = (λ_ _).hom ≫ ∑ j, g x.2 j ≫ g' j y
  simp only [Preadditive.comp_sum, Category.assoc]

omit [LocallyPreadditive B] in
theorem comp_matLeftUnitInvMap (g : N ⟶ N') (g' : N' ⟶ N'') :
    g ≫ matLeftUnitInvMap g' = matLeftUnitInvMap (g ≫ g') := by
  ext x y
  show ∑ z : N'.ι, g x z ≫ (g' z y.2 ≫ (λ_ _).inv) = (∑ j, g x j ≫ g' j y.2) ≫ (λ_ _).inv
  simp only [Preadditive.sum_comp, Category.assoc]

omit [LocallyPreadditive B] in
theorem matLeftUnitInvMap_matCompMap (g : N ⟶ N') (g' : N' ⟶ N'') :
    matLeftUnitInvMap g ≫ matCompMap (𝟙 (matOne a)) g' = matLeftUnitInvMap (g ≫ g') := by
  ext x y
  show ∑ z : (matOne a).ι × N'.ι, (g x z.2 ≫ (λ_ _).inv) ≫
      hcomp₂B ((𝟙 (matOne a) : matOne a ⟶ matOne a) z.1 y.1) (g' z.2 y.2) =
    (∑ j, g x j ≫ g' j y.2) ≫ (λ_ _).inv
  rw [sum_matOne_prod, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOne_id_apply, Category.assoc, leftUnitor_inv_hcomp₂, Category.assoc]

omit [LocallyPreadditive B] in
theorem matLeftUnitMap_matLeftUnitInvMap (g : N ⟶ N') (g' : N' ⟶ N'') :
    matLeftUnitMap g ≫ matLeftUnitInvMap g' = matCompMap (𝟙 (matOne a)) (g ≫ g') := by
  ext x y
  show ∑ z : N'.ι, ((λ_ _).hom ≫ g x.2 z) ≫ (g' z y.2 ≫ (λ_ _).inv) =
    hcomp₂B ((𝟙 (matOne a) : matOne a ⟶ matOne a) x.1 y.1) (∑ j, g x.2 j ≫ g' j y.2)
  rw [matOne_id_apply, hcomp₂_id_left]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

omit [LocallyPreadditive B] in
theorem matLeftUnitInvMap_matLeftUnitMap (g : N ⟶ N') (g' : N' ⟶ N'') :
    matLeftUnitInvMap g ≫ matLeftUnitMap g' = g ≫ g' := by
  ext x y
  show ∑ z : (matOne a).ι × N'.ι, (g x z.2 ≫ (λ_ _).inv) ≫ ((λ_ _).hom ≫ g' z.2 y) =
    ∑ j, g x j ≫ g' j y
  rw [sum_matOne_prod]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable {M M' M'' : Mat_ (a ⟶ b)}

/-- A matrix of 2-morphisms, preceded by the right unitors. -/
def matRightUnitMap (f : M ⟶ M') : matComp M (matOne b) ⟶ M' :=
  fun x y => (ρ_ _).hom ≫ f x.1 y

/-- A matrix of 2-morphisms, followed by the inverse right unitors. -/
def matRightUnitInvMap (f : M ⟶ M') : M ⟶ matComp M' (matOne b) :=
  fun x y => f x y.1 ≫ (ρ_ _).inv

omit [LocallyPreadditive B] in
theorem matCompMap_matRightUnitMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matCompMap f (𝟙 (matOne b)) ≫ matRightUnitMap f' = matRightUnitMap (f ≫ f') := by
  ext x y
  show ∑ z : M'.ι × (matOne b).ι,
      hcomp₂B (f x.1 z.1) ((𝟙 (matOne b) : matOne b ⟶ matOne b) x.2 z.2) ≫
      ((ρ_ _).hom ≫ f' z.1 y) = (ρ_ _).hom ≫ ∑ j, f x.1 j ≫ f' j y
  rw [sum_prod_matOne, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOne_id_apply, ← Category.assoc, hcomp₂_rightUnitor, Category.assoc]

omit [LocallyPreadditive B] in
theorem matRightUnitMap_comp (f : M ⟶ M') (f' : M' ⟶ M'') :
    matRightUnitMap f ≫ f' = matRightUnitMap (f ≫ f') := by
  ext x y
  show ∑ z : M'.ι, ((ρ_ _).hom ≫ f x.1 z) ≫ f' z y = (ρ_ _).hom ≫ ∑ j, f x.1 j ≫ f' j y
  simp only [Preadditive.comp_sum, Category.assoc]

omit [LocallyPreadditive B] in
theorem comp_matRightUnitInvMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    f ≫ matRightUnitInvMap f' = matRightUnitInvMap (f ≫ f') := by
  ext x y
  show ∑ z : M'.ι, f x z ≫ (f' z y.1 ≫ (ρ_ _).inv) = (∑ j, f x j ≫ f' j y.1) ≫ (ρ_ _).inv
  simp only [Preadditive.sum_comp, Category.assoc]

omit [LocallyPreadditive B] in
theorem matRightUnitInvMap_matCompMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matRightUnitInvMap f ≫ matCompMap f' (𝟙 (matOne b)) = matRightUnitInvMap (f ≫ f') := by
  ext x y
  show ∑ z : M'.ι × (matOne b).ι, (f x z.1 ≫ (ρ_ _).inv) ≫
      hcomp₂B (f' z.1 y.1) ((𝟙 (matOne b) : matOne b ⟶ matOne b) z.2 y.2) =
    (∑ j, f x j ≫ f' j y.1) ≫ (ρ_ _).inv
  rw [sum_prod_matOne, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOne_id_apply, Category.assoc, rightUnitor_inv_hcomp₂, Category.assoc]

omit [LocallyPreadditive B] in
theorem matRightUnitMap_matRightUnitInvMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matRightUnitMap f ≫ matRightUnitInvMap f' = matCompMap (f ≫ f') (𝟙 (matOne b)) := by
  ext x y
  show ∑ z : M'.ι, ((ρ_ _).hom ≫ f x.1 z) ≫ (f' z y.1 ≫ (ρ_ _).inv) =
    hcomp₂B (∑ j, f x.1 j ≫ f' j y.1) ((𝟙 (matOne b) : matOne b ⟶ matOne b) x.2 y.2)
  rw [matOne_id_apply, hcomp₂_id_right]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

omit [LocallyPreadditive B] in
theorem matRightUnitInvMap_matRightUnitMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matRightUnitInvMap f ≫ matRightUnitMap f' = f ≫ f' := by
  ext x y
  show ∑ z : M'.ι × (matOne b).ι, (f x z.1 ≫ (ρ_ _).inv) ≫ ((ρ_ _).hom ≫ f' z.1 y) =
    ∑ j, f x j ≫ f' j y
  rw [sum_prod_matOne]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]


end Mat

noncomputable section Karoubi

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b c d : B}

/-- The composite of two objects of the idempotent completions of the categories of formal
direct sums of 1-morphisms: compose the formal direct sums and the idempotent matrices. -/
def karComp (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    Karoubi (Mat_ (a ⟶ c)) where
  X := matComp P.X Q.X
  p := matCompMap P.p Q.p
  idem := by rw [← matCompMap_comp, P.idem, Q.idem]

/-- The horizontal composite of two morphisms of the idempotent completions. -/
def karCompMap {P P' : Karoubi (Mat_ (a ⟶ b))} {Q Q' : Karoubi (Mat_ (b ⟶ c))} (f : P ⟶ P')
    (g : Q ⟶ Q') : karComp P Q ⟶ karComp P' Q' where
  f := matCompMap f.f g.f
  comm := by
    show matCompMap P.p Q.p ≫ matCompMap f.f g.f ≫ matCompMap P'.p Q'.p = matCompMap f.f g.f
    rw [← matCompMap_comp, ← matCompMap_comp, f.comm, g.comm]

/-- Horizontal composition preserves identities. -/
theorem karCompMap_id (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    karCompMap (𝟙 P) (𝟙 Q) = 𝟙 (karComp P Q) :=
  rfl

/-- The interchange law in the idempotent completions. -/
theorem karCompMap_comp {P P' P'' : Karoubi (Mat_ (a ⟶ b))} {Q Q' Q'' : Karoubi (Mat_ (b ⟶ c))}
    (f : P ⟶ P') (f' : P' ⟶ P'') (g : Q ⟶ Q') (g' : Q' ⟶ Q'') :
    karCompMap (f ≫ f') (g ≫ g') = karCompMap f g ≫ karCompMap f' g' :=
  Karoubi.hom_ext _ _ (matCompMap_comp f.f f'.f g.f g'.f)

/-- Horizontal composition in the idempotent completions is additive in the first variable. -/
theorem karCompMap_add_left {P P' : Karoubi (Mat_ (a ⟶ b))} {Q Q' : Karoubi (Mat_ (b ⟶ c))}
    (f f' : P ⟶ P') (g : Q ⟶ Q') :
    karCompMap (f + f') g = karCompMap f g + karCompMap f' g :=
  Karoubi.hom_ext _ _ (matCompMap_add_left f.f f'.f g.f)

/-- Horizontal composition in the idempotent completions is additive in the second variable. -/
theorem karCompMap_add_right {P P' : Karoubi (Mat_ (a ⟶ b))} {Q Q' : Karoubi (Mat_ (b ⟶ c))}
    (f : P ⟶ P') (g g' : Q ⟶ Q') :
    karCompMap f (g + g') = karCompMap f g + karCompMap f g' :=
  Karoubi.hom_ext _ _ (matCompMap_add_right f.f g.f g'.f)

/-- The identity 1-morphism of `a` as an object of the idempotent completion. -/
def karOne (a : B) : Karoubi (Mat_ (a ⟶ a)) where
  X := matOne a
  p := 𝟙 _

/-- Associativity of the composition of objects of the idempotent completions. -/
def karAssoc (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c)))
    (R : Karoubi (Mat_ (c ⟶ d))) : karComp (karComp P Q) R ≅ karComp P (karComp Q R) where
  hom :=
    { f := matAssocMap P.p Q.p R.p
      comm := by
        show matCompMap (matCompMap P.p Q.p) R.p ≫ matAssocMap P.p Q.p R.p ≫
          matCompMap P.p (matCompMap Q.p R.p) = matAssocMap P.p Q.p R.p
        rw [matAssocMap_matCompMap, matCompMap_matAssocMap]
        simp only [Karoubi.idem] }
  inv :=
    { f := matAssocInvMap P.p Q.p R.p
      comm := by
        show matCompMap P.p (matCompMap Q.p R.p) ≫ matAssocInvMap P.p Q.p R.p ≫
          matCompMap (matCompMap P.p Q.p) R.p = matAssocInvMap P.p Q.p R.p
        rw [matAssocInvMap_matCompMap, matCompMap_matAssocInvMap]
        simp only [Karoubi.idem] }
  hom_inv_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matAssocMap P.p Q.p R.p ≫ matAssocInvMap P.p Q.p R.p =
      matCompMap (matCompMap P.p Q.p) R.p
    rw [matAssocMap_matAssocInvMap]
    simp only [Karoubi.idem]
  inv_hom_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matAssocInvMap P.p Q.p R.p ≫ matAssocMap P.p Q.p R.p =
      matCompMap P.p (matCompMap Q.p R.p)
    rw [matAssocInvMap_matAssocMap]
    simp only [Karoubi.idem]

/-- The identity 1-morphism is a left unit for the composition of objects of the idempotent
completions. -/
def karLeftUnitor (P : Karoubi (Mat_ (a ⟶ b))) : karComp (karOne a) P ≅ P where
  hom :=
    { f := matLeftUnitMap P.p
      comm := by
        show matCompMap (𝟙 (matOne a)) P.p ≫ matLeftUnitMap P.p ≫ P.p = matLeftUnitMap P.p
        rw [matLeftUnitMap_comp, matCompMap_matLeftUnitMap]
        simp only [Karoubi.idem] }
  inv :=
    { f := matLeftUnitInvMap P.p
      comm := by
        show P.p ≫ matLeftUnitInvMap P.p ≫ matCompMap (𝟙 (matOne a)) P.p = matLeftUnitInvMap P.p
        rw [matLeftUnitInvMap_matCompMap, comp_matLeftUnitInvMap]
        simp only [Karoubi.idem] }
  hom_inv_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matLeftUnitMap P.p ≫ matLeftUnitInvMap P.p = matCompMap (𝟙 (matOne a)) P.p
    rw [matLeftUnitMap_matLeftUnitInvMap, P.idem]
  inv_hom_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matLeftUnitInvMap P.p ≫ matLeftUnitMap P.p = P.p
    rw [matLeftUnitInvMap_matLeftUnitMap, P.idem]

/-- The identity 1-morphism is a right unit for the composition of objects of the idempotent
completions. -/
def karRightUnitor (P : Karoubi (Mat_ (a ⟶ b))) : karComp P (karOne b) ≅ P where
  hom :=
    { f := matRightUnitMap P.p
      comm := by
        show matCompMap P.p (𝟙 (matOne b)) ≫ matRightUnitMap P.p ≫ P.p = matRightUnitMap P.p
        rw [matRightUnitMap_comp, matCompMap_matRightUnitMap]
        simp only [Karoubi.idem] }
  inv :=
    { f := matRightUnitInvMap P.p
      comm := by
        show P.p ≫ matRightUnitInvMap P.p ≫ matCompMap P.p (𝟙 (matOne b)) =
          matRightUnitInvMap P.p
        rw [matRightUnitInvMap_matCompMap, comp_matRightUnitInvMap]
        simp only [Karoubi.idem] }
  hom_inv_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matRightUnitMap P.p ≫ matRightUnitInvMap P.p = matCompMap P.p (𝟙 (matOne b))
    rw [matRightUnitMap_matRightUnitInvMap, P.idem]
  inv_hom_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matRightUnitInvMap P.p ≫ matRightUnitMap P.p = P.p
    rw [matRightUnitInvMap_matRightUnitMap, P.idem]

/-- Composition with a fixed object `P` on the left, as a functor between idempotent
completions. -/
def karCompLeft (P : Karoubi (Mat_ (a ⟶ b))) (c : B) :
    Karoubi (Mat_ (b ⟶ c)) ⥤ Karoubi (Mat_ (a ⟶ c)) where
  obj Q := karComp P Q
  map g := karCompMap (𝟙 P) g
  map_id Q := karCompMap_id P Q
  map_comp g g' := by rw [← karCompMap_comp, Category.id_comp]

/-- Composition with a fixed object `Q` on the right, as a functor between idempotent
completions. -/
def karCompRight (a : B) (Q : Karoubi (Mat_ (b ⟶ c))) :
    Karoubi (Mat_ (a ⟶ b)) ⥤ Karoubi (Mat_ (a ⟶ c)) where
  obj P := karComp P Q
  map f := karCompMap f (𝟙 Q)
  map_id P := karCompMap_id P Q
  map_comp f f' := by rw [← karCompMap_comp, Category.id_comp]

/-- Composition with a fixed object on the left is an additive functor. -/
instance karCompLeft_additive (P : Karoubi (Mat_ (a ⟶ b))) (c : B) :
    (karCompLeft P c).Additive where
  map_add := karCompMap_add_right _ _ _

/-- Composition with a fixed object on the right is an additive functor. -/
instance karCompRight_additive (a : B) (Q : Karoubi (Mat_ (b ⟶ c))) :
    (karCompRight a Q).Additive where
  map_add := karCompMap_add_left _ _ _

end Karoubi

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

open Bicategory Idempotents

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section Hcomp

variable {a b c : B}

/-- Horizontal composition with an identity 2-morphism on the left is left whiskering. -/
theorem hcomp₂_id_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ⟶ g') :
    hcomp₂B (𝟙 f) θ = f ◁ θ := by
  simp [hcomp₂B]

/-- Horizontal composition with an identity 2-morphism on the right is right whiskering. -/
theorem hcomp₂_whiskerRight_id {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    hcomp₂B η (𝟙 g) = η ▷ g := by
  simp [hcomp₂B]

end Hcomp

section Single

variable [∀ a b : B, Preadditive (a ⟶ b)] {a b c : B}

/-- A 1-morphism as a formal direct sum with one summand. -/
abbrev matOf (f : a ⟶ b) : Mat_ (a ⟶ b) := ⟨PUnit, fun _ => f⟩

/-- The identity matrix of a formal direct sum with one summand. -/
theorem matOf_id_apply (f : a ⟶ b) (x y : (matOf f).ι) :
    (𝟙 (matOf f) : matOf f ⟶ matOf f) x y = 𝟙 f := by
  cases x; cases y
  exact Mat_.id_apply_self (matOf f) PUnit.unit

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- A sum over pairs whose first entry is the index of a one-term formal direct sum. -/
theorem sum_matOf_prod {κ : Type*} [Fintype κ] {A : Type*} [AddCommMonoid A] (f : a ⟶ b)
    (F : (matOf f).ι × κ → A) : ∑ z, F z = ∑ j, F (PUnit.unit, j) := by
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_unique _

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- A sum over pairs whose second entry is the index of a one-term formal direct sum. -/
theorem sum_prod_matOf {κ : Type*} [Fintype κ] {A : Type*} [AddCommMonoid A] (f : a ⟶ b)
    (F : κ × (matOf f).ι → A) : ∑ z, F z = ∑ j, F (j, PUnit.unit) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _

/-- The matrix with one entry `η`. -/
def matOfMap {f g : a ⟶ b} (η : f ⟶ g) : matOf f ⟶ matOf g :=
  fun _ _ => η

/-- Composition of matrices with one entry. -/
theorem matOfMap_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    matOfMap η ≫ matOfMap θ = matOfMap (η ≫ θ) := by
  ext x y
  show ∑ z : PUnit, η ≫ θ = η ≫ θ
  exact Fintype.sum_unique _

/-- The identity matrix with one entry. -/
theorem matOfMap_id (f : a ⟶ b) : matOfMap (𝟙 f) = 𝟙 (matOf f) := by
  ext x y
  exact (matOf_id_apply f x y).symm

/-- A sum of matrices with one entry. -/
theorem matOfMap_add {f g : a ⟶ b} (η θ : f ⟶ g) :
    matOfMap (η + θ) = matOfMap η + matOfMap θ :=
  rfl

/-- The object of the idempotent completion given by a 1-morphism `f` and an idempotent
2-endomorphism `e` of `f`. -/
def karOfIdem (f : a ⟶ b) (e : f ⟶ f) (he : e ≫ e = e) : Karoubi (Mat_ (a ⟶ b)) where
  X := matOf f
  p := matOfMap e
  idem := by rw [matOfMap_comp, he]

/-- Two 1-morphisms with idempotents give isomorphic objects of the idempotent completion
when 2-morphisms `η` and `θ` factor the idempotents as `η ≫ θ` and `θ ≫ η`. -/
def karOfIdemIso {f g : a ⟶ b} {e : f ⟶ f} {e' : g ⟶ g} (he : e ≫ e = e)
    (he' : e' ≫ e' = e') (η : f ⟶ g) (θ : g ⟶ f) (h₁ : η ≫ θ = e) (h₂ : θ ≫ η = e') :
    karOfIdem f e he ≅ karOfIdem g e' he' where
  hom :=
    { f := matOfMap (e ≫ η)
      comm := by
        show matOfMap e ≫ matOfMap (e ≫ η) ≫ matOfMap e' = matOfMap (e ≫ η)
        rw [matOfMap_comp, matOfMap_comp]
        congr 1
        subst h₁ h₂
        simp only [Category.assoc] at he ⊢
        rw [reassoc_of% he, reassoc_of% he] }
  inv :=
    { f := matOfMap (e' ≫ θ)
      comm := by
        show matOfMap e' ≫ matOfMap (e' ≫ θ) ≫ matOfMap e = matOfMap (e' ≫ θ)
        rw [matOfMap_comp, matOfMap_comp]
        congr 1
        subst h₁ h₂
        simp only [Category.assoc] at he' ⊢
        rw [reassoc_of% he', reassoc_of% he'] }
  hom_inv_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matOfMap (e ≫ η) ≫ matOfMap (e' ≫ θ) = matOfMap e
    rw [matOfMap_comp]
    congr 1
    subst h₁ h₂
    simp only [Category.assoc] at he ⊢
    rw [reassoc_of% he, he]
  inv_hom_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matOfMap (e' ≫ θ) ≫ matOfMap (e ≫ η) = matOfMap e'
    rw [matOfMap_comp]
    congr 1
    subst h₁ h₂
    simp only [Category.assoc] at he' ⊢
    rw [reassoc_of% he', he']

end Single

section Comp

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b c : B}

/-- The composite of two objects of the idempotent completions given by single 1-morphisms
with idempotents is given by the composite 1-morphism with the horizontal composite of the
idempotents. -/
noncomputable def karOfIdemComp (f : a ⟶ b) (e : f ⟶ f) (he : e ≫ e = e) (g : b ⟶ c) (e' : g ⟶ g)
    (he' : e' ≫ e' = e') :
    karComp (karOfIdem f e he) (karOfIdem g e' he') ≅
      karOfIdem (f ≫ g) (hcomp₂B e e') (by rw [← hcomp₂_comp, he, he']) where
  hom :=
    { f := fun _ _ => hcomp₂B e e'
      comm := by
        have h : hcomp₂B e e' ≫ hcomp₂B e e' = hcomp₂B e e' := by rw [← hcomp₂_comp, he, he']
        ext x y
        show ∑ z : PUnit × PUnit, hcomp₂B e e' ≫ ∑ w : PUnit, hcomp₂B e e' ≫ hcomp₂B e e' =
          hcomp₂B e e'
        rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique, h,
          h] }
  inv :=
    { f := fun _ _ => hcomp₂B e e'
      comm := by
        have h : hcomp₂B e e' ≫ hcomp₂B e e' = hcomp₂B e e' := by rw [← hcomp₂_comp, he, he']
        ext x y
        show ∑ z : PUnit, hcomp₂B e e' ≫ ∑ w : PUnit × PUnit, hcomp₂B e e' ≫ hcomp₂B e e' =
          hcomp₂B e e'
        rw [Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, h,
          h] }
  hom_inv_id := by
    have h : hcomp₂B e e' ≫ hcomp₂B e e' = hcomp₂B e e' := by rw [← hcomp₂_comp, he, he']
    refine Karoubi.hom_ext _ _ ?_
    ext x y
    show ∑ z : PUnit, hcomp₂B e e' ≫ hcomp₂B e e' = hcomp₂B e e'
    rw [Fintype.sum_unique, h]
  inv_hom_id := by
    have h : hcomp₂B e e' ≫ hcomp₂B e e' = hcomp₂B e e' := by rw [← hcomp₂_comp, he, he']
    refine Karoubi.hom_ext _ _ ?_
    ext x y
    show ∑ z : PUnit × PUnit, hcomp₂B e e' ≫ hcomp₂B e e' = hcomp₂B e e'
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, h]

end Comp

section Central

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b : B}
  (u : ∀ a : B, a ⟶ a) (β : ∀ {a b : B} (g : a ⟶ b), u a ≫ g ≅ g ≫ u b)

/-- A matrix of 2-morphisms, moved across the central family `u` from left to right. -/
def matCentralMap {M M' : Mat_ (a ⟶ b)} (f : M ⟶ M') :
    matComp (matOf (u a)) M ⟶ matComp M' (matOf (u b)) :=
  fun x y => (β (M.X x.2)).hom ≫ f x.2 y.1 ▷ u b

/-- A matrix of 2-morphisms, moved across the central family `u` from right to left. -/
def matCentralInvMap {M M' : Mat_ (a ⟶ b)} (f : M ⟶ M') :
    matComp M (matOf (u b)) ⟶ matComp (matOf (u a)) M' :=
  fun x y => (β (M.X x.1)).inv ≫ u a ◁ f x.1 y.2

variable (hβ : ∀ {a b : B} {g g' : a ⟶ b} (η : g ⟶ g'),
  u a ◁ η ≫ (β g').hom = (β g).hom ≫ η ▷ u b)
variable {M M' M'' : Mat_ (a ⟶ b)}

include hβ in
omit [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] in
/-- Naturality of the inverses of a central family. -/
theorem central_inv_naturality {g g' : a ⟶ b} (η : g ⟶ g') :
    η ▷ u b ≫ (β g').inv = (β g).inv ≫ u a ◁ η := by
  rw [Iso.comp_inv_eq, Category.assoc, hβ, Iso.inv_hom_id_assoc]

include hβ in
/-- Moving across the central family absorbs a matrix on the left. -/
theorem matCompMap_matCentralMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matCompMap (𝟙 (matOf (u a))) f ≫ matCentralMap u β f' = matCentralMap u β (f ≫ f') := by
  ext x y
  show ∑ z : (matOf (u a)).ι × M'.ι,
      hcomp₂B ((𝟙 (matOf (u a)) : matOf (u a) ⟶ matOf (u a)) x.1 z.1) (f x.2 z.2) ≫
        ((β (M'.X z.2)).hom ≫ f' z.2 y.1 ▷ u b) =
    (β (M.X x.2)).hom ≫ (∑ j, f x.2 j ≫ f' j y.1) ▷ u b
  rw [sum_matOf_prod, sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOf_id_apply, hcomp₂_id_whiskerLeft, ← Category.assoc, hβ, Category.assoc,
    comp_whiskerRight]

/-- Moving across the central family absorbs a matrix on the right. -/
theorem matCentralMap_matCompMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matCentralMap u β f ≫ matCompMap f' (𝟙 (matOf (u b))) = matCentralMap u β (f ≫ f') := by
  ext x y
  show ∑ z : M'.ι × (matOf (u b)).ι, ((β (M.X x.2)).hom ≫ f x.2 z.1 ▷ u b) ≫
        hcomp₂B (f' z.1 y.1) ((𝟙 (matOf (u b)) : matOf (u b) ⟶ matOf (u b)) z.2 y.2) =
    (β (M.X x.2)).hom ≫ (∑ j, f x.2 j ≫ f' j y.1) ▷ u b
  rw [sum_prod_matOf, sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOf_id_apply, hcomp₂_whiskerRight_id, Category.assoc, comp_whiskerRight]

include hβ in
/-- Moving across the central family and back gives the composite matrix. -/
theorem matCentralMap_matCentralInvMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matCentralMap u β f ≫ matCentralInvMap u β f' =
      matCompMap (𝟙 (matOf (u a))) (f ≫ f') := by
  ext x y
  show ∑ z : M'.ι × (matOf (u b)).ι, ((β (M.X x.2)).hom ≫ f x.2 z.1 ▷ u b) ≫
        ((β (M'.X z.1)).inv ≫ u a ◁ f' z.1 y.2) =
    hcomp₂B ((𝟙 (matOf (u a)) : matOf (u a) ⟶ matOf (u a)) x.1 y.1) (∑ j, f x.2 j ≫ f' j y.2)
  rw [sum_prod_matOf, matOf_id_apply, hcomp₂_id_whiskerLeft, whiskerLeft_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, ← Category.assoc (f x.2 j ▷ u b), central_inv_naturality u β hβ,
    Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp]

include hβ in
/-- Moving back across the central family and forth gives the composite matrix. -/
theorem matCentralInvMap_matCentralMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matCentralInvMap u β f ≫ matCentralMap u β f' =
      matCompMap (f ≫ f') (𝟙 (matOf (u b))) := by
  ext x y
  show ∑ z : (matOf (u a)).ι × M'.ι, ((β (M.X x.1)).inv ≫ u a ◁ f x.1 z.2) ≫
        ((β (M'.X z.2)).hom ≫ f' z.2 y.1 ▷ u b) =
    hcomp₂B (∑ j, f x.1 j ≫ f' j y.1) ((𝟙 (matOf (u b)) : matOf (u b) ⟶ matOf (u b)) x.2 y.2)
  rw [sum_matOf_prod, matOf_id_apply, hcomp₂_whiskerRight_id, sum_whiskerRight]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, ← Category.assoc (u a ◁ f x.1 j), hβ, Category.assoc,
    Iso.inv_hom_id_assoc, comp_whiskerRight]

include hβ in
/-- Moving back across the central family absorbs a matrix on the left. -/
theorem matCompMap_matCentralInvMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matCompMap f (𝟙 (matOf (u b))) ≫ matCentralInvMap u β f' =
      matCentralInvMap u β (f ≫ f') := by
  ext x y
  show ∑ z : M'.ι × (matOf (u b)).ι,
      hcomp₂B (f x.1 z.1) ((𝟙 (matOf (u b)) : matOf (u b) ⟶ matOf (u b)) x.2 z.2) ≫
        ((β (M'.X z.1)).inv ≫ u a ◁ f' z.1 y.2) =
    (β (M.X x.1)).inv ≫ u a ◁ (∑ j, f x.1 j ≫ f' j y.2)
  rw [sum_prod_matOf, whiskerLeft_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOf_id_apply, hcomp₂_whiskerRight_id, ← Category.assoc, central_inv_naturality u β hβ,
    Category.assoc, whiskerLeft_comp]

/-- Moving back across the central family absorbs a matrix on the right. -/
theorem matCentralInvMap_matCompMap (f : M ⟶ M') (f' : M' ⟶ M'') :
    matCentralInvMap u β f ≫ matCompMap (𝟙 (matOf (u a))) f' =
      matCentralInvMap u β (f ≫ f') := by
  ext x y
  show ∑ z : (matOf (u a)).ι × M'.ι, ((β (M.X x.1)).inv ≫ u a ◁ f x.1 z.2) ≫
        hcomp₂B ((𝟙 (matOf (u a)) : matOf (u a) ⟶ matOf (u a)) z.1 y.1) (f' z.2 y.2) =
    (β (M.X x.1)).inv ≫ u a ◁ (∑ j, f x.1 j ≫ f' j y.2)
  rw [sum_matOf_prod, whiskerLeft_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOf_id_apply, hcomp₂_id_whiskerLeft, Category.assoc, whiskerLeft_comp]

include hβ in
/-- An object of the idempotent completion commutes, up to isomorphism, with the objects given
by a central family of 1-endomorphisms. -/
noncomputable def karCentral (Q : Karoubi (Mat_ (a ⟶ b))) :
    karComp (karOfIdem (u a) (𝟙 _) (Category.id_comp _)) Q ≅
      karComp Q (karOfIdem (u b) (𝟙 _) (Category.id_comp _)) where
  hom :=
    { f := matCentralMap u β Q.p
      comm := by
        show matCompMap (matOfMap (𝟙 (u a))) Q.p ≫ matCentralMap u β Q.p ≫
          matCompMap Q.p (matOfMap (𝟙 (u b))) = matCentralMap u β Q.p
        rw [matOfMap_id, matOfMap_id, matCentralMap_matCompMap, matCompMap_matCentralMap u β hβ]
        simp only [Karoubi.idem] }
  inv :=
    { f := matCentralInvMap u β Q.p
      comm := by
        show matCompMap Q.p (matOfMap (𝟙 (u b))) ≫ matCentralInvMap u β Q.p ≫
          matCompMap (matOfMap (𝟙 (u a))) Q.p = matCentralInvMap u β Q.p
        rw [matOfMap_id, matOfMap_id, matCentralInvMap_matCompMap,
          matCompMap_matCentralInvMap u β hβ]
        simp only [Karoubi.idem] }
  hom_inv_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matCentralMap u β Q.p ≫ matCentralInvMap u β Q.p =
      matCompMap (matOfMap (𝟙 (u a))) Q.p
    rw [matCentralMap_matCentralInvMap u β hβ, matOfMap_id, Q.idem]
  inv_hom_id := by
    refine Karoubi.hom_ext _ _ ?_
    show matCentralInvMap u β Q.p ≫ matCentralMap u β Q.p =
      matCompMap Q.p (matOfMap (𝟙 (u b)))
    rw [matCentralInvMap_matCentralMap u β hβ, matOfMap_id, Q.idem]

end Central

end CategoryTheory.Bicategory

namespace KTheory

open CategoryTheory CategoryTheory.Limits Idempotents

universe v u

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Trace

variable {C : Type u} [Category.{v} C] [Preadditive C] {G : Type*} [AddCommGroup G]

/-- The homomorphism on the split Grothendieck group of an additive category induced by a
trace: it sends `[X]` to the trace of the identity of `X`. -/
noncomputable def SplitK0.traceHom [HasFiniteBiproducts C] (τ : ∀ X : C, (X ⟶ X) →+ G)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) : SplitK0 C →+ G :=
  SplitK0.lift (fun X => τ X (𝟙 X)) (by
    rintro X Y Z ⟨e⟩
    have h1 : τ X (𝟙 X) = τ X ((e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv)) +
        τ X ((e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv)) := by
      rw [← map_add]
      congr 1
      have h2 : (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
          (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) =
          e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [h2, biprod.total, Category.id_comp, e.hom_inv_id]
    rw [h1, hτ (e.hom ≫ biprod.fst), hτ (e.hom ≫ biprod.snd)]
    congr 1
    · congr 1
      simp
    · congr 1
      simp)

/-- The homomorphism induced by a trace sends `[X]` to the trace of the identity of `X`. -/
theorem SplitK0.traceHom_of [HasFiniteBiproducts C] (τ : ∀ X : C, (X ⟶ X) →+ G)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) (X : C) :
    SplitK0.traceHom τ hτ (SplitK0.of X) = τ X (𝟙 X) :=
  SplitK0.lift_of _ _ X

/-- The extension of a trace to formal direct sums: the sum of the traces of the diagonal
entries of a matrix. -/
def matTrace (τ : ∀ X : C, (X ⟶ X) →+ G) (M : Mat_ C) : (M ⟶ M) →+ G where
  toFun f := ∑ i, τ (M.X i) (f i i)
  map_zero' := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (τ (M.X i)).map_zero
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (τ (M.X i)).map_add (f i i) (g i i)

/-- The extension of a trace to formal direct sums is a trace. -/
theorem matTrace_comm (τ : ∀ X : C, (X ⟶ X) →+ G)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) {M N : Mat_ C}
    (f : M ⟶ N) (g : N ⟶ M) : matTrace τ M (f ≫ g) = matTrace τ N (g ≫ f) := by
  show ∑ i, τ (M.X i) (∑ j, f i j ≫ g j i) = ∑ j, τ (N.X j) (∑ i, g j i ≫ f i j)
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hτ _ _

/-- The extension of a trace to the idempotent completion. -/
def karTrace (τ : ∀ X : C, (X ⟶ X) →+ G) (P : Karoubi C) : (P ⟶ P) →+ G :=
  (τ P.X).comp (Karoubi.inclusionHom P P)

/-- The extension of a trace to the idempotent completion is a trace. -/
theorem karTrace_comm (τ : ∀ X : C, (X ⟶ X) →+ G)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) {P Q : Karoubi C}
    (f : P ⟶ Q) (g : Q ⟶ P) : karTrace τ P (f ≫ g) = karTrace τ Q (g ≫ f) :=
  hτ f.f g.f

/-- The homomorphism on the split Grothendieck group of the idempotent completion of the
formal direct sums induced by a trace on `C`. -/
noncomputable def SplitK0.matTraceHom (τ : ∀ X : C, (X ⟶ X) →+ G)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) :
    SplitK0 (Karoubi (Mat_ C)) →+ G :=
  SplitK0.traceHom (karTrace (matTrace τ)) (karTrace_comm _ (matTrace_comm τ hτ))

/-- The homomorphism induced by a trace sends the class of a formal direct sum with an
idempotent matrix to the sum of the traces of the diagonal entries. -/
theorem SplitK0.matTraceHom_of (τ : ∀ X : C, (X ⟶ X) →+ G)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    (P : Karoubi (Mat_ C)) :
    SplitK0.matTraceHom τ hτ (SplitK0.of P) = ∑ i, τ (P.X.X i) (P.p i i) :=
  SplitK0.traceHom_of (karTrace (matTrace τ)) (karTrace_comm _ (matTrace_comm τ hτ)) P

end Trace

end KTheory

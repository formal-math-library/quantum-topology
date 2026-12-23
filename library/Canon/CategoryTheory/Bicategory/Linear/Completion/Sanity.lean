/-
Tests for the additive completion of a bicategory and for the monoidal structure on the additive
completion `Mat_ C` of a monoidal preadditive category.
-/
import Canon.CategoryTheory.Bicategory.Linear.Completion
import Canon.CategoryTheory.Preadditive.AdditiveClosure
import Canon.Lemmas.Bicategory.LinearisationTwoPoint
import Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Tests for the completions of a bicategory and for the tensor product on `Mat_ C`

When the 2-morphisms of a bicategory `B` are added and whiskering is additive
(`WhiskeringAdditive`), the additive completion `LocalMat` has the formal finite direct sums of
1-morphisms as its 1-morphisms and the matrices of 2-morphisms as its 2-morphisms, with the
composition `matHComp` and the identities `matId`.  The tests read off these data, with the
entries off the diagonal, and compute in two bicategories with two objects over the field with
five elements: the linearisation of `TwoPointZFour`, whose categories of endomorphisms are the
lines graded by `ℤ/4`, and that of `OrbitZ2`, which has 1-morphisms in one direction only.

The additive completion `Mat_ C` of a monoidal preadditive category `C` carries the monoidal
structure `Mat_.monoidalCategory`: the tensor product of two families is the family of the tensor
products over the pairs of indices, the tensor product of two matrices is their Kronecker
product, the unit is the one-member family of the unit object, and the associators and unitors
have the associators and unitors of `C` as their entries. The embedding `C ⥤ Mat_ C` is compatible
with the tensor products, and the empty family is not a unit.
-/

namespace CompletionSanity

universe w v u

open CategoryTheory
attribute [local instance] CategoryTheory.MonoidalSingleObj.homPreadditive

section IdempotentCompletion

open Idempotents Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The 2-morphisms of the idempotent completion are added as those of `B`. -/
theorem localIdempotentCompletion_add_f {a b : LocalIdempotentCompletion B} {P Q : a ⟶ b}
    (φ ψ : P ⟶ Q) : (φ + ψ).f = φ.f + ψ.f :=
  rfl

end IdempotentCompletion

section AdditiveCompletion

open Bicategory Limits

variable {B : Type u} [Bicategory.{w, v} B]

/-- The composite of two formal direct sums is indexed by the pairs of indices, and its member
at `(i, j)` is the composite of the `i`-th and the `j`-th summand. -/
theorem matHComp_ι_X {a b c : B} (F : Mat_ (a ⟶ b)) (G : Mat_ (b ⟶ c)) :
    (matHComp F G).ι = (F.ι × G.ι) ∧ ∀ x : F.ι × G.ι, (matHComp F G).X x = F.X x.1 ≫ G.X x.2 :=
  ⟨rfl, fun _ => rfl⟩

/-- The composite of a sum of `n` and a sum of `m` 1-morphisms has `n * m` summands. -/
theorem card_matHComp_ι {a b c : B} (F : Mat_ (a ⟶ b)) (G : Mat_ (b ⟶ c)) :
    Fintype.card (matHComp F G).ι = Fintype.card F.ι * Fintype.card G.ι :=
  Fintype.card_prod _ _

/-- The composite with the empty sum is empty. -/
theorem isEmpty_matHComp_ι {a b c : B} (G : Mat_ (b ⟶ c)) :
    IsEmpty (matHComp (⟨PEmpty, PEmpty.elim⟩ : Mat_ (a ⟶ b)) G).ι :=
  Prod.isEmpty_left

/-- The identity 1-morphism of the additive completion is the one-term sum of `𝟙 a`. -/
theorem matId_ι_X (a : B) : (matId a).ι = Unit ∧ ∀ u : Unit, (matId a).X u = 𝟙 a :=
  ⟨rfl, fun _ => rfl⟩

/-- The identity 1-morphism of the additive completion has exactly one summand. -/
theorem card_matId_ι (a : B) : Fintype.card (matId a).ι = 1 :=
  Fintype.card_unit

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- The composite of the one-term sums of `f` and `g` has the single summand `f ≫ g`. -/
theorem matHComp_embedding_X {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : PUnit × PUnit) :
    (matHComp ((Mat_.embedding (a ⟶ b)).obj f) ((Mat_.embedding (b ⟶ c)).obj g)).X x = f ≫ g :=
  rfl

/-- The identity 1-morphism `matId a` is the image of `𝟙 a` under the embedding of the category
`a ⟶ a` in its additive completion, up to the isomorphism with entry `𝟙 (𝟙 a)`. -/
theorem exists_matId_iso_embedding (a : B) :
    ∃ e : matId a ≅ (Mat_.embedding (a ⟶ a)).obj (𝟙 a),
      (e.hom : Mat_.Hom _ _) () PUnit.unit = 𝟙 (𝟙 a) := by
  refine ⟨⟨(fun _ _ => 𝟙 (𝟙 a) : Mat_.Hom (matId a) ((Mat_.embedding (a ⟶ a)).obj (𝟙 a))),
    (fun _ _ => 𝟙 (𝟙 a) : Mat_.Hom ((Mat_.embedding (a ⟶ a)).obj (𝟙 a)) (matId a)), ?_, ?_⟩, rfl⟩
  · funext i j
    change ∑ _ : PUnit, 𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) = (𝟙 (matId a) : Mat_.Hom _ _) i j
    rw [matId_id_apply, Fintype.sum_unique, Category.comp_id]
  · funext i j
    obtain rfl : i = j := Subsingleton.elim (α := PUnit) _ _
    change ∑ _ : Unit, 𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) = (𝟙 ((Mat_.embedding (a ⟶ a)).obj (𝟙 a)) : Mat_.Hom _ _) i i
    rw [Mat_.id_apply_self, Fintype.sum_unique, Category.comp_id]
    rfl

variable [WhiskeringAdditive B]

/-- `matId a` is a left unit for the composition of formal sums, up to isomorphism. -/
theorem nonempty_matId_matHComp_iso {a b : B} (F : Mat_ (a ⟶ b)) :
    Nonempty (matHComp (matId a) F ≅ F) :=
  ⟨⟨LocalMat.leftUnitorHom F, LocalMat.leftUnitorInv F, LocalMat.leftUnitor_hom_inv F,
    LocalMat.leftUnitor_inv_hom F⟩⟩

/-- `matId b` is a right unit for the composition of formal sums, up to isomorphism. -/
theorem nonempty_matHComp_matId_iso {a b : B} (F : Mat_ (a ⟶ b)) :
    Nonempty (matHComp F (matId b) ≅ F) :=
  ⟨⟨LocalMat.rightUnitorHom F, LocalMat.rightUnitorInv F, LocalMat.rightUnitor_hom_inv F,
    LocalMat.rightUnitor_inv_hom F⟩⟩

/-- A 1-morphism of the additive completion of `B` is a formal finite direct sum of 1-morphisms
of `B`, and a 2-morphism is a matrix of 2-morphisms of `B`. -/
theorem localMat_hom (a b : LocalMatObj B) : (a ⟶ b) = Mat_ (LocalMat.as a ⟶ LocalMat.as b) :=
  rfl

/-- The identity 1-morphisms and the composition of 1-morphisms of the additive completion are
`matId` and `matHComp`. -/
theorem localMat_id_comp {a b c : LocalMatObj B} (F : a ⟶ b) (G : b ⟶ c) :
    𝟙 a = matId (LocalMat.as a) ∧ F ≫ G = matHComp F G :=
  ⟨rfl, rfl⟩

/-- Whiskering a matrix of 2-morphisms on the left by a formal sum `F`: the entry at
`((i, j), (i', j'))` is the horizontal composite of the `(i, i')` entry of the identity matrix of
`F` and the `(j, j')` entry of the matrix. -/
theorem localMat_whiskerLeft_apply {a b c : LocalMatObj B} (F : a ⟶ b) {G G' : b ⟶ c}
    (ψ : G ⟶ G') (x : F.ι × G.ι) (y : F.ι × G'.ι) :
    (F ◁ ψ : Mat_.Hom (matHComp F G) (matHComp F G')) x y =
      (𝟙 F : Mat_.Hom F F) x.1 y.1 ▷ G.X x.2 ≫ F.X y.1 ◁ ψ x.2 y.2 :=
  rfl

/-- Whiskering a matrix of 2-morphisms on the right by a formal sum `G`. -/
theorem localMat_whiskerRight_apply {a b c : LocalMatObj B} {F F' : a ⟶ b} (φ : F ⟶ F')
    (G : b ⟶ c) (x : F.ι × G.ι) (y : F'.ι × G.ι) :
    (φ ▷ G : Mat_.Hom (matHComp F G) (matHComp F' G)) x y =
      φ x.1 y.1 ▷ G.X x.2 ≫ F'.X y.1 ◁ (𝟙 G : Mat_.Hom G G) x.2 y.2 :=
  rfl

/-- The horizontal composite of two matrices of 2-morphisms is their Kronecker product: its
entry at `((i, j), (i', j'))` is the horizontal composite of the entries at `(i, i')` and at
`(j, j')`. -/
theorem localMat_hcomp_apply {a b c : LocalMatObj B} {F F' : a ⟶ b} {G G' : b ⟶ c} (φ : F ⟶ F')
    (ψ : G ⟶ G') (x : F.ι × G.ι) (y : F'.ι × G'.ι) :
    (φ ▷ G ≫ F' ◁ ψ : Mat_.Hom (matHComp F G) (matHComp F' G')) x y =
      φ x.1 y.1 ▷ G.X x.2 ≫ F'.X y.1 ◁ ψ x.2 y.2 := by
  have h : (φ ▷ G ≫ F' ◁ ψ : Mat_.Hom (matHComp F G) (matHComp F' G')) x y =
      ∑ z : F'.ι × G.ι, hcomp₂ (φ x.1 z.1) ((𝟙 G : Mat_.Hom G G) x.2 z.2) ≫
        hcomp₂ ((𝟙 F' : Mat_.Hom F' F') z.1 y.1) (ψ z.2 y.2) :=
    rfl
  rw [h]
  simp only [hcomp₂_comp_hcomp₂, Fintype.sum_prod_type, hcomp₂_sum, sum_hcomp₂, Mat_.sum_comp_id,
    Mat_.sum_id_comp]
  rfl

/-- The left unitor of the additive completion has the left unitors of `B` as its diagonal
entries. -/
theorem localMat_leftUnitor_hom_apply_self {a b : LocalMatObj B} (F : a ⟶ b) (i : F.ι) :
    ((λ_ F).hom : Mat_.Hom (matHComp (matId (LocalMat.as a)) F) F) ((), i) i =
      (λ_ (F.X i)).hom := by
  change (λ_ (F.X i)).hom ≫ (𝟙 F : Mat_.Hom F F) i i = _
  rw [Mat_.id_apply_self]
  exact Category.comp_id _

/-- The right unitor of the additive completion has the right unitors of `B` as its diagonal
entries. -/
theorem localMat_rightUnitor_hom_apply_self {a b : LocalMatObj B} (F : a ⟶ b) (i : F.ι) :
    ((ρ_ F).hom : Mat_.Hom (matHComp F (matId (LocalMat.as b))) F) (i, ()) i =
      (ρ_ (F.X i)).hom := by
  change (ρ_ (F.X i)).hom ≫ (𝟙 F : Mat_.Hom F F) i i = _
  rw [Mat_.id_apply_self]
  exact Category.comp_id _

/-- The associator of the additive completion has the associators of `B` as its entries between
corresponding triples of indices. -/
theorem localMat_associator_hom_apply_self {a b c d : LocalMatObj B} (F : a ⟶ b) (G : b ⟶ c)
    (H : c ⟶ d) (i : F.ι) (j : G.ι) (k : H.ι) :
    ((α_ F G H).hom : Mat_.Hom (matHComp (matHComp F G) H) (matHComp F (matHComp G H)))
      ((i, j), k) (i, j, k) = (α_ (F.X i) (G.X j) (H.X k)).hom := by
  change LocalMat.associatorHom F G H ((i, j), k) (i, j, k) = _
  unfold LocalMat.associatorHom
  dsimp only
  rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self, hcomp₂_id, hcomp₂_id]
  exact Category.id_comp _

/-- The associator of the additive completion is zero between triples of indices that differ. -/
theorem localMat_associator_hom_apply_of_ne {a b c d : LocalMatObj B} (F : a ⟶ b) (G : b ⟶ c)
    (H : c ⟶ d) (x : (F.ι × G.ι) × H.ι) (y : F.ι × G.ι × H.ι)
    (h : x ≠ ((y.1, y.2.1), y.2.2)) :
    ((α_ F G H).hom : Mat_.Hom (matHComp (matHComp F G) H) (matHComp F (matHComp G H))) x y =
      0 := by
  change LocalMat.associatorHom F G H x y = 0
  unfold LocalMat.associatorHom
  obtain ⟨⟨i, j⟩, k⟩ := x
  obtain ⟨i', j', k'⟩ := y
  dsimp only
  by_cases hi : i = i'
  · by_cases hj : j = j'
    · have hk : k ≠ k' := fun hk => h (by subst hi hj hk; rfl)
      rw [Mat_.id_apply_of_ne H k k' hk]
      simp only [hcomp₂_zero, Limits.zero_comp]
    · rw [Mat_.id_apply_of_ne G j j' hj]
      simp only [hcomp₂_zero, zero_hcomp₂, Limits.zero_comp]
  · rw [Mat_.id_apply_of_ne F i i' hi]
    simp only [zero_hcomp₂, Limits.zero_comp]

/-- The left unitor of the additive completion is zero off the diagonal. -/
theorem localMat_leftUnitor_hom_apply_of_ne {a b : LocalMatObj B} (F : a ⟶ b) (i i' : F.ι)
    (h : i ≠ i') :
    ((λ_ F).hom : Mat_.Hom (matHComp (matId (LocalMat.as a)) F) F) ((), i) i' = 0 := by
  change (λ_ (F.X i)).hom ≫ (𝟙 F : Mat_.Hom F F) i i' = _
  rw [Mat_.id_apply_of_ne F i i' h]
  exact Limits.comp_zero

/-- The right unitor of the additive completion is zero off the diagonal. -/
theorem localMat_rightUnitor_hom_apply_of_ne {a b : LocalMatObj B} (F : a ⟶ b) (i i' : F.ι)
    (h : i ≠ i') :
    ((ρ_ F).hom : Mat_.Hom (matHComp F (matId (LocalMat.as b))) F) (i, ()) i' = 0 := by
  change (ρ_ (F.X i)).hom ≫ (𝟙 F : Mat_.Hom F F) i i' = _
  rw [Mat_.id_apply_of_ne F i i' h]
  exact Limits.comp_zero

/-- Any two parallel 1-morphisms of the additive completion have a direct sum. -/
theorem localMat_hasBinaryBiproducts (a b : LocalMatObj B) : HasBinaryBiproducts (a ⟶ b) :=
  hasBinaryBiproducts_of_finite_biproducts _

end AdditiveCompletion

section Whiskering

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- Whiskering is additive exactly when the functors of composition with a 1-morphism, on
either side, are additive functors between the categories of 1-morphisms. -/
theorem whiskeringAdditive_iff :
    WhiskeringAdditive B ↔
      (∀ {a b : B} (c : B) (f : a ⟶ b), (precomp c f).Additive) ∧
        ∀ (a : B) {b c : B} (h : b ⟶ c), (postcomp a h).Additive := by
  constructor
  · intro h
    exact ⟨fun c f => ⟨fun {_ _ η θ} => h.whiskerLeft_add f η θ⟩,
      fun a _ _ k => ⟨fun {_ _ η θ} => h.add_whiskerRight η θ k⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun f _ _ η θ => (h₁ _ f).map_add, fun η θ k => (h₂ _ k).map_add⟩

variable [WhiskeringAdditive B]

/-- Additive whiskering on the left sends the zero 2-morphism to zero and commutes with
negation. -/
theorem whiskerLeft_zero_neg {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ (0 : g ⟶ h) = 0 ∧ f ◁ (-η) = -(f ◁ η) := by
  have h0 : f ◁ (0 : g ⟶ h) = 0 := by
    have := WhiskeringAdditive.whiskerLeft_add f (0 : g ⟶ h) 0
    rwa [add_zero, left_eq_add] at this
  refine ⟨h0, eq_neg_of_add_eq_zero_left ?_⟩
  rw [← WhiskeringAdditive.whiskerLeft_add, neg_add_cancel, h0]

/-- Additive whiskering on the right sends the zero 2-morphism to zero and commutes with
negation. -/
theorem zero_neg_whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (0 : f ⟶ g) ▷ h = 0 ∧ (-η) ▷ h = -(η ▷ h) := by
  have h0 : (0 : f ⟶ g) ▷ h = 0 := by
    have := WhiskeringAdditive.add_whiskerRight (0 : f ⟶ g) 0 h
    rwa [add_zero, left_eq_add] at this
  refine ⟨h0, eq_neg_of_add_eq_zero_left ?_⟩
  rw [← WhiskeringAdditive.add_whiskerRight, neg_add_cancel, h0]

end Whiskering

section WhiskeringMonoidal

open MonoidalCategory

/-- For the one-object bicategory of a monoidal category `C` with preadditive morphisms,
whiskering is additive exactly when `C` is monoidal preadditive. -/
theorem whiskeringAdditive_monoidalSingleObj_iff (C : Type u) [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] :
    Bicategory.WhiskeringAdditive (MonoidalSingleObj C) ↔ MonoidalPreadditive C := by
  constructor
  · intro h
    have hl : ∀ {X Y Z : C} (f g : Y ⟶ Z), X ◁ (f + g) = X ◁ f + X ◁ g := fun {X Y Z} f g =>
      h.whiskerLeft_add (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C)
        (c := MonoidalSingleObj.star C) X (g := Y) (h := Z) f g
    have hr : ∀ {X Y Z : C} (f g : Y ⟶ Z), (f + g) ▷ X = f ▷ X + g ▷ X := fun {X Y Z} f g =>
      h.add_whiskerRight (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C)
        (c := MonoidalSingleObj.star C) (f := Y) (g := Z) f g X
    refine ⟨?_, ?_, hl, hr⟩
    · intro X Y Z
      have := hl (X := X) (0 : Y ⟶ Z) 0
      rwa [add_zero, left_eq_add] at this
    · intro X Y Z
      have := hr (X := X) (0 : Y ⟶ Z) 0
      rwa [add_zero, left_eq_add] at this
  · intro h
    exact inferInstance

end WhiskeringMonoidal

section Families

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A matrix between one-member families whose single entry is an isomorphism is an
isomorphism; here for the entry `𝟙 Z` between two one-member families of the same object. -/
theorem exists_iso_of_punit (M N : Mat_ C) (Z : C) (hM : ∀ i, M.X i = Z) (hN : ∀ j, N.X j = Z)
    [hUM : Unique M.ι] [hUN : Unique N.ι] :
    ∃ e : M ≅ N, ∀ i j, (e.hom : Mat_.Hom M N) i j = eqToHom (hM i) ≫ eqToHom (hN j).symm := by
  refine ⟨⟨(fun i j => eqToHom (hM i) ≫ eqToHom (hN j).symm : Mat_.Hom M N),
    (fun j i => eqToHom (hN j) ≫ eqToHom (hM i).symm : Mat_.Hom N M), ?_, ?_⟩, fun _ _ => rfl⟩
  · funext i i'
    obtain rfl : i = i' := Subsingleton.elim _ _
    change ∑ j : N.ι, (eqToHom (hM i) ≫ eqToHom (hN j).symm) ≫
      (eqToHom (hN j) ≫ eqToHom (hM i).symm) = (𝟙 M : Mat_.Hom M M) i i
    rw [Mat_.id_apply_self, Fintype.sum_unique]
    simp
  · funext j j'
    obtain rfl : j = j' := Subsingleton.elim _ _
    change ∑ i : M.ι, (eqToHom (hN j) ≫ eqToHom (hM i).symm) ≫
      (eqToHom (hM i) ≫ eqToHom (hN j).symm) = (𝟙 N : Mat_.Hom N N) j j
    rw [Mat_.id_apply_self, Fintype.sum_unique]
    simp

end Families

section Completion

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The tensor product of two families is indexed by the pairs of indices. -/
theorem tensorObj_ι (M N : Mat_ C) : (M ⊗ N).ι = (M.ι × N.ι) :=
  rfl

/-- The member of `M ⊗ N` at the pair `(i, j)` is `M.X i ⊗ N.X j`. -/
theorem tensorObj_X (M N : Mat_ C) (p : M.ι × N.ι) : (M ⊗ N).X p = (M.X p.1 ⊗ N.X p.2) :=
  rfl

/-- A family of `n` objects tensored with a family of `m` objects has `n * m` members. -/
theorem card_tensorObj_ι (M N : Mat_ C) :
    Fintype.card (M ⊗ N).ι = Fintype.card M.ι * Fintype.card N.ι :=
  Fintype.card_prod _ _

/-- The unit of `Mat_ C` is the one-member family of the unit object of `C`. -/
theorem tensorUnit_eq : 𝟙_ (Mat_ C) = ⟨Unit, fun _ => 𝟙_ C⟩ :=
  rfl

/-- The unit of `Mat_ C` has exactly one member: it is not the empty family. -/
theorem card_tensorUnit_ι : Fintype.card (𝟙_ (Mat_ C)).ι = 1 :=
  Fintype.card_unit

/-- Left whiskering by a family `M` tensors the entries with the entries of the identity matrix
of `M`. -/
theorem whiskerLeft_apply (M : Mat_ C) {N N' : Mat_ C} (g : N ⟶ N') (x : M.ι × N.ι)
    (y : M.ι × N'.ι) :
    (M ◁ g : Mat_.Hom (M ⊗ N) (M ⊗ N')) x y = (𝟙 M : Mat_.Hom M M) x.1 y.1 ⊗ₘ g x.2 y.2 :=
  (MonoidalCategory.tensorHom_def _ _).symm

/-- Right whiskering by a family `N` tensors the entries with the entries of the identity matrix
of `N`. -/
theorem whiskerRight_apply {M M' : Mat_ C} (f : M ⟶ M') (N : Mat_ C) (x : M.ι × N.ι)
    (y : M'.ι × N.ι) :
    (f ▷ N : Mat_.Hom (M ⊗ N) (M' ⊗ N)) x y = f x.1 y.1 ⊗ₘ (𝟙 N : Mat_.Hom N N) x.2 y.2 :=
  (MonoidalCategory.tensorHom_def _ _).symm

/-- The tensor product of two matrices of morphisms is their Kronecker product: its entry at
`((i, k), (j, l))` is `f i j ⊗ₘ g k l`. -/
theorem tensorHom_apply {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') (x : M.ι × N.ι)
    (y : M'.ι × N'.ι) :
    (f ⊗ₘ g : Mat_.Hom (M ⊗ N) (M' ⊗ N')) x y = f x.1 y.1 ⊗ₘ g x.2 y.2 := by
  have h1 : f ▷ N = Mat_.tensorHom f (𝟙 N) := by
    funext x y
    exact whiskerRight_apply f N x y
  have h2 : M' ◁ g = Mat_.tensorHom (𝟙 M') g := by
    funext x y
    exact whiskerLeft_apply M' g x y
  have h3 : f ⊗ₘ g = Mat_.tensorHom f g := by
    rw [MonoidalCategory.tensorHom_def, h1, h2]
    exact (Mat_.tensorHom_comp f (𝟙 N) (𝟙 M') g).trans
      (by rw [Category.comp_id, Category.id_comp])
  exact congrFun (congrFun h3 x) y

/-- The associator of `Mat_ C` has the associators of `C` as its entries between corresponding
triples of indices. -/
theorem associator_hom_apply_self (M N K : Mat_ C) (i : M.ι) (j : N.ι) (k : K.ι) :
    ((α_ M N K).hom : Mat_.Hom ((M ⊗ N) ⊗ K) (M ⊗ N ⊗ K)) ((i, j), k) (i, j, k) =
      (α_ (M.X i) (N.X j) (K.X k)).hom := by
  change Bicategory.LocalMat.associatorHom (B := MonoidalSingleObj C) M N K ((i, j), k)
    (i, j, k) = _
  unfold Bicategory.LocalMat.associatorHom
  dsimp only
  rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self, Bicategory.hcomp₂_id,
    Bicategory.hcomp₂_id]
  exact Category.id_comp _

/-- The left unitor of `Mat_ C` has the left unitors of `C` as its diagonal entries. -/
theorem leftUnitor_hom_apply_self (M : Mat_ C) (i : M.ι) :
    ((λ_ M).hom : Mat_.Hom (𝟙_ (Mat_ C) ⊗ M) M) ((), i) i = (λ_ (M.X i)).hom := by
  change (λ_ (M.X i)).hom ≫ (𝟙 M : Mat_.Hom M M) i i = _
  rw [Mat_.id_apply_self]
  exact Category.comp_id _

/-- The right unitor of `Mat_ C` has the right unitors of `C` as its diagonal entries. -/
theorem rightUnitor_hom_apply_self (M : Mat_ C) (i : M.ι) :
    ((ρ_ M).hom : Mat_.Hom (M ⊗ 𝟙_ (Mat_ C)) M) (i, ()) i = (ρ_ (M.X i)).hom := by
  change (ρ_ (M.X i)).hom ≫ (𝟙 M : Mat_.Hom M M) i i = _
  rw [Mat_.id_apply_self]
  exact Category.comp_id _

/-- The tensor product of `Mat_ C` is additive in its second argument. -/
theorem whiskerLeft_add (M : Mat_ C) {N N' : Mat_ C} (g g' : N ⟶ N') :
    M ◁ (g + g') = M ◁ g + M ◁ g' := by
  funext x y
  rw [whiskerLeft_apply]
  exact (MonoidalPreadditive.tensor_add _ _ _).trans
    (congrArg₂ (· + ·) (whiskerLeft_apply M g x y).symm (whiskerLeft_apply M g' x y).symm)

/-- The tensor product of `Mat_ C` is additive in its first argument. -/
theorem add_whiskerRight {M M' : Mat_ C} (f f' : M ⟶ M') (N : Mat_ C) :
    (f + f') ▷ N = f ▷ N + f' ▷ N := by
  funext x y
  rw [whiskerRight_apply]
  exact (MonoidalPreadditive.add_tensor _ _ _).trans
    (congrArg₂ (· + ·) (whiskerRight_apply f N x y).symm (whiskerRight_apply f' N x y).symm)

/-- The embedding of `C` in its additive completion is compatible with the tensor products: the
tensor product of the one-member families of `X` and of `Y` is isomorphic to the one-member
family of `X ⊗ Y`, by the matrix with the single entry `𝟙 (X ⊗ Y)`. -/
theorem embedding_tensor_iso (X Y : C) :
    ∃ e : (Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y ≅ (Mat_.embedding C).obj (X ⊗ Y),
      (e.hom : Mat_.Hom _ _) (PUnit.unit, PUnit.unit) PUnit.unit = 𝟙 (X ⊗ Y) := by
  obtain ⟨e, he⟩ := exists_iso_of_punit ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y)
    ((Mat_.embedding C).obj (X ⊗ Y)) (X ⊗ Y) (fun _ => rfl) (fun _ => rfl)
    (hUM := ⟨⟨(PUnit.unit, PUnit.unit)⟩, fun _ => rfl⟩)
    (hUN := (inferInstance : Unique PUnit.{1}))
  exact ⟨e, (he _ _).trans (Category.comp_id (𝟙 (X ⊗ Y)))⟩

/-- The unit of `Mat_ C` is the image of the unit of `C` under the embedding, up to the
isomorphism with entry `𝟙 (𝟙_ C)`. -/
theorem embedding_unit_iso :
    ∃ e : 𝟙_ (Mat_ C) ≅ (Mat_.embedding C).obj (𝟙_ C),
      (e.hom : Mat_.Hom _ _) () PUnit.unit = 𝟙 (𝟙_ C) := by
  obtain ⟨e, he⟩ := exists_iso_of_punit (𝟙_ (Mat_ C)) ((Mat_.embedding C).obj (𝟙_ C)) (𝟙_ C)
    (fun _ => rfl) (fun _ => rfl)
    (hUM := (inferInstance : Unique Unit)) (hUN := (inferInstance : Unique PUnit.{1}))
  exact ⟨e, (he _ _).trans (Category.comp_id (𝟙 (𝟙_ C)))⟩

end Completion

section SingleObject

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The 2-morphisms between two 1-morphisms of the one-object bicategory of `C` are added as the
morphisms of `C` are. -/
theorem monoidalSingleObj_homGroup (a b : MonoidalSingleObj C) (X Y : a ⟶ b) :
    (MonoidalSingleObj.homPreadditive C a b).homGroup X Y =
      (inferInstance : AddCommGroup ((show C from X) ⟶ (show C from Y))) :=
  rfl

/-- Whiskering in the one-object bicategory of a monoidal preadditive category is additive. -/
theorem monoidalSingleObj_whiskerLeft_add [MonoidalPreadditive C] {a b c : MonoidalSingleObj C}
    (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) : f ◁ (η + θ) = f ◁ η + f ◁ θ :=
  MonoidalPreadditive.whiskerLeft_add (X := f) (f := η) (g := θ)

end SingleObject

section Rational

open MonoidalCategory

/-- The identity of the unit `ℚ` of `ModuleCat ℚ` is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => f.hom (1 : ℚ)) h
  simp at h1
  exact absurd h1 (one_ne_zero (α := ℚ))

/-- The identity of the unit of `Mat_ (ModuleCat ℚ)` is not zero, so the unit is not a zero
object: the tensor product of `Mat_ C` is not the direct sum of families, whose unit is the empty
family. -/
theorem id_tensorUnit_ne_zero_rat : 𝟙 (𝟙_ (Mat_ (ModuleCat.{0} ℚ))) ≠ 0 := by
  intro h
  have h1 : (𝟙 (𝟙_ (Mat_ (ModuleCat.{0} ℚ))) : Mat_.Hom _ _) () () = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) :=
    Mat_.id_apply_self _ _
  have h2 : (𝟙 (𝟙_ (Mat_ (ModuleCat.{0} ℚ))) : Mat_.Hom _ _) () () = 0 :=
    congrFun (congrFun h ()) ()
  exact id_unit_ne_zero (h1.symm.trans h2)

/-- The left unitor of the unit `ℚ` of `ModuleCat ℚ` is not its own negative. -/
theorem leftUnitor_ne_neg :
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≠ -(λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  intro h
  have h1 := congrArg (fun f => f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h
  simp at h1
  norm_num at h1

/-- Over `ModuleCat ℚ`, the diagonal entries of the left unitor of a family are the left unitors
of its members. -/
theorem leftUnitor_hom_apply_self_rat (M : Mat_ (ModuleCat.{0} ℚ)) (i : M.ι) :
    ((λ_ M).hom : Mat_.Hom (𝟙_ (Mat_ (ModuleCat.{0} ℚ)) ⊗ M) M) ((), i) i =
      (λ_ (M.X i)).hom :=
  leftUnitor_hom_apply_self M i

/-- Over `ModuleCat ℚ`, the left unitor of the one-member family `(ℚ)` has the entry `λ_ ℚ`, not
`-λ_ ℚ`: the unit isomorphisms are not the negatives of those of `ModuleCat ℚ`. -/
theorem leftUnitor_hom_embedding_ne_neg_rat :
    ((λ_ ((Mat_.embedding (ModuleCat.{0} ℚ)).obj (𝟙_ _))).hom : Mat_.Hom _ _) ((), PUnit.unit)
      PUnit.unit ≠ -(λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  exact fun h => leftUnitor_ne_neg ((leftUnitor_hom_apply_self_rat _ _).symm.trans h)

/-- Over `ModuleCat ℚ`, the Kronecker product of the one-by-one matrices `(a)` and `(b)` on the
family `(ℚ)` is the one-by-one matrix whose entry is `a • 𝟙 ⊗ₘ b • 𝟙`, which sends `1 ⊗ 1` to
`(a * b) • (1 ⊗ 1)`. -/
theorem tensorHom_scalar_rat (a b : ℚ)
    (f g : (Mat_.embedding (ModuleCat.{0} ℚ)).obj (𝟙_ _) ⟶ (Mat_.embedding _).obj (𝟙_ _))
    (hf : f PUnit.unit PUnit.unit = a • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))
    (hg : g PUnit.unit PUnit.unit = b • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) :
    (f ⊗ₘ g : Mat_.Hom _ _) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
        a • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ⊗ₘ b • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ∧
      (a • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ⊗ₘ b • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))).hom
        ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (a * b) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  refine ⟨(tensorHom_apply f g _ _).trans (congrArg₂ (fun x y => x ⊗ₘ y) hf hg), ?_⟩
  have h : a ⊗ₜ[ℚ] b = (a * b) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
    rw [← TensorProduct.smul_tmul_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  simpa using h

/-- The empty family is not a unit for the tensor product of `Mat_ (ModuleCat ℚ)`: its tensor
product with the one-member family `(ℚ)` is not isomorphic to `(ℚ)`. -/
theorem not_nonempty_empty_tensor_iso_rat :
    ¬ Nonempty ((⟨PEmpty, PEmpty.elim⟩ : Mat_ (ModuleCat.{0} ℚ)) ⊗
      (Mat_.embedding (ModuleCat.{0} ℚ)).obj (𝟙_ _) ≅ (Mat_.embedding _).obj (𝟙_ _)) := by
  rintro ⟨e⟩
  have h : (∑ x : PEmpty.{1} × PUnit.{1}, (e.inv : Mat_.Hom _ _) PUnit.unit x ≫
      (e.hom : Mat_.Hom _ _) x PUnit.unit) = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) :=
    (congrFun (congrFun e.inv_hom_id PUnit.unit) PUnit.unit).trans (Mat_.id_apply_self _ _)
  exact id_unit_ne_zero (h.symm.trans (Finset.sum_eq_zero fun x _ => x.1.elim))

/-- In the one-object bicategory of `ModuleCat ℚ`, the sum `𝟙 + 𝟙` of 2-morphisms on the identity
1-morphism is not `𝟙`. -/
theorem monoidalSingleObj_id_add_id_ne_rat :
    (𝟙 (𝟙 (MonoidalSingleObj.star (ModuleCat.{0} ℚ))) +
        𝟙 (𝟙 (MonoidalSingleObj.star (ModuleCat.{0} ℚ))) :
      𝟙 (MonoidalSingleObj.star (ModuleCat.{0} ℚ)) ⟶ 𝟙 (MonoidalSingleObj.star _)) ≠ 𝟙 _ := by
  intro h
  have h1 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) + 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := h
  have h2 := congrArg (fun f => f.hom (1 : ℚ)) h1
  simp at h2
  exact absurd h2 (one_ne_zero (α := ℚ))

/-- Whiskering in the one-object bicategory of `ModuleCat ℚ` is additive. -/
theorem whiskeringAdditive_monoidalSingleObj_rat :
    Bicategory.WhiskeringAdditive (MonoidalSingleObj (ModuleCat.{0} ℚ)) :=
  inferInstance

/-- Whiskering is not additive in the one-object bicategory of the endofunctors of `ModuleCat ℚ`
under composition: whiskering on the right by the constant functor at `ℚ` sends every natural
transformation to the identity. -/
theorem not_whiskeringAdditive_endofunctor_rat :
    letI : MonoidalCategory (ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ) := endofunctorMonoidalCategory _
    ¬ Bicategory.WhiskeringAdditive (MonoidalSingleObj (ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ)) := by
  let _ : MonoidalCategory (ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ) := endofunctorMonoidalCategory _
  intro h
  have h1 := h.add_whiskerRight (a := MonoidalSingleObj.star _) (b := MonoidalSingleObj.star _)
    (c := MonoidalSingleObj.star _) (f := 𝟭 (ModuleCat.{0} ℚ)) (g := 𝟭 (ModuleCat.{0} ℚ))
    (𝟙 (𝟭 (ModuleCat.{0} ℚ))) (𝟙 (𝟭 (ModuleCat.{0} ℚ)))
    ((Functor.const (ModuleCat.{0} ℚ)).obj (𝟙_ (ModuleCat.{0} ℚ)))
  have h2 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) + 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) :=
    congrArg (fun t : NatTrans _ _ => t.app (𝟙_ (ModuleCat.{0} ℚ))) h1
  exact id_unit_ne_zero (left_eq_add.mp h2)

end Rational

section RationalBicategory

open Bicategory

/-- In the additive completion of the one-object bicategory of `ModuleCat ℚ`, the left unitor of
the identity 1-morphism has the entry `λ_ ℚ`, not `-λ_ ℚ`. -/
theorem localMat_leftUnitor_hom_id_ne_neg_rat :
    ((λ_ (𝟙 (show LocalMatObj (MonoidalSingleObj (ModuleCat.{0} ℚ)) from
        MonoidalSingleObj.star _))).hom : Mat_.Hom _ _) ((), ()) () ≠
      -(MonoidalCategory.leftUnitor (MonoidalCategory.tensorUnit (ModuleCat.{0} ℚ))).hom := by
  intro h
  exact leftUnitor_ne_neg ((localMat_leftUnitor_hom_apply_self
    (𝟙 (show LocalMatObj (MonoidalSingleObj (ModuleCat.{0} ℚ)) from MonoidalSingleObj.star _))
    ()).symm.trans h)

end RationalBicategory

section TwoObjects

open Bicategory Linearisation TwoPointZFour

/-- Whiskering is additive in the linearisation of a category: it keeps the scalars. -/
local instance whiskeringAdditive_linearisation {R : Type u} {C : Type w} [Category.{v} C]
    [CommRing R] : WhiskeringAdditive (Linearisation R C) where
  whiskerLeft_add _ _ _ _ _ := Linearisation.hom_ext rfl
  add_whiskerRight _ _ _ := Linearisation.hom_ext rfl

/-- The 1-morphism of a residue between two objects of the linearisation of `TwoPointZFour`. -/
abbrev line {a b : Linearisation (ZMod 5) TwoPointZFour} (n : ZMod 4) : a ⟶ b :=
  Linearisation.Hom.mk (shift n)

/-- The formal sum of the lines of a finite family of residues. -/
abbrev lines {a b : LocalMatObj (Linearisation (ZMod 5) TwoPointZFour)} {n : ℕ}
    (f : Fin n → ZMod 4) : a ⟶ b :=
  (⟨Fin n, fun i => line (f i)⟩ : Mat_ (LocalMat.as a ⟶ LocalMat.as b))

/-- The first object. -/
abbrev objLeft : LocalMatObj (Linearisation (ZMod 5) TwoPointZFour) :=
  (⟨TwoPointZFour.left⟩ : Linearisation (ZMod 5) TwoPointZFour)

/-- The second object. -/
abbrev objRight : LocalMatObj (Linearisation (ZMod 5) TwoPointZFour) :=
  (⟨TwoPointZFour.right⟩ : Linearisation (ZMod 5) TwoPointZFour)

/-- In the additive completion, `(1 ⊕ 2)` from the first object to the second followed by the
line `3` back is `0 ⊕ 1` at the first object. -/
theorem lines_comp_lines :
    ((matHComp (lines ![1, 2] : objLeft ⟶ objRight) (lines ![3] : objRight ⟶ objLeft)).X
          ((0 : Fin 2), (0 : Fin 1))).as = shift 0 ∧
      ((matHComp (lines ![1, 2] : objLeft ⟶ objRight) (lines ![3] : objRight ⟶ objLeft)).X
          ((1 : Fin 2), (0 : Fin 1))).as = shift 1 ∧
      (lines ![1, 2] : objLeft ⟶ objRight) ≫ (lines ![3] : objRight ⟶ objLeft) =
        matHComp (lines ![1, 2] : objLeft ⟶ objRight) (lines ![3] : objRight ⟶ objLeft) :=
  ⟨(shift_comp_shift _ _).trans (congrArg shift (by decide)),
    (shift_comp_shift _ _).trans (congrArg shift (by decide)), rfl⟩

/-- The sum `1 ⊕ 2` followed by the sum `3 ⊕ 1` has the four summands `0`, `1`, `2` and `3`:
each line of the first sum is followed by each line of the second. -/
theorem forall_residue_exists_lines_comp_lines (r : ZMod 4) :
    ∃ x, ((matHComp (lines ![1, 2] : objLeft ⟶ objRight)
      (lines ![3, 1] : objRight ⟶ objLeft)).X x).as = shift r := by
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 × Fin 2, ![1, 2] x.1 + ![3, 1] x.2 = r := by revert r; decide
  exact ⟨x, (shift_comp_shift _ _).trans (congrArg shift hx)⟩

/-- In the composite of `1 ⊕ 2` and `3 ⊕ 1` the pair `(0, 1)` names the first line of the first
sum followed by the second line of the second sum, the line `2`; the pair `(1, 0)` names the
line `1`. -/
theorem lines_comp_lines_pair :
    ((matHComp (lines ![1, 2] : objLeft ⟶ objRight) (lines ![3, 1] : objRight ⟶ objLeft)).X
          ((0 : Fin 2), (1 : Fin 2))).as = shift 2 ∧
      ((matHComp (lines ![1, 2] : objLeft ⟶ objRight) (lines ![3, 1] : objRight ⟶ objLeft)).X
          ((1 : Fin 2), (0 : Fin 2))).as = shift 1 :=
  ⟨(shift_comp_shift _ _).trans (congrArg shift (by decide)),
    (shift_comp_shift _ _).trans (congrArg shift (by decide))⟩

/-- Left and right composites with the identity 1-morphism keep the number of summands. -/
theorem card_matId_matHComp_lines :
    Fintype.card (matHComp (matId (LocalMat.as objLeft))
        (lines ![1, 2] : objLeft ⟶ objRight)).ι = 2 ∧
      Fintype.card (matHComp (lines ![1, 2] : objLeft ⟶ objRight)
        (matId (LocalMat.as objRight))).ι = 2 :=
  ⟨rfl, rfl⟩

/-- The identity 1-morphism of the first object is the line `0`. -/
theorem id_objLeft_X (u : Unit) : ((𝟙 objLeft : objLeft ⟶ objLeft).X u).as = shift 0 :=
  rfl

/-- The matrix with a given array of scalars between two sums of copies of one line. -/
abbrev scalars {a b : LocalMatObj (Linearisation (ZMod 5) TwoPointZFour)} {n m : ℕ} (r : ZMod 4)
    (A : Fin n → Fin m → ZMod 5) :
    (lines (a := a) (b := b) fun _ : Fin n => r) ⟶ lines fun _ : Fin m => r :=
  fun i j => ⟨A i j, Or.inr rfl⟩

/-- An entry of the product of two matrices of scalars is summed over the middle index, the
source index first. -/
theorem scalar_scalars_comp {n m l : ℕ} (r : ZMod 4) (A : Fin n → Fin m → ZMod 5)
    (A' : Fin m → Fin l → ZMod 5) (i : Fin n) (k : Fin l) :
    scalar ((scalars (a := objLeft) (b := objRight) r A ≫
      scalars r A' : Mat_.Hom _ _) i k) = ∑ j, A i j * A' j k := by
  rw [Mat_.comp_apply]
  exact map_sum (AddSubgroup.subtype _) _ _

/-- The upper left entry of `(1 2; 3 4)` times `(1 1; 0 1)` is `1`, and in the other order it
is `4`. -/
theorem scalar_scalars_comp_example :
    scalar ((scalars (a := objLeft) (b := objRight) 1 ![![1, 2], ![3, 4]] ≫
        scalars 1 ![![1, 1], ![0, 1]] : Mat_.Hom _ _) (0 : Fin 2) (0 : Fin 2)) = 1 ∧
      scalar ((scalars (a := objLeft) (b := objRight) 1 ![![1, 1], ![0, 1]] ≫
        scalars 1 ![![1, 2], ![3, 4]] : Mat_.Hom _ _) (0 : Fin 2) (0 : Fin 2)) = 4 :=
  ⟨(scalar_scalars_comp _ _ _ _ _).trans (by decide),
    (scalar_scalars_comp _ _ _ _ _).trans (by decide)⟩

/-- The entry at `((i, j), (i', j'))` of the horizontal composite of two matrices of scalars, one
from the first object to the second and one back, is the product of the entries at `(i, i')`
and at `(j, j')`. -/
theorem scalar_scalars_hcomp {n n' m m' : ℕ} (r s : ZMod 4) (A : Fin n → Fin n' → ZMod 5)
    (A' : Fin m → Fin m' → ZMod 5) (x : Fin n × Fin m) (y : Fin n' × Fin m') :
    scalar ((scalars (a := objLeft) (b := objRight) r A ▷ lines (fun _ : Fin m => s) ≫
        lines (fun _ : Fin n' => r) ◁ scalars (a := objRight) (b := objLeft) s A' :
          Mat_.Hom _ _) x y) = A x.1 y.1 * A' x.2 y.2 :=
  congrArg scalar (localMat_hcomp_apply (scalars (a := objLeft) (b := objRight) r A)
    (scalars (a := objRight) (b := objLeft) s A') x y)

/-- Whiskering a matrix on the left by one line keeps its scalars: whiskering is the identity on
scalars. -/
theorem scalar_line_whiskerLeft {m m' : ℕ} (r s : ZMod 4) (A : Fin m → Fin m' → ZMod 5)
    (j : Fin m) (j' : Fin m') :
    scalar (((lines (fun _ : Fin 1 => r) : objLeft ⟶ objRight) ◁
        scalars (a := objRight) (b := objLeft) s A : Mat_.Hom _ _)
      ((0 : Fin 1), j) ((0 : Fin 1), j')) = A j j' := by
  refine (congrArg scalar (localMat_whiskerLeft_apply
    (lines (fun _ : Fin 1 => r) : objLeft ⟶ objRight)
    (scalars (a := objRight) (b := objLeft) s A) ((0 : Fin 1), j) ((0 : Fin 1), j'))).trans ?_
  rw [Mat_.id_apply_self]
  exact one_mul _

/-- Whiskering a matrix on the right by one line keeps its scalars. -/
theorem scalar_whiskerRight_line {n n' : ℕ} (r s : ZMod 4) (A : Fin n → Fin n' → ZMod 5)
    (i : Fin n) (i' : Fin n') :
    scalar ((scalars (a := objLeft) (b := objRight) r A ▷
        (lines (fun _ : Fin 1 => s) : objRight ⟶ objLeft) : Mat_.Hom _ _)
      (i, (0 : Fin 1)) (i', (0 : Fin 1))) = A i i' := by
  refine (congrArg scalar (localMat_whiskerRight_apply
    (scalars (a := objLeft) (b := objRight) r A)
    (lines (fun _ : Fin 1 => s) : objRight ⟶ objLeft) (i, (0 : Fin 1)) (i', (0 : Fin 1)))).trans ?_
  rw [Mat_.id_apply_self]
  exact mul_one _

/-- The associator of three sums of lines has the scalar `1` between corresponding triples of
indices, whatever the numbers of lines. -/
theorem scalar_associator_lines {n m k : ℕ} (r s t : ZMod 4) (i : Fin n) (j : Fin m) (l : Fin k) :
    scalar (((α_ (lines (fun _ : Fin n => r) : objLeft ⟶ objRight)
        (lines (fun _ : Fin m => s) : objRight ⟶ objLeft)
        (lines (fun _ : Fin k => t) : objLeft ⟶ objRight)).hom : Mat_.Hom _ _)
      ((i, j), l) (i, j, l)) = 1 :=
  congrArg scalar (localMat_associator_hom_apply_self
    (lines (fun _ : Fin n => r) : objLeft ⟶ objRight)
    (lines (fun _ : Fin m => s) : objRight ⟶ objLeft)
    (lines (fun _ : Fin k => t) : objLeft ⟶ objRight) i j l)

/-- In the additive completion of the linearisation of the orbit category of `ℤ/2`, every
1-morphism from the point to the free orbit is the empty sum, as there is no map in that
direction. -/
theorem isEmpty_ι_point_free
    (F : (show LocalMatObj (Linearisation (ZMod 5) OrbitZ2) from
        (⟨OrbitZ2.point⟩ : Linearisation (ZMod 5) OrbitZ2)) ⟶
      (show LocalMatObj (Linearisation (ZMod 5) OrbitZ2) from
        (⟨OrbitZ2.free⟩ : Linearisation (ZMod 5) OrbitZ2))) :
    IsEmpty F.ι :=
  ⟨fun i => Empty.elim (F.X i).as⟩

end TwoObjects

section Ordinary

open Limits

/-- The additive completion has finite biproducts, and so a zero object. -/
theorem additiveCompletion_hasFiniteBiproducts (A : Type u) [Category.{v} A] [Preadditive A] :
    HasFiniteBiproducts (AdditiveCompletion A) ∧ HasZeroObject (AdditiveCompletion A) :=
  ⟨inferInstance, inferInstance⟩

/-- Including a category in its additive completion is fully faithful and additive, and every
object of the completion is a finite direct sum of objects in the image. -/
theorem additiveCompletion_embedding (A : Type u) [Category.{v} A] [Preadditive A] :
    (Mat_.embedding A).Faithful ∧ (Mat_.embedding A).Full ∧ (Mat_.embedding A).Additive ∧
      ∀ M : AdditiveCompletion A,
        Nonempty (M ≅ ⨁ fun i => (Mat_.embedding A).obj (M.X i)) :=
  ⟨inferInstance, inferInstance, inferInstance, fun M => ⟨M.isoBiproductEmbedding⟩⟩

/-- The preadditive category with no objects, in `Type 1`. -/
abbrev NoPoint : Type 1 :=
  InducedCategory (SingleObj ℤ) (fun x : PEmpty.{2} => x.elim)

/-- The additive completion of the category with no objects has an object, the empty family. -/
theorem additiveCompletion_noPoint_nonempty : Nonempty (AdditiveCompletion NoPoint) :=
  ⟨⟨PEmpty, fun x => x.elim⟩⟩

/-- The integers as a category with one object, whose only object is a point of `Type 1`. -/
abbrev IntPoint : Type 1 :=
  InducedCategory (SingleObj ℤ) (fun _ : PUnit.{2} => SingleObj.star ℤ)

/-- The category with one object whose endomorphisms are the integers has no zero object, and its
additive completion has one. -/
theorem additiveCompletion_intPoint_hasZeroObject :
    ¬ HasZeroObject IntPoint ∧ HasZeroObject (AdditiveCompletion IntPoint) := by
  refine ⟨fun h => ?_, inferInstance⟩
  obtain ⟨X, hX⟩ := h
  have h01 : (0 : X ⟶ X) = 𝟙 X := hX.eq_of_src _ _
  exact absurd (show (0 : ℤ) = 1 from congrArg InducedCategory.Hom.hom h01) (by decide)

/-- In the additive completion of the one-object category of the integers two endomorphisms of
one object need not commute: at the pair of two copies of the object they are the two-by-two
integer matrices. -/
theorem additiveCompletion_intPoint_noncommutative :
    ∃ X : AdditiveCompletion IntPoint, ∃ f g : X ⟶ X, f ≫ g ≠ g ≫ f := by
  let X : Mat_ IntPoint := ⟨Fin 2, fun _ => PUnit.unit⟩
  let f : X ⟶ X := fun (i j : Fin 2) => ⟨if i = 0 ∧ j = 1 then (1 : ℤ) else (0 : ℤ)⟩
  let g : X ⟶ X := fun (i j : Fin 2) => ⟨if i = 1 ∧ j = 0 then (1 : ℤ) else (0 : ℤ)⟩
  refine ⟨X, f, g, fun h => ?_⟩
  have h00 := congrArg InducedCategory.Hom.hom (congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2))
  rw [Mat_.comp_apply, Mat_.comp_apply] at h00
  simp [f, g, X, SingleObj.comp_as_mul, Fin.sum_univ_two] at h00
  exact absurd (show (0 : ℤ) * 0 + 1 * 1 = 0 * 0 + 0 * 0 from h00) (by decide)

/-- The additive completion of a preadditive category is its additive closure, the category of
formal direct sums and matrices. -/
theorem additiveCompletion_eq_additiveClosure (A : Type u) [Category.{v} A] [Preadditive A] :
    AdditiveCompletion A = AdditiveClosure A :=
  rfl

end Ordinary

end CompletionSanity

import Canon.Lemmas.CategoryTheory.Monoidal.IdempotentObject
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# The join of two idempotent objects

In a braided triangulated category with exact tensor product let `a : 𝟙 ⟶ A` and `b : 𝟙 ⟶ B` be
idempotent objects, for instance the structure sheaves of two quasi-compact opens pushed forward.
Then `A ⊗ B` is idempotent, and so is the fibre `E` of the difference of the two maps
`A ⊞ B ⟶ A ⊗ B`: it plays the role of the structure sheaf of the union, with a Mayer–Vietoris
triangle by construction (compare Balmer–Favi, Theorem 3.14).  No category of sheaves on the
union is needed.

## Main results

* `CategoryTheory.Triangulated.exists_idempotentJoin`: the join.
* `CategoryTheory.Triangulated.exists_glue_of_idempotentJoin`: maps to the join glue.
-/

universe v u

open CategoryTheory Limits Pretriangulated MonoidalCategory
open scoped ZeroObject MonObj

namespace CategoryTheory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a braided category whiskering on the left and on the right are invertible together. -/
lemma isIso_whiskerLeft_of_whiskerRight [BraidedCategory C] {Y Z : C} (f : Y ⟶ Z) (X : C)
    [IsIso (f ▷ X)] : IsIso (X ◁ f) := by
  have h : X ◁ f = (β_ X Y).hom ≫ f ▷ X ≫ (β_ X Z).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

variable {A B E X : C} {a : 𝟙_ C ⟶ A} {b : 𝟙_ C ⟶ B} {e : 𝟙_ C ⟶ E}

/-- Being local for `e` passes from `A` to the objects that are local for `a`. -/
lemma isIso_whiskerRight_trans (hA : IsIso (e ▷ A)) (hX : IsIso (a ▷ X)) : IsIso (e ▷ X) := by
  refine isIso_whiskerRight_of_retract (X := X) (Z := A ⊗ X)
    (Retract.ofIso ((λ_ X).symm ≪≫ asIso (a ▷ X))) ?_
  rw [whiskerRight_tensor]
  infer_instance

/-- An object that is local for `a` and for `b` is local for their product. -/
lemma isIso_whiskerRight_prod (hX : IsIso (a ▷ X)) (hX' : IsIso (b ▷ X)) :
    IsIso ((a ≫ (ρ_ A).inv ≫ A ◁ b) ▷ X) := by
  have h : (A ◁ b) ▷ X = (α_ A (𝟙_ C) X).hom ≫ A ◁ (b ▷ X) ≫ (α_ A B X).inv := by simp
  rw [comp_whiskerRight, comp_whiskerRight, h]
  infer_instance

/-- The product of two idempotent objects is idempotent. -/
theorem IsIdempotentObject.prod [BraidedCategory C] (ha : IsIdempotentObject a)
    (hb : IsIdempotentObject b) : IsIdempotentObject (a ≫ (ρ_ A).inv ≫ A ◁ b) := by
  have h₁ : IsIso (a ▷ (A ⊗ B)) := ha.isIso_whiskerRight_tensor B
  have h₂ : IsIso (b ▷ (A ⊗ B)) :=
    isIso_whiskerRight_of_retract (Retract.ofIso (β_ A B)) (hb.isIso_whiskerRight_tensor A)
  have h := isIso_whiskerRight_prod h₁ h₂
  exact ⟨h, isIso_whiskerLeft_of_whiskerRight _ _⟩

/-- A map of idempotent objects under the unit respects their multiplications. -/
lemma IsIdempotentObject.isMonHom [MonObj E] [MonObj A] (he : IsIdempotentObject η[E]) (r : E ⟶ A)
    (hr : η[E] ≫ r = η[A]) : IsMonHom r where
  one_hom := hr
  mul_hom := by
    have := he.1
    rw [← cancel_epi (η[E] ▷ E), MonObj.one_mul_assoc, tensorHom_def, Category.assoc,
      ← comp_whiskerRight_assoc, hr, ← whisker_exchange_assoc, MonObj.one_mul,
      leftUnitor_naturality]

end MonoidalCategory

namespace Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a distinguished triangle whose middle term is the sum of `Y₁` and `Y₂`, if the third term
is `Y₂` then the first one is `Y₁`. -/
lemma isIso_comp_of_isIso_comp {X Y Z Y₁ Y₂ : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (j : Y₁ ⟶ Y) (i : Y₂ ⟶ Y) (p : Y ⟶ Y₁) (q : Y ⟶ Y₂)
    (hjp : j ≫ p = 𝟙 Y₁) (hip : i ≫ p = 0) (htot : p ≫ j + q ≫ i = 𝟙 _)
    [IsIso (i ≫ g)] : IsIso (f ≫ p) := by
  have hg : Epi g := epi_of_epi i g
  have : Mono f := Triangle.mono₁ _ hT (Triangle.mor₃_eq_zero_of_epi₂ _ hT hg)
  obtain ⟨w, hw⟩ : ∃ w : Y₁ ⟶ X, j - j ≫ g ≫ inv (i ≫ g) ≫ i = w ≫ f :=
    Triangle.coyoneda_exact₂ _ hT (j - j ≫ g ≫ inv (i ≫ g) ≫ i) (by
      change (j - j ≫ g ≫ inv (i ≫ g) ≫ i) ≫ g = 0
      simp [Preadditive.sub_comp])
  have hw' : w ≫ f ≫ p = 𝟙 Y₁ := by
    rw [← Category.assoc, ← hw, Preadditive.sub_comp, hjp]
    simp [hip]
  have : IsSplitEpi (f ≫ p) := IsSplitEpi.mk' ⟨w, hw'⟩
  have : Mono (f ≫ p) := Preadditive.mono_of_cancel_zero _ fun {W} x hx => by
    rw [← cancel_mono f, zero_comp]
    have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hy : x ≫ f = (x ≫ f ≫ q) ≫ i := by
      conv_lhs => rw [← Category.comp_id f, ← htot]
      simp [Preadditive.comp_add, reassoc_of% hx]
    have h0 : (x ≫ f ≫ q) ≫ i ≫ g = 0 := by
      rw [← Category.assoc, ← hy, Category.assoc, hfg, comp_zero]
    rw [hy, (cancel_mono (i ≫ g)).1 (h0.trans zero_comp.symm), zero_comp]
  exact isIso_of_mono_of_isSplitEpi _

variable [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated]

/-- **The join of two idempotent objects.** -/
theorem exists_idempotentJoin {A B : C} {a : 𝟙_ C ⟶ A} {b : 𝟙_ C ⟶ B}
    (ha : IsIdempotentObject a) (hb : IsIdempotentObject b) :
    ∃ (E : C) (e : 𝟙_ C ⟶ E) (r : E ⟶ A) (s : E ⟶ B) (δ : A ⊗ B ⟶ E⟦(1 : ℤ)⟧),
      IsIdempotentObject e ∧ e ≫ r = a ∧ e ≫ s = b ∧ IsIso (e ▷ A) ∧ IsIso (e ▷ B) ∧
        Triangle.mk (biprod.lift r s)
          (biprod.desc ((ρ_ A).inv ≫ A ◁ b) (-((λ_ B).inv ≫ a ▷ B))) δ ∈ distTriang C := by
  let α : A ⟶ A ⊗ B := (ρ_ A).inv ≫ A ◁ b
  let β : B ⟶ A ⊗ B := (λ_ B).inv ≫ a ▷ B
  obtain ⟨E, l, δ, hT⟩ := distinguished_cocone_triangle₁ (biprod.desc α (-β))
  have hab : a ≫ α = b ≫ β := by
    simp only [α, β]
    rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, ← whisker_exchange,
      unitors_inv_equal]
  obtain ⟨e, he⟩ : ∃ e : 𝟙_ C ⟶ E, biprod.lift a b = e ≫ l :=
    Triangle.coyoneda_exact₂ _ hT (biprod.lift a b) (by
      change biprod.lift a b ≫ biprod.desc α (-β) = 0
      rw [biprod.lift_desc, hab, Preadditive.comp_neg, add_neg_cancel])
  have h₁ : e ≫ l ≫ biprod.fst = a := by rw [← Category.assoc, ← he, biprod.lift_fst]
  have h₂ : e ≫ l ≫ biprod.snd = b := by rw [← Category.assoc, ← he, biprod.lift_snd]
  -- after tensoring with a factor the projection to it is invertible
  have hA : IsIso (e ▷ A) := by
    let F := tensorRight A
    have hB : IsIso (β ▷ A) := by
      have : IsIso ((a ▷ B) ▷ A) := by
        have : IsIso (a ▷ (B ⊗ A)) :=
          isIso_whiskerRight_of_retract (Retract.ofIso (β_ B A)) (ha.isIso_whiskerRight_tensor B)
        have h : (a ▷ B) ▷ A = (α_ _ B A).hom ≫ a ▷ (B ⊗ A) ≫ (α_ A B A).inv := by simp
        rw [h]
        infer_instance
      simp only [β, comp_whiskerRight]
      infer_instance
    have : IsIso (F.map (biprod.inr : B ⟶ A ⊞ B) ≫ F.map (biprod.desc α (-β))) := by
      rw [← F.map_comp, biprod.inr_desc, F.map_neg]
      have : IsIso (F.map β) := hB
      exact ⟨-inv (F.map β), by simp, by simp⟩
    have := isIso_comp_of_isIso_comp (f := F.map l) (g := F.map (biprod.desc α (-β)))
      (F.map_distinguished _ hT) (F.map biprod.inl)
      (F.map biprod.inr) (F.map biprod.fst) (F.map biprod.snd)
      (by rw [← F.map_comp, biprod.inl_fst, F.map_id])
      (by rw [← F.map_comp, biprod.inr_fst, F.map_zero])
      (by
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id])
    have h : IsIso (e ▷ A ≫ F.map l ≫ F.map biprod.fst) := by
      change IsIso (e ▷ A ≫ l ▷ A ≫ (biprod.fst : A ⊞ B ⟶ A) ▷ A)
      rw [← comp_whiskerRight, ← comp_whiskerRight, h₁]
      exact ha.1
    exact IsIso.of_isIso_comp_right (e ▷ A) (F.map l ≫ F.map biprod.fst)
  have hB : IsIso (e ▷ B) := by
    let F := tensorRight B
    have hα : IsIso (α ▷ B) := by
      have : IsIso ((A ◁ b) ▷ B) := by
        have := hb.1
        have h : (A ◁ b) ▷ B = (α_ A _ B).hom ≫ A ◁ (b ▷ B) ≫ (α_ A B B).inv := by simp
        rw [h]
        infer_instance
      simp only [α, comp_whiskerRight]
      infer_instance
    have : IsIso (F.map (biprod.inl : A ⟶ A ⊞ B) ≫ F.map (biprod.desc α (-β))) := by
      rw [← F.map_comp, biprod.inl_desc]
      exact hα
    have := isIso_comp_of_isIso_comp (f := F.map l) (g := F.map (biprod.desc α (-β)))
      (F.map_distinguished _ hT) (F.map biprod.inr)
      (F.map biprod.inl) (F.map biprod.snd) (F.map biprod.fst)
      (by rw [← F.map_comp, biprod.inr_snd, F.map_id])
      (by rw [← F.map_comp, biprod.inl_snd, F.map_zero])
      (by
        rw [add_comm, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id])
    have h : IsIso (e ▷ B ≫ F.map l ≫ F.map biprod.snd) := by
      change IsIso (e ▷ B ≫ l ▷ B ≫ (biprod.snd : A ⊞ B ⟶ B) ▷ B)
      rw [← comp_whiskerRight, ← comp_whiskerRight, h₂]
      exact hb.1
    exact IsIso.of_isIso_comp_right (e ▷ B) (F.map l ≫ F.map biprod.snd)
  -- the fibre of `e` is killed by both factors, hence by the join
  have hE : IsIso (e ▷ E) := by
    obtain ⟨K, f, g, hK⟩ := distinguished_cocone_triangle e
    have key : ∀ X, IsZero (K ⊗ X) ↔ IsIso (e ▷ X) := fun X =>
      Triangle.isZero₃_iff_isIso₁ _ ((tensorRight X).map_distinguished _ hK)
    have hAB : IsIso (e ▷ (A ⊗ B)) := by
      rw [whiskerRight_tensor]
      infer_instance
    refine (key E).1 (Triangle.isZero₁_of_isZero₂₃ _ ((tensorLeft K).map_distinguished _ hT) ?_
      ((key _).2 hAB))
    have hbi := (tensorLeft K).map_distinguished _ (binaryBiproductTriangle_distinguished A B)
    exact Triangle.isZero₂_of_isZero₁₃
      ((tensorLeft K).mapTriangle.obj (binaryBiproductTriangle A B)) hbi ((key A).2 hA) ((key B).2 hB)
  refine ⟨E, e, l ≫ biprod.fst, l ≫ biprod.snd, δ,
    ⟨hE, isIso_whiskerLeft_of_whiskerRight e E⟩, h₁, h₂, hA, hB, ?_⟩
  rw [show biprod.lift (l ≫ biprod.fst) (l ≫ biprod.snd) = l by ext <;> simp]
  exact hT

omit [BraidedCategory C] [∀ M : C, (tensorRight M).CommShift ℤ]
  [∀ M : C, (tensorRight M).IsTriangulated] in
/-- Two maps that agree in the product glue to a map to the join. -/
theorem exists_glue_of_idempotentJoin {A B E : C} {a : 𝟙_ C ⟶ A} {b : 𝟙_ C ⟶ B} {r : E ⟶ A}
    {s : E ⟶ B} {δ : A ⊗ B ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (biprod.lift r s)
      (biprod.desc ((ρ_ A).inv ≫ A ◁ b) (-((λ_ B).inv ≫ a ▷ B))) δ ∈ distTriang C)
    {Z : C} (P : C) (y : Z ⟶ P ⊗ A) (u : Z ⟶ P ⊗ B)
    (h : y ≫ P ◁ ((ρ_ A).inv ≫ A ◁ b) = u ≫ P ◁ ((λ_ B).inv ≫ a ▷ B)) :
    ∃ z : Z ⟶ P ⊗ E, z ≫ P ◁ r = y ∧ z ≫ P ◁ s = u := by
  obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₂ _ ((tensorLeft P).map_distinguished _ hT)
    (y ≫ P ◁ biprod.inl + u ≫ P ◁ biprod.inr) (by
      let α := (ρ_ A).inv ≫ A ◁ b
      let β : B ⟶ A ⊗ B := (λ_ B).inv ≫ a ▷ B
      change (y ≫ P ◁ biprod.inl + u ≫ P ◁ biprod.inr) ≫ P ◁ biprod.desc α (-β) = (0 : Z ⟶ P ⊗ (A ⊗ B))
      rw [Preadditive.add_comp, Category.assoc, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, biprod.inl_desc,
        biprod.inr_desc, show P ◁ (-((λ_ B).inv ≫ a ▷ B)) = -(P ◁ ((λ_ B).inv ≫ a ▷ B)) from
          (tensorLeft P).map_neg, Preadditive.comp_neg, h, add_neg_cancel])
  obtain ⟨z, hz⟩ : ∃ z : Z ⟶ P ⊗ E,
      z ≫ P ◁ biprod.lift r s = y ≫ P ◁ biprod.inl + u ≫ P ◁ biprod.inr := ⟨z, hz.symm⟩
  have h0 : ∀ {X Y : C}, P ◁ (0 : X ⟶ Y) = 0 := fun {X Y} => (tensorLeft P).map_zero X Y
  refine ⟨z, ?_, ?_⟩
  · simpa [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h0] using
      congrArg (· ≫ P ◁ (biprod.fst : A ⊞ B ⟶ A)) hz
  · simpa [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h0] using
      congrArg (· ≫ P ◁ (biprod.snd : A ⊞ B ⟶ B)) hz

end Triangulated

end CategoryTheory

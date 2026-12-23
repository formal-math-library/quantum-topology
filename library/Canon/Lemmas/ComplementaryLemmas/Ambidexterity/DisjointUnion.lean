import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Integration along a finite disjoint union

Let `L ⊣ F` and `F ⊣ L` be adjunctions in a bicategory such that the unit `𝟙 ⟶ L F` followed by the
counit `L F ⟶ 𝟙` is the identity. Let `I s` be a finite family of 1-morphisms with `F (I s) ≅ 𝟙`. If
the `I s` are jointly faithful and orthogonal, then `L` is the direct sum of the `I s`, and the
integral `c ⟶ c F L ⟶ d F L ⟶ d` of a 2-morphism `c F ⟶ d F` is the sum of its values `c ≅ c F (I s)
⟶ d F (I s) ≅ d`.

## Main results

* `ComplementaryLemmas.integral_eq_sum_of_components`: the integral is the sum of the values.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B] {a b T : B} {L : a ⟶ b} {F : b ⟶ a}

/-- The component `I ⟶ L` of `L ⊣ F` at a 1-morphism `I` with `F I ≅ 𝟙`. -/
def summandIncl (A : L ⊣ F) {I : a ⟶ b} (k : F ≫ I ≅ 𝟙 b) : I ⟶ L :=
  𝟙 _ ⊗≫ A.unit ▷ I ⊗≫ L ◁ k.hom ⊗≫ 𝟙 _

/-- The component `L ⟶ I` of a 2-morphism `L F ⟶ 𝟙` at a 1-morphism `I` with `F I ≅ 𝟙`. -/
def summandProj (ν : L ≫ F ⟶ 𝟙 a) {I : a ⟶ b} (k : F ≫ I ≅ 𝟙 b) : L ⟶ I :=
  𝟙 _ ⊗≫ L ◁ k.inv ⊗≫ ν ▷ I ⊗≫ 𝟙 _

variable (A : L ⊣ F) (A' : F ⊣ L) {I : a ⟶ b} (k : F ≫ I ≅ 𝟙 b)

/-- The component `I ⟶ L` followed by the component `L ⟶ I` is the identity. -/
theorem summandIncl_proj {ν : L ≫ F ⟶ 𝟙 a} (h : A.unit ≫ ν = 𝟙 _) :
    summandIncl A k ≫ summandProj ν k = 𝟙 I := by
  calc _ = 𝟙 _ ⊗≫ A.unit ▷ I ⊗≫ L ◁ (k.hom ≫ k.inv) ⊗≫ ν ▷ I ⊗≫ 𝟙 _ := by
        dsimp only [summandIncl, summandProj]
        bicategory
    _ = 𝟙 _ ⊗≫ (A.unit ≫ ν) ▷ I ⊗≫ 𝟙 _ := by
        rw [k.hom_inv_id]
        bicategory
    _ = _ := by
        rw [h]
        bicategory

/-- The unit of `F ⊣ L` followed by the component at `I` is `𝟙 ≅ F I`. -/
theorem unit_summandProj : A'.unit ≫ F ◁ summandProj A'.counit k = k.inv := by
  calc _ = 𝟙 _ ⊗≫ (A'.unit ▷ 𝟙 b ≫ (F ≫ L) ◁ k.inv) ⊗≫ F ◁ A'.counit ▷ I ⊗≫ 𝟙 _ := by
        dsimp only [summandProj]
        bicategory
    _ = k.inv ⊗≫ (leftZigzag A'.unit A'.counit) ▷ I ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        dsimp only [leftZigzag]
        bicategory
    _ = _ := by
        rw [A'.left_triangle]
        bicategory

/-- The component at `I` followed by the counit of `L ⊣ F` is `F I ≅ 𝟙`. -/
theorem summandIncl_counit : F ◁ summandIncl A k ≫ A.counit = k.hom := by
  calc _ = 𝟙 _ ⊗≫ F ◁ A.unit ▷ I ⊗≫ ((F ≫ L) ◁ k.hom ≫ A.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
        dsimp only [summandIncl]
        bicategory
    _ = 𝟙 _ ⊗≫ (rightZigzag A.unit A.counit) ▷ I ⊗≫ k.hom := by
        rw [whisker_exchange]
        dsimp only [rightZigzag]
        bicategory
    _ = _ := by
        rw [A.right_triangle]
        bicategory

/-- The identity of `c F` has the identity of `c` as its value at `I`. -/
theorem value_id (c : T ⟶ b) : (ρ_ c).inv ≫ c ◁ k.inv ≫ (α_ c F I).inv ≫ 𝟙 (c ≫ F) ▷ I ≫
    (α_ c F I).hom ≫ c ◁ k.hom ≫ (ρ_ c).hom = 𝟙 c := by
  simp

/-- Two 2-morphisms out of `e L` agree if they agree on the components `e I s`, provided that
2-morphisms into `a` are determined by their composites with the `I s`. -/
theorem ext_summandIncl {ι : Type*} {I : ι → (a ⟶ b)} (k : ∀ s, F ≫ I s ≅ 𝟙 b) {e : T ⟶ a}
    {w : T ⟶ b} (hI : ∀ (α β : e ⟶ w ≫ F), (∀ s, α ▷ I s = β ▷ I s) → α = β) {g g' : e ≫ L ⟶ w}
    (h : ∀ s, e ◁ summandIncl A (k s) ≫ g = e ◁ summandIncl A (k s) ≫ g') : g = g' := by
  have key (g : e ≫ L ⟶ w) (s : ι) : (A.homEquiv₂ g) ▷ I s =
      (e ◁ summandIncl A (k s) ≫ g) ≫ (ρ_ w).inv ≫ w ◁ (k s).inv ≫ (α_ w F (I s)).inv := by
    calc _ = 𝟙 _ ⊗≫ e ◁ A.unit ▷ I s ⊗≫ g ▷ (F ≫ I s) ⊗≫ w ◁ ((k s).hom ≫ (k s).inv) ⊗≫ 𝟙 _ := by
          rw [Adjunction.homEquiv₂_apply, (k s).hom_inv_id]
          bicategory
      _ = 𝟙 _ ⊗≫ e ◁ A.unit ▷ I s ⊗≫ ((e ≫ L) ◁ (k s).hom ≫ g ▷ 𝟙 b) ⊗≫ w ◁ (k s).inv ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          bicategory
      _ = _ := by
          dsimp only [summandIncl]
          bicategory
  refine A.homEquiv₂.injective (hI _ _ fun s => ?_)
  rw [key, key, h]

variable [Preadditive (T ⟶ b)]

open scoped Classical in
/-- The identity of `e L` is the sum of its projections to the components `e I s`. -/
theorem sum_summandProj_incl {ι : Type*} [Fintype ι] {I : ι → (a ⟶ b)} (k : ∀ s, F ≫ I s ≅ 𝟙 b)
    (h : A.unit ≫ A'.counit = 𝟙 _) {e : T ⟶ a}
    (hI : ∀ (w : T ⟶ b) (α β : e ⟶ w ≫ F), (∀ s, α ▷ I s = β ▷ I s) → α = β)
    (h₀ : ∀ s t, s ≠ t → ∀ z : I s ⟶ I t, e ◁ z = 0) :
    ∑ s, e ◁ summandProj A'.counit (k s) ≫ e ◁ summandIncl A (k s) = 𝟙 (e ≫ L) := by
  refine ext_summandIncl A k (hI _) fun t => ?_
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single t]
  · rw [← Bicategory.whiskerLeft_comp_assoc, summandIncl_proj A _ h, whiskerLeft_id,
      Category.id_comp]
  · intro s _ hs
    rw [← Bicategory.whiskerLeft_comp_assoc, h₀ t s hs.symm, Limits.zero_comp]
  · exact fun h => absurd (Finset.mem_univ t) h

/-- If `e I J I'` is a zero object, where `J ⊣ I`, every 2-morphism `I ⟶ I'` becomes zero after
composition with `e`. -/
theorem whiskerLeft_eq_zero_of_isZero {I I' : a ⟶ b} {J : b ⟶ a} (A : J ⊣ I) {e : T ⟶ a}
    (h : Limits.IsZero ((e ≫ I) ≫ J ≫ I')) (z : I ⟶ I') : e ◁ z = 0 := by
  have hz : e ◁ z = (𝟙 _ ⊗≫ (e ≫ I) ◁ A.unit ⊗≫ (e ≫ I) ◁ J ◁ z) ≫
      (𝟙 _ ⊗≫ e ◁ A.counit ▷ I' ⊗≫ 𝟙 _) := by
    calc e ◁ z = 𝟙 _ ⊗≫ e ◁ (rightZigzag A.unit A.counit) ⊗≫ e ◁ z ⊗≫ 𝟙 _ := by
          rw [A.right_triangle]
          bicategory
      _ = 𝟙 _ ⊗≫ (e ≫ I) ◁ A.unit ⊗≫ e ◁ (A.counit ▷ I ≫ 𝟙 a ◁ z) ⊗≫ 𝟙 _ := by
          dsimp only [rightZigzag]
          bicategory
      _ = _ := by
          rw [← whisker_exchange]
          bicategory
  rw [hz, h.eq_zero_of_tgt (𝟙 _ ⊗≫ (e ≫ I) ◁ A.unit ⊗≫ (e ≫ I) ◁ J ◁ z), Limits.zero_comp]

/-- If there is at most one 2-morphism between any two 1-morphisms `T ⟶ o`, the composites `T ⟶ o ⟶
b` with a left adjoint are zero objects. -/
theorem isZero_comp_of_subsingleton {o : B} {Q : o ⟶ b} {P : b ⟶ o} (A : Q ⊣ P)
    (h : ∀ e e' : T ⟶ o, Subsingleton (e ⟶ e')) (e : T ⟶ o) : Limits.IsZero (e ≫ Q) :=
  (Limits.IsZero.iff_id_eq_zero _).2 (A.homEquiv₂.injective ((h _ _).elim _ _))

/-- **Integration along a finite disjoint union is summation**: `c ⟶ c F L ⟶ d F L ⟶ d` is the sum
of the composites `c ≅ c F I s ⟶ d F I s ≅ d`. -/
theorem integral_eq_sum_of_components {ι : Type*} [Fintype ι] {I : ι → (a ⟶ b)}
    (k : ∀ s, F ≫ I s ≅ 𝟙 b) (h : A.unit ≫ A'.counit = 𝟙 _) {c d : T ⟶ b} (u : c ≫ F ⟶ d ≫ F)
    (hI : ∀ (w : T ⟶ b) (α β : c ≫ F ⟶ w ≫ F), (∀ s, α ▷ I s = β ▷ I s) → α = β)
    (h₀ : ∀ s t, s ≠ t → ∀ z : I s ⟶ I t, (c ≫ F) ◁ z = 0) :
    (ρ_ c).inv ≫ c ◁ A'.unit ≫ (α_ _ _ _).inv ≫ u ▷ L ≫ (α_ _ _ _).hom ≫ d ◁ A.counit ≫
        (ρ_ d).hom =
      ∑ s, (ρ_ c).inv ≫ c ◁ (k s).inv ≫ (α_ _ _ _).inv ≫ u ▷ I s ≫ (α_ _ _ _).hom ≫
        d ◁ (k s).hom ≫ (ρ_ d).hom := by
  have key (s : ι) : (ρ_ c).inv ≫ c ◁ (k s).inv ≫ (α_ _ _ _).inv ≫ u ▷ I s ≫ (α_ _ _ _).hom ≫
      d ◁ (k s).hom ≫ (ρ_ d).hom = (ρ_ c).inv ≫ c ◁ A'.unit ≫ (α_ _ _ _).inv ≫
        ((c ≫ F) ◁ summandProj A'.counit (k s) ≫ (c ≫ F) ◁ summandIncl A (k s)) ≫ u ▷ L ≫
          (α_ _ _ _).hom ≫ d ◁ A.counit ≫ (ρ_ d).hom := by
    rw [← unit_summandProj A' (k s), ← summandIncl_counit A (k s), Category.assoc,
      whisker_exchange_assoc]
    simp
  rw [Finset.sum_congr rfl fun s _ => key s, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
    ← Preadditive.comp_sum, ← Preadditive.sum_comp, sum_summandProj_incl A A' k h hI h₀,
    Category.id_comp]

end ComplementaryLemmas

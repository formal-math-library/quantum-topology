import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The unit and the duals in a graded monoidal category

Let `C = ⊕_g C_g` be a decomposition of a preadditive monoidal category indexed by a group `G`, with
`C_g ⊗ C_h ⊆ C_{gh}` (`CategoryTheory.MonoidalCategory.GroupGrading`). Then the unit object lies
in `C_1`, and a right dual of an object of `C_g` lies in `C_{g⁻¹}`: both facts follow from the
compatibility with the tensor product.

## Main results

* `CategoryTheory.MonoidalCategory.GroupGrading.mem_of_isZero`: an object all of whose homogeneous
  summands of degree other than `g` vanish lies in `C_g`.
* `CategoryTheory.MonoidalCategory.GroupGrading.unit_mem`: the unit object lies in `C_1`.
* `CategoryTheory.MonoidalCategory.GroupGrading.rightDual_mem`: the right dual of an object of
  `C_g` lies in `C_{g⁻¹}`.
* `CategoryTheory.MonoidalCategory.isZero_of_isZero_rightDual`: an object with a zero right dual
  is zero.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.MonoidalCategory

/-- In a monoidal category with a biadditive tensor product, an object whose right dual is a zero
object is a zero object. -/
theorem isZero_of_isZero_rightDual {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {X : C} [HasRightDual X] (h : IsZero Xᘁ) :
    IsZero X := by
  have hε : ε_ X Xᘁ = 0 := by
    have h1 : ε_ X Xᘁ = (𝟙 Xᘁ ▷ X) ≫ ε_ X Xᘁ := by simp
    rw [h1, h.eq_of_src (𝟙 Xᘁ) 0, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  have h2 := ExactPairing.evaluation_coevaluation X Xᘁ
  rw [hε, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at h2
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have h3 : 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
  rw [h3, ← h2, zero_comp, comp_zero]

namespace GroupGrading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C] {G : Type w} [Group G] (γ : GroupGrading G C)

/-- An object all of whose homogeneous summands of degree other than `g` vanish lies in `C_g`. -/
theorem mem_of_isZero {X : C} {s : Finset G} {Y : s → C} (hY : ∀ i : s, γ.component i (Y i))
    (e : X ≅ ⨁ Y) (g : G) (hz : ∀ i : s, (i : G) ≠ g → IsZero (Y i)) : γ.component g X := by
  have := γ.isClosedUnderIsomorphisms g
  have := γ.containsZero g
  by_cases hg : g ∈ s
  · have hπ : IsIso (biproduct.π Y ⟨g, hg⟩) :=
      ⟨⟨biproduct.ι Y ⟨g, hg⟩, biproduct.hom_ext _ _ fun i => by
        by_cases hi : i = ⟨g, hg⟩
        · subst hi; simp
        · exact (hz i fun h => hi (Subtype.ext h)).eq_of_tgt _ _, biproduct.ι_π_self _ _⟩⟩
    exact (γ.component g).prop_of_iso (e ≪≫ asIso (biproduct.π Y ⟨g, hg⟩)).symm (hY ⟨g, hg⟩)
  · refine (γ.component g).prop_of_isZero (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) e)
    exact biproduct.hom_ext _ _ fun i => (hz i fun h => hg (h ▸ i.2)).eq_of_tgt _ _

/-- An object lies in `C_g` as soon as every morphism to it from an object of another component
vanishes. -/
theorem mem_of_hom_to {X : C} (g : G)
    (h : ∀ i : G, i ≠ g → ∀ W : C, γ.component i W → ∀ u : W ⟶ X, u = 0) : γ.component g X := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  refine γ.mem_of_isZero hY e g fun i hi => (IsZero.iff_id_eq_zero _).2 ?_
  have h0 : biproduct.ι Y i = 0 := by
    simpa using h i hi (Y i) (hY i) (biproduct.ι Y i ≫ e.inv) =≫ e.hom
  rw [← biproduct.ι_π_self Y i, h0, zero_comp]

/-- The unit object of a graded monoidal category lies in the component of the identity. -/
theorem unit_mem : γ.component 1 (𝟙_ C) := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct (𝟙_ C)
  refine γ.mem_of_hom_to 1 fun i hi W hW u => ?_
  have hk (k : s) : u ▷ Y k = 0 := by
    have h0 := γ.hom_eq_zero (g := i * k) (h := k) (by simpa using hi) (γ.tensor_mem hW (hY k))
      (hY k) (u ▷ Y k ≫ (λ_ (Y k)).hom)
    exact (cancel_mono (λ_ (Y k)).hom).1 (by rw [h0, zero_comp])
  have htot : 𝟙 (𝟙_ C) = ∑ k, (e.hom ≫ biproduct.π Y k) ≫ (biproduct.ι Y k ≫ e.inv) := by
    have h1 : 𝟙 (𝟙_ C) = e.hom ≫ 𝟙 (⨁ Y) ≫ e.inv := by simp
    rw [h1, ← IsBilimit.total (biproduct.isBilimit Y), Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Category.assoc]
  have h1 : u ▷ 𝟙_ C = 0 := by
    have h2 : u ▷ 𝟙_ C = u ▷ 𝟙_ C ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C) := by simp
    rw [h2, htot, whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [whiskerLeft_comp, ← Category.assoc, ← whisker_exchange, hk k, comp_zero, zero_comp]
  have h3 : u = (ρ_ W).inv ≫ u ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by simp
  rw [h3, h1, zero_comp, comp_zero]

/-- In a graded monoidal category the right dual of an object of degree `g` has degree `g⁻¹`. -/
theorem rightDual_mem [RightRigidCategory C] {g : G} {X : C} (hX : γ.component g X) :
    γ.component g⁻¹ Xᘁ := by
  refine γ.mem_of_hom_to g⁻¹ fun i hi W hW u => ?_
  have key (f : W ⟶ 𝟙_ C ⊗ Xᘁ) : f = 0 := by
    have h0 : (tensorRightHomEquiv W X Xᘁ (𝟙_ C)).symm f = 0 :=
      γ.hom_eq_zero (g := i * g) (h := 1) (fun h => hi (eq_inv_of_mul_eq_one_left h))
        (γ.tensor_mem hW hX) γ.unit_mem _
    rw [← (tensorRightHomEquiv W X Xᘁ (𝟙_ C)).apply_symm_apply f, h0]
    simp [tensorRightHomEquiv]
  have h1 : u = (u ≫ (λ_ Xᘁ).inv) ≫ (λ_ Xᘁ).hom := by simp
  rw [h1, key (u ≫ (λ_ Xᘁ).inv), zero_comp]

end GroupGrading

end CategoryTheory.MonoidalCategory

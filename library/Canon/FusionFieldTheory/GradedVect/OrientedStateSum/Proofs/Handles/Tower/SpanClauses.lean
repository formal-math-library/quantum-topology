/-
The steps of a tower from the cells of a slab with two circles.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutPasting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The steps from the cells of two circles

A slab of a tower meets its level in two circles, one on each side of a hole. The colours of the
two circles act on the label of the slice by pairs of elements of the group, and a colour of the
whole surface only sees the product round the hole. So a 1-handle whose cell lies in the span of
the pairs and is fixed by the loops of the circle it fills takes the vector of a tuple to one
multiple of the sum over its extensions. A 2-handle fixed by them, when the cells into the cut are
spanned by the loops of the other circle, either meets vanishing vectors or takes the vector of a
tuple to one multiple of that of its restriction.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_step_snoc_of_span`: **the step of a 1-handle.**
* `FusionFieldTheory.Handles.Tower.exists_step_init_of_span`: **the step of a 2-handle.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o Q₁ Q₂ : FinBimodCat k C D}
  {p : o ⟶ Q₁} {q : Q₂ ⟶ o} {b₁ : Q₁ ⟶ o} {b₂ : Q₂ ⟶ o}

/-- The vector of a surface cut in three, as a linear map of the cell of the middle part. -/
def slabLinear (gp : 𝟙 o ⟶ p ≫ b₁) (gq : b₂ ⟶ q) (d : Q₁ ⟶ Q₂) :
    (b₁ ⟶ d ≫ b₂) →ₗ[k] (𝟙 o ⟶ p ≫ d ≫ q) where
  toFun := slabVector gp gq
  map_add' x y := by simpa [Fin.sum_univ_two] using slabVector_smul_sum gp gq (1 : k) ![x, y]
  map_smul' c x := by simpa using slabVector_smul_sum gp gq c fun _ : Fin 1 => x

namespace Tower

variable {G : Type*} [Group G] [Fintype G] {j : ℕ} (τ : G → G ≃ G)
  (gp : (Fin j → G) → (𝟙 o ⟶ p ≫ b₁)) (gq : (Fin j → G) → (b₂ ⟶ q)) {d₁ d : Q₁ ⟶ Q₂}
  (M : G → G → (b₁ ⟶ b₁)) (hM : ∀ g h g' h', M g h ≫ M g' h' = M (g * g') (h * h'))
  (L : b₁ ⟶ d₁ ≫ b₂) (hcard : (Fintype.card G : k) ≠ 0) {S S' : o ⟶ o}

include hM hcard

/-- **The step of a 1-handle at two circles.** -/
theorem exists_step_snoc_of_span (γ : b₁ ⟶ d ≫ b₂) (η : d ⟶ d₁) (a : G → G → k)
    (hspan : γ ≫ η ▷ b₂ = ∑ g, ∑ h, a g h • (M g h ≫ L))
    (hfix : ∀ g, M g 1 ≫ γ ≫ η ▷ b₂ = γ ≫ η ▷ b₂)
    (e : S ≅ p ≫ d ≫ q) (e' : S' ≅ p ≫ d₁ ≫ q) (u : S ⟶ S')
    (hu : u ≫ e'.hom = e.hom ≫ p ◁ η ▷ q)
    (v : (Fin j → G) → (𝟙 o ⟶ S)) (v' : (Fin (j + 1) → G) → (𝟙 o ⟶ S'))
    (hv : ∀ z, v z ≫ e.hom = slabVector (gp z) (gq z) γ)
    (hv' : ∀ z g h, v' (Fin.snoc z (τ h g)) ≫ e'.hom = slabVector (gp z) (gq z) (M g h ≫ L)) :
    ∃ c : k, ∀ z, v z ≫ u = c • ∑ y, v' (Fin.snoc z y) := by
  have havg : (Fintype.card G : k) • (γ ≫ η ▷ b₂) =
      ∑ g, ∑ h, a g h • ∑ y, M y h ≫ L := by
    calc (Fintype.card G : k) • (γ ≫ η ▷ b₂) = ∑ g', M g' 1 ≫ γ ≫ η ▷ b₂ := by
          simp_rw [hfix]
          rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      _ = ∑ g', ∑ g, ∑ h, a g h • (M (g' * g) h ≫ L) := by
          simp_rw [hspan, Preadditive.comp_sum, Linear.comp_smul, ← Category.assoc, hM, one_mul]
      _ = ∑ g, ∑ h, a g h • ∑ g', M (g' * g) h ≫ L := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.smul_sum]
      _ = _ := Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ =>
          congrArg (a g h • ·) (Equiv.sum_comp (Equiv.mulRight g) fun y => M y h ≫ L)
  refine ⟨(Fintype.card G : k)⁻¹ * ∑ g, ∑ h, a g h, fun z => (cancel_mono e'.hom).1 ?_⟩
  have hsum : ∀ h, ∑ y, slabVector (gp z) (gq z) (M y h ≫ L) =
      (∑ y, v' (Fin.snoc z y)) ≫ e'.hom := fun h => by
    rw [Preadditive.sum_comp, ← (τ h).sum_comp fun y => v' (Fin.snoc z y) ≫ e'.hom]
    simp only [hv']
  rw [Category.assoc, comp_step η e e' u hu (hv z), Linear.smul_comp, mul_smul,
    eq_inv_smul_iff₀ hcard]
  refine ((slabLinear (k := k) (gp z) (gq z) d₁).map_smul _ _).symm.trans ?_
  rw [havg, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, map_sum, ← hsum h]
  rfl

/-- **The step of a 2-handle at two circles.** -/
theorem exists_step_init_of_span (γ : b₁ ⟶ d ≫ b₂) (η : d₁ ⟶ d) (Γ : b₁ ⟶ d ≫ b₂)
    (hspan : ∀ φ : b₁ ⟶ d ≫ b₂, ∃ a : G → k, φ = ∑ h, a h • (M 1 h ≫ Γ))
    (hfix : ∀ g, M g 1 ≫ L ≫ η ▷ b₂ = L ≫ η ▷ b₂)
    (e : S ≅ p ≫ d₁ ≫ q) (e' : S' ≅ p ≫ d ≫ q) (u : S ⟶ S')
    (hu : u ≫ e'.hom = e.hom ≫ p ◁ η ▷ q)
    (v : (Fin (j + 1) → G) → (𝟙 o ⟶ S)) (v' : (Fin j → G) → (𝟙 o ⟶ S'))
    (hv : ∀ z g h, v (Fin.snoc z (τ h g)) ≫ e.hom = slabVector (gp z) (gq z) (M g h ≫ L))
    (hv' : ∀ z h, v' z ≫ e'.hom = slabVector (gp z) (gq z) (M 1 h ≫ γ)) :
    (∀ z, v' z = 0) ∨ ∃ c : k, ∀ z, v z ≫ u = c • v' (Fin.init z) := by
  have hX : ∀ z y h, v (Fin.snoc z y) ≫ u ≫ e'.hom =
      slabVector (gp z) (gq z) (M 1 h ≫ L ≫ η ▷ b₂) := fun z y h => by
    obtain ⟨g, rfl⟩ := (τ h).surjective y
    rw [comp_step η e e' u hu (hv z g h), Category.assoc]
    conv_rhs => rw [← hfix g, ← Category.assoc, hM, one_mul, mul_one]
  have hP : ∀ φ, ∃ A : k, ∀ z s, (∀ h, slabVector (gp z) (gq z) (M 1 h ≫ φ) = s) →
      (Fintype.card G : k) • s = A • ∑ h, slabVector (gp z) (gq z) (M 1 h ≫ Γ) := fun φ => by
    obtain ⟨a, rfl⟩ := hspan φ
    refine ⟨∑ h, a h, fun z s hs => ?_⟩
    let T := slabLinear (k := k) (gp z) (gq z) d
    calc (Fintype.card G : k) • s = ∑ h', T (M 1 h' ≫ ∑ h, a h • (M 1 h ≫ Γ)) := by
          rw [← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun h _ => (hs h).symm
      _ = ∑ h', ∑ h, a h • T (M 1 (h' * h) ≫ Γ) := by
          simp_rw [Preadditive.comp_sum, Linear.comp_smul, ← Category.assoc, hM, mul_one, map_sum,
            map_smul]
      _ = _ := by
          rw [Finset.sum_comm, Finset.sum_smul]
          simp_rw [← Finset.smul_sum]
          exact Finset.sum_congr rfl fun h _ =>
            congrArg (a h • ·) (Equiv.sum_comp (Equiv.mulRight h) fun y => T (M 1 y ≫ Γ))
  obtain ⟨A, hA⟩ := hP (L ≫ η ▷ b₂)
  obtain ⟨B, hB⟩ := hP γ
  have hB' : ∀ z, (Fintype.card G : k) • (v' z ≫ e'.hom) =
      B • ∑ h, slabVector (gp z) (gq z) (M 1 h ≫ Γ) := fun z =>
    hB z _ fun h => (hv' z h).symm
  rcases eq_or_ne B 0 with rfl | hB₀
  · refine Or.inl fun z => (cancel_mono e'.hom).1 ((smul_eq_zero.1 ?_).resolve_left hcard |>.trans
      Limits.zero_comp.symm)
    rw [hB' z, zero_smul]
  · refine Or.inr ⟨A / B, fun z => (cancel_mono e'.hom).1
      (smul_right_injective (𝟙 o ⟶ p ≫ d ≫ q) hcard ?_)⟩
    have h := hA (Fin.init z) (v z ≫ u ≫ e'.hom) fun h => by
      conv_rhs => rw [← Fin.snoc_init_self z]
      exact (hX _ _ h).symm
    change (Fintype.card G : k) • ((v z ≫ u) ≫ e'.hom) = _ • ((A / B) • v' _) ≫ e'.hom
    rw [Category.assoc, h, Linear.smul_comp, smul_comm, hB', smul_smul, div_mul_cancel₀ _ hB₀]

end Tower

end FusionFieldTheory.Handles

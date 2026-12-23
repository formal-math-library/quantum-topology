import Canon.Lemmas.BraidRep.CablePlace
import Canon.Lemmas.BraidRep.PathBasis
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The idempotent of the part of a tensor power killed by placed morphisms

Let `Z` be a retract of `V^{⊗m}`, with inclusion `i` and projection `p`, and let `f` be an
endomorphism of `V ⊗ V`. The cable criterion `BraidRep.comp_cableProj_comp_cableIncl_eq_self` asks that
the idempotent complementary to `p ≫ i` be a sum of morphisms that begin with `f` placed on two
adjacent strands. This file gives that sum.

* `one_sub_mem_span_range_of_forall`: in a semisimple ring, if every `g` with `T j * g = 0` for
  all `j` has `P * g = g`, then `1 - P` is in the left ideal spanned by the `T j`.
* `exists_add_sum_placeNat_comp_eq_id`: hence, when the endomorphism ring of `V^{⊗m}` is
  semisimple and every endomorphism of `V^{⊗m}` that is killed by `f` on all pairs of adjacent
  strands is fixed by `p ≫ i`, the complementary idempotent is such a sum.
* `PathBasis.exists_sum_comp_eq_id`: for fusion data of Temperley–Lieb type, the identity of
  `V^{⊗m}` is a sum of morphisms through the objects `W ℓ` of the family, `ℓ + m` odd.
* `PathBasis.comp_eq_self_of_family`: so the condition on endomorphisms need only be checked
  on the morphisms from the objects of the family.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

section Ring

variable {R : Type*} [Ring R] [IsSemisimpleRing R]

/-- In a semisimple ring, if every `g` that is killed on the left by all the `T j` is fixed on
the left by `P`, then `1 - P` lies in the left ideal spanned by the `T j`. -/
theorem one_sub_mem_span_range_of_forall {ι : Type*} (T : ι → R) (P : R)
    (h : ∀ g : R, (∀ j, T j * g = 0) → P * g = g) : 1 - P ∈ Ideal.span (Set.range T) := by
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span (Set.range T))
  have hT : ∀ j, T j * (1 - e) = 0 := by
    intro j
    have hj : T j ∈ Ideal.span {e} := hI ▸ Ideal.subset_span ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hj
    rw [← ha, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
  have h1 := h (1 - e) hT
  have h2 : 1 - P = (1 - P) * e := by
    have h3 : (1 - P) * (1 - e) = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at h3
    exact h3
  rw [h2, hI]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

end Ring

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- If the endomorphism ring of `V^{⊗m}` is semisimple and every endomorphism of `V^{⊗m}` that
is killed by `f` placed on any two adjacent strands is fixed by the idempotent `p ≫ i`, then
the complementary idempotent is a sum of morphisms that begin with `f` placed on two adjacent
strands. -/
theorem exists_add_sum_placeNat_comp_eq_id {V Z : C} {m : ℕ} (f : V ⊗ V ⟶ V ⊗ V)
    (i : Z ⟶ tensorPow V m) (p : tensorPow V m ⟶ Z) [IsSemisimpleRing (End (tensorPow V m))]
    (hker : ∀ g : tensorPow V m ⟶ tensorPow V m,
      (∀ j, j + 1 < m → g ≫ placeNat V f m j = 0) → g ≫ p ≫ i = g) :
    ∃ x : ℕ → (tensorPow V m ⟶ tensorPow V m),
      p ≫ i + ∑ j ∈ Finset.range (m - 1), placeNat V f m j ≫ x j = 𝟙 _ := by
  let T : Fin (m - 1) → End (tensorPow V m) := fun j => placeNat V f m j
  have h := one_sub_mem_span_range_of_forall T (p ≫ i : End (tensorPow V m)) (fun g hg =>
    hker g fun j hj => hg ⟨j, by omega⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (End (tensorPow V m))).mp h
  refine ⟨fun k => if hk : k < m - 1 then c ⟨k, hk⟩ else 0, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => placeNat V f m k ≫ (if hk : k < m - 1 then c ⟨k, hk⟩ else 0)) (m - 1)]
  have h2 : ∑ j : Fin (m - 1), placeNat V f m j ≫ (if hk : (j : ℕ) < m - 1 then c ⟨j, hk⟩ else 0) =
      ∑ j : Fin (m - 1), c j • T j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos j.isLt]
    rfl
  rw [h2, hc]
  exact add_sub_cancel (p ≫ i : End (tensorPow V m)) (1 : End (tensorPow V m))

end Category

namespace PathBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {r : ℕ} {W : ℕ → C} {V : C}

/-- For fusion data of Temperley–Lieb type, the identity of `V^{⊗m}` is a finite sum of
morphisms that factor through the objects `W ℓ` of the family with `0 < ℓ < r` and `ℓ + m`
odd. The sum may contain zero terms through other objects. -/
theorem exists_sum_comp_eq_id (hr : 2 ≤ r) (D : FusionData r W V) (u : W 1 ≅ 𝟙_ C) :
    ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (L : J → ℕ) (π : ∀ s, tensorPow V m ⟶ W (L s))
      (ι : ∀ s, W (L s) ⟶ tensorPow V m),
      (∀ s, (0 < L s ∧ L s < r ∧ (L s + m) % 2 = 1) ∨ ι s = 0) ∧ ∑ s, π s ≫ ι s = 𝟙 _
  | 0 => ⟨Unit, inferInstance, fun _ => 1, fun _ => u.inv, fun _ => u.hom,
      fun _ => Or.inl ⟨Nat.one_pos, (by omega : 1 < r), rfl⟩, by
        rw [Fintype.sum_unique]
        exact u.inv_hom_id⟩
  | m + 1 => by
    obtain ⟨J, _, L, π, ι, hL, hsum⟩ := exists_sum_comp_eq_id hr D u m
    let L' : J × Bool → ℕ := fun sb => if sb.2 then L sb.1 + 1 else L sb.1 - 1
    refine ⟨J × Bool, inferInstance, L',
      fun sb => V ◁ π sb.1 ≫ D.prj (L sb.1) (L' sb),
      fun sb => D.inc (L sb.1) (L' sb) ≫ V ◁ ι sb.1, ?_, ?_⟩
    · rintro ⟨s, b⟩
      rcases hL s with ⟨h0, h1, h2⟩ | h0
      · by_cases hv : Valid r (L s) (L' (s, b))
        · left
          refine ⟨hv.2.2.1, hv.2.2.2.1, ?_⟩
          rcases hv.2.2.2.2 with h3 | h3 <;> omega
        · right
          change D.inc (L s) (L' (s, b)) ≫ V ◁ ι s = 0
          rw [D.inc_eq_zero _ _ hv, Limits.zero_comp]
      · right
        change D.inc (L s) (L' (s, b)) ≫ V ◁ ι s = 0
        rw [h0, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
    · change ∑ sb : J × Bool, (V ◁ π sb.1 ≫ D.prj (L sb.1) (L' sb)) ≫
        D.inc (L sb.1) (L' sb) ≫ V ◁ ι sb.1 = 𝟙 (V ⊗ tensorPow V m)
      rw [Fintype.sum_prod_type]
      have hterm : ∀ s, ∑ b : Bool, (V ◁ π s ≫ D.prj (L s) (L' (s, b))) ≫
          D.inc (L s) (L' (s, b)) ≫ V ◁ ι s = V ◁ (π s ≫ ι s) := by
        intro s
        rw [Fintype.sum_bool]
        change (V ◁ π s ≫ D.prj (L s) (L s + 1)) ≫ D.inc (L s) (L s + 1) ≫ V ◁ ι s +
          (V ◁ π s ≫ D.prj (L s) (L s - 1)) ≫ D.inc (L s) (L s - 1) ≫ V ◁ ι s = _
        rcases hL s with ⟨h0, h1, -⟩ | h0
        · have hd := D.decomp (L s) h0 h1
          have h3 : (V ◁ π s ≫ D.prj (L s) (L s + 1)) ≫ D.inc (L s) (L s + 1) ≫ V ◁ ι s +
              (V ◁ π s ≫ D.prj (L s) (L s - 1)) ≫ D.inc (L s) (L s - 1) ≫ V ◁ ι s =
              V ◁ π s ≫ (D.prj (L s) (L s - 1) ≫ D.inc (L s) (L s - 1) +
                D.prj (L s) (L s + 1) ≫ D.inc (L s) (L s + 1)) ≫ V ◁ ι s := by
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
            exact add_comm _ _
          rw [h3, hd, Category.id_comp, MonoidalCategory.whiskerLeft_comp]
        · simp only [h0, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, add_zero]
      refine (Finset.sum_congr rfl fun s _ => hterm s).trans ?_
      rw [← whiskerLeft_sum, hsum]
      exact MonoidalCategory.whiskerLeft_id V (tensorPow V m)

/-- For fusion data of Temperley–Lieb type: if every morphism from an object `W ℓ` of the
family, `0 < ℓ < r` and `ℓ + m` odd, to `V^{⊗m}` that is killed by `f` placed on any two
adjacent strands is fixed by `Q`, then so is every such endomorphism of `V^{⊗m}`. -/
theorem comp_eq_self_of_family (hr : 2 ≤ r) (D : FusionData r W V) (u : W 1 ≅ 𝟙_ C) {m : ℕ}
    (f : V ⊗ V ⟶ V ⊗ V) (Q : tensorPow V m ⟶ tensorPow V m)
    (hK : ∀ ℓ, 0 < ℓ → ℓ < r → (ℓ + m) % 2 = 1 → ∀ h : W ℓ ⟶ tensorPow V m,
      (∀ j, j + 1 < m → h ≫ placeNat V f m j = 0) → h ≫ Q = h)
    (g : tensorPow V m ⟶ tensorPow V m) (hg : ∀ j, j + 1 < m → g ≫ placeNat V f m j = 0) :
    g ≫ Q = g := by
  obtain ⟨J, _, L, π, ι, hL, hsum⟩ := exists_sum_comp_eq_id hr D u m
  have h1 : ∀ s, (ι s ≫ g) ≫ Q = ι s ≫ g := by
    intro s
    rcases hL s with ⟨h0, h1, h2⟩ | h0
    · exact hK (L s) h0 h1 h2 (ι s ≫ g) fun j hj => by
        rw [Category.assoc, hg j hj, Limits.comp_zero]
    · rw [h0, Limits.zero_comp, Limits.zero_comp]
  calc g ≫ Q = (∑ s, π s ≫ ι s) ≫ g ≫ Q := by rw [hsum, Category.id_comp]
    _ = ∑ s, π s ≫ (ι s ≫ g) ≫ Q := by
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun s _ => by simp only [Category.assoc]
    _ = ∑ s, π s ≫ ι s ≫ g := Finset.sum_congr rfl fun s _ => by rw [h1 s]
    _ = (∑ s, π s ≫ ι s) ≫ g := by
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun s _ => by simp only [Category.assoc]
    _ = g := by rw [hsum, Category.id_comp]

end PathBasis

end BraidRep

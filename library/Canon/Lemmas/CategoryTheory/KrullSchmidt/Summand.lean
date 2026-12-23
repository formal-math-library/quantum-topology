import Canon.Lemmas.KTheory.KrullSchmidtBasis
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Direct summands of sums of objects with local endomorphism rings

Let `S i` be finitely many objects of an additive category with local endomorphism rings. Every
direct summand of `⨁ S` is isomorphic to the direct sum of some of the `S i`. Idempotents need not
split in the category.

## Main results

* `CategoryTheory.exists_iso_biproduct_of_biprod_iso`: the statement on summands.
-/

universe v u

namespace CategoryTheory

open Limits Idempotents

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In an idempotent complete category a retract has a complement. -/
theorem exists_complement_of_retract [IsIdempotentComplete C] {A X : C} (a : A ⟶ X) (r : X ⟶ A)
    (h : a ≫ r = 𝟙 A) : ∃ (B : C) (i : B ⟶ X) (p : X ⟶ B),
      i ≫ p = 𝟙 B ∧ r ≫ a + p ≫ i = 𝟙 X ∧ a ≫ p = 0 ∧ i ≫ r = 0 := by
  obtain ⟨B, i, p, h1, h2⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - r ≫ a) (by
    simp [reassoc_of% h])
  refine ⟨B, i, p, h1, by rw [h2, add_sub_cancel], ?_, ?_⟩
  · calc a ≫ p = a ≫ (p ≫ i) ≫ p := by rw [Category.assoc, h1, Category.comp_id]
      _ = 0 := by rw [h2]; simp [reassoc_of% h]
  · calc i ≫ r = i ≫ (p ≫ i) ≫ r := by rw [Category.assoc, reassoc_of% h1]
      _ = 0 := by rw [h2]; simp [h]

variable [HasFiniteBiproducts C]

/-- If the component of `S 0` in the summand `X` of `⨁ S` is an isomorphism, `S 0` may be removed
from `X` and from `⨁ S`. -/
theorem exists_iso_biprod_of_isIso_component [IsIdempotentComplete C] {n : ℕ} (S : Fin (n + 1) → C)
    {X N : C} (e : X ⊞ N ≅ ⨁ S)
    (h : IsIso ((biproduct.ι S 0 ≫ e.inv ≫ biprod.fst) ≫
      biprod.inl ≫ e.hom ≫ biproduct.π S 0)) :
    ∃ Y : C, Nonempty (X ≅ S 0 ⊞ Y) ∧ Nonempty (Y ⊞ N ≅ ⨁ fun i : Fin n => S i.succ) := by
  set a := biproduct.ι S 0 ≫ e.inv ≫ biprod.fst
  set s := biprod.inl ≫ e.hom ≫ biproduct.π S 0
  have har : a ≫ s ≫ inv (a ≫ s) = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  obtain ⟨B, i, p, h1, h2, h3, h4⟩ := exists_complement_of_retract a (s ≫ inv (a ≫ s)) har
  refine ⟨B, ⟨⟨biprod.lift (s ≫ inv (a ≫ s)) p, biprod.desc a i, ?_, ?_⟩⟩, ?_⟩
  · rw [biprod.lift_desc, h2]
  · ext <;> simp [har, h1, h3, h4]
  · refine TensorCat.nonempty_iso_of_isIso_component (X := ⨁ S)
      (a ≫ biprod.inl ≫ e.hom) (e.inv ≫ biprod.fst ≫ s ≫ inv (a ≫ s))
      (biprod.map i (𝟙 N) ≫ e.hom) (e.inv ≫ biprod.map p (𝟙 N))
      (biproduct.ι S 0) (biproduct.π S 0) (biproduct.desc fun i : Fin n => biproduct.ι S i.succ)
      (biproduct.lift fun i : Fin n => biproduct.π S i.succ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ext <;> simp [reassoc_of% h1]
    · simp [reassoc_of% h3]
    · have key : biprod.fst ≫ ((s ≫ inv (a ≫ s)) ≫ a) ≫ biprod.inl +
          biprod.map p (𝟙 N) ≫ biprod.map i (𝟙 N) = 𝟙 (X ⊞ N) := by
        rw [eq_sub_of_add_eq h2]
        ext <;> simp
      rw [← cancel_epi e.hom, ← cancel_mono e.inv]
      simpa using key
    · ext i j
      by_cases h : i = j
      · subst h
        simp
      · simp [biproduct.ι_π_ne _ (Ne.symm h),
          biproduct.ι_π_ne S (fun h' => h (Fin.succ_injective _ h').symm)]
    · ext i
      simp [biproduct.ι_π_ne S (Fin.succ_ne_zero i)]
    · rw [biproduct.lift_desc, ← biproduct.total (f := S), Fin.sum_univ_succ]
    · simpa [s] using h

/-- The statement on summands in an idempotent complete category. -/
theorem exists_iso_biproduct_of_isIdempotentComplete [IsIdempotentComplete C] {n : ℕ}
    (S : Fin n → C) (hS : ∀ i, IsLocalRing (End (S i))) {X N : C} (e : X ⊞ N ≅ ⨁ S) :
    ∃ (J : Type) (_ : Fintype J) (f : J → Fin n), Nonempty (X ≅ ⨁ fun j => S (f j)) := by
  induction n generalizing X N with
  | zero =>
    have h (J : Type) [Fintype J] [IsEmpty J] (T : J → C) : IsZero (⨁ T) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => isEmptyElim j)
    have hX : IsZero X := (IsZero.iff_id_eq_zero _).2 (by
      rw [← biprod.inl_fst (X := X) (Y := N), ((h _ S).of_iso e).eq_of_tgt biprod.inl 0, zero_comp])
    exact ⟨Fin 0, inferInstance, id, ⟨hX.iso (h _ _)⟩⟩
  | succ n ih =>
    have hsum : (biproduct.ι S 0 ≫ e.inv ≫ biprod.fst) ≫ biprod.inl ≫ e.hom ≫ biproduct.π S 0 +
        (biproduct.ι S 0 ≫ e.inv ≫ biprod.snd) ≫ biprod.inr ≫ e.hom ≫ biproduct.π S 0 =
          𝟙 (S 0) := by
      calc _ = biproduct.ι S 0 ≫ e.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            e.hom ≫ biproduct.π S 0 := by simp only [Preadditive.comp_add, Preadditive.add_comp,
              Category.assoc]
        _ = 𝟙 (S 0) := by rw [biprod.total]; simp
    have := hS 0
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (R := End (S 0)) hsum with h | h
    · obtain ⟨Y, ⟨e1⟩, ⟨e2⟩⟩ :=
        exists_iso_biprod_of_isIso_component S e ((isUnit_iff_isIso _).1 h)
      obtain ⟨J, _, f, ⟨e3⟩⟩ := ih (fun i => S i.succ) (fun i => hS _) e2
      obtain ⟨e4⟩ := nonempty_biprod_iso_biproduct_sum
        fun j : Unit ⊕ J => S (Sum.elim (fun _ => 0) (fun j => (f j).succ) j)
      exact ⟨Unit ⊕ J, inferInstance, _, ⟨e1 ≪≫ biprod.mapIso
        (biproductUniqueIso fun _ : Unit => S 0).symm e3 ≪≫ e4⟩⟩
    · have hb : (biprod.inl : N ⟶ N ⊞ X) ≫ biprod.lift biprod.snd biprod.fst = biprod.inr := by
        ext <;> simp
      obtain ⟨Y, -, ⟨e2⟩⟩ := exists_iso_biprod_of_isIso_component S (biprod.braiding N X ≪≫ e)
        (by simpa [reassoc_of% hb] using (isUnit_iff_isIso _).1 h)
      obtain ⟨J, _, f, ⟨e3⟩⟩ := ih (fun i => S i.succ) (fun i => hS _) (biprod.braiding X Y ≪≫ e2)
      exact ⟨J, inferInstance, _, ⟨e3⟩⟩

/-- Let `S i` be finitely many objects with local endomorphism rings. Every direct summand of `⨁ S`
is isomorphic to the direct sum of some of the `S i`. -/
theorem exists_iso_biproduct_of_biprod_iso {n : ℕ} (S : Fin n → C)
    (hS : ∀ i, IsLocalRing (End (S i))) {X N : C} (e : X ⊞ N ≅ ⨁ S) :
    ∃ (J : Type) (_ : Fintype J) (f : J → Fin n), Nonempty (X ≅ ⨁ fun j => S (f j)) := by
  let F := toKaroubi C
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  obtain ⟨J, _, f, ⟨e'⟩⟩ := exists_iso_biproduct_of_isIdempotentComplete (fun i => F.obj (S i))
    (fun i => (F.isLocalRing_end_obj_iff _).2 (hS i))
    ((F.mapBiprod X N).symm ≪≫ F.mapIso e ≪≫ F.mapBiproduct S)
  exact ⟨J, inferInstance, f, ⟨F.preimageIso (e' ≪≫ (F.mapBiproduct fun j => S (f j)).symm)⟩⟩

end CategoryTheory

/-
The simple objects with a nonzero morphism to a tensor power of an object of Temperley–Lieb
type: members of the family of the parity of the number of strands.
-/
import Canon.Lemmas.BraidRep.SmallRank.TLData

/-!
# Parity of the summands of the tensor powers of an object of Temperley–Lieb type

Let `V` be of Temperley–Lieb type at `r` with the family `W 1, …, W (r - 1)`. The tensor power
`V^{⊗n}` is a direct sum of members `W l` with `l + n` odd: the walks of `n` steps from `1` end
at vertices of the parity of `n + 1`.

* `IsTLType.exists_parity_resolution`: the identity of `V^{⊗n}` is a sum of morphisms through
  objects `W l`, those with `l` out of the range `1, …, r - 1` or with `l + n` even being zero.
* `IsTLType.exists_iso_of_hom_ne_zero`: a simple object with a nonzero morphism to `V^{⊗n}` is
  isomorphic to a member `W l` with `l + n` odd.
* `IsTLType.exists_iso_or_forall_eq_zero`: the alternative for every simple object.
-/

namespace BraidRep.SmallRank

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

namespace IsTLType

variable {r : ℕ} {V : C} {W : ℕ → C}

/-- Every tensor power `V^{⊗n}` is a direct sum of members `W l` of the family with `l + n`
odd: its identity is a sum of morphisms through objects `W l`, those with `l` out of the range
`1, …, r - 1` or with `l + n` even being zero. -/
theorem exists_parity_resolution (h : IsTLType r V W) (hr : 2 ≤ r) (n : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (l : A → ℕ) (p : ∀ a, tensorPow V n ⟶ W (l a))
      (i : ∀ a, W (l a) ⟶ tensorPow V n),
      (∀ a, ¬ (0 < l a ∧ l a < r ∧ (l a + n) % 2 = 1) → i a = 0) ∧ ∑ a, p a ≫ i a = 𝟙 _ := by
  obtain ⟨D⟩ := h.nonempty_fusionData
  induction n with
  | zero =>
    obtain ⟨u⟩ := h.unit
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => u.inv, fun _ => u.hom,
      fun a ha => absurd (show 0 < 1 ∧ 1 < r ∧ (1 + 0) % 2 = 1 from ⟨by omega, by omega, rfl⟩) ha,
      (Fintype.sum_unique _).trans u.inv_hom_id⟩
  | succ n ih =>
    obtain ⟨A, _, l, p, i, hi, hsum⟩ := ih
    let l' : A × Bool → ℕ := fun x => if x.2 then l x.1 + 1 else l x.1 - 1
    let p' : ∀ x : A × Bool, V ⊗ tensorPow V n ⟶ W (l' x) := fun x =>
      V ◁ p x.1 ≫ D.prj (l x.1) (l' x)
    let i' : ∀ x : A × Bool, W (l' x) ⟶ V ⊗ tensorPow V n := fun x =>
      D.inc (l x.1) (l' x) ≫ V ◁ i x.1
    refine ⟨A × Bool, inferInstance, l', p', i', ?_, ?_⟩
    · rintro ⟨a, b⟩ hx
      change D.inc (l a) (l' (a, b)) ≫ V ◁ i a = 0
      by_cases ha : 0 < l a ∧ l a < r ∧ (l a + n) % 2 = 1
      · have hl' : l' (a, b) = l a + 1 ∨ l' (a, b) + 1 = l a := by
          cases b
          · right
            change l a - 1 + 1 = l a
            omega
          · left
            rfl
        rw [D.inc_eq_zero _ _ (fun hv => hx ⟨hv.2.2.1, hv.2.2.2.1, by
          have := ha.2.2
          rcases hl' with h1 | h1 <;> omega⟩), zero_comp]
      · rw [hi a ha, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    · change ∑ x : A × Bool, p' x ≫ i' x = 𝟙 (V ⊗ tensorPow V n)
      rw [Fintype.sum_prod_type]
      have key : ∀ a, ∑ b : Bool, p' (a, b) ≫ i' (a, b) = V ◁ (p a ≫ i a) := by
        intro a
        rw [Fintype.sum_bool]
        change (V ◁ p a ≫ D.prj (l a) (l a + 1)) ≫ D.inc (l a) (l a + 1) ≫ V ◁ i a +
          (V ◁ p a ≫ D.prj (l a) (l a - 1)) ≫ D.inc (l a) (l a - 1) ≫ V ◁ i a = _
        by_cases ha : 0 < l a ∧ l a < r
        · have hd := D.decomp (l a) ha.1 ha.2
          simp only [Category.assoc]
          rw [← Category.assoc (D.prj _ _), ← Category.assoc (D.prj _ _), ← Preadditive.comp_add,
            ← Preadditive.add_comp, add_comm, hd, Category.id_comp,
            MonoidalCategory.whiskerLeft_comp]
        · rw [hi a (fun h' => ha ⟨h'.1, h'.2.1⟩)]
          simp
      rw [Finset.sum_congr rfl fun a _ => key a, ← CategoryTheory.whiskerLeft_sum, hsum,
        MonoidalCategory.whiskerLeft_id]

/-- A simple object with a nonzero morphism to the tensor power `V^{⊗n}` is isomorphic to a
member `W l` of the family with `l + n` odd. -/
theorem exists_iso_of_hom_ne_zero [HasKernels C] (h : IsTLType r V W) (hr : 2 ≤ r) {Y : C}
    [Simple Y] {n : ℕ} {f : Y ⟶ tensorPow V n} (hf : f ≠ 0) :
    ∃ l, 0 < l ∧ l < r ∧ (l + n) % 2 = 1 ∧ Nonempty (Y ≅ W l) := by
  obtain ⟨A, _, l, p, i, hi, hsum⟩ := h.exists_parity_resolution hr n
  have h1 : f = ∑ a, (f ≫ p a) ≫ i a := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, hsum, Category.comp_id]
  by_contra hcon
  apply hf
  rw [h1]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : 0 < l a ∧ l a < r ∧ (l a + n) % 2 = 1
  · have := h.simple (l a) ha.1 ha.2.1
    have h2 : f ≫ p a = 0 := by
      by_contra hne
      have := isIso_of_hom_simple hne
      exact hcon ⟨l a, ha.1, ha.2.1, ha.2.2, ⟨asIso (f ≫ p a)⟩⟩
    rw [h2, zero_comp]
  · rw [hi a ha, comp_zero]

/-- Every simple object is isomorphic to a member `W l` of the family with `l + n` odd, or has
no nonzero morphism to the tensor power `V^{⊗n}`. -/
theorem exists_iso_or_forall_eq_zero [HasKernels C] (h : IsTLType r V W) (hr : 2 ≤ r) (Y : C)
    [Simple Y] (n : ℕ) :
    (∃ l, 0 < l ∧ l < r ∧ (l + n) % 2 = 1 ∧ Nonempty (Y ≅ W l)) ∨
      ∀ f : Y ⟶ tensorPow V n, f = 0 := by
  by_cases hex : ∃ f : Y ⟶ tensorPow V n, f ≠ 0
  · obtain ⟨f, hf⟩ := hex
    exact Or.inl (h.exists_iso_of_hom_ne_zero hr hf)
  · exact Or.inr fun f => by
      by_contra hf
      exact hex ⟨f, hf⟩

end IsTLType

end BraidRep.SmallRank

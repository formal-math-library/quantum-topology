import Canon.Braid.Basic

/-!
# First lemmas on Artin's braid groups

The defining relations between the Artin generators, the universal property of the presentation
(`Braid.BraidGroup.lift`), and induction and extensionality principles.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- The one-letter word `i` represents the generator `σ i`. -/
@[simp]
theorem mk_of (i : Fin (n - 1)) : mk n (FreeGroup.of i) = σ i :=
  rfl

/-- Every braid is represented by a word. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  PresentedGroup.mk_surjective _

/-- To prove a property of all braids it is enough to prove it for the braids of words. -/
theorem induction_on {C : BraidGroup n → Prop} (b : BraidGroup n)
    (h : ∀ w : FreeGroup (Fin (n - 1)), C (mk n w)) : C b := by
  obtain ⟨w, rfl⟩ := mk_surjective n b
  exact h w

/-- A relator of Artin's presentation represents the trivial braid. -/
theorem mk_eq_one_of_mem {r : FreeGroup (Fin (n - 1))} (hr : r ∈ artinRelators n) :
    mk n r = 1 :=
  (PresentedGroup.mk_eq_one_iff (rels := artinRelators n)).2 (Subgroup.subset_normalClosure hr)

/-- Far commutation: `σ i` and `σ j` commute when `i + 2 ≤ j`. -/
theorem σ_comm {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    σ i * σ j = σ j * σ i := by
  have hr : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈
      artinRelators n := Or.inl ⟨i, j, h, rfl⟩
  have h1 := mk_eq_one_of_mem hr
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  simpa using h1

/-- Far commutation, with the larger index first. -/
theorem σ_comm' {i j : Fin (n - 1)} (h : j.val + 2 ≤ i.val) :
    σ i * σ j = σ j * σ i :=
  (σ_comm h).symm

/-- The braid relation between neighbouring generators. -/
theorem σ_braid {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    σ i * σ j * σ i = σ j * σ i * σ j := by
  have hr : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ artinRelators n :=
    Or.inr ⟨i, j, h, rfl⟩
  have h1 := mk_eq_one_of_mem hr
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  simpa using h1

/-- The universal property of Artin's presentation: elements of a group that satisfy far
commutation and the braid relation define a homomorphism from the braid group. -/
def lift {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (rels := artinRelators n) (f := f) (by
    rintro r (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · simp [hcomm i j h]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact hbraid i j h)

@[simp]
theorem lift_σ {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (i : Fin (n - 1)) : lift f hcomm hbraid (σ i) = f i :=
  PresentedGroup.toGroup.of _

/-- The lift of a family, evaluated on the braid of a word, is the value of the word. -/
@[simp]
theorem lift_mk {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (w : FreeGroup (Fin (n - 1))) : lift f hcomm hbraid (mk n w) = FreeGroup.lift f w :=
  rfl

/-- The braid of a word is the value of the word on the Artin generators. -/
theorem mk_eq_lift (n : ℕ) : mk n = FreeGroup.lift (σ : Fin (n - 1) → BraidGroup n) :=
  FreeGroup.ext_hom _ _ fun i => (FreeGroup.lift_apply_of (f := σ) (x := i)).symm

/-- Two homomorphisms from a braid group that agree on the Artin generators are equal. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {φ ψ : BraidGroup n →* G}
    (h : ∀ i : Fin (n - 1), φ (σ i) = ψ (σ i)) : φ = ψ :=
  PresentedGroup.ext h

/-- The Artin generators generate the braid group. -/
theorem closure_range_σ (n : ℕ) :
    Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) = ⊤ :=
  PresentedGroup.closure_range_of _

/-- A neighbour of a generator is a conjugate of it. -/
theorem σ_eq_conj {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    σ j = σ i * σ j * σ i * (σ i * σ j)⁻¹ := by
  rw [σ_braid h, mul_assoc (σ j), mul_inv_cancel_right]

/-- Any two Artin generators are conjugate. -/
theorem isConj_σ (i j : Fin (n - 1)) : IsConj (σ i) (σ j) := by
  have step : ∀ (a b : Fin (n - 1)), a.val + 1 = b.val → IsConj (σ a) (σ b) := by
    intro a b h
    rw [isConj_iff]
    exact ⟨σ a * σ b, (σ_eq_conj h).symm⟩
  have up : ∀ (d : ℕ) (a b : Fin (n - 1)), a.val + d = b.val → IsConj (σ a) (σ b) := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have : a = b := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro a b h
      have hc : a.val + d < n - 1 := by have := b.isLt; omega
      exact (ih a ⟨a.val + d, hc⟩ rfl).trans (step ⟨a.val + d, hc⟩ b (by simp only; omega))
  rcases le_total i.val j.val with h | h
  · exact up (j.val - i.val) i j (by omega)
  · exact (up (i.val - j.val) j i (by omega)).symm

end BraidGroup

end Braid

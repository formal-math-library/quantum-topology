/-
The index of a current and the indices of its components.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.EmbeddedContact.Adjunction.EndSum

/-!
# The index of a current and the indices of its components

The relative Chern numbers and intersection numbers of the components of a current are expressed by
their indices, tangencies, intersections with translates and winding numbers at the ends.  The index
of the current is the sum of the indices of the components that are not cylinders over orbits, plus
the intersections of components and translates less the tangencies, plus what the ends contribute.
So it is at least the number of these components; if it is one, all estimates are equalities.

## Main results

* `EmbeddedContact.indexValue_eq`: the formula.
* `EmbeddedContact.card_le_indexValue`: the estimate.
-/

open Finset

namespace EmbeddedContact

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Ω] {D : ι → Type*}
  {P : (i : ι) → Finset (D i)} {σ : (i : ι) → D i → ℤˣ} {C : (i : ι) → D i → Ω}
  {a : (i : ι) → D i → ℕ} {w : (i : ι) → D i → ℤ} {A : Finset ι} {Γ : ι → Ω} {d : ι → ℕ}
  {c ind Z : ι → ℤ} {q N : ι → ι → ℤ} {n : Ω → ℕ → ℤ} {p m : Ω →₀ ℕ} {θ : Ω → ℝ}

omit [DecidableEq Ω] in
/-- The covers up to the multiplicities may be summed over more orbits. -/
theorem coverSum_eq_of_subset {S : Finset Ω} (h : p.support ⊆ S) :
    coverSum n p = ∑ g ∈ S, ∑ k ∈ Finset.Icc 1 (p g), n g k :=
  sum_subset h fun g _ hg => by rw [Finsupp.notMem_support_iff.1 hg]; simp

/-- The ends of one sign `s` at the orbit `g`, of all components in `A`. -/
def endsAt (A : Finset ι) (P : (i : ι) → Finset (D i)) (σ : (i : ι) → D i → ℤˣ)
    (C : (i : ι) → D i → Ω) (s : ℤˣ) (g : Ω) : Finset (Σ i, D i) :=
  {x ∈ A.sigma P | σ x.1 x.2 = s ∧ C x.1 x.2 = g}

omit [Fintype ι] [DecidableEq ι] in
/-- Sums over the ends of one sign at one orbit. -/
theorem sum_endsAt {β : Type*} [AddCommMonoid β] (s : ℤˣ) (g : Ω) (f : (i : ι) → D i → β) :
    ∑ x ∈ endsAt A P σ C s g, f x.1 x.2 =
      ∑ i ∈ A, ∑ x ∈ P i with σ i x = s ∧ C i x = g, f i x := by
  rw [endsAt, sum_filter, sum_sigma]
  exact sum_congr rfl fun i _ => (sum_filter _ _).symm

/-- What the ends of the sign `s` at the orbit `g` of the components in `A` contribute to the index,
with the cylinder over the orbit. -/
def orbitTerm (A : Finset ι) (P : (i : ι) → Finset (D i)) (σ : (i : ι) → D i → ℤˣ)
    (C : (i : ι) → D i → Ω) (a : (i : ι) → D i → ℕ) (w : (i : ι) → D i → ℤ) (d : ι → ℕ) (Γ : ι → Ω)
    (n : Ω → ℕ → ℤ) (s : ℤˣ) (g : Ω) : ℤ :=
  Ends.endTerm (fun x : Σ i, D i => a x.1 x.2) (fun x => d x.1) (fun x => w x.1 x.2)
    (fun k => s * n g k) (∑ i ∈ Aᶜ with Γ i = g, d i) (endsAt A P σ C s g)

section Formula

variable (hd : ∀ i, 0 < d i) (ha : ∀ i ∈ A, ∀ x ∈ P i, 0 < a i x)
  (hcA : ∀ i ∈ A, c i = ind i - Z i + ∑ x ∈ P i, (w i x - σ i x * n (C i x) (a i x)))
  (hcB : ∀ i ∉ A, c i = 0)
  (hqA : ∀ i ∈ A, ∀ j ∈ A, q i j = N i j -
    ∑ x ∈ P i, ∑ y ∈ P j with σ j y = σ i x ∧ C j y = C i x, max (a j y * w i x) (a i x * w j y))
  (hqAB : ∀ i ∈ A, ∀ j ∉ A, q i j = N i j - ∑ x ∈ P i with C i x = Γ j, w i x)
  (hqBA : ∀ i ∈ A, ∀ j ∉ A, q j i = N j i - ∑ x ∈ P i with C i x = Γ j, w i x)
  (hqB : ∀ i ∉ A, ∀ j ∉ A, q i j = 0)
  (hp : ∀ g, p g = ∑ i ∈ A, d i * ∑ x ∈ P i with σ i x = 1 ∧ C i x = g, a i x +
    ∑ i ∈ Aᶜ with Γ i = g, d i)
  (hm : ∀ g, m g = ∑ i ∈ A, d i * ∑ x ∈ P i with σ i x = -1 ∧ C i x = g, a i x +
    ∑ i ∈ Aᶜ with Γ i = g, d i)
include hd ha hcA hcB hqA hqAB hqBA hqB hp hm

/-- **The index of a current** with the components `i` of multiplicities `d i`, of which those
outside `A` are the cylinders over the orbits `Γ i`.  The components in `A` have the indices
`ind i`, `Z i` tangencies, `N i j` intersections with translates of others, and at their ends the
winding numbers `w i`. -/
theorem indexValue_eq : indexValue d c q n p m =
    ∑ i ∈ A, d i * (ind i - Z i) + ∑ i ∈ A, ∑ j ∈ A, (d i * d j : ℤ) * N i j +
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (d i * d j : ℤ) * (N i j + N j i) + ∑ g ∈ p.support ∪ m.support,
        (orbitTerm A P σ C a w d Γ n 1 g + orbitTerm A P σ C a w d Γ n (-1) g) := by
  let t : Ω → ℕ := fun g => ∑ i ∈ Aᶜ with Γ i = g, d i
  have hsum (s : ℤˣ) (g : Ω) : ∑ x ∈ endsAt A P σ C s g, d x.1 * a x.1 x.2 =
      ∑ i ∈ A, d i * ∑ x ∈ P i with σ i x = s ∧ C i x = g, a i x :=
    (sum_endsAt s g fun i x => d i * a i x).trans (sum_congr rfl fun i _ => (mul_sum _ _ _).symm)
  have hS : ∀ x ∈ A.sigma P, C x.1 x.2 ∈ p.support ∪ m.support := by
    intro x hx
    have hpos : 0 < d x.1 * a x.1 x.2 :=
      Nat.mul_pos (hd _) (ha _ (mem_sigma.1 hx).1 _ (mem_sigma.1 hx).2)
    have hle (s : ℤˣ) (hs : σ x.1 x.2 = s) :
        0 < ∑ i ∈ A, d i * ∑ y ∈ P i with σ i y = s ∧ C i y = C x.1 x.2, a i y := by
      rw [← hsum]
      exact hpos.trans_le (single_le_sum (f := fun y : Σ i, D i => d y.1 * a y.1 y.2)
        (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hx, hs, rfl⟩))
    rw [mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    rcases Int.units_eq_one_or (σ x.1 x.2) with h | h
    · exact .inl (by rw [hp]; exact (Nat.add_pos_left (hle 1 h) _).ne')
    · exact .inr (by rw [hm]; exact (Nat.add_pos_left (hle (-1) h) _).ne')
  have h1 := Ends.sum_endTerm (a := fun x : Σ i, D i => a x.1 x.2) (d := fun x => d x.1)
    (w := fun x => w x.1 x.2) (σ := fun x => σ x.1 x.2) hS (t := t) (p := p) (m := m)
    (fun g _ => by rw [hp, ← hsum]; rfl) (fun g _ => by rw [hm, ← hsum]; rfl) n
  rw [sum_sigma (f := fun x : Σ i, D i => (d x.1 : ℤ) *
      (w x.1 x.2 - σ x.1 x.2 * n (C x.1 x.2) (a x.1 x.2))),
    sum_sigma (f := fun x : Σ i, D i => (t (C x.1 x.2) : ℤ) * (d x.1 * w x.1 x.2)),
    sum_sub_distrib (s := p.support ∪ m.support), ← coverSum_eq_of_subset subset_union_left,
    ← coverSum_eq_of_subset subset_union_right] at h1
  -- pairs of ends
  have h2 : ∑ x ∈ A.sigma P, ∑ y ∈ A.sigma P with σ y.1 y.2 = σ x.1 x.2 ∧ C y.1 y.2 = C x.1 x.2,
      (d x.1 * d y.1 : ℤ) * max (a y.1 y.2 * w x.1 x.2) (a x.1 x.2 * w y.1 y.2) =
      ∑ i ∈ A, ∑ j ∈ A, (d i * d j : ℤ) * ∑ x ∈ P i, ∑ y ∈ P j with σ j y = σ i x ∧ C j y = C i x,
        max (a j y * w i x) (a i x * w j y) := by
    rw [sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    refine (sum_congr rfl fun x _ => sum_endsAt (σ i x) (C i x) fun j y =>
      (d i * d j : ℤ) * max (a j y * w i x) (a i x * w j y)).trans ?_
    rw [sum_comm]
    simp only [mul_sum]
  -- ends at cylinders
  have h3 : ∑ i ∈ A, ∑ x ∈ P i, (t (C i x) : ℤ) * (d i * w i x) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (d i * d j : ℤ) * ∑ x ∈ P i with C i x = Γ j, w i x := by
    refine sum_congr rfl fun i _ => ?_
    simp only [t, sum_filter, mul_sum, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
    by_cases h : C i x = Γ j
    · simp only [h, if_true]
      ring
    · simp [h, Ne.symm h]
  have h4 : ∑ i, (d i : ℤ) * c i = ∑ i ∈ A, d i * (ind i - Z i) +
      ∑ i ∈ A, ∑ x ∈ P i, (d i : ℤ) * (w i x - σ i x * n (C i x) (a i x)) := by
    rw [← sum_add_sum_compl A, sum_eq_zero (s := Aᶜ) fun i hi => by
      rw [hcB i (mem_compl.1 hi), mul_zero], add_zero, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [hcA i hi, mul_add, mul_sum]
  have h5 : ∑ i, ∑ j, (d i * d j : ℤ) * q i j = ∑ i ∈ A, ∑ j ∈ A, (d i * d j : ℤ) * q i j +
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (d i * d j : ℤ) * (q i j + q j i) := by
    have h : ∑ i ∈ Aᶜ, ∑ j, (d i * d j : ℤ) * q i j =
        ∑ i ∈ A, ∑ j ∈ Aᶜ, (d i * d j : ℤ) * q j i := by
      rw [sum_comm' (s := A) (t := fun _ => Aᶜ) (t' := Aᶜ) (s' := fun _ => A) (by simp)]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_add_sum_compl A, sum_eq_zero (s := Aᶜ) fun j hj => by
        rw [hqB i (mem_compl.1 hi) j (mem_compl.1 hj), mul_zero], add_zero]
      exact sum_congr rfl fun j _ => by ring
    rw [← sum_add_sum_compl A, h, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_sum_compl A, add_assoc, ← sum_add_distrib]
    simp only [mul_add]
  have h6 : ∑ i ∈ A, ∑ j ∈ A, (d i * d j : ℤ) * q i j = ∑ i ∈ A, ∑ j ∈ A, (d i * d j : ℤ) * N i j -
      ∑ i ∈ A, ∑ j ∈ A, (d i * d j : ℤ) * ∑ x ∈ P i, ∑ y ∈ P j with σ j y = σ i x ∧ C j y = C i x,
        max (a j y * w i x) (a i x * w j y) := by
    simp only [← sum_sub_distrib, ← mul_sub]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hqA i hi j hj]
  have h7 : ∑ i ∈ A, ∑ j ∈ Aᶜ, (d i * d j : ℤ) * (q i j + q j i) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (d i * d j : ℤ) * (N i j + N j i) -
        2 * ∑ i ∈ A, ∑ j ∈ Aᶜ, (d i * d j : ℤ) * ∑ x ∈ P i with C i x = Γ j, w i x := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [hqAB i hi j (mem_compl.1 hj), hqBA i hi j (mem_compl.1 hj)]
    ring
  rw [indexValue, h4, h5, h6, h7]
  rw [h2, h3] at h1
  simp only [orbitTerm, Units.val_one, one_mul, Units.val_neg, neg_one_mul]
  refine Eq.trans ?_ (congrArg _ h1.symm)
  ring

end Formula

section Estimate

variable (hd : ∀ i, 0 < d i) (ha : ∀ i ∈ A, ∀ x ∈ P i, 0 < a i x)
  (hw : ∀ i ∈ A, ∀ x ∈ P i, w i x ≤ ⌊a i x * (((σ i x : ℤ) : ℝ) * θ (C i x))⌋)
  (hp : ∀ g, p g = ∑ i ∈ A, d i * ∑ x ∈ P i with σ i x = 1 ∧ C i x = g, a i x +
    ∑ i ∈ Aᶜ with Γ i = g, d i)
  (hm : ∀ g, m g = ∑ i ∈ A, d i * ∑ x ∈ P i with σ i x = -1 ∧ C i x = g, a i x +
    ∑ i ∈ Aᶜ with Γ i = g, d i) {g : Ω}
  (hn : ∀ k ∈ Finset.Icc 1 (max (p g) (m g)), n g k = ⌊k * θ g⌋ + ⌈k * θ g⌉) (s : ℤˣ)
include hd ha hw hp hm hn

/-- The contribution of the ends of one sign at one orbit, and the case of equality. -/
theorem le_orbitTerm :
    ∑ k ∈ Finset.Icc 1 (∑ i ∈ Aᶜ with Γ i = g, d i), s * n g k ≤ orbitTerm A P σ C a w d Γ n s g ∧
      (orbitTerm A P σ C a w d Γ n s g ≤
          ∑ k ∈ Finset.Icc 1 (∑ i ∈ Aᶜ with Γ i = g, d i), s * n g k →
        ∀ i, A = {i} → d i = 1 →
          ∑ x ∈ P i with σ i x = s ∧ C i x = g, ∑ y ∈ P i with σ i y = s ∧ C i y = g,
              max (a i y * w i x) (a i x * w i y) - ∑ x ∈ P i with σ i x = s ∧ C i x = g, w i x =
            s * (∑ k ∈ Finset.Icc 1 (∑ x ∈ P i with σ i x = s ∧ C i x = g, a i x), n g k -
              ∑ x ∈ P i with σ i x = s ∧ C i x = g, n g (a i x)) ∧
          ∀ k ∈ Finset.Icc 1 (∑ i ∈ Aᶜ with Γ i = g, d i),
            s * n g k + 2 * ∑ x ∈ P i with σ i x = s ∧ C i x = g, w i x =
              s * n g (∑ x ∈ P i with σ i x = s ∧ C i x = g, a i x + k)) := by
  have h1 : ∀ x ∈ endsAt A P σ C s g, (x.1 ∈ A ∧ x.2 ∈ P x.1) ∧ σ x.1 x.2 = s ∧ C x.1 x.2 = g :=
    fun x hx => ⟨mem_sigma.1 (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  have h2 : ∑ x ∈ endsAt A P σ C s g, d x.1 * a x.1 x.2 + ∑ i ∈ Aᶜ with Γ i = g, d i ≤
      max (p g) (m g) := by
    rw [sum_endsAt s g fun i x => d i * a i x]
    simp only [← mul_sum]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (hp g).ge.trans (le_max_left _ _)
    · exact (hm g).ge.trans (le_max_right _ _)
  have h3 : ∀ k ∈ Finset.Icc 1 (∑ x ∈ endsAt A P σ C s g, d x.1 * a x.1 x.2 +
      ∑ i ∈ Aᶜ with Γ i = g, d i), (s : ℤ) * n g k =
        ⌊k * (((s : ℤ) : ℝ) * θ g)⌋ + ⌈k * (((s : ℤ) : ℝ) * θ g)⌉ := by
    intro k hk
    rw [hn k (Finset.Icc_subset_Icc_right h2 hk)]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        mul_neg, Int.floor_neg, Int.ceil_neg]
      ring
  have h4 : ∀ x ∈ endsAt A P σ C s g, w x.1 x.2 ≤ ⌊a x.1 x.2 * (((s : ℤ) : ℝ) * θ g)⌋ := by
    intro x hx
    obtain ⟨h5, rfl, rfl⟩ := h1 x hx
    exact hw _ h5.1 _ h5.2
  have h5 : ∀ x ∈ endsAt A P σ C s g, 0 < a x.1 x.2 := fun x hx =>
    ha _ (h1 x hx).1.1 _ (h1 x hx).1.2
  refine ⟨Ends.le_endTerm h5 (fun x _ => hd _) h4 h3, fun h i hA hi => ?_⟩
  have h6 := Ends.eq_of_endTerm_le h5 (fun x _ => hd _) h4 h3 h
  have e1 {β : Type} [AddCommMonoid β] (f : (Σ i, D i) → β) : ∑ x ∈ endsAt A P σ C s g, f x =
      ∑ x ∈ P i with σ i x = s ∧ C i x = g, f ⟨i, x⟩ := by
    rw [hA, endsAt, sum_filter, sum_sigma, sum_singleton, sum_filter]
  simpa only [e1, hi, Nat.cast_one, one_mul, ← mul_sum, ← mul_sub] using h6

end Estimate

omit [DecidableEq Ω] in
/-- The components of a current of small index, and the contributions `E g` of the orbits. -/
theorem exists_of_sum_eq {S : Finset Ω} {E : Ω → ℤ} {I : ℤ} (hd : ∀ i, 0 < d i)
    (hi : ∀ i ∈ A, 1 ≤ ind i) (hN : ∀ i ∈ A, ∀ j, 0 ≤ N i j ∧ 0 ≤ N j i)
    (hZ : ∀ i ∈ A, Z i ≤ N i i) (hE : ∀ g ∈ S, 0 ≤ E g)
    (h : I = ∑ i ∈ A, d i * (ind i - Z i) + ∑ i ∈ A, ∑ j ∈ A, (d i * d j : ℤ) * N i j +
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (d i * d j : ℤ) * (N i j + N j i) + ∑ g ∈ S, E g) :
    (A.card : ℤ) ≤ I ∧ (I ≤ 1 → ∀ i ∈ A, A = {i} ∧ d i = 1 ∧ ind i = 1 ∧ N i i ≤ Z i ∧
      (∀ j ∉ A, N i j ≤ 0) ∧ ∀ g ∈ S, E g ≤ 0) := by
  let R (i : ι) : ℤ := ∑ j ∈ Aᶜ, (d i * d j : ℤ) * (N i j + N j i)
  let t (i : ι) : ℤ := d i * (ind i - Z i) + d i * d i * N i i + R i
  have hR : ∀ i ∈ A, ∀ j ∈ Aᶜ, 0 ≤ (d i * d j : ℤ) * (N i j + N j i) := fun i hi j _ =>
    mul_nonneg (by positivity) (add_nonneg (hN i hi j).1 (hN i hi j).2)
  have h0 : 0 ≤ ∑ g ∈ S, E g := sum_nonneg hE
  have h1 : ∑ i ∈ A, t i + ∑ g ∈ S, E g ≤ I := by
    rw [h]
    simp only [t, sum_add_distrib]
    gcongr with i hi
    exact single_le_sum (f := fun j => (d i * d j : ℤ) * N i j)
      (fun j _ => mul_nonneg (by positivity) (hN i hi j).1) hi
  have h2 : ∀ i ∈ A, 1 ≤ t i ∧ (t i ≤ 1 → d i = 1 ∧ ind i = 1 ∧ N i i ≤ Z i ∧ R i ≤ 0) := by
    intro i hiA
    have h3 : (1 : ℤ) ≤ d i := by exact_mod_cast hd i
    have h4 := hi i hiA
    have h5 := (hN i hiA i).1
    have h6 := hZ i hiA
    have h7 : 0 ≤ R i := sum_nonneg (hR i hiA)
    have h8 : t i = d i * ind i + d i * (N i i - Z i) + d i * (d i - 1) * N i i + R i := by
      simp only [t]
      ring
    have h9 : 0 ≤ (d i : ℤ) * (N i i - Z i) := mul_nonneg (by lia) (by lia)
    have h10 : 0 ≤ (d i : ℤ) * (d i - 1) * N i i := mul_nonneg (mul_nonneg (by lia) (by lia)) h5
    have h11 : (d i : ℤ) ≤ d i * ind i := le_mul_of_one_le_right (by lia) h4
    refine ⟨by lia, fun h12 => ?_⟩
    have h13 : (d i : ℤ) = 1 := by lia
    rw [h13] at h8 h9 h10 h11
    exact ⟨by exact_mod_cast h13, by lia, by lia, by lia⟩
  have h3 : (A.card : ℤ) ≤ ∑ i ∈ A, t i := by
    simpa using card_nsmul_le_sum A t 1 fun i hi => (h2 i hi).1
  refine ⟨by linarith, fun hI i hiA => ?_⟩
  have h4 : A = {i} := eq_singleton_iff_unique_mem.2 ⟨hiA, fun j hj =>
    card_le_one.1 (by exact_mod_cast (by linarith : (A.card : ℤ) ≤ 1)) j hj i hiA⟩
  have ht : t i = ∑ i ∈ A, t i := by simp [h4]
  have h5 := (h2 i hiA).2 (by linarith)
  have ht1 := (h2 i hiA).1
  refine ⟨h4, h5.1, h5.2.1, h5.2.2.1, fun j hj => ?_, fun g hg =>
    (single_le_sum hE hg).trans (by linarith)⟩
  have h6 := (single_le_sum (hR i hiA) (mem_compl.2 hj)).trans h5.2.2.2
  have h7 : N i j + N j i ≤ 0 := by
    have h8 : (0 : ℤ) < d i * d j := mul_pos (by exact_mod_cast hd i) (by exact_mod_cast hd j)
    exact nonpos_of_mul_nonpos_right h6 h8
  linarith [(hN i hiA j).2]

/-- **The index of a current** is at least the number of the components that are not cylinders over
orbits.  If the index is one, there is at most one such component, and it has the multiplicity and
the index one. -/
theorem card_le_indexValue (hd : ∀ i, 0 < d i) (ha : ∀ i ∈ A, ∀ x ∈ P i, 0 < a i x)
    (hcA : ∀ i ∈ A, c i = ind i - Z i + ∑ x ∈ P i, (w i x - σ i x * n (C i x) (a i x)))
    (hcB : ∀ i ∉ A, c i = 0)
    (hqA : ∀ i ∈ A, ∀ j ∈ A, q i j = N i j - ∑ x ∈ P i,
      ∑ y ∈ P j with σ j y = σ i x ∧ C j y = C i x, max (a j y * w i x) (a i x * w j y))
    (hqAB : ∀ i ∈ A, ∀ j ∉ A, q i j = N i j - ∑ x ∈ P i with C i x = Γ j, w i x)
    (hqBA : ∀ i ∈ A, ∀ j ∉ A, q j i = N j i - ∑ x ∈ P i with C i x = Γ j, w i x)
    (hqB : ∀ i ∉ A, ∀ j ∉ A, q i j = 0)
    (hp : ∀ g, p g = ∑ i ∈ A, d i * ∑ x ∈ P i with σ i x = 1 ∧ C i x = g, a i x +
      ∑ i ∈ Aᶜ with Γ i = g, d i)
    (hm : ∀ g, m g = ∑ i ∈ A, d i * ∑ x ∈ P i with σ i x = -1 ∧ C i x = g, a i x +
      ∑ i ∈ Aᶜ with Γ i = g, d i)
    (hw : ∀ i ∈ A, ∀ x ∈ P i, w i x ≤ ⌊a i x * (((σ i x : ℤ) : ℝ) * θ (C i x))⌋)
    (hn : ∀ g ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p g) (m g)),
      n g k = ⌊k * θ g⌋ + ⌈k * θ g⌉)
    (hi : ∀ i ∈ A, 1 ≤ ind i) (hN : ∀ i ∈ A, ∀ j, 0 ≤ N i j ∧ 0 ≤ N j i)
    (hZ : ∀ i ∈ A, Z i ≤ N i i) :
    (A.card : ℤ) ≤ indexValue d c q n p m ∧ (indexValue d c q n p m ≤ 1 → ∀ i ∈ A,
      A = {i} ∧ d i = 1 ∧ ind i = 1 ∧ N i i ≤ Z i ∧ (∀ j ∉ A, N i j ≤ 0) ∧
        ∀ g ∈ p.support ∪ m.support, ∀ s : ℤˣ,
          ∑ x ∈ P i with σ i x = s ∧ C i x = g, ∑ y ∈ P i with σ i y = s ∧ C i y = g,
              max (a i y * w i x) (a i x * w i y) - ∑ x ∈ P i with σ i x = s ∧ C i x = g, w i x =
            s * (∑ k ∈ Finset.Icc 1 (∑ x ∈ P i with σ i x = s ∧ C i x = g, a i x), n g k -
              ∑ x ∈ P i with σ i x = s ∧ C i x = g, n g (a i x)) ∧
          ∀ k ∈ Finset.Icc 1 (∑ i ∈ Aᶜ with Γ i = g, d i),
            s * n g k + 2 * ∑ x ∈ P i with σ i x = s ∧ C i x = g, w i x =
              s * n g (∑ x ∈ P i with σ i x = s ∧ C i x = g, a i x + k)) := by
  let T (s : ℤˣ) (g : Ω) : ℤ := ∑ k ∈ Finset.Icc 1 (∑ i ∈ Aᶜ with Γ i = g, d i), s * n g k
  have hT (g : Ω) : T 1 g + T (-1) g = 0 := by simp [T]
  have h1 := fun g hg => le_orbitTerm (g := g) (n := n) hd ha hw hp hm (hn g hg)
  have h2 : ∀ g ∈ p.support ∪ m.support,
      0 ≤ orbitTerm A P σ C a w d Γ n 1 g + orbitTerm A P σ C a w d Γ n (-1) g := fun g hg =>
    (hT g).ge.trans (add_le_add (h1 g hg 1).1 (h1 g hg (-1)).1)
  refine (exists_of_sum_eq hd hi hN hZ h2
    (indexValue_eq hd ha hcA hcB hqA hqAB hqBA hqB hp hm)).imp_right fun h hI i hiA => ?_
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h hI i hiA
  refine ⟨h3, h4, h5, h6, h7, fun g hg s => (h1 g hg s).2 ?_ i h3 h4⟩
  have h9 := h8 g hg
  have h10 : T 1 g ≤ _ := (h1 g hg 1).1
  have h11 : T (-1) g ≤ _ := (h1 g hg (-1)).1
  rcases Int.units_eq_one_or s with rfl | rfl
  · change orbitTerm A P σ C a w d Γ n 1 g ≤ T 1 g
    linarith [hT g]
  · change orbitTerm A P σ C a w d Γ n (-1) g ≤ T (-1) g
    linarith [hT g]

end EmbeddedContact

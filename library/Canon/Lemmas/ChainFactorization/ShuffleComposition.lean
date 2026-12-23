/-
Composites of shuffles.
-/
import Canon.Lemmas.ChainFactorization.EilenbergZilber.Combinatorics

/-!
# Composites of shuffles

A shuffle of `p` steps with `q + r` steps followed by one of `q` with `r`, and a shuffle of
`p + q` with `r` steps followed by one of `p` with `q`, both amount to a colouring of
`0, …, n - 1` in three colours; the product of the two signs is the sign of the colouring.
This is the combinatorial content of the associativity of the shuffle product.

## Main results

* `ChainFactorization.Shuffle.sum_pairs_eq`: the two iterated sums over shuffles agree.
-/

open ChainFactorization.EilenbergZilber Finset

namespace ChainFactorization.Shuffle

variable {n p q : ℕ}

/-- The colourings: two disjoint sets of steps of sizes `p` and `q`. -/
def colourings (n p q : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((range n).powersetCard p ×ˢ (range n).powersetCard q).filter fun x => Disjoint x.1 x.2

/-- Counting below `k` is additive on disjoint sets. -/
theorem lv_union {A B : Finset ℕ} (h : Disjoint A B) (k : ℕ) :
    EZ.lv (A ∪ B) k = EZ.lv A k + EZ.lv B k := by
  rw [EZ.lv, EZ.lv, EZ.lv, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

/-- The position of a member among the members of its set is below their number. -/
theorem lv_lt_card {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : EZ.lv S x < S.card := by
  have h1 : EZ.lv S (x + 1) = EZ.lv S x + 1 := by rw [EZ.lv_succ, if_pos hx]
  have := EZ.lv_le_card S (x + 1)
  omega

/-- The position among the members is injective on the set. -/
theorem lv_injOn (S : Finset ℕ) : Set.InjOn (EZ.lv S) S := by
  intro x hx y hy h
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h1 : EZ.lv S (x + 1) = EZ.lv S x + 1 := by rw [EZ.lv_succ, if_pos (mem_coe.1 hx)]
    have := EZ.lv_mono S hlt
    simp only [Nat.succ_eq_add_one] at this
    omega
  · exact heq
  · have h1 : EZ.lv S (y + 1) = EZ.lv S y + 1 := by rw [EZ.lv_succ, if_pos (mem_coe.1 hy)]
    have := EZ.lv_mono S hgt
    simp only [Nat.succ_eq_add_one] at this
    omega

/-- The positions of the members of `S` fill `0, …, #S - 1`. -/
theorem image_lv (S : Finset ℕ) : S.image (EZ.lv S) = range S.card := by
  refine eq_of_subset_of_card_le (image_subset_iff.2 fun x hx => mem_range.2 (lv_lt_card hx)) ?_
  rw [card_image_of_injOn (lv_injOn S), card_range]

/-- A subset of `S`, read on the positions: counting below a position is counting in the subset. -/
theorem lv_image_lv {S A : Finset ℕ} (hA : A ⊆ S) (x : ℕ) :
    EZ.lv (A.image (EZ.lv S)) (EZ.lv S x) = EZ.lv A x := by
  change ((A.image (EZ.lv S)).filter fun y => y < EZ.lv S x).card = (A.filter (· < x)).card
  rw [filter_image, card_image_of_injOn ((lv_injOn S).mono fun y hy =>
    mem_coe.2 (hA (mem_filter.1 (mem_coe.1 hy)).1))]
  congr 1
  refine filter_congr fun a ha => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hx
    have := EZ.lv_mono S (not_lt.1 hx)
    omega
  · have h1 : EZ.lv S (a + 1) = EZ.lv S a + 1 := by rw [EZ.lv_succ, if_pos (hA ha)]
    have := EZ.lv_mono S (show a + 1 ≤ x from h)
    omega

/-- The members whose positions lie in `T` have exactly the positions `T`. -/
theorem image_lv_filter {S T : Finset ℕ} {c : ℕ} (hc : S.card = c) (hT : T ⊆ range c) :
    (S.filter fun a => EZ.lv S a ∈ T).image (EZ.lv S) = T := by
  ext t
  simp only [mem_image, mem_filter]
  refine ⟨fun ⟨a, ha, e⟩ => e ▸ ha.2, fun h => ?_⟩
  obtain ⟨a, ha, e⟩ := mem_image.1 (show t ∈ S.image (EZ.lv S) by rw [image_lv, hc]; exact hT h)
  exact ⟨a, ⟨ha, e ▸ h⟩, e⟩

/-- Pairs from two disjoint sets are ordered one way or the other. -/
theorem sum_lv_add_sum_lv {A B : Finset ℕ} (h : Disjoint A B) :
    ∑ a ∈ A, EZ.lv B a + ∑ b ∈ B, EZ.lv A b = A.card * B.card := by
  simp only [EZ.lv, card_filter]
  rw [sum_comm (s := B), ← sum_add_distrib]
  have hab : ∀ a ∈ A,
      (∑ b ∈ B, if b < a then 1 else 0) + (∑ b ∈ B, if a < b then 1 else 0) = B.card :=
    fun a ha => by
      rw [← sum_add_distrib, card_eq_sum_ones]
      refine sum_congr rfl fun b hb => ?_
      have : a ≠ b := disjoint_iff_ne.1 h a ha b hb
      split_ifs <;> omega
  rw [sum_congr rfl hab, sum_const, smul_eq_mul]

/-- The positions of the members sum to the sum of the first natural numbers. -/
theorem sum_lv_self (S : Finset ℕ) : ∑ a ∈ S, EZ.lv S a = ∑ m ∈ range S.card, m := by
  rw [← image_lv S, sum_image (lv_injOn S)]

/-- The sum of the first `a + b` numbers. -/
theorem sum_range_add_id (a b : ℕ) :
    ∑ m ∈ range (a + b), m = ∑ m ∈ range a, m + ∑ m ∈ range b, m + a * b := by
  rw [sum_range_add, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  ring

/-- Both ways of composing two shuffles give the sign of the colouring. -/
theorem sgn_mul_sgn {A B : Finset ℕ} (hB : B ⊆ range n) (h : Disjoint A B) :
    EZ.sgn (A.card + B.card) (A ∪ B) * EZ.sgn A.card (A.image (EZ.lv (A ∪ B))) =
      EZ.sgn A.card A * EZ.sgn B.card (B.image (EZ.lv (range n \ A))) := by
  have hBc : B ⊆ range n \ A := fun b hb =>
    mem_sdiff.2 ⟨hB hb, fun ha => disjoint_left.1 h ha hb⟩
  unfold EZ.sgn
  rw [sum_image ((lv_injOn _).mono fun a ha => mem_coe.2 (mem_union_left _ (mem_coe.1 ha))),
    sum_image ((lv_injOn _).mono fun b hb => mem_coe.2 (hBc (mem_coe.1 hb))),
    sum_union h, sum_range_add_id, ← pow_add, ← pow_add]
  apply EZ.negpow
  have e1 : ∑ a ∈ A, EZ.lv (A ∪ B) a = ∑ a ∈ A, EZ.lv A a + ∑ a ∈ A, EZ.lv B a := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => lv_union h a
  have e2 : ∑ b ∈ B, EZ.lv (range n \ A) b + ∑ b ∈ B, EZ.lv A b = ∑ b ∈ B, b := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b hb => EZ.lv_compl A b (mem_range.1 (hB hb)).le
  have e3 := sum_lv_add_sum_lv h
  have e4 := sum_lv_self A
  omega

/-- A shuffle of `p + q` with the rest, followed by one of `p` with `q`, is a colouring. -/
theorem sum_pairs_left {M : Type*} [AddCommMonoid M] (f : Finset ℕ → Finset ℕ → M) :
    ∑ S ∈ (range n).powersetCard (p + q), ∑ T ∈ (range (p + q)).powersetCard p, f S T =
      ∑ x ∈ colourings n p q, f (x.1 ∪ x.2) (x.1.image (EZ.lv (x.1 ∪ x.2))) := by
  rw [← sum_product']
  refine (sum_nbij' (fun x : Finset ℕ × Finset ℕ => (x.1 ∪ x.2, x.1.image (EZ.lv (x.1 ∪ x.2))))
    (fun y : Finset ℕ × Finset ℕ =>
        (y.1.filter fun a => EZ.lv y.1 a ∈ y.2, y.1.filter fun a => EZ.lv y.1 a ∉ y.2))
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · rintro ⟨A, B⟩ hx
    simp only [colourings, mem_filter, mem_product, mem_powersetCard] at hx
    obtain ⟨⟨⟨hA, hAc⟩, hB, hBc⟩, hd⟩ := hx
    simp only [mem_product, mem_powersetCard] at *
    have hc : (A ∪ B).card = p + q := by rw [card_union_of_disjoint hd, hAc, hBc]
    refine ⟨⟨union_subset hA hB, hc⟩, ?_, ?_⟩
    · rw [← hc, ← image_lv]; exact image_subset_image subset_union_left
    · rw [card_image_of_injOn ((lv_injOn _).mono fun a ha =>
        mem_coe.2 (mem_union_left _ (mem_coe.1 ha))), hAc]
  · rintro ⟨S, T⟩ hy
    simp only [mem_product, mem_powersetCard] at hy
    obtain ⟨⟨hS, hSc⟩, hT, hTc⟩ := hy
    simp only [colourings, mem_filter, mem_product, mem_powersetCard]
    have himg := image_lv_filter hSc hT
    have hAc : (S.filter fun a => EZ.lv S a ∈ T).card = p := by
      rw [← card_image_of_injOn ((lv_injOn S).mono fun a ha =>
        mem_coe.2 (mem_filter.1 (mem_coe.1 ha)).1), himg, hTc]
    refine ⟨⟨⟨(filter_subset _ _).trans hS, hAc⟩, (filter_subset _ _).trans hS, ?_⟩,
      disjoint_filter_filter_not _ _ _⟩
    have := card_filter_add_card_filter_not (s := S) (fun a => EZ.lv S a ∈ T)
    omega
  · rintro ⟨A, B⟩ hx
    simp only [colourings, mem_filter, mem_product, mem_powersetCard] at hx
    obtain ⟨⟨⟨hA, hAc⟩, hB, hBc⟩, hd⟩ := hx
    have key : ∀ a ∈ A ∪ B, EZ.lv (A ∪ B) a ∈ A.image (EZ.lv (A ∪ B)) ↔ a ∈ A := by
      refine fun a ha => ⟨fun h => ?_, fun h => mem_image_of_mem _ h⟩
      obtain ⟨a', ha', e⟩ := mem_image.1 h
      exact lv_injOn _ (mem_coe.2 ha) (mem_coe.2 (mem_union_left _ ha')) e.symm ▸ ha'
    refine Prod.ext ?_ ?_ <;> ext a <;> simp only [mem_filter]
    · exact ⟨fun h => (key a h.1).1 h.2,
        fun h => ⟨mem_union_left _ h, mem_image_of_mem _ h⟩⟩
    · refine ⟨fun h => (mem_union.1 h.1).resolve_left fun h' => h.2 ((key a h.1).2 h'),
        fun h => ⟨mem_union_right _ h, fun h' =>
          disjoint_left.1 hd ((key a (mem_union_right _ h)).1 h') h⟩⟩
  · rintro ⟨S, T⟩ hy
    simp only [mem_product, mem_powersetCard] at hy
    obtain ⟨⟨hS, hSc⟩, hT, hTc⟩ := hy
    have hU : (S.filter fun a => EZ.lv S a ∈ T) ∪ (S.filter fun a => EZ.lv S a ∉ T) = S :=
      filter_union_filter_not_eq _ S
    simp only [hU]
    exact Prod.ext rfl (image_lv_filter hSc hT)

/-- A shuffle of `p` with the rest, followed by one of `q` with the others, is a colouring. -/
theorem sum_pairs_right {M : Type*} [AddCommMonoid M]
    (f : Finset ℕ → Finset ℕ → M) :
    ∑ A ∈ (range n).powersetCard p, ∑ U ∈ (range (n - p)).powersetCard q, f A U =
      ∑ x ∈ colourings n p q, f x.1 (x.2.image (EZ.lv (range n \ x.1))) := by
  rw [← sum_product']
  refine (sum_nbij' (fun x : Finset ℕ × Finset ℕ => (x.1, x.2.image (EZ.lv (range n \ x.1))))
    (fun y : Finset ℕ × Finset ℕ =>
        (y.1, (range n \ y.1).filter fun b => EZ.lv (range n \ y.1) b ∈ y.2))
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · rintro ⟨A, B⟩ hx
    simp only [colourings, mem_filter, mem_product, mem_powersetCard] at hx
    obtain ⟨⟨⟨hA, hAc⟩, hB, hBc⟩, hd⟩ := hx
    simp only [mem_product, mem_powersetCard]
    have hsub : B ⊆ range n \ A := fun b hb =>
      mem_sdiff.2 ⟨hB hb, fun ha => disjoint_left.1 hd ha hb⟩
    refine ⟨⟨hA, hAc⟩, ?_, ?_⟩
    · rw [← hAc, show n - A.card = (range n \ A).card by
        rw [card_sdiff_of_subset hA, card_range], ← image_lv]
      exact image_subset_image hsub
    · rw [card_image_of_injOn ((lv_injOn _).mono fun b hb => mem_coe.2 (hsub (mem_coe.1 hb))),
        hBc]
  · rintro ⟨A, U⟩ hy
    simp only [mem_product, mem_powersetCard] at hy
    obtain ⟨⟨hA, hAc⟩, hU, hUc⟩ := hy
    simp only [colourings, mem_filter, mem_product, mem_powersetCard]
    have hc : (range n \ A).card = n - p := by rw [card_sdiff_of_subset hA, card_range, hAc]
    refine ⟨⟨⟨hA, hAc⟩, (filter_subset _ _).trans sdiff_subset, ?_⟩,
      disjoint_left.2 fun a ha hb => (mem_sdiff.1 (mem_filter.1 hb).1).2 ha⟩
    rw [← card_image_of_injOn ((lv_injOn (range n \ A)).mono fun a ha =>
        mem_coe.2 (mem_filter.1 (mem_coe.1 ha)).1), image_lv_filter hc hU, hUc]
  · rintro ⟨A, B⟩ hx
    simp only [colourings, mem_filter, mem_product, mem_powersetCard] at hx
    obtain ⟨⟨⟨hA, hAc⟩, hB, hBc⟩, hd⟩ := hx
    have hsub : B ⊆ range n \ A := fun b hb =>
      mem_sdiff.2 ⟨hB hb, fun ha => disjoint_left.1 hd ha hb⟩
    refine Prod.ext rfl ?_
    ext b
    simp only [mem_filter]
    refine ⟨fun h => ?_, fun h => ⟨hsub h, mem_image_of_mem _ h⟩⟩
    obtain ⟨b', hb', e⟩ := mem_image.1 h.2
    exact lv_injOn _ (mem_coe.2 h.1) (mem_coe.2 (hsub hb')) e.symm ▸ hb'
  · rintro ⟨A, U⟩ hy
    simp only [mem_product, mem_powersetCard] at hy
    obtain ⟨⟨hA, hAc⟩, hU, hUc⟩ := hy
    simp only
    exact Prod.ext rfl
      (image_lv_filter (by rw [card_sdiff_of_subset hA, card_range, hAc]) hU)

/-- The two iterated sums over shuffles agree, for any function of the three degeneracies. -/
theorem sum_pairs_eq {M : Type*} [AddCommGroup M] {r : ℕ} (h : p + q + r = n)
    (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → M)
    (hF : ∀ f f' g g' k k', (∀ x ≤ n, f x = f' x) → (∀ x ≤ n, g x = g' x) →
      (∀ x ≤ n, k x = k' x) → F f g k = F f' g' k') :
    ∑ S ∈ (range n).powersetCard (p + q), ∑ T ∈ (range (p + q)).powersetCard p,
        (EZ.sgn (p + q) S * EZ.sgn p T) • F (fun x => EZ.lv T (EZ.lv S x))
          (fun x => EZ.lv S x - EZ.lv T (EZ.lv S x)) (fun x => x - EZ.lv S x) =
      ∑ A ∈ (range n).powersetCard p, ∑ U ∈ (range (q + r)).powersetCard q,
        (EZ.sgn p A * EZ.sgn q U) • F (fun x => EZ.lv A x)
          (fun x => EZ.lv U (x - EZ.lv A x))
          (fun x => (x - EZ.lv A x) - EZ.lv U (x - EZ.lv A x)) := by
  rw [sum_pairs_left, show q + r = n - p by omega, sum_pairs_right]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨A, B⟩ := x
  simp only [colourings, mem_filter, mem_product, mem_powersetCard] at hx
  obtain ⟨⟨⟨hA, hAc⟩, hB, hBc⟩, hd⟩ := hx
  simp only
  have hsub : B ⊆ range n \ A := fun b hb =>
    mem_sdiff.2 ⟨hB hb, fun ha => disjoint_left.1 hd ha hb⟩
  congr 1
  · rw [← hAc, ← hBc]; exact sgn_mul_sgn hB hd
  · apply hF <;> intro x hx' <;> have e := EZ.lv_compl A x hx' <;>
      have u := lv_union hd x <;> have l := lv_image_lv (S := A ∪ B) (A := A) subset_union_left x
    · exact l
    all_goals
      have k : EZ.lv (B.image (EZ.lv (range n \ A))) (x - EZ.lv A x) = EZ.lv B x := by
        rw [show x - EZ.lv A x = EZ.lv (range n \ A) x by omega]; exact lv_image_lv hsub x
    · rw [l, k]; omega
    · rw [k]; omega

end ChainFactorization.Shuffle

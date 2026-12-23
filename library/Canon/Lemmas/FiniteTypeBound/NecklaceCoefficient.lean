import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# The coefficient that separates necklace polynomials

A necklace polynomial is a sum over pairs of colours `(i, j)` of `(X j - X i) ^ (2 * b)` times one
factor for each gadget, the factor of a gadget `ν` being, up to terms with fewer new colours, the
sum over both ends of `∏ r ∈ ν, ∑ f, (X f - X i) ^ r`. We show that, when there are just enough
colours, the coefficient of a monomial with full support and exponents at most `b` is nonzero
exactly when its exponents are `b`, `b` and the numbers in the gadgets.
-/

noncomputable section

namespace FiniteTypeBound

open MvPolynomial Finset

variable {ι : Type*} [DecidableEq ι]

/-- The polynomials in which every monomial has at most `K` colours besides `i` and `j`. -/
def lowerPart (i j : ι) (K : ℕ) : Submodule ℚ (MvPolynomial ι ℚ) :=
  restrictSupport ℚ {m | (m.support \ {i, j}).card ≤ K}

variable [Fintype ι]

/-- The product over one gadget of the sums over a new colour, seen from the colour `i`. -/
def sideFactor (ν : List ℕ) (i : ι) : MvPolynomial ι ℚ :=
  (ν.map fun r => ∑ f, (X f - X i) ^ r).prod

/-- The main part of the factor of one gadget between the colours `i` and `j`. -/
def mainFactor (ν : List ℕ) (i j : ι) : MvPolynomial ι ℚ :=
  sideFactor ν i + sideFactor ν j

/-- The necklace polynomial with `2 * b` legs on the main cycle and gadget factors `κ`. -/
def necklaceSum (b : ℕ) (νs : List (List ℕ)) (κ : ι → ι → List ℕ → MvPolynomial ι ℚ) :
    MvPolynomial ι ℚ :=
  ∑ i, ∑ j, (X j - X i) ^ (2 * b) * (νs.map (κ i j)).prod

namespace Necklace

/-- The exponents with at most `k` colours besides `i, j`, and with weight on them at most `R` if
there are `k` of them. -/
def fullSet (i j : ι) (k R : ℕ) : Set (ι →₀ ℕ) :=
  {m | (m.support \ {i, j}).card < k ∨
    (m.support \ {i, j}).card ≤ k ∧ ∑ c ∈ univ \ {i, j}, m c ≤ R}

/-- The exponents of `fullSet i j k R` below the top: fewer colours or less weight. -/
def lowSet (i j : ι) (k R : ℕ) : Set (ι →₀ ℕ) :=
  {m | (m.support \ {i, j}).card < k ∨
    (m.support \ {i, j}).card ≤ k ∧ ∑ c ∈ univ \ {i, j}, m c < R}

variable {i j : ι} {k k' R R' : ℕ}

/-- `lowSet` lies in `fullSet`. -/
theorem lowSet_subset : lowSet i j k R ⊆ fullSet i j k R :=
  fun _ h => h.imp_right fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.le⟩

omit [Fintype ι] in
/-- The colours of a sum of exponents are at most the colours of the summands. -/
theorem card_support_add_le (i j : ι) (m m' : ι →₀ ℕ) :
    ((m + m').support \ {i, j}).card ≤ (m.support \ {i, j}).card + (m'.support \ {i, j}).card :=
  (card_le_card ((sdiff_subset_sdiff Finsupp.support_add Subset.rfl).trans
    (union_sdiff_distrib _ _ _).le)).trans (card_union_le _ _)

/-- Products respect `fullSet`. -/
theorem mul_mem_full {p q : MvPolynomial ι ℚ} (hp : p ∈ restrictSupport ℚ (fullSet i j k R))
    (hq : q ∈ restrictSupport ℚ (fullSet i j k' R')) :
    p * q ∈ restrictSupport ℚ (fullSet i j (k + k') (R + R')) := by
  refine restrictSupport_mono ℚ ?_
    ((restrictSupport_add ℚ _ _).ge (Submodule.mul_mem_mul hp hq))
  rintro _ ⟨m, hm, m', hm', rfl⟩
  have := card_support_add_le i j m m'
  have : ∑ c ∈ univ \ {i, j}, (m + m') c =
      ∑ c ∈ univ \ {i, j}, m c + ∑ c ∈ univ \ {i, j}, m' c := by simp [sum_add_distrib]
  rcases hm with h | ⟨h, h'⟩ <;> rcases hm' with g | ⟨g, g'⟩ <;>
    simp only [fullSet, Set.mem_ofPred_eq] <;> omega

/-- A product with a factor below the top is below the top. -/
theorem mul_mem_low {p q : MvPolynomial ι ℚ} (hp : p ∈ restrictSupport ℚ (lowSet i j k R))
    (hq : q ∈ restrictSupport ℚ (fullSet i j k' R')) :
    p * q ∈ restrictSupport ℚ (lowSet i j (k + k') (R + R')) := by
  refine restrictSupport_mono ℚ ?_
    ((restrictSupport_add ℚ _ _).ge (Submodule.mul_mem_mul hp hq))
  rintro _ ⟨m, hm, m', hm', rfl⟩
  have := card_support_add_le i j m m'
  have : ∑ c ∈ univ \ {i, j}, (m + m') c =
      ∑ c ∈ univ \ {i, j}, m c + ∑ c ∈ univ \ {i, j}, m' c := by simp [sum_add_distrib]
  rcases hm with h | ⟨h, h'⟩ <;> rcases hm' with g | ⟨g, g'⟩ <;>
    simp only [lowSet, Set.mem_ofPred_eq] <;> omega

/-- `Q` is the top of `P` at level `(k, R)`: it lies there and differs from `P` below it. -/
def IsTop (i j : ι) (k R : ℕ) (P Q : MvPolynomial ι ℚ) : Prop :=
  Q ∈ restrictSupport ℚ (fullSet i j k R) ∧ P - Q ∈ restrictSupport ℚ (lowSet i j k R)

/-- A polynomial with a top at a level lies at that level. -/
theorem IsTop.mem {P Q : MvPolynomial ι ℚ} (h : IsTop i j k R P Q) :
    P ∈ restrictSupport ℚ (fullSet i j k R) := by
  simpa using add_mem (restrictSupport_mono ℚ lowSet_subset h.2) h.1

/-- The top of a product is the product of the tops. -/
theorem IsTop.mul {P Q P' Q' : MvPolynomial ι ℚ} (h : IsTop i j k R P Q)
    (h' : IsTop i j k' R' P' Q') : IsTop i j (k + k') (R + R') (P * P') (Q * Q') := by
  refine ⟨mul_mem_full h.1 h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + (P' - Q') * Q := by ring
  rw [e]
  refine add_mem (mul_mem_low h.2 h'.mem) ?_
  have := mul_mem_low h'.2 h.1
  rwa [add_comm k', add_comm R'] at this

/-- A polynomial in `X i`, `X j` alone has itself as top at level `(0, 0)`. -/
theorem isTop_zero {P : MvPolynomial ι ℚ} (h : ∀ m ∈ P.support, m.support ⊆ {i, j}) :
    IsTop i j 0 0 P P := by
  refine ⟨(mem_restrictSupport_iff ℚ).2 fun m hm => Or.inr ⟨?_, ?_⟩, by simp⟩
  · rw [sdiff_eq_empty_iff_subset.2 (h m hm)]; simp
  · refine (sum_eq_zero fun c hc => ?_).le
    by_contra hne
    exact (mem_sdiff.1 hc).2 (h m hm (Finsupp.mem_support_iff.2 hne))

/-- The top of a product over a list is the product of the tops. -/
theorem IsTop.listProd {α : Type*} {F G : α → MvPolynomial ι ℚ} {d e : α → ℕ} :
    ∀ l : List α, (∀ a ∈ l, IsTop i j (d a) (e a) (F a) (G a)) →
      IsTop i j (l.map d).sum (l.map e).sum (l.map F).prod (l.map G).prod
  | [], _ => by
    refine isTop_zero fun m hm => ?_
    rw [List.map_nil, List.prod_nil] at hm
    rw [Finset.mem_singleton.1 (support_one.subset hm)]
    simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h a (List.mem_cons_self ..)).mul
      (IsTop.listProd l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The top of a sum over a new colour is the sum of the powers of the colours other than the two
ends. -/
theorem isTop_sum_pow {e : ι} (he : e ∈ ({i, j} : Finset ι)) (r : ℕ) :
    IsTop i j 1 r (∑ f, (X f - X e) ^ r) (∑ f ∈ univ \ {i, j}, X f ^ r) := by
  have hsing : ∀ f a, ((Finsupp.single f a : ι →₀ ℕ).support \ {i, j}).card ≤ 1 := fun f a =>
    (card_le_card sdiff_subset).trans
      ((card_le_card Finsupp.support_single_subset).trans (card_singleton f).le)
  refine ⟨sum_mem fun f hf => ?_, ?_⟩
  · rw [X_pow_eq_monomial, monomial_mem_restrictSupport]
    refine Or.inl (Or.inr ⟨hsing f r, ?_⟩)
    rw [sum_eq_single f (fun c _ hc => Finsupp.single_eq_of_ne hc) (fun h => absurd hf h),
      Finsupp.single_eq_same]
  rw [← sum_sdiff (subset_univ ({i, j} : Finset ι)), add_sub_right_comm, ← sum_sub_distrib]
  refine add_mem (sum_mem fun f hf => ?_) (sum_mem fun f hf => ?_)
  · rw [sub_pow, sum_range_succ]
    have hlast : (-1 : MvPolynomial ι ℚ) ^ (r + r) * X f ^ r * X e ^ (r - r) *
        ((r.choose r : ℕ) : MvPolynomial ι ℚ) = X f ^ r := by simp [← two_mul, pow_mul]
    rw [hlast, add_sub_cancel_right]
    refine sum_mem fun a ha => ?_
    have hmon : (-1 : MvPolynomial ι ℚ) ^ (a + r) * X f ^ a * X e ^ (r - a) *
        ((r.choose a : ℕ) : MvPolynomial ι ℚ) =
        monomial (Finsupp.single f a + Finsupp.single e (r - a))
          ((-1 : ℚ) ^ (a + r) * r.choose a) := by
      rw [show (-1 : MvPolynomial ι ℚ) ^ (a + r) = C ((-1 : ℚ) ^ (a + r)) by simp,
        ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), X_pow_eq_monomial, X_pow_eq_monomial,
        C_mul_monomial,
        monomial_mul, mul_comm _ (C _), C_mul_monomial]
      ring_nf
    rw [hmon, monomial_mem_restrictSupport]
    have he' : (Finsupp.single e (r - a)).support \ {i, j} = ∅ :=
      sdiff_eq_empty_iff_subset.2
        (Finsupp.support_single_subset.trans (singleton_subset_iff.2 he))
    refine Or.inl (Or.inr ⟨?_, ?_⟩)
    · refine (card_support_add_le i j _ _).trans ?_
      rw [he', card_empty, add_zero]
      exact hsing f a
    · have hz : ∀ c ∈ univ \ {i, j}, (Finsupp.single e (r - a) : ι →₀ ℕ) c = 0 := fun c hc =>
        Finsupp.single_eq_of_ne fun h => (mem_sdiff.1 hc).2 (h ▸ he)
      simp only [Finsupp.add_apply, sum_add_distrib, sum_eq_zero hz, add_zero]
      rw [sum_eq_single f (fun c _ hc => Finsupp.single_eq_of_ne hc) (fun h => absurd hf h),
        Finsupp.single_eq_same]
      exact mem_range.1 ha
  · refine (mem_restrictSupport_iff ℚ).2 fun m hm => Or.inl ?_
    have hsupp : m.support ⊆ ({i, j} : Finset ι) := fun c hc => by
      have hc' : c ∈ ((X f - X e) ^ r : MvPolynomial ι ℚ).vars :=
        (mem_vars_iff_mem_support _).2 ⟨m, hm, hc⟩
      have := (vars_pow _ r) hc'
      rcases mem_union.1 (vars_sub_subset _ this) with h | h
      · rw [vars_X, mem_singleton] at h; exact h ▸ hf
      · rw [vars_X, mem_singleton] at h; exact h ▸ he
    rw [sdiff_eq_empty_iff_subset.2 hsupp, card_empty]
    exact one_pos

/-- The top of the main factor of a gadget. -/
theorem isTop_mainFactor (ν : List ℕ) (i j : ι) :
    IsTop i j ν.length ν.sum (mainFactor ν i j)
      (2 * (ν.map fun r => ∑ f ∈ univ \ {i, j}, X f ^ r).prod) := by
  have h : ∀ e ∈ ({i, j} : Finset ι), IsTop i j ν.length ν.sum (sideFactor ν e)
      (ν.map fun r => ∑ f ∈ univ \ {i, j}, X f ^ r).prod := fun e he => by
    simpa [sideFactor] using IsTop.listProd (d := fun _ => 1) (e := id) ν
      fun r _ => isTop_sum_pow (i := i) (j := j) he r
  obtain ⟨h₁, h₂⟩ := h i (by simp)
  obtain ⟨h₃, h₄⟩ := h j (by simp)
  rw [two_mul]
  refine ⟨add_mem h₁ h₃, ?_⟩
  rw [mainFactor, add_sub_add_comm]
  exact add_mem h₂ h₄

omit [Fintype ι] [DecidableEq ι] in
/-- A product of power sums over `s` is a sum of monomials, one for each list of colours in `s`. -/
theorem listProd_sum_X_pow (rs : List ℕ) (s : Finset ι) :
    (rs.map fun r => ∑ f ∈ s, (X f : MvPolynomial ι ℚ) ^ r).prod =
      ∑ g ∈ Fintype.piFinset fun _ : Fin rs.length => s,
        monomial (∑ t, Finsupp.single (g t) rs[t]) 1 := by
  rw [← Fin.prod_univ_fun_getElem, prod_univ_sum]
  exact sum_congr rfl fun g _ => by rw [monomial_sum_one]; simp [X_pow_eq_monomial]

/-- A colouring of the numbers in `rs` by the colours besides `i, j` gives `μ` exactly when the
values of `μ` there are those numbers. -/
theorem exists_colouring_iff {μ : ι →₀ ℕ} (hμ : ∀ c, 1 ≤ μ c) (rs : List ℕ) (i j : ι)
    (hcard : (univ \ ({i, j} : Finset ι)).card = rs.length) :
    (∃ g ∈ Fintype.piFinset fun _ : Fin rs.length => univ \ ({i, j} : Finset ι),
        ∀ c ∈ univ \ ({i, j} : Finset ι), (∑ t, Finsupp.single (g t) rs[t] : ι →₀ ℕ) c = μ c) ↔
      (univ \ ({i, j} : Finset ι)).val.map μ = (rs : Multiset ℕ) := by
  constructor
  · rintro ⟨g, hg, hgμ⟩
    rw [Fintype.mem_piFinset] at hg
    have himg : univ.image g = univ \ {i, j} := by
      refine subset_antisymm (fun c hc => ?_) fun c hc => ?_
      · obtain ⟨t, -, rfl⟩ := mem_image.1 hc; exact hg t
      · by_contra hne
        have h0 := hgμ c hc
        rw [Finsupp.finsetSum_apply, sum_eq_zero] at h0
        · exact absurd h0.symm (Nat.one_le_iff_ne_zero.1 (hμ c))
        · exact fun t _ => Finsupp.single_eq_of_ne fun e =>
            hne (mem_image.2 ⟨t, mem_univ t, e.symm⟩)
    have hinj : Function.Injective g := by
      have := card_image_iff.1
        (show (univ.image g).card = (univ : Finset (Fin rs.length)).card by
          rw [himg, hcard, card_univ, Fintype.card_fin])
      exact fun a a' h => this (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ a')) h
    have hval : ∀ t, μ (g t) = rs[t] := fun t => by
      rw [← hgμ _ (hg t), Finsupp.finsetSum_apply, sum_eq_single t, Finsupp.single_eq_same]
      · exact fun t' _ h => Finsupp.single_eq_of_ne fun e => h (hinj e.symm)
      · exact fun h => absurd (mem_univ t) h
    rw [← himg, image_val_of_injOn hinj.injOn, Multiset.map_map,
      show μ ∘ g = fun t => rs[t] from funext hval, Fin.univ_val_map]
    simp
  · intro h
    have key : ∀ (l : List ι) (rs : List ℕ), (l.map μ).Perm rs →
        ∃ l' : List ι, l'.Perm l ∧ l'.map μ = rs := by
      intro l rs h
      induction rs generalizing l with
      | nil => exact ⟨[], by simpa using h, rfl⟩
      | cons r rs ih =>
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (h.mem_iff.2 (List.mem_cons_self ..))
        have hp := List.perm_cons_erase hc
        obtain ⟨l', hl', hl''⟩ := ih (l.erase c)
          ((List.perm_cons _).1 ((hp.map μ).symm.trans h))
        exact ⟨c :: l', (hl'.cons c).trans hp.symm, by simp [hl'']⟩
    obtain ⟨l, hl, rfl⟩ := key (univ \ ({i, j} : Finset ι)).toList rs <| by
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, coe_toList, h]
    refine ⟨fun t => l.get (t.cast (List.length_map _)), Fintype.mem_piFinset.2 fun t => ?_,
      fun c hc => ?_⟩
    · exact mem_toList.1 (hl.mem_iff.1 (List.get_mem ..))
    · obtain ⟨t, ht⟩ := List.mem_iff_get.1 (hl.mem_iff.2 (mem_toList.2 hc))
      have hnd : l.Nodup := hl.nodup_iff.2 (nodup_toList _)
      rw [Finsupp.finsetSum_apply, sum_eq_single (t.cast (List.length_map _).symm)]
      · simp [← ht]
      · exact fun t' _ h' => Finsupp.single_eq_of_ne fun e => h' <| by
          have := hnd.injective_get (e.symm.trans ht.symm)
          ext; simpa using congrArg Fin.val this
      · exact fun h' => absurd (mem_univ _) h'

/-- The coefficient of a monomial with full support and exponents at most `b` in the top of one
term: a sign and a binomial times the number of colourings of the new colours by the numbers. -/
theorem coeff_topTerm {b : ℕ} {i j : ι} (hij : i ≠ j) (rs : List ℕ) (μ : ι →₀ ℕ) :
    coeff μ ((X j - X i) ^ (2 * b) * (rs.map fun r => ∑ f ∈ univ \ {i, j}, X f ^ r).prod) =
      ∑ g ∈ Fintype.piFinset fun _ : Fin rs.length => univ \ ({i, j} : Finset ι),
        if (∀ c ∈ univ \ ({i, j} : Finset ι), (∑ t, Finsupp.single (g t) rs[t] : ι →₀ ℕ) c = μ c) ∧
            μ i + μ j = 2 * b then
          (-1) ^ (μ j + 2 * b) * ((2 * b).choose (μ j) : ℚ) else 0 := by
  rw [listProd_sum_X_pow, mul_sum, coeff_sum]
  refine sum_congr rfl fun g hg => ?_
  rw [Fintype.mem_piFinset] at hg
  set ν : ι →₀ ℕ := ∑ t, Finsupp.single (g t) rs[t] with hν
  have hνij : ν i = 0 ∧ ν j = 0 := by
    constructor <;>
    · rw [hν, Finsupp.finsetSum_apply]
      exact sum_eq_zero fun t _ => Finsupp.single_eq_of_ne fun e => by
        have := (mem_sdiff.1 (hg t)).2; simp [← e] at this
  rw [sub_pow, sum_mul, coeff_sum]
  have hterm : ∀ a, (-1 : MvPolynomial ι ℚ) ^ (a + 2 * b) * X j ^ a * X i ^ (2 * b - a) *
        (((2 * b).choose a : ℕ) : MvPolynomial ι ℚ) * monomial ν 1 =
      monomial (Finsupp.single j a + Finsupp.single i (2 * b - a) + ν)
        ((-1 : ℚ) ^ (a + 2 * b) * (2 * b).choose a) := fun a => by
    rw [show monomial (Finsupp.single j a + Finsupp.single i (2 * b - a) + ν)
        ((-1 : ℚ) ^ (a + 2 * b) * (2 * b).choose a) =
        monomial (Finsupp.single j a + Finsupp.single i (2 * b - a))
          ((-1 : ℚ) ^ (a + 2 * b) * (2 * b).choose a) * monomial ν 1 by
      rw [monomial_mul, mul_one]]
    congr 1
    rw [show (-1 : MvPolynomial ι ℚ) ^ (a + 2 * b) = C ((-1 : ℚ) ^ (a + 2 * b)) by simp,
      ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), X_pow_eq_monomial, X_pow_eq_monomial,
      C_mul_monomial,
      monomial_mul, mul_comm _ (C _), C_mul_monomial]
    ring_nf
  simp only [hterm, coeff_monomial]
  have hiff : ∀ a ∈ range (2 * b + 1),
      Finsupp.single j a + Finsupp.single i (2 * b - a) + ν = μ ↔
        a = μ j ∧ ((∀ c ∈ univ \ ({i, j} : Finset ι), ν c = μ c) ∧ μ i + μ j = 2 * b) := by
    intro a ha
    have ha' := mem_range.1 ha
    constructor
    · rintro rfl
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
        Finsupp.single_eq_of_ne hij.symm, hνij.1, hνij.2, add_zero, zero_add]
      refine ⟨trivial, fun c hc => ?_, by omega⟩
      obtain ⟨hci, hcj⟩ := not_or.1 (by simpa using (mem_sdiff.1 hc).2)
      simp [Finsupp.single_eq_of_ne hci, Finsupp.single_eq_of_ne hcj]
    · rintro ⟨rfl, hrest, hsum⟩
      ext c
      by_cases hci : c = i
      · subst hci
        simp [Finsupp.single_eq_of_ne hij, hνij.1]
        omega
      by_cases hcj : c = j
      · subst hcj
        simp [Finsupp.single_eq_of_ne hci, hνij.2]
      simp [Finsupp.single_eq_of_ne hci, Finsupp.single_eq_of_ne hcj, hrest c (by simp [hci, hcj])]
  rw [sum_congr rfl fun a ha => if_congr (hiff a ha) rfl rfl]
  simp only [ite_and, sum_ite_eq', mem_range]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | (exfalso; omega)

end Necklace

open Necklace in
/-- **The separating coefficient**: with `νs.flatten.length + 2` colours, the coefficient of a
monomial with full support, exponents at most `b` and the degree of the necklace polynomial
vanishes unless its exponents are `b`, `b` and the numbers in the gadgets, and not then. -/
theorem coeff_necklaceSum_eq_zero_iff (b : ℕ) (νs : List (List ℕ))
    (κ : ι → ι → List ℕ → MvPolynomial ι ℚ) (hν : ∀ ν ∈ νs, ν ≠ [])
    (hκ : ∀ ν ∈ νs, ∀ i j, i ≠ j → κ i j ν - mainFactor ν i j ∈ lowerPart i j (ν.length - 1))
    (hι : Fintype.card ι = νs.flatten.length + 2) (μ : ι →₀ ℕ) (hμ : ∀ c, 1 ≤ μ c ∧ μ c ≤ b)
    (hsum : ∑ c, μ c = 2 * b + νs.flatten.sum) :
    coeff μ (necklaceSum b νs κ) = 0 ↔
      Finset.univ.val.map μ ≠ b ::ₘ b ::ₘ (↑νs.flatten : Multiset ℕ) := by
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card ι)
  have hb : 1 ≤ b := (hμ c₀).1.trans (hμ c₀).2
  set rs := νs.flatten with hrs
  set C₀ : ℚ := (-1) ^ (b + 2 * b) * ((2 * b).choose b : ℚ) * 2 ^ νs.length with hC₀
  set S : ι × ι → Finset (Fin rs.length → ι) := fun p =>
    {g ∈ Fintype.piFinset fun _ => univ \ ({p.1, p.2} : Finset ι) |
      ∀ c ∈ univ \ ({p.1, p.2} : Finset ι), (∑ t, Finsupp.single (g t) rs[t] : ι →₀ ℕ) c = μ c}
    with hS
  set good : Finset (ι × ι) := {p | p.1 ≠ p.2 ∧ μ p.1 = b ∧ μ p.2 = b} with hgood
  have hcard : ∀ i j : ι, i ≠ j → (univ \ ({i, j} : Finset ι)).card = rs.length := fun i j h => by
    rw [card_sdiff_of_subset (subset_univ _), card_pair h, card_univ, hι]; omega
  have hterm : ∀ p : ι × ι,
      coeff μ ((X p.2 - X p.1) ^ (2 * b) * (νs.map (κ p.1 p.2)).prod) =
        if p ∈ good then C₀ * (S p).card else 0 := by
    rintro ⟨i, j⟩
    dsimp only
    rcases eq_or_ne i j with rfl | hij
    · rw [sub_self, zero_pow (by omega), zero_mul, coeff_zero, if_neg (by simp [hgood])]
    have htop := (isTop_zero (i := i) (j := j)
        (P := ((X j - X i) ^ (2 * b) : MvPolynomial ι ℚ)) fun m hm c hc => by
          have := vars_sub_subset _ ((vars_pow _ _) ((mem_vars_iff_mem_support _).2 ⟨m, hm, hc⟩))
          simpa [vars_X, or_comm] using this).mul
      (IsTop.listProd (d := List.length) (e := List.sum) (F := κ i j)
        (G := fun ν => 2 * (ν.map fun r => ∑ f ∈ univ \ {i, j}, X f ^ r).prod) νs fun ν hν' => by
          obtain ⟨h₁, h₂⟩ := isTop_mainFactor ν i j
          refine ⟨h₁, ?_⟩
          rw [← sub_add_sub_cancel _ (mainFactor ν i j)]
          refine add_mem (restrictSupport_mono ℚ (fun m hm => Or.inl ?_) (hκ ν hν' i j hij)) h₂
          have : 0 < ν.length := List.length_pos_iff.2 (hν ν hν')
          simp only [Set.mem_ofPred_eq] at hm
          omega)
    rw [zero_add, zero_add, ← List.length_flatten, ← List.sum_flatten] at htop
    have hlow : μ ∉ lowSet i j rs.length rs.sum := by
      have h1 : μ.support = univ := eq_univ_of_forall fun c =>
        Finsupp.mem_support_iff.2 (Nat.one_le_iff_ne_zero.1 (hμ c).1)
      have h2 := sum_sdiff (f := fun c => μ c) (subset_univ ({i, j} : Finset ι))
      rw [sum_pair hij, hsum] at h2
      simp only [lowSet, Set.mem_ofPred_eq, h1, hcard i j hij]
      have := (hμ i).2
      have := (hμ j).2
      omega
    have hzero := by_contra fun h =>
      hlow ((mem_restrictSupport_iff ℚ).1 htop.2 (mem_support_iff.2 h))
    rw [coeff_sub, sub_eq_zero] at hzero
    rw [hzero]
    have hprod : (νs.map fun ν => (2 : MvPolynomial ι ℚ) *
          (ν.map fun r => ∑ f ∈ univ \ {i, j}, X f ^ r).prod).prod =
        C ((2 : ℚ) ^ νs.length) * (rs.map fun r => ∑ f ∈ univ \ {i, j}, X f ^ r).prod := by
      rw [List.prod_map_mul, List.map_flatten, List.prod_flatten, List.map_map]
      simp only [Function.comp_def, List.map_const', List.prod_replicate, map_pow, map_ofNat]
    rw [hprod, mul_left_comm, coeff_C_mul, coeff_topTerm hij]
    have hsplit : μ i + μ j = 2 * b ↔ μ i = b ∧ μ j = b := by
      have := (hμ i).2
      have := (hμ j).2
      omega
    by_cases hg : μ i = b ∧ μ j = b
    · rw [if_pos (show (i, j) ∈ good by simp [hgood, hij, hg.1, hg.2])]
      rw [hg.1, hg.2]
      simp only [← two_mul, and_true, ← sum_filter, sum_const, nsmul_eq_mul, hS, hC₀]
      ring
    · rw [if_neg (show (i, j) ∉ good by simp [hgood, hij]; tauto)]
      simp [hsplit, hg]
  rw [necklaceSum, ← Fintype.sum_prod_type'
      (fun i j => (X j - X i) ^ (2 * b) * (νs.map (κ i j)).prod), coeff_sum,
    sum_congr rfl fun p _ => hterm p, sum_ite_mem, univ_inter, ← mul_sum,
    mul_eq_zero, or_iff_right (by
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) (by simp)
      exact_mod_cast (Nat.choose_pos (by omega)).ne'),
    ← Nat.cast_sum, Nat.cast_eq_zero, sum_eq_zero_iff]
  simp only [card_eq_zero, hS, filter_eq_empty_iff]
  constructor
  · intro h heq
    have hi : b ∈ univ.val.map μ := by simp [heq]
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hi
    rw [← Multiset.cons_erase (show i ∈ (univ : Finset ι).val from mem_univ i), Multiset.map_cons,
      hi, Multiset.cons_inj_right] at heq
    have hj : b ∈ (univ.val.erase i).map μ := by simp [heq]
    obtain ⟨j, hj', hj⟩ := Multiset.mem_map.1 hj
    rw [← Multiset.cons_erase hj', Multiset.map_cons, hj, Multiset.cons_inj_right] at heq
    have hij : i ≠ j := fun e => by
      subst e
      exact ((univ : Finset ι).nodup.mem_erase_iff.1 hj').1 rfl
    have hset : (univ.val.erase i).erase j = (univ \ ({i, j} : Finset ι)).val := by
      rw [← erase_val, ← erase_val]
      congr 1
      ext c
      simp [and_comm]
    rw [hset, ← exists_colouring_iff (fun c => (hμ c).1) rs i j (hcard i j hij)] at heq
    obtain ⟨g, hg, hg'⟩ := heq
    exact h (i, j) (by simp [hgood, hij, hi, hj]) hg hg'
  · rintro hne ⟨i, j⟩ hp g hg hg'
    simp only [hgood, mem_filter, mem_univ, true_and] at hp
    apply hne
    have := (exists_colouring_iff (fun c => (hμ c).1) rs i j (hcard i j hp.1)).1 ⟨g, hg, hg'⟩
    rw [← union_sdiff_of_subset (subset_univ ({i, j} : Finset ι)), ← disjUnion_eq_union _ _
      disjoint_sdiff, disjUnion_val, Multiset.map_add, this]
    simp [hp.1, hp.2.1, hp.2.2]

end FiniteTypeBound

end

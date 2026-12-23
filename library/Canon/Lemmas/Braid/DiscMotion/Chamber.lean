import Canon.Lemmas.Braid.DiscMotion.Segment

/-!
# Chambers of configurations and pattern neighbourhoods

The tuples of points of the plane whose real parts are pairwise distinct fall into chambers, one
for each order of the labels from left to right.  A chamber is a convex set of injective tuples
and contains exactly one standard configuration.  Every injective tuple `Q` has a *pattern
neighbourhood*: the tuples in which every strict inequality between real parts, and between
imaginary parts, of two points of `Q` persists.  It is open and convex, its tuples are injective,
and its tuples with pairwise distinct real parts are dense enough: every open set of tuples
contains one.  This file also holds the combinatorics of the orders: two different orders
differ on two labels that are neighbours in the first, and exchanging these lowers the number
of pairs of labels on which the orders differ.

## Main definitions

* `Braid.chamber α`: the tuples in which the label `j` is left of the label `k` whenever
  `α j < α k`.
* `Braid.patternNhd Q`: the pattern neighbourhood of the tuple `Q`.
* `Braid.inversions α β`: the pairs of labels that `α` and `β` order differently.
* `Braid.swapRe a b R`: the tuple `R` with the real parts of the points `a` and `b` exchanged,
  scaled by one half.
-/

namespace Braid

variable {n : ℕ}

/-- A convex combination of two strict inequalities between real numbers. -/
theorem convexComb_lt {a b x x' y y' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < x') (hy : y < y') : a * x + b * y < a * x' + b * y' := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

/-! ### Chambers -/

/-- The chamber of the order `α` of the labels: the tuples of points of the plane in which the
label `j` has a smaller real part than the label `k` whenever `α j < α k`.  So `α k` is the place
of the label `k` when the points are counted from left to right. -/
def chamber (α : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) :=
  {R | ∀ j k, α j < α k → (R j).re < (R k).re}

/-- The real parts of the points of a tuple of a chamber are pairwise distinct. -/
theorem injective_re_of_mem_chamber {α : Equiv.Perm (Fin n)} {R : Fin n → ℂ}
    (hR : R ∈ chamber α) : Function.Injective fun k => (R k).re := by
  intro j k hjk
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (α.injective h)) with h | h
  · exact (hR j k h).ne hjk
  · exact (hR k j h).ne' hjk

/-- A chamber is a convex set of injective tuples. -/
theorem injConvex_chamber (α : Equiv.Perm (Fin n)) : InjConvex (chamber α) := by
  refine ⟨fun R hR S hS a b ha hb hab j k hjk => ?_, fun R hR j k hjk => ?_⟩
  · simpa using convexComb_lt ha hb hab (hR j k hjk) (hS j k hjk)
  · exact injective_re_of_mem_chamber hR (congrArg Complex.re hjk)

/-- The standard configuration with the labels permuted by `α` lies in the chamber of `α`. -/
theorem stdConf_mem_chamber (α : Equiv.Perm (Fin n)) : (stdConf n α).1 ∈ chamber α := by
  intro j k hjk
  rw [stdConf_apply, stdConf_apply, Complex.ofReal_re, Complex.ofReal_re]
  exact standardCoord_strictMono n hjk

/-- A tuple lies in the chamber of at most one order. -/
theorem chamber_eq {α β : Equiv.Perm (Fin n)} {R : Fin n → ℂ} (hα : R ∈ chamber α)
    (hβ : R ∈ chamber β) : α = β := by
  have hmono : StrictMono fun p => β (α.symm p) := by
    intro p q hpq
    have h1 : (R (α.symm p)).re < (R (α.symm q)).re :=
      hα _ _ (by simpa using hpq)
    by_contra hcon
    rcases eq_or_lt_of_le (not_lt.1 hcon) with h | h
    · have h2 : q = p := α.symm.injective (β.injective h)
      subst h2
      exact lt_irrefl _ hpq
    · exact lt_asymm h1 (hβ _ _ h)
  ext k
  have h := le_antisymm (hmono.apply_le (x := α k)) (hmono.le_apply (x := α k))
  simp only [Equiv.symm_apply_apply] at h
  rw [h]

/-- A tuple whose points have pairwise distinct real parts lies in a chamber. -/
theorem exists_mem_chamber {R : Fin n → ℂ} (hR : Function.Injective fun k => (R k).re) :
    ∃ α : Equiv.Perm (Fin n), R ∈ chamber α := by
  classical
  -- the place of a label is the number of labels to its left
  have hlt : ∀ k : Fin n, (Finset.univ.filter fun j => (R j).re < (R k).re).card < n := by
    intro k
    have h1 : (Finset.univ.filter fun j => (R j).re < (R k).re) ⊂ Finset.univ :=
      Finset.filter_ssubset.2 ⟨k, Finset.mem_univ k, lt_irrefl _⟩
    simpa using Finset.card_lt_card h1
  have hmono : ∀ j k, (R j).re < (R k).re →
      (Finset.univ.filter fun i => (R i).re < (R j).re).card <
        (Finset.univ.filter fun i => (R i).re < (R k).re).card := by
    intro j k hjk
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨j, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans hjk⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hjk⟩
    · simp
  have hinj : Function.Injective fun k : Fin n =>
      (⟨(Finset.univ.filter fun j => (R j).re < (R k).re).card, hlt k⟩ : Fin n) := by
    intro j k hjk
    have hjk' := congrArg Fin.val hjk
    simp only at hjk'
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hR h)) with h | h
    · exact (hmono j k h).ne hjk'
    · exact (hmono k j h).ne' hjk'
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun j k hjk => ?_⟩
  by_contra hcon
  rcases eq_or_lt_of_le (not_lt.1 hcon) with h | h
  · have h2 : k = j := hR h
    subst h2
    exact lt_irrefl _ hjk
  · exact lt_asymm hjk (hmono k j h)

/-! ### Pattern neighbourhoods -/

/-- The pattern neighbourhood of a tuple `Q` of points of the plane: the tuples in which every
strict inequality between the real parts of two points of `Q`, and every strict inequality
between their imaginary parts, still holds. -/
def patternNhd (Q : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {R | ∀ j k, ((Q j).re < (Q k).re → (R j).re < (R k).re) ∧
    ((Q j).im < (Q k).im → (R j).im < (R k).im)}

/-- A tuple lies in its own pattern neighbourhood. -/
theorem mem_patternNhd_self (Q : Fin n → ℂ) : Q ∈ patternNhd Q :=
  fun _ _ => ⟨id, id⟩

/-- A pattern neighbourhood is open. -/
theorem isOpen_patternNhd (Q : Fin n → ℂ) : IsOpen (patternNhd Q) := by
  have h : patternNhd Q = ⋂ j, ⋂ k, ({R : Fin n → ℂ | (Q j).re < (Q k).re → (R j).re < (R k).re} ∩
      {R : Fin n → ℂ | (Q j).im < (Q k).im → (R j).im < (R k).im}) := by
    ext R
    simp only [patternNhd, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [h]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => IsOpen.inter ?_ ?_
  · by_cases hjk : (Q j).re < (Q k).re
    · simp only [hjk, forall_const]
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · simp only [hjk, IsEmpty.forall_iff, Set.ofPred_true, isOpen_univ]
  · by_cases hjk : (Q j).im < (Q k).im
    · simp only [hjk, forall_const]
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · simp only [hjk, IsEmpty.forall_iff, Set.ofPred_true, isOpen_univ]

/-- The pattern neighbourhood of an injective tuple is a convex set of injective tuples. -/
theorem injConvex_patternNhd {Q : Fin n → ℂ} (hQ : Function.Injective Q) :
    InjConvex (patternNhd Q) := by
  refine ⟨fun R hR S hS a b ha hb hab j k => ⟨fun hjk => ?_, fun hjk => ?_⟩,
    fun R hR j k hjk => ?_⟩
  · simpa using convexComb_lt ha hb hab ((hR j k).1 hjk) ((hS j k).1 hjk)
  · simpa using convexComb_lt ha hb hab ((hR j k).2 hjk) ((hS j k).2 hjk)
  · by_contra hne
    have hQne : Q j ≠ Q k := fun h => hne (hQ h)
    have hre := congrArg Complex.re hjk
    have him := congrArg Complex.im hjk
    by_cases h1 : (Q j).re = (Q k).re
    · have h2 : (Q j).im ≠ (Q k).im := fun h => hQne (Complex.ext h1 h)
      rcases lt_or_gt_of_ne h2 with h | h
      · exact ((hR j k).2 h).ne him
      · exact ((hR k j).2 h).ne' him
    · rcases lt_or_gt_of_ne h1 with h | h
      · exact ((hR j k).1 h).ne hre
      · exact ((hR k j).1 h).ne' hre

/-- Every open set of tuples of points of the plane that contains a tuple contains a tuple whose
points have pairwise distinct real parts: move the point with the label `k` to the right by
`ε k`, for a small `ε` outside a finite set. -/
theorem exists_mem_injective_re {U : Set (Fin n → ℂ)} (hU : IsOpen U) {Q : Fin n → ℂ}
    (hQ : Q ∈ U) : ∃ R ∈ U, Function.Injective fun k => (R k).re := by
  classical
  set f : ℝ → Fin n → ℂ := fun ε k => Q k + ((ε * (k : ℕ) : ℝ) : ℂ) with hf
  have hcont : Continuous f := by fun_prop
  have h0 : f 0 = Q := by
    funext k
    simp [hf]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) 0 (by simpa [h0] using hQ)
  set T : Finset ℝ := Finset.univ.image fun p : Fin n × Fin n =>
    ((Q p.2).re - (Q p.1).re) / (((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) with hT
  obtain ⟨ε, hε, hεT⟩ := (Set.Ioo_infinite hδ).exists_notMem_finset T
  refine ⟨f ε, hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε.1]
    exact hε.2), fun j k hjk => ?_⟩
  by_contra hne
  apply hεT
  have hjk' : (Q j).re + ε * ((j : ℕ) : ℝ) = (Q k).re + ε * ((k : ℕ) : ℝ) := by
    simpa [hf] using hjk
  have hd : (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) ≠ 0 := by
    intro h
    exact hne (Fin.ext (by exact_mod_cast sub_eq_zero.1 h))
  rw [hT, Finset.mem_image]
  refine ⟨(j, k), Finset.mem_univ _, ?_⟩
  simp only
  rw [div_eq_iff hd]
  linarith

/-! ### Orders of the labels -/

/-- Exchanging two neighbouring values keeps the order of two values, unless they are the two
values exchanged. -/
theorem adjSwap_lt_adjSwap {i : Fin (n - 1)} {x y : Fin n}
    (h : BraidGroup.adjSwap n i x < BraidGroup.adjSwap n i y) :
    x < y ∨ ((x : ℕ) = i + 1 ∧ (y : ℕ) = i) := by
  revert h
  simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> intro h <;> (try simp only at h) <;> omega

/-- Two values in their natural order stay in it when two neighbouring values are exchanged,
unless they are the two values exchanged. -/
theorem adjSwap_lt_adjSwap_of_lt {i : Fin (n - 1)} {x y : Fin n} (h : x < y)
    (hxy : ¬((x : ℕ) = i ∧ (y : ℕ) = i + 1)) :
    BraidGroup.adjSwap n i x < BraidGroup.adjSwap n i y := by
  revert h hxy
  simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> intro h hxy <;> (try simp only) <;> omega

/-- Exchanging the neighbouring values `i` and `i + 1` after `α` is exchanging before `α` the
two labels that `α` sends to them. -/
theorem adjSwap_mul_eq {i : Fin (n - 1)} {α : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : (α a : ℕ) = i) (hb : (α b : ℕ) = i + 1) :
    BraidGroup.adjSwap n i * α = α * Equiv.swap a b := by
  have h1 : (⟨i.val, by omega⟩ : Fin n) = α a := Fin.ext ha.symm
  have h2 : (⟨i.val + 1, by omega⟩ : Fin n) = α b := Fin.ext hb.symm
  rw [Equiv.mul_swap_eq_swap_mul, BraidGroup.adjSwap, h1, h2]

/-- Two different orders of the labels differ on two labels that are neighbours in the first
one. -/
theorem exists_adjacent_inversion {α β : Equiv.Perm (Fin n)} (h : α ≠ β) :
    ∃ a b : Fin n, (α b : ℕ) = α a + 1 ∧ β b < β a := by
  by_contra hcon
  push Not at hcon
  apply h
  have hstep : ∀ p q : Fin n, (q : ℕ) = p + 1 → β (α.symm p) < β (α.symm q) := by
    intro p q hpq
    refine lt_of_le_of_ne (hcon _ _ (by simpa using hpq)) fun h1 => ?_
    have h2 : p = q := α.symm.injective (β.injective h1)
    rw [h2] at hpq
    omega
  have hmono : StrictMono fun p => β (α.symm p) := by
    have key : ∀ (d : ℕ) (p q : Fin n), (q : ℕ) = p + d + 1 →
        β (α.symm p) < β (α.symm q) := by
      intro d
      induction d with
      | zero => exact fun p q hpq => hstep p q (by omega)
      | succ d ih =>
        intro p q hpq
        exact (ih p ⟨p + d + 1, by omega⟩ rfl).trans (hstep _ q (by simp only; omega))
    intro p q hpq
    exact key (q - p - 1) p q (by have := Fin.lt_def.1 hpq; omega)
  ext k
  have h1 := le_antisymm (hmono.apply_le (x := α k)) (hmono.le_apply (x := α k))
  simp only [Equiv.symm_apply_apply] at h1
  rw [h1]

/-- The pairs of labels that the orders `α` and `β` put in different orders, listed in the order
of `α`. -/
def inversions (α β : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => α p.1 < α p.2 ∧ β p.2 < β p.1

/-- Exchanging two labels that are neighbours in the order `α` and that `β` puts in the other
order lowers the number of pairs of labels on which the two orders differ. -/
theorem card_inversions_adjSwap_lt {i : Fin (n - 1)} {α β : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : (α a : ℕ) = i) (hb : (α b : ℕ) = i + 1) (hβ : β b < β a) :
    (inversions (BraidGroup.adjSwap n i * α) β).card < (inversions α β).card := by
  have hab : α a < α b := by
    rw [Fin.lt_def]
    omega
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun p hp => ?_).2 ⟨(a, b), ?_, ?_⟩)
  · rw [inversions, Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_, hp.2.2⟩
    rcases adjSwap_lt_adjSwap hp.2.1 with h1 | ⟨h1, h2⟩
    · exact h1
    · have h3 : p.1 = b := α.injective (Fin.ext (by omega))
      have h4 : p.2 = a := α.injective (Fin.ext (by omega))
      rw [h3, h4] at hp
      exact absurd hp.2.2 (lt_asymm hβ)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hβ⟩
  · rw [inversions, Finset.mem_filter]
    rintro ⟨-, h1, -⟩
    rw [adjSwap_mul_eq ha hb] at h1
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
    exact lt_asymm h1 hab

/-! ### Exchanging two real parts -/

/-- The tuple `R` with the real parts of the points with the labels `a` and `b` exchanged, and
then scaled by one half, which keeps the tuples of points of the unit disc in the disc. -/
noncomputable def swapRe (a b : Fin n) (R : Fin n → ℂ) : Fin n → ℂ :=
  fun k => ⟨(R (Equiv.swap a b k)).re / 2, (R k).im / 2⟩

/-- The real parts of the points of `swapRe a b R`. -/
theorem swapRe_re (a b : Fin n) (R : Fin n → ℂ) (k : Fin n) :
    (swapRe a b R k).re = (R (Equiv.swap a b k)).re / 2 :=
  rfl

/-- The imaginary parts of the points of `swapRe a b R`. -/
theorem swapRe_im (a b : Fin n) (R : Fin n → ℂ) (k : Fin n) :
    (swapRe a b R k).im = (R k).im / 2 :=
  rfl

/-- If the points of `R` lie in the open unit disc, so do the points of `swapRe a b R`. -/
theorem norm_swapRe_lt (a b : Fin n) {R : Fin n → ℂ} (hR : ∀ k, ‖R k‖ < 1) (k : Fin n) :
    ‖swapRe a b R k‖ < 1 := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (swapRe a b R k)
  have h2 := (Complex.abs_re_le_norm (R (Equiv.swap a b k))).trans_lt (hR _)
  have h3 := (Complex.abs_im_le_norm (R k)).trans_lt (hR k)
  rw [swapRe_re, swapRe_im, abs_div, abs_div, abs_two] at h1
  linarith

/-- If the points `a` and `b` of `Q` have the same real part, exchanging the real parts of the
points `a` and `b` keeps a tuple in the pattern neighbourhood of `Q`. -/
theorem swapRe_mem_patternNhd {a b : Fin n} {Q R : Fin n → ℂ} (hab : (Q a).re = (Q b).re)
    (hR : R ∈ patternNhd Q) : swapRe a b R ∈ patternNhd Q := by
  have hQ : ∀ k, (Q (Equiv.swap a b k)).re = (Q k).re := by
    intro k
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hab]
    · rw [h2, hab]
    · rfl
  refine fun j k => ⟨fun hjk => ?_, fun hjk => ?_⟩
  · rw [swapRe_re, swapRe_re]
    have h := (hR (Equiv.swap a b j) (Equiv.swap a b k)).1 (by rwa [hQ, hQ])
    linarith
  · rw [swapRe_im, swapRe_im]
    have h := (hR j k).2 hjk
    linarith

/-- Exchanging the real parts of two labels that are neighbours in the order `α` sends the
chamber of `α` to the chamber of the order with the two labels exchanged. -/
theorem swapRe_mem_chamber {i : Fin (n - 1)} {α : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : (α a : ℕ) = i) (hb : (α b : ℕ) = i + 1) {R : Fin n → ℂ} (hR : R ∈ chamber α) :
    swapRe a b R ∈ chamber (BraidGroup.adjSwap n i * α) := by
  rw [adjSwap_mul_eq ha hb]
  intro j k hjk
  rw [swapRe_re, swapRe_re]
  have h := hR (Equiv.swap a b j) (Equiv.swap a b k) (by simpa using hjk)
  linarith

end Braid

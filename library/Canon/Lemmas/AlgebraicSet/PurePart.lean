import Canon.AlgebraicSet.PurePart
import Canon.Lemmas.AlgebraicSet.PlaneCurve

/-!
# The part of pure dimension `d`: basic lemmas

Membership, invariance under Zariski closure, points and finite sets, the plane, and plane curves
over an algebraically closed field.
-/

namespace MvPolynomial

variable {σ : Type*} {K : Type*} [Field K]

/-- Membership in the part of pure dimension `d`, spelled out. -/
theorem mem_purePart {d : ℕ} {V : Set (σ → K)} {x : σ → K} :
    x ∈ purePart K d V ↔ ∃ P ∈ (vanishingIdeal K V).minimalPrimes,
      ringKrullDim (MvPolynomial σ K ⧸ P) = d ∧ x ∈ zeroLocus K P := by
  simp only [purePart, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, and_assoc]

/-- The part of pure dimension `d` lies in the Zariski closure. -/
theorem purePart_subset_zeroLocus_vanishingIdeal (d : ℕ) (V : Set (σ → K)) :
    purePart K d V ⊆ zeroLocus K (vanishingIdeal K V) := by
  intro x hx
  obtain ⟨P, hP, -, hx⟩ := mem_purePart.1 hx
  exact zeroLocus_anti_mono hP.1.2 hx

/-- A set and its Zariski closure have the same part of pure dimension `d`. -/
theorem purePart_zeroLocus_vanishingIdeal (d : ℕ) (V : Set (σ → K)) :
    purePart K d (zeroLocus K (vanishingIdeal K V)) = purePart K d V := by
  have h : vanishingIdeal K (zeroLocus K (vanishingIdeal K V)) = vanishingIdeal K V :=
    zeroLocus_vanishingIdeal_galoisConnection.u_l_u_eq_u V
  simp only [purePart, h]

/-- The empty set has no part of any dimension. -/
theorem purePart_empty (d : ℕ) : purePart K d (∅ : Set (σ → K)) = ∅ := by
  ext y
  rw [mem_purePart, vanishingIdeal_empty, Ideal.minimalPrimes_top]
  simp

/-- A point is its own part of dimension zero. -/
theorem purePart_zero_singleton (x : σ → K) : purePart K 0 {x} = {x} := by
  ext y
  rw [mem_purePart, minimalPrimes_vanishingIdeal_singleton]
  constructor
  · rintro ⟨P, rfl, -, hy⟩
    rwa [zeroLocus_vanishingIdeal_singleton] at hy
  · intro hy
    refine ⟨_, rfl, ?_, ?_⟩
    · simpa using ringKrullDim_quotient_vanishingIdeal_singleton x
    · rwa [zeroLocus_vanishingIdeal_singleton]

/-- A point has no part of positive dimension. -/
theorem purePart_singleton_of_ne_zero (x : σ → K) {d : ℕ} (hd : d ≠ 0) :
    purePart K d {x} = ∅ := by
  ext y
  rw [mem_purePart, minimalPrimes_vanishingIdeal_singleton]
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨P, rfl, hdim, -⟩
  rw [ringKrullDim_quotient_vanishingIdeal_singleton] at hdim
  exact hd (by exact_mod_cast hdim.symm)

/-- Adding a point does not change the part of positive dimension `d`. -/
theorem purePart_union_singleton {d : ℕ} (hd : d ≠ 0) (V : Set (σ → K)) (x : σ → K) :
    purePart K d (V ∪ {x}) = purePart K d V := by
  ext y
  rw [mem_purePart, mem_purePart, vanishingIdeal_union]
  constructor
  · rintro ⟨P, hP, hdim, hy⟩
    rcases mem_minimalPrimes_of_mem_minimalPrimes_inf hP with h | h
    · exact ⟨P, h, hdim, hy⟩
    · rw [minimalPrimes_vanishingIdeal_singleton] at h
      rw [h, ringKrullDim_quotient_vanishingIdeal_singleton] at hdim
      exact absurd hdim.symm (by exact_mod_cast hd)
  · rintro ⟨P, hP, hdim, hy⟩
    refine ⟨P, mem_minimalPrimes_inf_of_mem_minimalPrimes hP ?_, hdim, hy⟩
    intro Q _ hxQ hQP
    exfalso
    have hPx : vanishingIdeal K {x} = P :=
      Ideal.IsMaximal.eq_of_le inferInstance hP.1.1.ne_top (hxQ.trans hQP)
    rw [← hPx, ringKrullDim_quotient_vanishingIdeal_singleton] at hdim
    exact hd (by exact_mod_cast hdim.symm)

/-- Adding finitely many points does not change the part of positive dimension `d`. -/
theorem purePart_union_finite {d : ℕ} (hd : d ≠ 0) (V : Set (σ → K)) {F : Set (σ → K)}
    (hF : F.Finite) : purePart K d (V ∪ F) = purePart K d V := by
  induction F, hF using Set.Finite.induction_on with
  | empty => rw [Set.union_empty]
  | @insert x F _ _ ih =>
    rw [Set.insert_eq, Set.union_comm {x} F, ← Set.union_assoc, purePart_union_singleton hd, ih]

/-- A finite set has no part of positive dimension. -/
theorem purePart_finite {d : ℕ} (hd : d ≠ 0) {F : Set (σ → K)} (hF : F.Finite) :
    purePart K d F = ∅ := by
  rw [← Set.empty_union F, purePart_union_finite hd ∅ hF, purePart_empty]

/-- The affine plane over an infinite field is its own part of dimension two. -/
theorem purePart_two_univ [Infinite K] :
    purePart K 2 (Set.univ : Set (Fin 2 → K)) = Set.univ := by
  ext y
  rw [mem_purePart, vanishingIdeal_univ, Ideal.minimalPrimes_eq_subsingleton_self]
  simp only [Set.mem_univ, iff_true]
  exact ⟨⊥, rfl, by simpa using ringKrullDim_fin_two_quotient_bot (K := K), by simp⟩

/-- The affine plane over an infinite field has no part of dimension other than two. -/
theorem purePart_univ_of_ne_two [Infinite K] {d : ℕ} (hd : d ≠ 2) :
    purePart K d (Set.univ : Set (Fin 2 → K)) = ∅ := by
  ext y
  rw [mem_purePart, vanishingIdeal_univ, Ideal.minimalPrimes_eq_subsingleton_self]
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨P, rfl, hdim, -⟩
  rw [ringKrullDim_fin_two_quotient_bot] at hdim
  exact hd (by exact_mod_cast hdim.symm)

/-- Every plane algebraic set is the union of its parts of dimension zero, one and two. -/
theorem zeroLocus_vanishingIdeal_eq_union_purePart (V : Set (Fin 2 → K)) :
    zeroLocus K (vanishingIdeal K V) = purePart K 0 V ∪ purePart K 1 V ∪ purePart K 2 V := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [zeroLocus_eq_iUnion_minimalPrimes] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨P, hP, hxP⟩ := hx
    have hprime : P.IsPrime := hP.1.1
    have h2 : ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) ≤ 2 := by
      rw [← ringKrullDim_fin_two (K := K)]
      exact ringKrullDim_quotient_le P
    have h0 : 0 ≤ ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) := ringKrullDim_nonneg_of_nontrivial
    have key : ∀ d : WithBot ℕ∞, 0 ≤ d → d ≤ 2 → d = (0 : ℕ) ∨ d = (1 : ℕ) ∨ d = (2 : ℕ) := by
      intro d hd0 hd2
      induction d using WithBot.recBotCoe with
      | bot => simp at hd0
      | coe e =>
        have he2 : e ≤ 2 := by
          have h : ((e : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := hd2
          exact WithBot.coe_le_coe.1 h
        induction e using ENat.recTopCoe with
        | top => simp at he2
        | coe n =>
          have hn : n ≤ 2 := by exact_mod_cast he2
          interval_cases n
          · left; rfl
          · right; left; rfl
          · right; right; rfl
    rcases key _ h0 h2 with h | h | h
    · exact Or.inl (Or.inl (mem_purePart.2 ⟨P, hP, h, hxP⟩))
    · exact Or.inl (Or.inr (mem_purePart.2 ⟨P, hP, h, hxP⟩))
    · exact Or.inr (mem_purePart.2 ⟨P, hP, h, hxP⟩)
  · intro x hx
    rcases hx with (hx | hx) | hx <;> exact purePart_subset_zeroLocus_vanishingIdeal _ V hx

/-- In the plane the parts of different pure dimensions are disjoint: a point component lies on
no curve component, and the plane is a component only of a dense set. -/
theorem disjoint_purePart_fin_two (V : Set (Fin 2 → K)) {d e : ℕ} (hde : d ≠ e) :
    Disjoint (purePart K d V) (purePart K e V) := by
  rw [Set.disjoint_left]
  intro x hxd hxe
  obtain ⟨P, hP, hPd, hxP⟩ := mem_purePart.1 hxd
  obtain ⟨Q, hQ, hQe, hxQ⟩ := mem_purePart.1 hxe
  have hcast : ∀ {a b : ℕ}, ((a : ℕ) : WithBot ℕ∞) = ((b : ℕ) : WithBot ℕ∞) → a = b := by
    intro a b h
    exact_mod_cast h
  have hle : ∀ {R : Ideal (MvPolynomial (Fin 2) K)} {a : ℕ},
      ringKrullDim (MvPolynomial (Fin 2) K ⧸ R) = a → a ≤ 2 := by
    intro R a h
    have h2 : ringKrullDim (MvPolynomial (Fin 2) K ⧸ R) ≤ 2 := by
      rw [← ringKrullDim_fin_two (K := K)]
      exact ringKrullDim_quotient_le R
    rw [h] at h2
    exact_mod_cast h2
  have hd2 := hle hPd
  have he2 := hle hQe
  have key : P = Q → False := by
    intro h
    rw [h, hQe] at hPd
    exact hde (hcast hPd).symm
  interval_cases d
  · exact key (eq_of_mem_minimalPrimes_of_ringKrullDim_eq_zero hP hQ (by exact_mod_cast hPd) hxP hxQ)
  · interval_cases e
    · exact key (eq_of_mem_minimalPrimes_of_ringKrullDim_eq_zero hQ hP (by exact_mod_cast hQe)
        hxQ hxP).symm
    · exact hde rfl
    · exact key (eq_of_mem_minimalPrimes_of_ringKrullDim_eq_two hQ hP (by exact_mod_cast hQe)).symm
  · exact key (eq_of_mem_minimalPrimes_of_ringKrullDim_eq_two hP hQ (by exact_mod_cast hPd))

/-- The union of the one-dimensional irreducible components of a subset of the plane is a plane
curve: it is the zero set of one non-zero polynomial. -/
theorem exists_purePart_one_eq_zeroLocus_span_singleton (V : Set (Fin 2 → K)) :
    ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ purePart K 1 V = zeroLocus K (Ideal.span {f}) := by
  classical
  set S : Set (Ideal (MvPolynomial (Fin 2) K)) :=
    {P ∈ (vanishingIdeal K V).minimalPrimes | ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) = (1 : ℕ)}
    with hS
  have hfin : S.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal K V)).subset
      fun P hP => hP.1
  have hgen : ∀ P : Ideal (MvPolynomial (Fin 2) K), ∃ p : MvPolynomial (Fin 2) K,
      p ≠ 0 ∧ (P ∈ S → P = Ideal.span {p}) := by
    intro P
    by_cases hP : P ∈ S
    · obtain ⟨p, hp, hPp⟩ := exists_prime_span_singleton_eq_of_ringKrullDim_eq_one hP.1.1.1
        (by simpa using hP.2)
      exact ⟨p, hp.ne_zero, fun _ => hPp⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hP⟩
  choose g hg0 hg using hgen
  refine ⟨∏ P ∈ hfin.toFinset, g P, Finset.prod_ne_zero_iff.2 fun P _ => hg0 P, ?_⟩
  rw [zeroLocus_span_prod]
  ext x
  simp only [purePart, Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
  constructor
  · rintro ⟨P, hP, hx⟩
    exact ⟨P, hP, by rw [← hg P hP]; exact hx⟩
  · rintro ⟨P, hP, hx⟩
    exact ⟨P, hP, by rw [hg P hP]; exact hx⟩

section Curves

variable [IsAlgClosed K]

/-- A plane curve is pure of dimension one: the zero set of a non-zero polynomial in two
variables over an algebraically closed field is its own part of dimension one. -/
theorem purePart_one_zeroLocus_span_singleton {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) :
    purePart K 1 (zeroLocus K (Ideal.span {f})) = zeroLocus K (Ideal.span {f}) := by
  ext x
  rw [mem_purePart, vanishingIdeal_zeroLocus_eq_radical, Ideal.radical_minimalPrimes]
  constructor
  · rintro ⟨P, hP, -, hx⟩
    exact zeroLocus_anti_mono hP.1.2 hx
  · intro hx
    rw [zeroLocus_eq_iUnion_minimalPrimes] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨P, hP, hxP⟩ := hx
    exact ⟨P, hP, by simpa using ringKrullDim_quotient_of_mem_minimalPrimes_span_singleton hf hP,
      hxP⟩

/-- A plane curve has no part of dimension zero or two. -/
theorem purePart_zeroLocus_span_singleton_of_ne_one {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0)
    {d : ℕ} (hd : d ≠ 1) : purePart K d (zeroLocus K (Ideal.span {f})) = ∅ := by
  ext x
  rw [mem_purePart, vanishingIdeal_zeroLocus_eq_radical, Ideal.radical_minimalPrimes]
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨P, hP, hdim, -⟩
  rw [ringKrullDim_quotient_of_mem_minimalPrimes_span_singleton hf hP] at hdim
  exact hd (by exact_mod_cast hdim.symm)

/-- A plane curve together with a point off the curve: the part of dimension zero is the
point. -/
theorem purePart_zero_curve_union_singleton {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0)
    {x : Fin 2 → K} (hx : aeval x f ≠ 0) :
    purePart K 0 (zeroLocus K (Ideal.span {f}) ∪ {x}) = {x} := by
  have hfx : f ∉ vanishingIdeal K {x} := fun h => hx ((mem_vanishingIdeal_singleton_iff x f).1 h)
  ext y
  rw [mem_purePart, vanishingIdeal_union, vanishingIdeal_zeroLocus_eq_radical]
  constructor
  · rintro ⟨P, hP, hdim, hy⟩
    rcases mem_minimalPrimes_of_mem_minimalPrimes_inf hP with h | h
    · rw [Ideal.radical_minimalPrimes] at h
      rw [ringKrullDim_quotient_of_mem_minimalPrimes_span_singleton hf h] at hdim
      exact absurd hdim (by norm_num)
    · rw [minimalPrimes_vanishingIdeal_singleton] at h
      rw [h, zeroLocus_vanishingIdeal_singleton] at hy
      exact hy
  · intro hy
    refine ⟨vanishingIdeal K {x}, ?_, by
      simpa using ringKrullDim_quotient_vanishingIdeal_singleton x, by
      rwa [zeroLocus_vanishingIdeal_singleton]⟩
    rw [inf_comm]
    apply mem_minimalPrimes_inf_of_mem_minimalPrimes
    · rw [minimalPrimes_vanishingIdeal_singleton]
      rfl
    · intro Q _ hfQ hQx
      exact absurd (hQx (hfQ (Ideal.le_radical (Ideal.mem_span_singleton_self f)))) hfx

end Curves

end MvPolynomial

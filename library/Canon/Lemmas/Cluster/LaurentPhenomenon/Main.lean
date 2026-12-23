import Canon.Lemmas.Cluster.LaurentPhenomenon.TwoStep

/-!
# The Laurent phenomenon for exchange patterns with independent columns

Let a seed of a pattern with coefficients in an abelian group have linearly independent columns
and injective evaluation of Laurent polynomials in a field. Every variable of every seed obtained
from it by mutations is a Laurent polynomial in it. The proof is the induction of Fomin and
Zelevinsky on the length of the mutation sequence, with the coprimality of
`Cluster.LaurentPhenomenon.Seed.exists_coprime_of_three_steps`.

* `Cluster.LaurentPhenomenon.Path`: sequences of mutations.
* `Cluster.LaurentPhenomenon.Path.mem_range`: the theorem.
-/

namespace Cluster

namespace LaurentPhenomenon

open AddMonoidAlgebra

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {P : Type*} [CommGroup P] {A : Type*} [CommRing A] {K : Type*} [Field K]
  {R : CoeffRule P A} {f : A →+* K}

/-- The seed `S'` is reached from `S` by mutations at the labels of a list, the first first. -/
def Path (R : CoeffRule P A) (f : A →+* K) : List n → Seed n m P K → Seed n m P K → Prop
  | [], S, S' => S' = S
  | k :: w, S, S' => ∃ T, S.IsStep R f k T ∧ Path R f w T S'

/-- The hypotheses on a seed that are kept by mutation. -/
structure Seed.IsGood (f : A →+* K) (S : Seed n m P K) : Prop where
  /-- The principal part is skew-symmetrizable. -/
  valid : S.D.Valid
  /-- The columns are independent. -/
  indep : S.D.Indep
  /-- Laurent polynomials in the seed have independent values. -/
  injective : Function.Injective (S.ev f)

/-- Mutation keeps the hypotheses. -/
theorem Seed.IsGood.step [IsDomain A] {k : n} {S S' : Seed n m P K} (hS : S.IsGood f)
    (h : S.IsStep R f k S') : S'.IsGood f :=
  ⟨h.data ▸ hS.valid.mut R k, h.data ▸ hS.indep.mut R hS.valid k,
    h.injective hS.valid hS.injective⟩

/-- A seed has only one mutation at each label. -/
theorem Seed.IsStep.unique {k : n} {S T T' : Seed n m P K} (h : S.IsStep R f k T)
    (h' : S.IsStep R f k T') : T = T' := by
  obtain ⟨D, X⟩ := T
  obtain ⟨D', X'⟩ := T'
  have hX : X = X' := by
    funext l
    by_cases hl : l = Sum.inl k
    · exact Units.ext (by rw [hl]; exact h.new.trans h'.new.symm)
    · exact (h.others l hl).trans (h'.others l hl).symm
  have hD : D = D' := h.data.trans h'.data.symm
  rw [hX, hD]

omit [DecidableEq n] [DecidableEq m] [CommGroup P] in
/-- If every variable `x` of `S'` and every `x⁻¹ * c` are Laurent polynomials in `S`, then every
Laurent polynomial in `S'` becomes one in `S` after multiplication by a power of `c`. -/
theorem Seed.exists_mul_pow_mem_range {S S' : Seed n m P K}
    {c : AddMonoidAlgebra A (n ⊕ m → ℤ)}
    (hc : ∀ l, (S'.X l : K) ∈ (S.ev f).range ∧
      ((S'.X l)⁻¹ : Kˣ) * S.ev f c ∈ (S.ev f).range)
    (r : AddMonoidAlgebra A (n ⊕ m → ℤ)) :
    ∃ a : ℕ, S'.ev f r * S.ev f c ^ a ∈ (S.ev f).range := by
  classical
  set T : Set K := {z | ∃ a : ℕ, z * S.ev f c ^ a ∈ (S.ev f).range} with hT
  have hmem : ∀ {z}, z ∈ (S.ev f).range → z ∈ T := fun {z} hz => ⟨0, by simpa using hz⟩
  have hmul : ∀ z w, z ∈ T → w ∈ T → z * w ∈ T := by
    rintro z w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact mul_mem ha hb
  have hadd : ∀ z w, z ∈ T → w ∈ T → z + w ∈ T := by
    rintro z w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [add_mul]
    have hp : ∀ e : ℕ, S.ev f c ^ e ∈ (S.ev f).range := fun e =>
      pow_mem (show S.ev f c ∈ (S.ev f).range from ⟨c, rfl⟩) e
    refine add_mem ?_ ?_
    · rw [pow_add, ← mul_assoc]
      exact mul_mem ha (hp b)
    · rw [pow_add, mul_left_comm, mul_comm]
      exact mul_mem hb (hp a)
  have h1 : (1 : K) ∈ T := hmem (one_mem _)
  have hz : ∀ l (e : ℤ), ((S'.X l ^ e : Kˣ) : K) ∈ T := by
    intro l e
    obtain ⟨k, rfl | rfl⟩ := e.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact hmem (pow_mem (hc l).1 k)
    · refine ⟨k, ?_⟩
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, ← mul_pow]
      exact pow_mem (hc l).2 k
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [zero_mem]⟩
  | add r s hr hs =>
    rw [map_add]
    exact hadd _ _ hr hs
  | single g a =>
    have hfa : f a ∈ (S.ev f).range := ⟨single 0 a, by rw [S.ev_single]; simp⟩
    rw [S'.ev_single, Units.coe_prod]
    exact hmul _ _ (hmem hfa) (Finset.prod_induction _ (· ∈ T) hmul h1 fun l _ => hz l (g l))

/-- **The Laurent phenomenon.** Every variable of a seed reached by mutations is a Laurent
polynomial in the first seed. -/
theorem Path.mem_range [IsDomain A] {w : List n} {S S' : Seed n m P K} (hS : S.IsGood f)
    (hw : Path R f w S S') (l : n ⊕ m) : (S'.X l : K) ∈ (S.ev f).range := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w S S' l with
  | _ N ih =>
    match w, hw with
    | [], hw =>
      subst hw
      exact ⟨_, S'.ev_single_single f l⟩
    | [i], ⟨S₁, h₁, hw⟩ =>
      subst hw
      by_cases hl : l = Sum.inl i
      · exact hl ▸ ⟨_, h₁.new.symm⟩
      · rw [h₁.others l hl]
        exact ⟨_, S.ev_single_single f l⟩
    | i :: j :: rest, ⟨S₁, h₁, S₂, h₂, hw⟩ =>
      simp only [List.length_cons] at hlen
      by_cases hij : i = j
      · subst hij
        rw [h₂.unique (h₁.symm hS.valid)] at hw
        exact ih rest.length (by omega) (w := rest) hS hw l rfl
      have hS₁ := hS.step h₁
      have hS₂ := hS₁.step h₂
      obtain ⟨S₃, h₃⟩ := S₂.exists_isStep R hS₂.injective i
      -- the variable as a Laurent polynomial in the seeds after one and after three mutations
      obtain ⟨r₁, hr₁⟩ := ih (rest.length + 1) (by omega) hS₁
        (w := j :: rest) ⟨S₂, h₂, hw⟩ l (by simp)
      obtain ⟨r₃, hr₃⟩ := ih (rest.length + 1) (by omega) (hS₂.step h₃)
        (w := i :: rest) ⟨S₂, h₃.symm hS₂.valid, hw⟩ l (by simp)
      obtain ⟨φ, a, c, hp, hc, hX⟩ :=
        Seed.exists_coprime_of_three_steps hij hS.valid hS.indep h₁ h₂ h₃
      have hX₁ : ∀ l', (S₁.X l' : K) ∈ (S.ev f).range ∧
          ((S₁.X l')⁻¹ : Kˣ) * S.ev f (newVar R S.D i) ∈ (S.ev f).range := by
        intro l'
        by_cases hl : l' = Sum.inl i
        · subst hl
          refine ⟨⟨_, h₁.new.symm⟩, 1, ?_⟩
          rw [map_one, ← h₁.new, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        · rw [h₁.others l' hl]
          exact ⟨⟨_, S.ev_single_single f l'⟩,
            single (-Pi.single l' 1) 1 * newVar R S.D i, by
              rw [map_mul, S.ev_single_neg_single]⟩
      obtain ⟨e₁, u₁, hu₁⟩ := Seed.exists_mul_pow_mem_range hX₁ r₁
      obtain ⟨e₃, u₃, hu₃⟩ := Seed.exists_mul_pow_mem_range hX r₃
      rw [hr₁] at hu₁
      rw [hr₃] at hu₃
      have heq : c ^ e₃ * u₁ = newVar R S.D i ^ e₁ * u₃ := hS.injective (by
        rw [map_mul, map_mul, map_pow, map_pow, hu₁, hu₃]
        ring)
      obtain ⟨q, hq⟩ : newVar R S.D i ^ e₁ ∣ u₁ :=
        dvd_of_dvd_mul_of_homog_of_topUnit (hp.pow e₁) (hc.pow e₃) ⟨u₃, heq⟩
      refine ⟨q, ?_⟩
      have hne : S.ev f (newVar R S.D i) ^ e₁ ≠ 0 :=
        pow_ne_zero _ (h₁.new ▸ Units.ne_zero _)
      refine mul_left_cancel₀ hne ?_
      rw [← map_pow, ← map_mul, ← hq, hu₁, map_pow, mul_comm]

end LaurentPhenomenon

end Cluster

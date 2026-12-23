import Canon.FurtherNotions.StronglyAmenable.Witnesses.Word
import Canon.Subfactor.Witnesses.JonesTowerAmplification

/-!
# The tower of words in a finite family of unitaries

Let `A` be a star-subalgebra of a star-algebra `C` and `W p`, `p : Fin n`, unitaries of `C` that
normalise `A`. The tower of words has as its level `k` the span of the elements
`E_{st} ⊗ w_s a w_t⋆`, where `E_{st}` are the matrix units of the first `k` tensor factors of the
infinite tensor power of `M_n(ℂ)`, `w_s` is the alternating word `W (s 0) * (W (s 1))⋆ * ⋯` with `k`
factors, and `a` lies in `A`. The level `0` is `A`, and the level `1` consists of the matrices with
entries `W p * a p q * (W q)⋆`: this is the tower of a diagonal inclusion.

## Main definition

* `ComparisonTheorems.StronglyAmenable.DiagonalTower.wordLevel`: the levels of the tower.

## Main result

* `ComparisonTheorems.StronglyAmenable.DiagonalTower.isAlgebraicJonesTower_wordLevel`: with the Jones
  projections of the tower of matrix algebras the levels have the algebraic properties of the
  iterated basic construction.
-/

open scoped TensorProduct
open TensorTower Subfactor

namespace ComparisonTheorems.StronglyAmenable

namespace DiagonalTower

/-! ### The matrix units of the sites below `k` -/

section Units

variable {n : ℕ}

/-- The values of the sequence `s` at the sites below `k`. -/
def cut (k : ℕ) (s : ℕ → Fin n) : Config n (Finset.range k) := fun a => s a

/-- Two sequences have the same values at the sites below `k`. -/
theorem cut_eq_iff {k : ℕ} {s t : ℕ → Fin n} : cut k s = cut k t ↔ ∀ a < k, s a = t a :=
  ⟨fun h a ha => congrFun h ⟨a, Finset.mem_range.2 ha⟩,
    fun h => funext fun a => h a (Finset.mem_range.1 a.2)⟩

/-- Every configuration of the sites below `k` is given by a sequence. -/
theorem exists_cut_eq [NeZero n] {k : ℕ} (p : Config n (Finset.range k)) : ∃ s, cut k s = p :=
  ⟨fun a => if h : a ∈ Finset.range k then p ⟨a, h⟩ else 0, funext fun a => dif_pos a.2⟩

/-- The matrix unit `E_{st}` of the sites below `k`. -/
noncomputable def seqUnit (k : ℕ) (s t : ℕ → Fin n) : TensorTower n :=
  of (Finset.range k) (Matrix.single (cut k s) (cut k t) 1)

/-- A matrix unit of the sites below `k` lies in the level `k` of the tower of matrix algebras. -/
theorem seqUnit_mem_level (k : ℕ) (s t : ℕ → Fin n) : seqUnit k s t ∈ level n k := of_mem_loc _

/-- The adjoint of a matrix unit. -/
theorem star_seqUnit (k : ℕ) (s t : ℕ → Fin n) : star (seqUnit k s t) = seqUnit k t s := by
  unfold seqUnit
  rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]

/-- The product of two matrix units with matching inner indices. -/
theorem seqUnit_mul_seqUnit_same (k : ℕ) (s t u : ℕ → Fin n) :
    seqUnit k s t * seqUnit k t u = seqUnit k s u := by
  unfold seqUnit
  rw [← map_mul, Matrix.single_mul_single_same, mul_one]

/-- The product of two matrix units with different inner indices. -/
theorem seqUnit_mul_seqUnit_of_ne {k : ℕ} {t t' : ℕ → Fin n} (h : cut k t ≠ cut k t')
    (s u : ℕ → Fin n) : seqUnit k s t * seqUnit k t' u = 0 := by
  unfold seqUnit
  rw [← map_mul, Matrix.single_mul_single_of_ne (h := h), map_zero]

/-- A matrix unit depends on the indices of the sites below `k` alone. -/
theorem seqUnit_congr {k : ℕ} {s s' t t' : ℕ → Fin n} (hs : cut k s = cut k s')
    (ht : cut k t = cut k t') : seqUnit k s t = seqUnit k s' t' := by
  unfold seqUnit
  rw [hs, ht]

/-- One more site: `E_{st}` of the sites below `k + 1` is the product of `E_{st}` of the sites
below `k` with a matrix unit of the site `k`. -/
theorem seqUnit_succ (k : ℕ) (s t : ℕ → Fin n) :
    seqUnit (k + 1) s t = seqUnit k s t * siteUnit k (s k) (t k) := by
  have h : Finset.range k ⊆ Finset.range (k + 1) := Finset.range_mono (Nat.le_succ k)
  have h' : {k} ⊆ Finset.range (k + 1) :=
    Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ k)
  have hd : Disjoint (Finset.range k) {k} := Finset.disjoint_singleton_right.2
    Finset.notMem_range_self
  unfold seqUnit siteUnit
  rw [← of_incl h, ← of_incl h', ← map_mul]
  congr 1
  ext p q
  have hcut : ∀ (u : ℕ → Fin n) (r : Config n (Finset.range (k + 1))),
      cut (k + 1) u = r ↔ cut k u = res h r ∧ cstEquiv n k (u k) = res h' r := by
    intro u r
    constructor
    · rintro rfl
      refine ⟨rfl, funext fun a => ?_⟩
      obtain ⟨a, ha⟩ := a
      rw [Finset.mem_singleton] at ha
      subst ha
      rfl
    · rintro ⟨h1, h2⟩
      funext a
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 a.2) with ha | ha
      · exact congrFun h1 ⟨a, Finset.mem_range.2 ha⟩
      · have h3 := congrFun h2 ⟨a, Finset.mem_singleton.2 ha⟩
        rw [cut, ha]
        exact h3
  rw [incl_apply, incl_apply, inclFun_mul_inclFun h h' hd, if_pos, Matrix.single_apply,
    Matrix.single_apply, Matrix.single_apply]
  · simp only [hcut]
    split_ifs <;> simp_all
  · intro a ha
    exact absurd (Finset.mem_union.2 ((Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 a.2)).imp
      Finset.mem_range.2 Finset.mem_singleton.2)) ha

/-- The diagonal matrix units of the sites below `k` sum to one. -/
theorem sum_single_self (k : ℕ) :
    ∑ p : Config n (Finset.range k), of (Finset.range k) (Matrix.single p p (1 : ℂ)) = 1 := by
  rw [← map_sum, Matrix.sum_single_one, map_one]

/-- Multiplication by a matrix unit of the site `k` on the left of one of the sites below `k`. -/
theorem siteUnit_mul_seqUnit (k : ℕ) (p q : Fin n) (s t : ℕ → Fin n) :
    siteUnit k p q * seqUnit k s t = seqUnit k s t * siteUnit k p q :=
  siteUnit_commute Finset.notMem_range_self p q (seqUnit_mem_level k s t)

/-- A matrix unit of two sites from the matrix units of the first one and the sum
`∑ E_{pq} ⊗ E_{pq}` over both. -/
theorem siteUnit_mul_pairSum_mul_siteUnit {a b : ℕ} (hab : a ≠ b) (p q p' q' : Fin n) :
    siteUnit a p q * pairSum a b * siteUnit a p' q' = siteUnit a p q' * siteUnit b q p' := by
  rw [siteUnit_mul_pairSum, Finset.sum_mul, Finset.sum_eq_single p']
  · rw [mul_assoc, siteUnit_commute_siteUnit hab.symm, ← mul_assoc, siteUnit_mul_siteUnit_same]
  · intro r _ hr
    rw [mul_assoc, siteUnit_commute_siteUnit hab.symm, ← mul_assoc,
      siteUnit_mul_siteUnit_of_ne a hr, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ p') h

/-- The sum `∑ E_{pq} ⊗ E_{pq}` over the sites `k` and `k + 1` commutes with the matrix units of
the sites below `k`. -/
theorem pairSum_mul_seqUnit (k : ℕ) (s t : ℕ → Fin n) :
    pairSum k (k + 1) * seqUnit k s t = seqUnit k s t * pairSum k (k + 1) :=
  commute_of_mem_loc (Finset.disjoint_left.2 fun b hb hb' => by
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    have := Finset.mem_range.1 hb'
    omega) (pairSum_mem_loc k (k + 1)) (seqUnit_mem_level k s t)

end Units

/-! ### The levels -/

section Level

variable {n : ℕ} {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-- The alternating word of `s` in the unitaries `W`, as an element of the algebra. -/
def wordElem (W : Fin n → unitary C) (k : ℕ) (s : ℕ → Fin n) : C := (word W k s : unitary C)

omit [Algebra ℂ C] [StarModule ℂ C] in
/-- A word of unitaries is an isometry. -/
theorem star_wordElem_mul_self (W : Fin n → unitary C) (k : ℕ) (s : ℕ → Fin n) :
    star (wordElem W k s) * wordElem W k s = 1 := Unitary.coe_star_mul_self _

omit [Algebra ℂ C] [StarModule ℂ C] in
/-- A word of unitaries is a coisometry. -/
theorem wordElem_mul_star_self (W : Fin n → unitary C) (k : ℕ) (s : ℕ → Fin n) :
    wordElem W k s * star (wordElem W k s) = 1 := Unitary.coe_mul_star_self _

omit [Algebra ℂ C] [StarModule ℂ C] in
/-- A word depends on the first indices alone. -/
theorem wordElem_congr (W : Fin n → unitary C) {k : ℕ} {s t : ℕ → Fin n} (h : cut k s = cut k t) :
    wordElem W k s = wordElem W k t := congrArg Subtype.val (word_congr W (cut_eq_iff.1 h))

/-- The matrix units of the sites below `k` with twisted coefficients: `E_{st} ⊗ w_s a w_t⋆`,
where `w_s` is the alternating word of `s` in the unitaries `W` and `a` lies in `A`. -/
def levelUnits (A : StarSubalgebra ℂ C) (W : Fin n → unitary C) (k : ℕ) :
    Set (TensorTower n ⊗[ℂ] C) :=
  {z | ∃ s t : ℕ → Fin n, ∃ a ∈ A,
    z = seqUnit k s t ⊗ₜ[ℂ] (wordElem W k s * a * star (wordElem W k t))}

/-- The level `k` of the tower of a diagonal inclusion: the span of the matrix units of the sites
below `k` with twisted coefficients. -/
def wordLevel (A : StarSubalgebra ℂ C) (W : Fin n → unitary C) [NeZero n] (k : ℕ) :
    StarSubalgebra ℂ (TensorTower n ⊗[ℂ] C) where
  carrier := Submodule.span ℂ (levelUnits A W k)
  mul_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, t, a, ha, rfl⟩ := hx
        obtain ⟨s', t', b, hb, rfl⟩ := hy
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        by_cases h : cut k s' = cut k t
        · rw [seqUnit_congr h rfl, seqUnit_mul_seqUnit_same, wordElem_congr W h]
          refine Submodule.subset_span ⟨s, t', a * b, mul_mem ha hb, ?_⟩
          congr 1
          simp only [mul_assoc]
          rw [← mul_assoc (star (wordElem W k t)), star_wordElem_mul_self, one_mul]
        · rw [seqUnit_mul_seqUnit_of_ne (Ne.symm h), TensorProduct.zero_tmul]
          exact Submodule.zero_mem _
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, ← sum_single_self k,
      TensorProduct.sum_tmul]
    refine Submodule.smul_mem _ c (Submodule.sum_mem _ fun p _ => Submodule.subset_span ?_)
    obtain ⟨s, rfl⟩ := exists_cut_eq p
    exact ⟨s, s, 1, one_mem A, by rw [mul_one, wordElem_mul_star_self]; rfl⟩
  star_mem' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, t, a, ha, rfl⟩ := hx
      rw [TensorProduct.star_tmul, star_seqUnit]
      refine Submodule.subset_span ⟨t, s, star a, star_mem ha, ?_⟩
      rw [star_mul, star_mul, star_star, mul_assoc]
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [star_add]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

variable {A : StarSubalgebra ℂ C} {W : Fin n → unitary C}

/-- The factor of an alternating word at the site `k`. -/
def step (W : Fin n → unitary C) (k : ℕ) (p : Fin n) : unitary C :=
  if Even k then W p else (W p)⁻¹

omit [Algebra ℂ C] [StarModule ℂ C] in
/-- The factors at neighbouring sites are inverse to each other. -/
theorem coe_step_succ (W : Fin n → unitary C) (k : ℕ) (p : Fin n) :
    (step W (k + 1) p : C) = star (step W k p : C) := by
  unfold step
  by_cases hk : Even k
  · rw [if_pos hk, if_neg (by rwa [Nat.even_add_one, not_not]), ← Unitary.star_eq_inv,
      Unitary.coe_star]
  · rw [if_neg hk, if_pos (by rwa [Nat.even_add_one]), ← Unitary.star_eq_inv, Unitary.coe_star,
      star_star]

omit [Algebra ℂ C] [StarModule ℂ C] in
/-- The factors of a word are isometries. -/
theorem star_step_mul_self (W : Fin n → unitary C) (k : ℕ) (p : Fin n) :
    star (step W k p : C) * (step W k p : C) = 1 := Unitary.star_mul_self_of_mem (step W k p).2

omit [Algebra ℂ C] [StarModule ℂ C] in
/-- The factors of a word are coisometries. -/
theorem step_mul_star_self (W : Fin n → unitary C) (k : ℕ) (p : Fin n) :
    (step W k p : C) * star (step W k p : C) = 1 := Unitary.mul_star_self_of_mem (step W k p).2

omit [Algebra ℂ C] [StarModule ℂ C] in
/-- A word with one more factor. -/
theorem wordElem_succ (W : Fin n → unitary C) (k : ℕ) (s : ℕ → Fin n) :
    wordElem W (k + 1) s = wordElem W k s * step W k (s k) := rfl

/-- The unitaries `W p` normalise the subalgebra `A`. -/
def Normalises (A : StarSubalgebra ℂ C) (W : Fin n → unitary C) : Prop :=
  ∀ p, ∀ a ∈ A, (W p : C) * a * star (W p : C) ∈ A ∧ star (W p : C) * a * (W p : C) ∈ A

/-- The factors of a word normalise the subalgebra that the unitaries normalise. -/
theorem Normalises.step_mem (h : Normalises A W) (k : ℕ) (p : Fin n) {a : C} (ha : a ∈ A) :
    (step W k p : C) * a * star (step W k p : C) ∈ A ∧
      star (step W k p : C) * a * (step W k p : C) ∈ A := by
  unfold step
  split_ifs
  · exact h p a ha
  · rw [← Unitary.star_eq_inv, Unitary.coe_star, star_star]
    exact (h p a ha).symm

variable [NeZero n]

/-- Membership in a level of the tower. -/
theorem mem_wordLevel {k : ℕ} {x : TensorTower n ⊗[ℂ] C} :
    x ∈ wordLevel A W k ↔ x ∈ Submodule.span ℂ (levelUnits A W k) := Iff.rfl

/-- A matrix unit of one more site with a twisted coefficient. -/
theorem seqUnit_mul_siteUnit_tmul_mem (k : ℕ) (s t : ℕ → Fin n) (p q : Fin n) {a : C}
    (ha : a ∈ A) {c : C} (hc : c = wordElem W k s * step W k p * a * star (step W k q : C) *
      star (wordElem W k t)) :
    (seqUnit k s t * siteUnit k p q) ⊗ₜ[ℂ] c ∈ wordLevel A W (k + 1) := by
  have hcut : ∀ (u : ℕ → Fin n) (r : Fin n), cut k (Function.update u k r) = cut k u :=
    fun u r => cut_eq_iff.2 fun a ha => Function.update_of_ne ha.ne _ _
  refine Submodule.subset_span ⟨Function.update s k p, Function.update t k q, a, ha, ?_⟩
  rw [seqUnit_succ, seqUnit_congr (hcut s p) (hcut t q), Function.update_self,
    Function.update_self, hc, wordElem_succ, wordElem_succ, wordElem_congr W (hcut s p),
    wordElem_congr W (hcut t q), Function.update_self, Function.update_self, star_mul]
  simp only [mul_assoc]

/-- A matrix unit of two more sites with a twisted coefficient. -/
theorem seqUnit_mul_siteUnit_mul_siteUnit_tmul_mem (k : ℕ) (s t : ℕ → Fin n) (p q p' q' : Fin n)
    {a : C} (ha : a ∈ A) {c : C} (hc : c = wordElem W k s * step W k p * star (step W k p' : C) *
      a * step W k q' * star (step W k q : C) * star (wordElem W k t)) :
    (seqUnit k s t * siteUnit k p q * siteUnit (k + 1) p' q') ⊗ₜ[ℂ] c ∈
      wordLevel A W (k + 2) := by
  have hcut : ∀ (u : ℕ → Fin n) (r : Fin n), cut k (Function.update u k r) = cut k u :=
    fun u r => cut_eq_iff.2 fun a ha => Function.update_of_ne ha.ne _ _
  have h1 : seqUnit k s t * siteUnit k p q =
      seqUnit (k + 1) (Function.update s k p) (Function.update t k q) := by
    rw [seqUnit_succ, seqUnit_congr (hcut s p) (hcut t q), Function.update_self,
      Function.update_self]
  rw [h1]
  refine seqUnit_mul_siteUnit_tmul_mem (k + 1) _ _ p' q' ha ?_
  rw [hc, wordElem_succ, wordElem_succ, wordElem_congr W (hcut s p), wordElem_congr W (hcut t q),
    Function.update_self, Function.update_self, star_mul, coe_step_succ, coe_step_succ, star_star]
  simp only [mul_assoc]

/-- The levels increase. -/
theorem wordLevel_le_succ (h : Normalises A W) (k : ℕ) :
    wordLevel A W k ≤ wordLevel A W (k + 1) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, t, a, ha, rfl⟩ := hx
    rw [← mul_one (seqUnit k s t), ← sum_siteUnit_diag k, Finset.mul_sum, TensorProduct.sum_tmul]
    refine sum_mem fun p _ => seqUnit_mul_siteUnit_tmul_mem k s t p p (h.step_mem k p ha).2 ?_
    simp only [mul_assoc]
    rw [← mul_assoc (step W k p : C) (star (step W k p : C)), step_mul_star_self, one_mul,
      ← mul_assoc (step W k p : C) (star (step W k p : C)), step_mul_star_self, one_mul]
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact (wordLevel A W (k + 1)).smul_mem hx c

/-- The Jones projection of index `k + 1` lies in the level `k + 2`. -/
theorem jones_tmul_mem (k : ℕ) : jones n (k + 1) ⊗ₜ[ℂ] (1 : C) ∈ wordLevel A W (k + 2) := by
  rw [jones_succ, ← one_mul (jonesAt k (k + 1)), ← sum_single_self k, Finset.sum_mul,
    TensorProduct.sum_tmul]
  refine sum_mem fun r _ => ?_
  obtain ⟨s, rfl⟩ := exists_cut_eq r
  unfold jonesAt pairSum
  rw [mul_smul_comm, ← TensorProduct.smul_tmul', Finset.mul_sum, TensorProduct.sum_tmul]
  refine (wordLevel A W (k + 2)).smul_mem (sum_mem fun p _ => ?_) _
  rw [Finset.mul_sum, TensorProduct.sum_tmul]
  refine sum_mem fun q _ => ?_
  rw [← mul_assoc]
  refine seqUnit_mul_siteUnit_mul_siteUnit_tmul_mem k s s p q p q (one_mem A) ?_
  rw [mul_one, mul_assoc (wordElem W k s), step_mul_star_self, mul_one,
    mul_assoc (wordElem W k s), step_mul_star_self, mul_one, wordElem_mul_star_self]

/-- The Jones projection of index `k + 1` compresses the level `k + 1` into the level `k`. -/
theorem exists_jones_mul_mul_jones (h : Normalises A W) (k : ℕ) {x : TensorTower n ⊗[ℂ] C}
    (hx : x ∈ wordLevel A W (k + 1)) : ∃ y ∈ wordLevel A W k,
      jones n (k + 1) ⊗ₜ[ℂ] (1 : C) * x * jones n (k + 1) ⊗ₜ[ℂ] (1 : C) =
        y * jones n (k + 1) ⊗ₜ[ℂ] (1 : C) := by
  have hk : k ≠ k + 1 := (Nat.succ_ne_self k).symm
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, t, a, ha, rfl⟩ := hx
    have hcomm : jonesAt k (k + 1) * seqUnit k s t = seqUnit k s t * jonesAt k (k + 1) := by
      unfold jonesAt
      rw [smul_mul_assoc, pairSum_mul_seqUnit, mul_smul_comm]
    have h1 : jonesAt k (k + 1) * seqUnit (k + 1) s t * jonesAt k (k + 1) =
        seqUnit k s t * if s k = t k then (n : ℂ)⁻¹ • jonesAt k (k + 1) else 0 := by
      rw [seqUnit_succ, ← mul_assoc, hcomm, mul_assoc, mul_assoc, ← mul_assoc (jonesAt k (k + 1)),
        jonesAt_mul_siteUnit_mul_jonesAt hk]
    rw [jones_succ, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h1,
      one_mul, mul_one]
    by_cases hst : s k = t k
    · refine ⟨(n : ℂ)⁻¹ • seqUnit k s t ⊗ₜ[ℂ] (wordElem W (k + 1) s * a *
        star (wordElem W (k + 1) t)), (wordLevel A W k).smul_mem (Submodule.subset_span
          ⟨s, t, _, (h.step_mem k (s k) ha).1, ?_⟩) _, ?_⟩
      · rw [wordElem_succ, wordElem_succ, star_mul, hst]
        simp only [mul_assoc]
      · rw [if_pos hst, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_smul_comm,
          TensorProduct.smul_tmul']
    · exact ⟨0, zero_mem _, by rw [if_neg hst, mul_zero, TensorProduct.zero_tmul, zero_mul]⟩
  | zero => exact ⟨0, zero_mem _, by simp only [mul_zero, zero_mul]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨y, hy, hye⟩ := hx
    obtain ⟨y', hy', hye'⟩ := hx'
    exact ⟨y + y', add_mem hy hy', by rw [mul_add, add_mul, hye, hye', add_mul]⟩
  | smul c x _ hx =>
    obtain ⟨y, hy, hye⟩ := hx
    exact ⟨c • y, (wordLevel A W k).smul_mem hy c, by
      rw [mul_smul_comm, smul_mul_assoc, hye, smul_mul_assoc]⟩

/-- The level `k + 2` is spanned by the products `x * e * y` with `x`, `y` in the level `k + 1` and
`e` the Jones projection of index `k + 1`. -/
theorem mem_span_of_mem_wordLevel (h : Normalises A W) (k : ℕ) {x : TensorTower n ⊗[ℂ] C}
    (hx : x ∈ wordLevel A W (k + 2)) :
    x ∈ Submodule.span ℂ {z : TensorTower n ⊗[ℂ] C | ∃ x ∈ wordLevel A W (k + 1),
      ∃ y ∈ wordLevel A W (k + 1), z = x * jones n (k + 1) ⊗ₜ[ℂ] (1 : C) * y} := by
  have hk : k ≠ k + 1 := (Nat.succ_ne_self k).symm
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, t, a, ha, rfl⟩ := hx
    have h1 : seqUnit (k + 2) s t = (n : ℂ) • (seqUnit k s s * siteUnit k (s k) (s (k + 1)) *
        jonesAt k (k + 1) * (seqUnit k s t * siteUnit k (t (k + 1)) (t k))) := by
      have h2 : ∀ x y : TensorTower n, seqUnit k s s * x * pairSum k (k + 1) *
          (seqUnit k s t * y) = seqUnit k s s * (x * seqUnit k s t) * (pairSum k (k + 1) * y) := by
        intro x y
        calc _ = seqUnit k s s * x * (pairSum k (k + 1) * seqUnit k s t) * y := by
              simp only [mul_assoc]
          _ = _ := by
              rw [pairSum_mul_seqUnit]
              simp only [mul_assoc]
      unfold jonesAt
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hn, one_smul, h2,
        siteUnit_mul_seqUnit, ← mul_assoc (seqUnit k s s), seqUnit_mul_seqUnit_same,
        mul_assoc (seqUnit k s t), ← mul_assoc (siteUnit k (s k) (s (k + 1))),
        siteUnit_mul_pairSum_mul_siteUnit hk, seqUnit_succ, seqUnit_succ, mul_assoc]
    rw [h1, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(seqUnit k s s * siteUnit k (s k) (s (k + 1))) ⊗ₜ[ℂ] (wordElem W k s * step W k (s k) *
          (star (step W k (s (k + 1)) : C) * a * step W k (s (k + 1))) *
          star (step W k (s (k + 1)) : C) * star (wordElem W k s)),
        seqUnit_mul_siteUnit_tmul_mem k s s _ _ (h.step_mem k _ ha).2 rfl,
        (seqUnit k s t * siteUnit k (t (k + 1)) (t k)) ⊗ₜ[ℂ] (wordElem W k s *
          step W k (t (k + 1)) * 1 * star (step W k (t k) : C) * star (wordElem W k t)),
        seqUnit_mul_siteUnit_tmul_mem k s t _ _ (one_mem A) rfl, ?_⟩)
    rw [jones_succ, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    congr 1
    rw [wordElem_succ, wordElem_succ, wordElem_succ, wordElem_succ, coe_step_succ, coe_step_succ,
      star_mul, star_mul, star_star, mul_one, mul_one]
    simp only [mul_assoc]
    rw [← mul_assoc (star (wordElem W k s)) (wordElem W k s), star_wordElem_mul_self, one_mul,
      ← mul_assoc (step W k (s (k + 1)) : C) (star (step W k (s (k + 1)) : C)),
      step_mul_star_self, one_mul]
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- The levels lie in those of the amplified tower of matrix algebras. -/
theorem wordLevel_le_ampLevel (k : ℕ) :
    wordLevel A W k ≤ JonesAmplification.ampLevel C (level n k) := by
  intro x hx
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨s, t, a, -, rfl⟩
  exact ⟨_, seqUnit_mem_level k s t, _, rfl⟩

/-- **The tower of a diagonal inclusion.** If the unitaries `W p` normalise the star-subalgebra `A`
of `C` and `φ` is a faithful normalised trace on `C`, the levels `wordLevel A W k`, with the Jones
projections of the tower of matrix algebras and the trace `tr ⊗ φ`, have the algebraic properties
of the iterated basic construction. -/
theorem isAlgebraicJonesTower_wordLevel (h : Normalises A W) {φ : C →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1)
    (hφ : ∀ a b, φ (a * b) = φ (b * a))
    (hφpos : ∀ a : C, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) :
    IsAlgebraicJonesTower (wordLevel A W) (fun k => jones n k ⊗ₜ[ℂ] (1 : C))
      (JonesAmplification.ampTr TensorTower.tr φ) := by
  have hA := JonesAmplification.isAlgebraicJonesTower_ampLevel_level (n := n) hφ1 hφ hφpos
  have hle := wordLevel_le_ampLevel (A := A) (W := W)
  refine ⟨wordLevel_le_succ h, hA.tr_one, fun k x hx y hy => hA.tr_mul_comm k x (hle k hx) y
    (hle k hy), fun k x hx => hA.tr_star_mul_self_pos k x (hle k hx), hA.e_zero,
    hA.e_isStarProjection, fun k x hx => ?_, fun k => le_antisymm (Submodule.span_le.2 ?_)
      fun _ hx => mem_span_of_mem_wordLevel h k hx, fun k x hx => hA.markov k x (hle _ hx)⟩
  · obtain ⟨y, hy, hye⟩ := exists_jones_mul_mul_jones h k hx
    obtain ⟨z, hz, htr, hze⟩ := hA.e_mul_mul_e k x (hle _ hx)
    have hyz : y - z = 0 := hA.eq_zero_of_mul_e k (hA.mono k (sub_mem (hle k hy) hz)) (by
      rw [sub_mul, ← hze, hye, sub_self])
    rw [sub_eq_zero.1 hyz] at hy hye
    exact ⟨z, hy, fun w hw => htr w (hle k hw), hye⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (wordLevel A W (k + 2)).mul_mem ((wordLevel A W (k + 2)).mul_mem
      (wordLevel_le_succ h _ hx) (jones_tmul_mem k)) (wordLevel_le_succ h _ hy)

end Level

end DiagonalTower

end ComparisonTheorems.StronglyAmenable

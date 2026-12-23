import Canon.Algebra.Lie.SLTwoTriple.Kostant
import Canon.Lemmas.ComplementaryLemmas.PrincipalTriple.Conjugate
import Canon.Lemmas.FurtherTheory.PrincipalTriple.SpecialUnitary

/-!
# Principal nilpotent elements among the upper triangular matrices

In the traceless complex matrices of size `n` the smallest dimension of a centraliser is `n - 1`. A
strictly upper triangular matrix with a zero next to the diagonal has a larger centraliser, because
the bracket with it kills that entry, too. So the first diagonal above the main one of a principal
nilpotent upper triangular matrix has no zeros.

## Main results

* `ComplementaryLemmas.PrincipalTriple.le_finrank_of_entry_eq_zero`: a zero makes the centraliser larger.
* `ComplementaryLemmas.PrincipalTriple.isPrincipalNilpotent_stdE`: the standard triple is principal.
-/

open LieAlgebra LieAlgebra.SpecialLinear Matrix Module Gauge FurtherTheory.PrincipalTriple

noncomputable section

namespace ComplementaryLemmas.PrincipalTriple

variable {n : ℕ}

/-- The number of places on and above the diagonal. -/
theorem card_le_eq {i₀ j₀ : Fin n} (h₀ : i₀ < j₀) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} =
      Fintype.card {p : Fin n × Fin n // p.1 < p.2 ∧ p ≠ (i₀, j₀)} + 1 + n := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) =
      (insert (i₀, j₀) (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ p ≠ (i₀, j₀))) ∪
        Finset.univ.image fun i : Fin n => (i, i) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_image, Prod.mk.injEq, exists_eq_left, le_iff_lt_or_eq, ne_eq]
    constructor
    · rintro (h | h)
      · by_cases h' : i = i₀ ∧ j = j₀
        · exact .inl (.inl h')
        · exact .inl (.inr ⟨h, h'⟩)
      · exact .inr h
    · rintro ((⟨rfl, rfl⟩ | h) | h)
      · exact .inl h₀
      · exact .inl h.1
      · exact .inr h
  rw [h1, Finset.card_union_of_disjoint, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ fun i j h => congrArg Prod.fst h, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    not_exists]
  rintro p hp i rfl
  rcases hp with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact h₀.false
  · exact h.1.false

/-- The upper triangular matrix with given entries. -/
def ofUpper : ({p : Fin n × Fin n // p.1 ≤ p.2} → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := of fun i j => if h : i ≤ j then x ⟨(i, j), h⟩ else 0
  map_add' x y := by
    ext i j
    simp only [of_apply, Matrix.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c x := by
    ext i j
    simp only [of_apply, Matrix.smul_apply]
    split_ifs
    · rfl
    · rw [smul_zero]

/-- The matrix with given upper triangular entries vanishes below the diagonal. -/
theorem ofUpper_of_lt (x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℂ) {i j : Fin n} (h : j < i) :
    ofUpper x i j = 0 := dif_neg h.not_ge

/-- An upper triangular matrix determines its entries. -/
theorem ofUpper_injective : Function.Injective (ofUpper (n := n)) := fun x y h => funext fun p => by
  have := congrFun (congrFun h p.1.1) p.1.2
  exact (dif_pos p.2).symm.trans (this.trans (dif_pos p.2))

/-- **A strictly upper triangular matrix with a zero next to the diagonal** has a centraliser of
dimension at least `n` in the traceless matrices. -/
theorem le_finrank_of_entry_eq_zero {e : Matrix (Fin n) (Fin n) ℂ} (he : ∀ i j, j ≤ i → e i j = 0)
    {i₀ j₀ : Fin n} (h₀ : (i₀ : ℕ) + 1 = j₀) (h : e i₀ j₀ = 0) :
    n ≤ finrank ℂ (complexCentralizer (specialUnitaryGroup (Fin n) ℂ) e) := by
  have he' (i j : Fin n) (hij : j < i) : e i j = 0 := he i j hij.le
  -- the trace and the entries of the commutator that may differ from zero
  let T : ({p : Fin n × Fin n // p.1 ≤ p.2} → ℂ) →ₗ[ℂ]
      ({p : Fin n × Fin n // p.1 < p.2 ∧ p ≠ (i₀, j₀)} → ℂ) × ℂ :=
    { toFun := fun x => (fun p => (e * ofUpper x - ofUpper x * e) p.1.1 p.1.2, (ofUpper x).trace)
      map_add' := fun x y => Prod.ext (funext fun p => by
        simp only [map_add, mul_add, add_mul, Matrix.sub_apply, Matrix.add_apply, Prod.fst_add,
          Pi.add_apply]
        ring) (by simp only [map_add, trace_add, Prod.snd_add])
      map_smul' := fun c x => Prod.ext (funext fun p => by
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply,
          Prod.smul_fst, Pi.smul_apply, smul_sub, RingHom.id_apply])
          (by simp only [map_smul, trace_smul, Prod.smul_snd, RingHom.id_apply]) }
  have hT : n ≤ finrank ℂ (LinearMap.ker T) := by
    have h1 := T.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range T).finrank_le
    rw [finrank_prod, finrank_fintype_fun_eq_card, finrank_self] at h2
    rw [finrank_fintype_fun_eq_card, card_le_eq (Fin.lt_def.2 (by omega : (i₀ : ℕ) < j₀))] at h1
    omega
  refine hT.trans ?_
  have hmem (x : LinearMap.ker T) :
      ofUpper x.1 ∈ complexCentralizer (specialUnitaryGroup (Fin n) ℂ) e := by
    have hx : T x.1 = 0 := x.2
    refine mem_complexCentralizer_specialUnitaryGroup_iff.2 ⟨congrArg Prod.snd hx, ?_⟩
    have hu (i j : Fin n) (hij : j < i) : ofUpper x.1 i j = 0 := ofUpper_of_lt x.1 hij
    refine Matrix.ext fun i j => ?_
    rcases le_or_gt j i with hij | hij
    · -- on and below the diagonal both products vanish
      rw [mul_apply, mul_apply, Finset.sum_eq_zero fun k _ => ?_, Finset.sum_eq_zero fun k _ => ?_]
      · rcases lt_or_ge k i with hk | hk
        · rw [hu i k hk, zero_mul]
        · rw [he k j (hij.trans hk), mul_zero]
      · rcases le_or_gt k i with hk | hk
        · rw [he i k hk, zero_mul]
        · rw [hu k j (hij.trans_lt hk), mul_zero]
    · by_cases hp : (i, j) = (i₀, j₀)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        rw [mul_superdiag he' hu h₀, mul_superdiag hu he' h₀, he i i le_rfl, he j j le_rfl, h]
        ring
      · exact sub_eq_zero.1 (congrFun (congrArg Prod.fst hx) ⟨(i, j), hij, hp⟩)
  exact LinearMap.finrank_le_finrank_of_injective (f := (ofUpper ∘ₗ
    (LinearMap.ker T).subtype).codRestrict _ hmem) fun x y hxy =>
      Subtype.ext (ofUpper_injective (congrArg Subtype.val hxy))

/-- The centraliser of a traceless matrix is the kernel of its inner derivation. -/
theorem finrank_ker_ad (x : sl (Fin n) ℂ) : finrank ℂ (ad ℂ (sl (Fin n) ℂ) x).ker =
    finrank ℂ (complexCentralizer (specialUnitaryGroup (Fin n) ℂ) x.1) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun y => ⟨y.1.1, mem_complexCentralizer_specialUnitaryGroup_iff.2
        ⟨y.1.2, sub_eq_zero.1 (congrArg Subtype.val (LinearMap.mem_ker.1 y.2))⟩⟩
      invFun := fun y => ⟨⟨y.1, (mem_complexCentralizer_specialUnitaryGroup_iff.1 y.2).1⟩,
        LinearMap.mem_ker.2 (Subtype.ext (sub_eq_zero.2
          (mem_complexCentralizer_specialUnitaryGroup_iff.1 y.2).2))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The powers of the standard raising element carry the last vector of the standard basis to
multiples of all vectors of the basis. -/
theorem stdE_pow_mulVec (hn : 0 < n) (k : ℕ) (hk : k < n) : ∃ c : ℂ, c ≠ 0 ∧
    stdE n ^ k *ᵥ Pi.single ⟨n - 1, by omega⟩ 1 = c • Pi.single ⟨n - 1 - k, by omega⟩ 1 := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by rw [pow_zero, one_mulVec, one_smul]; rfl⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih (by omega)
    have h1 : (n : ℂ) - 1 - ((n - 1 - (k + 1) : ℕ) : ℂ) = k + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    refine ⟨c * ((((n - 1 - (k + 1) : ℕ) : ℂ) + 1) * (k + 1)), mul_ne_zero hc
      (mul_ne_zero (Nat.cast_add_one_ne_zero _) (Nat.cast_add_one_ne_zero _)), ?_⟩
    rw [pow_succ', ← mulVec_mulVec, h, mulVec_smul, mulVec_single_one, mul_smul]
    congr 1
    funext i
    rw [col_apply, stdE_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hi : (i : ℕ) + 1 = n - 1 - k
    · have hi' : (i : ℕ) = n - 1 - (k + 1) := by omega
      rw [if_pos hi, if_pos (Fin.ext hi'), hi', h1, mul_one]
    · rw [if_neg hi, if_neg (fun h => hi (by rw [h]; simp only; omega)), mul_zero]

/-- The standard raising element has a cyclic vector. -/
theorem span_stdE_pow (hn : 0 < n) : Submodule.span ℂ (Set.range fun k : ℕ =>
    stdE n ^ k *ᵥ (Pi.single ⟨n - 1, by omega⟩ 1 : Fin n → ℂ)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hc, h⟩ := stdE_pow_mulVec hn (n - 1 - i) (by omega)
  have h1 : (⟨n - 1 - (n - 1 - i), by omega⟩ : Fin n) = i := Fin.ext (by simp only; omega)
  rw [h1] at h
  rw [Pi.basisFun_apply, SetLike.mem_coe, ← Submodule.smul_mem_iff _ hc, ← h]
  exact Submodule.subset_span ⟨n - 1 - i, rfl⟩

/-- The product of the standard raising and lowering elements. -/
theorem stdE_mul_stdF :
    stdE n * stdF n = diagonal fun i : Fin n => ((i : ℕ) + 1 : ℂ) * (n - 1 - (i : ℕ)) := by
  ext i j
  rw [mul_apply, diagonal_apply]
  by_cases hi : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨i + 1, hi⟩ : Fin n) (fun k _ hk => ?_) (by simp), stdE_apply,
      if_pos rfl, stdF_apply]
    · by_cases hij : i = j
      · rw [if_pos hij, if_pos (congrArg (fun l : Fin n => (l : ℕ) + 1) hij.symm), mul_one]
      · rw [if_neg hij, if_neg fun h => hij (Fin.ext (Nat.succ_injective h).symm), mul_zero]
    · rw [stdE_apply, if_neg fun h => hk (Fin.ext h.symm), zero_mul]
  · have h0 : (n : ℂ) - 1 - (i : ℕ) = 0 := by
      have : n = (i : ℕ) + 1 := by omega
      rw [show (n : ℂ) = ((i : ℕ) : ℂ) + 1 by exact_mod_cast congrArg (Nat.cast (R := ℂ)) this]
      ring
    rw [h0, mul_zero, ite_self]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [stdE_apply, if_neg (by omega), zero_mul]

/-- The product of the standard lowering and raising elements. -/
theorem stdF_mul_stdE :
    stdF n * stdE n = diagonal fun i : Fin n => ((i : ℕ) : ℂ) * (n - (i : ℕ)) := by
  ext i j
  rw [mul_apply, diagonal_apply]
  obtain ⟨i, hi⟩ := i
  rcases i with _ | i
  · rw [Nat.cast_zero, zero_mul, ite_self]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [stdF_apply, if_neg (Nat.succ_ne_zero _), zero_mul]
  · rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin n) (fun k _ hk => ?_) (by simp), stdF_apply,
      if_pos rfl, stdE_apply, one_mul]
    · by_cases hij : i + 1 = j
      · rw [if_pos hij, if_pos (Fin.ext hij)]
        push_cast
        ring
      · rw [if_neg hij, if_neg fun h => hij (congrArg Fin.val h)]
    · rw [stdF_apply, if_neg fun h => hk (Fin.ext (Nat.succ_injective h)), zero_mul]

/-- The relations of the standard triple. -/
theorem std_relations : stdE n * stdF n - stdF n * stdE n = stdH n ∧
    stdH n * stdE n - stdE n * stdH n = (2 : ℂ) • stdE n ∧
    stdH n * stdF n - stdF n * stdH n = -((2 : ℂ) • stdF n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stdE_mul_stdF, stdF_mul_stdE, diagonal_sub, stdH]
    exact congrArg diagonal (funext fun i => by ring)
  · ext i j
    rw [stdH, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, stdE_apply,
      smul_eq_mul]
    split_ifs with h
    · rw [← h]
      push_cast
      ring
    · ring
  · ext i j
    rw [stdH, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.neg_apply, Matrix.smul_apply,
      stdF_apply, smul_eq_mul]
    split_ifs with h
    · rw [← h]
      push_cast
      ring
    · ring

variable (n) in
/-- The neutral element of the standard triple as a traceless matrix. -/
def slH : sl (Fin n) ℂ :=
  ⟨stdH n, by
    change (stdH n).trace = 0
    rw [← std_relations.1, trace_sub, trace_mul_comm, sub_self]⟩

variable (n) in
/-- The raising element of the standard triple as a traceless matrix. -/
def slE : sl (Fin n) ℂ :=
  ⟨stdE n, by
    change (stdE n).trace = 0
    exact Finset.sum_eq_zero fun i _ => if_neg (Nat.succ_ne_self _)⟩

variable (n) in
/-- The lowering element of the standard triple as a traceless matrix. -/
def slF : sl (Fin n) ℂ :=
  ⟨stdF n, by
    change (stdF n).trace = 0
    exact Finset.sum_eq_zero fun i _ => if_neg (Nat.succ_ne_self _)⟩

/-- The standard triple is an `sl₂`-triple. -/
theorem isSl2Triple_std : IsSl2Triple (slH (n + 2)) (slE (n + 2)) (slF (n + 2)) where
  h_ne_zero h := by
    have h1 : stdH (n + 2) 0 0 = 0 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    rw [stdH, diagonal_apply_eq, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h1
    refine Nat.cast_add_one_ne_zero (R := ℂ) n ?_
    push_cast at h1
    linear_combination h1
  lie_e_f := Subtype.ext std_relations.1
  lie_h_e_nsmul := Subtype.ext (std_relations.2.1.trans (by rw [two_smul, ← two_nsmul]; rfl))
  lie_h_f_nsmul := Subtype.ext (std_relations.2.2.trans (by rw [two_smul, ← two_nsmul]; rfl))

/-- **The standard triple is principal.** -/
theorem isPrincipalNilpotent_stdE (hn : 0 < n) : IsPrincipalNilpotent ℂ (slE n) := by
  have h1 : ((1 / 2 : ℂ) • stdH n) * stdE n - stdE n * ((1 / 2 : ℂ) • stdH n) = stdE n := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, std_relations.2.1, smul_smul]
    norm_num
  refine ⟨isNilpotent_ad_of_isNilpotent (isNilpotent_of_raise h1), ?_, fun y => ?_⟩
  · have h2 : ⁅(1 / 2 : ℂ) • slH n, slE n⁆ = slE n := Subtype.ext h1
    rw [← h2]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  · rw [finrank_ker_ad, finrank_ker_ad]
    exact (finrank_le_of_cyclic (span_stdE_pow hn)).trans (card_sub_one_le_finrank y.2)

/-- **The entries of a principal nilpotent upper triangular matrix next to the diagonal** are not
zero. -/
theorem superdiag_ne_zero {e : sl (Fin n) ℂ} (he : ∀ i j, j ≤ i → e.1 i j = 0)
    (hp : IsPrincipalNilpotent ℂ e) {i j : Fin n} (hij : (i : ℕ) + 1 = j) : e.1 i j ≠ 0 := by
  intro h
  have h1 := le_finrank_of_entry_eq_zero he hij h
  have h2 := hp.2.2 (slE n)
  rw [finrank_ker_ad, finrank_ker_ad] at h2
  have h3 := finrank_le_of_cyclic (span_stdE_pow i.pos)
  rw [Fintype.card_fin] at h3
  have h4 := i.pos
  have h5 : finrank ℂ (complexCentralizer (specialUnitaryGroup (Fin n) ℂ) (slE n).1) =
    finrank ℂ (complexCentralizer (specialUnitaryGroup (Fin n) ℂ) (stdE n)) := rfl
  omega

end ComplementaryLemmas.PrincipalTriple

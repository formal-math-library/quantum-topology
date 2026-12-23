import Canon.Algebra.Vertex.FieldTheory.VertexAlgebra
import Canon.Lemmas.ComplementaryLemmas.VertexModes.AdjointFields

/-!
# Modules over a vertex algebra through the relations of their modes

A linear family of fields on `M`, one for every vector of a vertex algebra, is a module if and only
if the field of the vacuum is the identity, the field of `T a` is the derivative of that of `a`, the
modes satisfy the commutator formula, and the field of `a₍₋₁₎ b` is the normally ordered product of
those of `a` and `b`.
-/

noncomputable section

open VertexOperator VertexOperator.Local

namespace ComplementaryLemmas.VertexModes

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
  {A : VertexAlgebra R V}

theorem neg_one_pow_mul_choose_neg_one (j : ℕ) : (-1) ^ j * Ring.choose (-1 : ℤ) j = 1 := by
  rw [Ring.choose_neg', Ring.multichoose_one, Units.smul_def, Int.coe_negOnePow_natCast,
    smul_eq_mul, mul_one, ← mul_pow]
  simp

/-- The coefficients of the product of index `-1` are those of the normally ordered product. -/
theorem commutatorExpansion_neg_one (F G : VertexOperator R M) (n : ℤ) (c : M) :
    commutatorExpansion F G (-1) 0 n c =
      ∑ᶠ j : ℕ, ((F[[-1 - j]]) ((G[[n + j]]) c)) + ∑ᶠ j : ℕ, ((G[[n - 1 - j]]) ((F[[j]]) c)) := by
  rw [commutatorExpansion_apply, expansion, expansion]
  simp only [neg_one_pow_mul_choose_neg_one, one_smul, zero_add]
  rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
    sub_neg_eq_add]
  rfl

/-- The coefficients of `(x - y) ^ r` times a commutator as one sum. -/
theorem finsum_eq_commutatorExpansion (F G : VertexOperator R M) (m n r : ℤ) (c : M) :
    ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) • ((F[[m + r - j]]) ((G[[n + j]]) c) -
        (r.negOnePow : ℤ) • (G[[n + r - j]]) ((F[[m + j]]) c)) =
      commutatorExpansion F G r m n c := by
  rw [commutatorExpansion_apply]
  obtain ⟨N, hN⟩ := isBounded_comp F G c
  obtain ⟨N', hN'⟩ := isBounded_comp G F c
  dsimp only at hN hN'
  have hM : N ≤ n + (max (N - n) (N' - m)).toNat := by omega
  have hM' : N' ≤ m + (max (N - n) (N' - m)).toNat := by omega
  rw [expansion_eq_sum hN r m n hM, expansion_eq_sum hN' r n m hM',
    finsum_eq_finsetSum_of_support_subset (s := Finset.range (max (N - n) (N' - m)).toNat) _
      fun j hj => ?_, Finset.smul_sum, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, smul_comm (r.negOnePow : ℤ)]
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hjM
    refine hj ?_
    dsimp only
    rw [hN _ _ (by omega), hN' _ _ (by omega), smul_zero, sub_zero, smul_zero]

/-- The field of `a₍ᵣ₎ b` on a module is the product of the fields of `a` and `b`. -/
theorem Y_ncoeff (N : VertexModule A M) (a b : V) (r : ℤ) :
    N.Y (((A.Y a)[[r]]) b) = product (N.Y a) (N.Y b) r := by
  refine ext_ncoeff fun n => LinearMap.ext fun c => ?_
  have h := N.borcherds a b 0 n r c
  rw [finsum_eq_commutatorExpansion, finsum_eq_single _ 0 fun j hj => by
    rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), zero_smul] ] at h
  rw [ncoeff_product, ← h]
  simp

/-- The field of `T a` on a module is the derivative of the field of `a`. -/
theorem ncoeff_Y_translation (N : VertexModule A M) (a : V) (n : ℤ) :
    (N.Y (A.translation a))[[n]] = -n • (N.Y a)[[n - 1]] := by
  rw [translation_apply, Y_ncoeff, Y_vacuum_eq_identity N.Y_vacuum, ncoeff_product_identity]

/-- The modes of `a₍₋₁₎ b` on a module are those of the normally ordered product. -/
theorem ncoeff_Y_neg_one (N : VertexModule A M) (a b : V) (n : ℤ) (c : M) :
    ((N.Y (((A.Y a)[[-1]]) b))[[n]]) c =
      ∑ᶠ j : ℕ, (((N.Y a)[[-1 - j]]) (((N.Y b)[[n + j]]) c)) +
        ∑ᶠ j : ℕ, (((N.Y b)[[n - 1 - j]]) (((N.Y a)[[j]]) c)) := by
  rw [Y_ncoeff, ncoeff_product, commutatorExpansion_neg_one]

/-- A family of mutually local fields that takes the vectors `a₍ᵣ₎ b` to the products of the fields
is a module. -/
def moduleOfProduct (Y : V →ₗ[R] VertexOperator R M)
    (hv : ∀ n : ℤ, (Y A.vacuum)[[n]] = if n = -1 then 1 else 0)
    (hloc : ∀ a b, IsLocal (Y a) (Y b))
    (hprod : ∀ (a b : V) (r : ℤ), Y (((A.Y a)[[r]]) b) = product (Y a) (Y b) r) :
    VertexModule A M where
  Y := Y
  Y_vacuum := hv
  borcherds a b m n r c := by
    rw [finsum_eq_commutatorExpansion, ← (hloc a b).borcherds]
    simp only [hprod]

/-- A vertex algebra as a module over itself. -/
def adjoint [IsAddTorsionFree V] (A : VertexAlgebra R V) : VertexModule A V :=
  moduleOfProduct A.Y A.Y_vacuum (isLocal_Y A) (Y_ncoeff_self A)

theorem succ_mul_choose_succ (r : ℤ) (j : ℕ) :
    ((j : ℤ) + 1) * Ring.choose r (j + 1) = r * Ring.choose (r - 1) j := by
  have h := Ring.choose_smul_choose r (show 1 ≤ j + 1 by omega)
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem sub_mul_choose (r : ℤ) (j : ℕ) :
    (r - j) * Ring.choose r j = r * Ring.choose (r - 1) j := by
  have h := Ring.choose_smul_choose r (Nat.le_succ j)
  rw [Nat.choose_succ_self_right, Nat.succ_sub (le_refl j), Nat.sub_self, Ring.choose_one_right,
    nsmul_eq_mul, Nat.succ_eq_add_one, Nat.cast_succ] at h
  rw [← succ_mul_choose_succ, h, mul_comm]

/-- The products of a derivative. -/
theorem product_of_derivative {F F' G : VertexOperator R M}
    (h : ∀ n : ℤ, F'[[n]] = -n • F[[n - 1]]) (r : ℤ) :
    product F' G r = -r • product F G (r - 1) := by
  refine ext_ncoeff fun n => LinearMap.ext fun c => ?_
  obtain ⟨N, hN⟩ := isBounded_comp F G c
  obtain ⟨N', hN'⟩ := isBounded_comp G F c
  dsimp only at hN hN'
  have hF : ∀ p q, N ≤ q → (F'[[p]]) ((G[[q]]) c) = 0 := fun p q hq => by
    have := hN (p - 1) q hq
    rw [h, LinearMap.smul_apply, this, smul_zero]
  have hG : ∀ q p, N' + 1 ≤ p → (G[[q]]) ((F'[[p]]) c) = 0 := fun q p hp => by
    have := hN' q (p - 1) (by omega)
    rw [h, LinearMap.smul_apply, map_zsmul, this, smul_zero]
  rw [map_zsmul, Pi.smul_apply, LinearMap.smul_apply, ncoeff_product, ncoeff_product,
    commutatorExpansion_apply, commutatorExpansion_apply,
    expansion_eq_sum hF r 0 n (M := (N - n).toNat) (by omega),
    expansion_eq_sum hN (r - 1) 0 n (M := (N - n).toNat) (by omega),
    expansion_eq_sum hG r n 0 (M := N'.toNat + 1) (by omega),
    expansion_eq_sum hN' (r - 1) n 0 (M := N'.toNat) (by omega), smul_sub,
    Finset.sum_range_succ']
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := sub_mul_choose r j
    rw [h, LinearMap.smul_apply, smul_smul, smul_smul,
      show 0 + r - (j : ℤ) - 1 = 0 + (r - 1) - j by ring]
    congr 1
    linear_combination (-(-1) ^ j : ℤ) * this
  · rw [show (0 : ℤ) + ((0 : ℕ) : ℤ) = 0 by simp, h 0, neg_zero, zero_smul, LinearMap.zero_apply,
      map_zero, smul_zero, add_zero, smul_comm (-r), Finset.smul_sum, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := succ_mul_choose_succ r j
    rw [h, LinearMap.smul_apply, map_zsmul, show n + r - ((j + 1 : ℕ) : ℤ) = n + (r - 1) - j by
      push_cast; ring, show 0 + ((j + 1 : ℕ) : ℤ) - 1 = 0 + j by push_cast; ring]
    simp only [smul_smul]
    congr 1
    rw [Int.negOnePow_sub, Int.negOnePow_one]
    push_cast
    linear_combination ((-1 : ℤ) ^ j * (r.negOnePow : ℤ)) * this

/-- The rule of Pascal's triangle for the sums on the left of the Borcherds identity. -/
theorem finsum_choose_succ {W : Type*} [AddCommGroup W] {P : ℤ → ℤ → W} {N : ℤ}
    (hP : ∀ q p, N ≤ q → P q p = 0) (m n r : ℤ) :
    ∑ᶠ j : ℕ, (Ring.choose (m + 1) j : ℤ) • P (r + j) (m + 1 + n - j) =
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • P (r + j) (m + (n + 1) - j) +
        ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • P (r + 1 + j) (m + n - j) := by
  have hs : ∀ (r : ℤ) (L : ℕ) (_ : N ≤ r + L) (c : ℕ → ℤ) (p : ℕ → ℤ),
      ∑ᶠ j : ℕ, c j • P (r + j) (p j) = ∑ j ∈ Finset.range L, c j • P (r + j) (p j) :=
    fun r L hL c p => finsum_eq_finsetSum_of_support_subset _ fun j hj => by
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hjL
      exact hj (by dsimp only; rw [hP _ _ (by omega), smul_zero])
  rw [hs r ((N - r).toNat + 1) (by omega), hs r ((N - r).toNat + 1) (by omega),
    hs (r + 1) (N - r).toNat (by omega), Finset.sum_range_succ', Finset.sum_range_succ',
    add_right_comm (Finset.sum _ _), ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ring.choose_succ_succ, show r + ((j + 1 : ℕ) : ℤ) = r + 1 + j by push_cast; ring,
      show m + 1 + n - ((j + 1 : ℕ) : ℤ) = m + n - j by push_cast; ring,
      show m + (n + 1) - ((j + 1 : ℕ) : ℤ) = m + n - j by push_cast; ring, add_smul, add_comm]
  · simp only [Ring.choose_zero_right, Nat.cast_zero]
    rw [show m + 1 + n - 0 = m + (n + 1) - 0 by ring]

section Converse

variable {Y : V →ₗ[R] VertexOperator R M}

/-- The commutator formula determines the coefficients of all products of non-negative index. -/
theorem commutatorExpansion_natCast
    (hc : ∀ (a b : V) (m n : ℤ) (c : M),
      ((Y a)[[m]]) (((Y b)[[n]]) c) - ((Y b)[[n]]) (((Y a)[[m]]) c) =
        ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ((Y (((A.Y a)[[j]]) b))[[m + n - j]]) c)
    (a b : V) (k : ℕ) (m n : ℤ) (c : M) : commutatorExpansion (Y a) (Y b) k m n c =
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ((Y (((A.Y a)[[k + j]]) b))[[m + n - j]]) c := by
  obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero (A.Y a) b
  induction k generalizing m n with
  | zero =>
    rw [Nat.cast_zero, commutatorExpansion_zero, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, hc]
    simp only [zero_add]
  | succ k ih =>
    have h := finsum_choose_succ (P := fun q p => ((Y (((A.Y a)[[q]]) b))[[p]]) c) (N := N)
      (fun q p hq => by
        rw [hN q hq, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply]) m n k
    rw [Nat.cast_succ, ← commutatorExpansion_sub, LinearMap.sub_apply, ih, ih, h,
      add_sub_cancel_left]

/-- The commutator formula implies locality. -/
theorem isLocal_of_commutator
    (hc : ∀ (a b : V) (m n : ℤ) (c : M),
      ((Y a)[[m]]) (((Y b)[[n]]) c) - ((Y b)[[n]]) (((Y a)[[m]]) c) =
        ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ((Y (((A.Y a)[[j]]) b))[[m + n - j]]) c)
    (a b : V) : IsLocal (Y a) (Y b) := by
  obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero (A.Y a) b
  refine isLocal_of_forall N.toNat fun m n => LinearMap.ext fun c => ?_
  rw [commutatorExpansion_natCast hc, LinearMap.zero_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun j => by
    rw [hN _ (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]

/-- Fields whose modes satisfy the relations of the modes of a vertex algebra form a module. -/
def moduleOfRelations [IsAddTorsionFree V] [IsAddTorsionFree M] (Y : V →ₗ[R] VertexOperator R M)
    (hv : ∀ n : ℤ, (Y A.vacuum)[[n]] = if n = -1 then 1 else 0)
    (hT : ∀ (a : V) (n : ℤ), (Y (A.translation a))[[n]] = -n • (Y a)[[n - 1]])
    (hc : ∀ (a b : V) (m n : ℤ) (c : M),
      ((Y a)[[m]]) (((Y b)[[n]]) c) - ((Y b)[[n]]) (((Y a)[[m]]) c) =
        ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ((Y (((A.Y a)[[j]]) b))[[m + n - j]]) c)
    (ho : ∀ (a b : V) (n : ℤ) (c : M), ((Y (((A.Y a)[[-1]]) b))[[n]]) c =
      ∑ᶠ j : ℕ, (((Y a)[[-1 - j]]) (((Y b)[[n + j]]) c)) +
        ∑ᶠ j : ℕ, (((Y b)[[n - 1 - j]]) (((Y a)[[j]]) c))) :
    VertexModule A M :=
  moduleOfProduct Y hv (isLocal_of_commutator hc) fun a b r => by
    rcases lt_or_ge r 0 with hr | hr
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = -k - 1 := ⟨(-r - 1).toNat, by omega⟩
      induction k generalizing a with
      | zero =>
        refine ext_ncoeff fun n => LinearMap.ext fun c => ?_
        rw [Nat.cast_zero, neg_zero, zero_sub, ho, ncoeff_product, commutatorExpansion_neg_one]
      | succ k ih =>
        have h := ih (A.translation a) (by omega)
        rw [ncoeff_translation, product_of_derivative (hT a), LinearMap.smul_apply, map_zsmul] at h
        refine ext_ncoeff fun n => LinearMap.ext fun c => ?_
        have h1 : (_[[n]]) c = (_[[n]]) c := congrArg (fun F : VertexOperator R M => (F[[n]]) c) h
        rw [map_zsmul, map_zsmul, Pi.smul_apply, Pi.smul_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, ← sub_eq_zero, ← smul_sub,
          IsAddTorsionFree.zsmul_eq_zero_iff_right (by omega), sub_eq_zero] at h1
        rwa [show -((k + 1 : ℕ) : ℤ) - 1 = -k - 1 - 1 by push_cast; ring]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hr
      refine ext_ncoeff fun n => LinearMap.ext fun c => ?_
      rw [ncoeff_product, commutatorExpansion_natCast hc, finsum_eq_single _ 0 fun j hj => by
        rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), zero_smul] ]
      simp

end Converse

/-- The commutator formula for the modes of a module. -/
theorem commutator (N : VertexModule A M) (a b : V) (m n : ℤ) (c : M) :
    ((N.Y a)[[m]]) (((N.Y b)[[n]]) c) - ((N.Y b)[[n]]) (((N.Y a)[[m]]) c) =
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ((N.Y (((A.Y a)[[j]]) b))[[m + n - j]]) c := by
  have h := N.borcherds a b m n 0 c
  rw [finsum_eq_commutatorExpansion, commutatorExpansion_zero] at h
  simpa using h.symm

/-- A linear family of fields is a module over a vertex algebra if and only if its modes satisfy
four relations: the vacuum acts as the identity, `T a` by the derivative of the field of `a`, and
the commutator formula and the formula for normally ordered products hold. -/
theorem exists_vertexModule_iff [IsAddTorsionFree V] [IsAddTorsionFree M]
    (Y : V →ₗ[R] VertexOperator R M) : (∃ N : VertexModule A M, N.Y = Y) ↔
      (∀ n : ℤ, (Y A.vacuum)[[n]] = if n = -1 then 1 else 0) ∧
      (∀ (a : V) (n : ℤ), (Y (A.translation a))[[n]] = -n • (Y a)[[n - 1]]) ∧
      (∀ (a b : V) (m n : ℤ) (c : M),
        ((Y a)[[m]]) (((Y b)[[n]]) c) - ((Y b)[[n]]) (((Y a)[[m]]) c) =
          ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ((Y (((A.Y a)[[j]]) b))[[m + n - j]]) c) ∧
      ∀ (a b : V) (n : ℤ) (c : M), ((Y (((A.Y a)[[-1]]) b))[[n]]) c =
        ∑ᶠ j : ℕ, (((Y a)[[-1 - j]]) (((Y b)[[n + j]]) c)) +
          ∑ᶠ j : ℕ, (((Y b)[[n - 1 - j]]) (((Y a)[[j]]) c)) := by
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨N.Y_vacuum, ncoeff_Y_translation N, commutator N, ncoeff_Y_neg_one N⟩
  · rintro ⟨hv, hT, hc, ho⟩
    exact ⟨moduleOfRelations Y hv hT hc ho, rfl⟩

end ComplementaryLemmas.VertexModes

import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Exponential
import Canon.Lemmas.Vertex.BosonAlgebra

/-!
# The vertex operators of a lattice of rank one

Let `r² = c`. The sum of the Fock spaces of momentum `j / r` over all integers `j` carries the modes
of the current and, for every integer `k`, a vertex operator which raises the momentum by `k / r`.
It acts on all summands if `c` divides `k`, and otherwise only on those with `c ∣ j`, so that only
integral powers of the variable occur. These fields are mutually local.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

section Expansion

variable {W : Type*} [AddCommGroup W] {F : ℤ → ℤ → W}

theorem isBounded_expansion (hF : IsBounded F) (κ : ℤ) :
    IsBounded fun p q => expansion F κ p q := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨N, fun p q hq => ?_⟩
  dsimp only
  rw [expansion_eq_sum hN (M := 0) _ _ _ (by omega), Finset.sum_range_zero]

/-- Multiplying an expansion by a power with natural exponent adds the exponents. -/
theorem expansion_expansion (hF : IsBounded F) (κ : ℤ) (N : ℕ) (m n : ℤ) :
    expansion (fun p q => expansion F κ p q) N m n = expansion F (κ + N) m n := by
  induction N generalizing m n with
  | zero => rw [Nat.cast_zero, expansion_zero, add_zero]
  | succ N ih =>
    rw [Nat.cast_succ, ← expansion_sub_expansion (isBounded_expansion hF κ), ih, ih,
      expansion_sub_expansion hF, add_assoc]

/-- For a natural exponent the two expansions agree up to a sign. -/
theorem expansion_swap (M : ℕ) (m n : ℤ) :
    expansion F M m n = ((M : ℤ).negOnePow : ℤ) • expansion (fun q p => F p q) M n m := by
  have h : ∀ (G : ℤ → ℤ → W) (m n : ℤ), expansion G M m n =
      ∑ j ∈ Finset.range (M + 1), ((-1) ^ j * (M.choose j : ℤ)) • G (m + M - j) (n + j) :=
    fun G m n => by
      rw [expansion, finsum_eq_finsetSum_of_support_subset (s := Finset.range (M + 1)) _
        fun j hj => ?_]
      · exact Finset.sum_congr rfl fun j _ => by rw [Ring.choose_natCast]
      · rw [Finset.coe_range, Set.mem_Iio]
        by_contra hjM
        refine hj ?_
        dsimp only
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero,
          zero_smul]
  rw [h, h, ← Finset.sum_range_reflect, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [smul_smul, show M + 1 - 1 - j = M - j by omega, Nat.choose_symm (by omega),
    Nat.cast_sub (by omega), Int.coe_negOnePow_natCast, ← mul_assoc, ← pow_add,
    show M + j = (M - j) + 2 * j by omega, pow_add _ _ (2 * j), pow_mul, neg_one_sq, one_pow,
    mul_one, show m + (M : ℤ) - (M - j) = m + j by ring, show n + ((M : ℤ) - j) = n + M - j by ring]

theorem expansion_shift (F : ℤ → ℤ → W) (κ m n a b : ℤ) :
    expansion (fun p q => F (p + a) (q + b)) κ m n = expansion F κ (m + a) (n + b) :=
  finsum_congr fun j => by
    dsimp only
    rw [show m + κ - (j : ℤ) + a = m + a + κ - j by ring,
      show n + (j : ℤ) + b = n + b + j by ring]

end Expansion

/-- The sum of the Fock spaces of the momenta `j / r`, for all integers `j`. -/
abbrev FockSum : Type := ℤ →₀ Fock

instance : AddCommGroup FockSum := Finsupp.instAddCommGroup

/-- A family of endomorphisms is a field if each vector of the form `single j f` is killed from
some index on. -/
theorem bddBelow_of_single {A : ℤ → Module.End ℂ FockSum}
    (h : ∀ j f, ∃ N : ℤ, ∀ n, N ≤ n → A n (Finsupp.single j f) = 0) (v : FockSum) :
    BddBelow (Function.support fun k : ℤ => A (-k - 1) v) := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ n, N ≤ n → A n v = 0 := by
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, fun n _ => map_zero _⟩
    | add v w hv hw =>
      obtain ⟨N, hN⟩ := hv
      obtain ⟨N', hN'⟩ := hw
      exact ⟨max N N', fun n hn => by
        rw [map_add, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn), add_zero]⟩
    | single j f => exact h j f
  refine ⟨-N, fun k hk => ?_⟩
  by_contra hlt
  exact hk (hN _ (by omega))

variable (r : ℂ) (c : ℤ)

/-- The mode `αₙ` of the current. -/
def currentMode (n : ℤ) : Module.End ℂ FockSum :=
  Finsupp.lsum ℂ fun j => Finsupp.lsingle j ∘ₗ mode (j / r) n

theorem currentMode_single (n j : ℤ) (f : Fock) :
    currentMode r n (Finsupp.single j f) = Finsupp.single j (mode (j / r) n f) := by
  rw [currentMode, Finsupp.lsum_single]
  rfl

/-- The current `∑ αₙ z⁻ⁿ⁻¹`. -/
def currentField : VertexOperator ℂ FockSum :=
  VertexOperator.of_coeff (fun k => currentMode r (-k - 1)) <| bddBelow_of_single fun j f => by
    obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero (current (j / r)) f
    exact ⟨N, fun n hn => by
      rw [currentMode_single, ← ncoeff_current, hN n hn, Finsupp.single_zero]⟩

theorem ncoeff_currentField (n : ℤ) : ncoeff (currentField r) n = currentMode r n := by
  rw [currentField, ncoeff_of_coeff]
  congr 1
  ring

/-- The sign of the vertex operator of charge `k` on the summand `j`; it is zero where the vertex
operator would have powers that are not integral. -/
def cocycle (k j : ℤ) : ℤ :=
  if c ∣ k then 1 else if c ∣ j then ((k * (j / c)).negOnePow : ℤ) else 0

/-- The modes of the vertex operator of charge `k`. -/
def vertexMode (k m : ℤ) : Module.End ℂ FockSum :=
  Finsupp.lsum ℂ fun j =>
    cocycle c k j • (Finsupp.lsingle (j + k) ∘ₗ expMode (k / r) (-m - 1 - k * j / c))

theorem vertexMode_single (k m j : ℤ) (f : Fock) : vertexMode r c k m (Finsupp.single j f) =
    cocycle c k j • Finsupp.single (j + k) (expMode (k / r) (-m - 1 - k * j / c) f) := by
  rw [vertexMode, Finsupp.lsum_single]
  rfl

/-- The vertex operator of charge `k`. -/
def vertexField (k : ℤ) : VertexOperator ℂ FockSum :=
  VertexOperator.of_coeff (fun m => vertexMode r c k (-m - 1)) <| bddBelow_of_single fun j f => by
    obtain ⟨N, hN⟩ := exists_expMode_eq_zero (k / r) f
    exact ⟨-N - k * j / c, fun m hm => by
      rw [vertexMode_single, hN _ (by omega), Finsupp.single_zero, smul_zero]⟩

theorem ncoeff_vertexField (k m : ℤ) : ncoeff (vertexField r c k) m = vertexMode r c k m := by
  rw [vertexField, ncoeff_of_coeff]
  congr 1
  ring

/-- The commutation relation of the current with a vertex operator. -/
theorem vertexMode_currentMode (k m n : ℤ) (v : FockSum) :
    vertexMode r c k m (currentMode r n v) =
      currentMode r n (vertexMode r c k m v) - (k / r) • vertexMode r c k (m + n) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, hv, hw, smul_add]
    abel
  | single j f =>
    rw [currentMode_single, vertexMode_single, vertexMode_single, vertexMode_single, expMode_mode,
      map_zsmul, currentMode_single, smul_comm (k / r : ℂ), Finsupp.smul_single (k / r : ℂ),
      Finsupp.single_sub, smul_sub, Int.cast_add, add_div,
      show -m - 1 - k * j / c - n = -(m + n) - 1 - k * j / c by ring]

variable {r c}

/-- A field that shifts the momentum by `x` commutes with the modes of the current up to a shift of
its own modes. -/
def IsCovariant (r x : ℂ) (A : VertexOperator ℂ FockSum) : Prop := ∀ m n v,
  ncoeff A m (currentMode r n v) = currentMode r n (ncoeff A m v) - x • ncoeff A (m + n) v

theorem isCovariant_vertexField (k : ℤ) :
    IsCovariant r (k / r) (vertexField r c k) := fun m n v => by
  simp only [ncoeff_vertexField, vertexMode_currentMode]

theorem IsCovariant.expansion {x y : ℂ} {A B : VertexOperator ℂ FockSum} (hA : IsCovariant r x A)
    (hB : IsCovariant r y B) (s m n k : ℤ) (v : FockSum) :
    expansion (fun p q => ncoeff A p (ncoeff B q (currentMode r k v))) s m n =
      currentMode r k (expansion (fun p q => ncoeff A p (ncoeff B q v)) s m n) -
        x • expansion (fun p q => ncoeff A p (ncoeff B q v)) s (m + k) n -
          y • expansion (fun p q => ncoeff A p (ncoeff B q v)) s m (n + k) := by
  have hb := isBounded_comp A B v
  have hx := map_expansion (DistribSMul.toAddMonoidHom FockSum x) hb s (m + k) n
  have hy := map_expansion (DistribSMul.toAddMonoidHom FockSum y) hb s m (n + k)
  have hk := map_expansion (currentMode r k).toAddMonoidHom hb s m n
  simp only [DistribSMul.toAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe] at hx hy hk
  have hx' := expansion_shift (fun p q => x • ncoeff A p (ncoeff B q v)) s m n k 0
  have hy' := expansion_shift (fun p q => y • ncoeff A p (ncoeff B q v)) s m n 0 k
  simp only [add_zero] at hx' hy'
  obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero B v
  rw [hx, hy, hk, ← hx', ← hy', ← expansion_sub, ← expansion_sub]
  · congr 1
    funext p q
    rw [hB, map_sub, hA, map_smul]
  · exact ⟨N, fun p q hq => by simp only [hN q hq, map_zero, smul_zero, sub_zero]⟩
  · exact ⟨N - k, fun p q hq => by simp only [hN (q + k) (by omega), map_zero, smul_zero]⟩
  · exact ⟨N, fun p q hq => by simp only [hN q hq, map_zero]⟩
  · exact ⟨N, fun p q hq => by simp only [hN q hq, map_zero, smul_zero]⟩

theorem IsCovariant.commutatorExpansion {x y : ℂ} {A B : VertexOperator ℂ FockSum}
    (hA : IsCovariant r x A) (hB : IsCovariant r y B) (s m n k : ℤ) (v : FockSum) :
    commutatorExpansion A B s m n (currentMode r k v) =
      currentMode r k (commutatorExpansion A B s m n v) -
        x • commutatorExpansion A B s (m + k) n v - y • commutatorExpansion A B s m (n + k) v := by
  simp only [commutatorExpansion_apply, hA.expansion hB, hB.expansion hA, map_sub, map_zsmul,
    smul_sub]
  rw [smul_comm x, smul_comm y]
  abel

/-- The sum of the Fock spaces is generated by the modes of the current from the vectors
`single j 1`. -/
theorem eq_top_of_single_mem {U : Submodule ℂ FockSum} (h1 : ∀ j, Finsupp.single j 1 ∈ U)
    (hU : ∀ n, ∀ v ∈ U, currentMode r n v ∈ U) : U = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => exact U.zero_mem
  | add v w hv hw => exact U.add_mem hv hw
  | single j f =>
    have h := eq_top_of_mode_mem (j / r) (W := U.comap (Finsupp.lsingle j)) (h1 j) fun n f hf => by
      rw [Submodule.mem_comap, Finsupp.lsingle_apply] at hf ⊢
      rw [← currentMode_single]
      exact hU n _ hf
    exact (Submodule.eq_top_iff'.1 h) f

/-- Two covariant fields are local if a power of `x - y` kills their commutator on the vectors
`single j 1`. -/
theorem IsCovariant.isLocal {x y : ℂ} {A B : VertexOperator ℂ FockSum} (hA : IsCovariant r x A)
    (hB : IsCovariant r y B) (s : ℤ)
    (h : ∀ j m n, Local.commutatorExpansion A B s m n (Finsupp.single j 1) = 0) : IsLocal A B := by
  refine isLocal_of_forall s fun m n => ?_
  have htop := eq_top_of_single_mem (r := r)
    (U := ⨅ p : ℤ × ℤ, LinearMap.ker (Local.commutatorExpansion A B s p.1 p.2))
    (fun j => by simpa [Submodule.mem_iInf] using fun m n => h j m n) fun k v hv => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Prod.forall] at hv ⊢
      intro m n
      rw [hA.commutatorExpansion hB, hv, hv, hv, map_zero, smul_zero, smul_zero, sub_zero, sub_zero]
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨅ p : ℤ × ℤ, LinearMap.ker (Local.commutatorExpansion A B s p.1 p.2) :=
    htop ▸ Submodule.mem_top
  exact (Submodule.mem_iInf _).1 hv (m, n)

/-- The product of two vertex operators on a vector `single j 1` is an expansion of a power of
`x - y`. -/
theorem vertexMode_vertexMode_single {k l κ : ℤ} (hr : r ^ 2 = c) (hc : c ≠ 0) (hκ : κ * c = k * l)
    (p q j : ℤ) : vertexMode r c k p (vertexMode r c l q (Finsupp.single j 1)) =
      (cocycle c k (j + l) * cocycle c l j) • Finsupp.single (j + l + k) (expansion (fun m n =>
        expMode (k / r) (-m - 1) 1 * expMode (l / r) (-n - 1) 1) κ (p + k * j / c)
          (q + l * j / c)) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hc (by exact_mod_cast hr.symm.trans (zero_pow two_ne_zero))
  have hκ' : (κ : ℂ) = k / r * (l / r) := by
    rw [div_mul_div_comm, ← pow_two, hr, eq_div_iff (Int.cast_ne_zero.2 hc)]
    exact_mod_cast hκ
  have h := expMode_expMode_one hκ' (p + k * j / c + κ) (q + l * j / c)
  rw [add_sub_cancel_right] at h
  rw [vertexMode_single, map_zsmul, vertexMode_single, smul_smul, mul_comm, ← h, mul_add, ← hκ,
    Int.add_mul_ediv_right _ _ hc, show -p - 1 - (k * j / c + κ) = -(p + k * j / c + κ) - 1 by ring,
    show -q - 1 - l * j / c = -(q + l * j / c) - 1 by ring]

theorem expansion_vertexMode_single {k l κ : ℤ} (hr : r ^ 2 = c) (hc : c ≠ 0) (hκ : κ * c = k * l)
    {N M : ℕ} (hM : κ + N = M) (m n j : ℤ) :
    expansion (fun p q => vertexMode r c k p (vertexMode r c l q (Finsupp.single j 1))) N m n =
      (cocycle c k (j + l) * cocycle c l j) • Finsupp.single (j + l + k) (expansion (fun m n =>
        expMode (k / r) (-m - 1) 1 * expMode (l / r) (-n - 1) 1) M (m + k * j / c)
          (n + l * j / c)) := by
  have hb : IsBounded fun m n : ℤ => expMode (k / r) (-m - 1) 1 * expMode (l / r) (-n - 1) 1 :=
    ⟨0, fun p q hq => by
      dsimp only
      rw [expMode_one_of_neg (l / r) (by omega), mul_zero]⟩
  have hb' := isBounded_expansion hb κ
  have h₁ := map_expansion (Finsupp.singleAddHom (j + l + k)) hb' N (m + k * j / c) (n + l * j / c)
  have h₂ := map_expansion (DistribSMul.toAddMonoidHom FockSum
    (cocycle c k (j + l) * cocycle c l j)) (isBounded_map (Finsupp.singleAddHom (j + l + k)) hb') N
      (m + k * j / c) (n + l * j / c)
  rw [expansion_expansion hb, hM] at h₁
  simp only [vertexMode_vertexMode_single hr hc hκ]
  refine (expansion_shift (fun p q => (cocycle c k (j + l) * cocycle c l j) •
    Finsupp.single (j + l + k) (expansion (fun m n => expMode (k / r) (-m - 1) 1 *
      expMode (l / r) (-n - 1) 1) κ p q)) N m n (k * j / c) (l * j / c)).trans (h₂.symm.trans ?_)
  rw [← h₁]
  rfl

/-- The signs compensate for the sign of an odd power of `x - y`. -/
theorem cocycle_mul_cocycle {k l κ : ℤ} (hc : Even c) (hc0 : c ≠ 0) (hκ : κ * c = k * l)
    (h : c ∣ k ∨ c ∣ l) (j : ℤ) : cocycle c k (j + l) * cocycle c l j =
      (κ.negOnePow : ℤ) * (cocycle c l (j + k) * cocycle c k j) := by
  have key : ∀ {k l κ : ℤ}, κ * c = k * l → c ∣ k → cocycle c k (j + l) * cocycle c l j =
      (κ.negOnePow : ℤ) * (cocycle c l (j + k) * cocycle c k j) := by
    rintro k l κ hκ ⟨k, rfl⟩
    have hκ' : κ = k * l := mul_right_cancel₀ hc0 (by rw [hκ]; ring)
    subst hκ'
    rw [cocycle, if_pos (dvd_mul_right c k), cocycle, cocycle, cocycle, if_pos (dvd_mul_right c k),
      one_mul, mul_one]
    split_ifs with h1 h2 h3 h3
    · obtain ⟨l, rfl⟩ := h1
      rw [Int.negOnePow_even _ ((hc.mul_right l).mul_left k), Units.val_one, mul_one]
    · obtain ⟨j, rfl⟩ := h2
      rw [← mul_add, Int.mul_ediv_cancel_left _ hc0, Int.mul_ediv_cancel_left _ hc0,
        ← Units.val_mul, ← Int.negOnePow_add,
        show k * l + l * (j + k) = l * j + 2 * (k * l) by ring, Int.negOnePow_add,
        Int.negOnePow_even _ (even_two_mul _), mul_one]
    · exact absurd (h2.add (dvd_mul_right c k)) h3
    · exact absurd ((dvd_add_left (dvd_mul_right c k)).1 h3) h2
    · rw [mul_zero]
  rcases h with h | h
  · exact key hκ h
  · rw [key (hκ.trans (mul_comm k l)) h, ← mul_assoc, ← Units.val_mul, ← Int.negOnePow_add,
      Int.negOnePow_even _ ⟨κ, rfl⟩, Units.val_one, one_mul]

theorem isLocal_vertexField (hr : r ^ 2 = c) (hc : Even c) (hc0 : c ≠ 0) (k l : ℤ) :
    IsLocal (vertexField r c k) (vertexField r c l) := by
  by_cases h : c ∣ k ∨ c ∣ l
  · obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, κ * c = k * l := by
      rcases h with ⟨k, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨k * l, by ring⟩
      · exact ⟨k * l, by ring⟩
    obtain ⟨M, hM⟩ : ∃ M : ℕ, κ + κ.natAbs = M := ⟨(κ + κ.natAbs).toNat, by omega⟩
    refine (isCovariant_vertexField k).isLocal (isCovariant_vertexField l) κ.natAbs fun j m n => ?_
    rw [commutatorExpansion_apply]
    simp only [ncoeff_vertexField]
    rw [expansion_vertexMode_single hr hc0 hκ hM,
      expansion_vertexMode_single hr hc0 (hκ.trans (mul_comm k l)) hM, expansion_swap M,
      cocycle_mul_cocycle hc hc0 hκ h, add_right_comm j l k, sub_eq_zero]
    simp only [mul_comm (expMode (l / r) _ 1)]
    rw [← Finsupp.smul_single, smul_smul, smul_smul, ← hM, Int.negOnePow_add, Units.val_mul]
    congr 1
    have h1 : (κ.negOnePow : ℤ) * κ.negOnePow = 1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨κ, rfl⟩, Units.val_one]
    linear_combination
      ((κ.natAbs : ℤ).negOnePow : ℤ) * (cocycle c l (j + k) * cocycle c k j) * h1
  · rw [not_or] at h
    have key : ∀ {k l : ℤ}, ¬c ∣ k → ¬c ∣ l → ∀ j, cocycle c k (j + l) * cocycle c l j = 0 :=
      fun hk hl j => by
        rw [cocycle, cocycle, if_neg hk, if_neg hl]
        split_ifs with h1 h2
        · exact absurd ((dvd_add_right h2).1 h1) hl
        · rw [mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]
    refine (isCovariant_vertexField k).isLocal (isCovariant_vertexField l) 0 fun j m n => ?_
    rw [commutatorExpansion_zero, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    simp only [ncoeff_vertexField, vertexMode_single, map_zsmul, smul_smul]
    rw [mul_comm (cocycle c l j), key h.1 h.2, mul_comm (cocycle c k j), key h.2 h.1, zero_smul,
      zero_smul, sub_zero]

end ComplementaryLemmas.LatticeBoson

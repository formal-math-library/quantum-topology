import Canon.Aarhus.Proofs.GaussWick

/-!
# The value of the Gaussian of the identity matrix

The negative-dimensional integral of the Gaussian alone is a weighted count of the pairings of the
ends of struts, each pairing weighing a power of the value of a circle. It commutes with maps of
rings, and for the identity matrix, with a circle counting `-2n`, it is `(-1)^(nk)`, where `k` is
the number of colours.

## Main definitions

* `Canon.FiniteType.LeggedGraph.strutsValue δ col`: the sum over the pairings of the ends of
  struts within colours of the powers of `δ` counting circles.
* `Canon.FiniteType.LeggedGraph.colourCount q v`: how often `q` takes the value `v`.

## Main results

* `Canon.FiniteType.LeggedGraph.strutsValue_eq_prod`: the sum for struts with ends of one colour.
* `Canon.FiniteType.LeggedGraph.map_gaussScalar`: naturality in the ring.
* `Canon.FiniteType.LeggedGraph.gaussScalar_one`: the value for the identity matrix.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

variable {R : Type} [CommRing R] {ι : Type}

/-- The sum over the pairings within colours of the ends of `m` struts of the powers of `δ` counting
the circles they close. -/
def strutsValue (δ : R) {m : ℕ} (col : Fin m × Fin 2 → ι) : R :=
  colourSum constantTerm δ col (cls R (struts m))

/-- An empty graph beside a graph only renames the legs. -/
theorem emptyLegged_unionCls {A : Type} [Fintype A] (z : LeggedSpace R A) :
    unionCls R (cls R emptyLegged) z = mapLegsCls R (Equiv.emptySum Empty A).symm z := by
  rw [unionCls_comm, unionCls_emptyLegged, mapLegsCls_trans]
  refine LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) z
  rfl

/-- The balanced sum of struts beside the empty graph. -/
theorem balancedSum_emptyLegged_struts (δ : R) (n : ℕ) {m : ℕ} (col : Fin m × Fin 2 → ι) :
    balancedSum constantTerm δ n (Sum.elim Empty.elim col)
        (unionCls R (cls R emptyLegged) (cls R (struts m))) =
      balancedSum constantTerm δ n col (cls R (struts m)) := by
  rw [emptyLegged_unionCls]
  exact balancedSum_mapLegsCls _ δ n _ (fun _ => rfl) _

/-- The sum over pairings of struts commutes with maps of rings. -/
theorem map_strutsValue {S : Type} [CommRing S] (f : R →+* S) (δ : R) {m : ℕ}
    (col : Fin m × Fin 2 → ι) : f (strutsValue δ col) = strutsValue (f δ) col := by
  classical
  simp only [strutsValue, colourSum_apply, map_sum, mapLegsCls_cls, joinLegsCls_cls, joinValue,
    map_smul, constantTerm_cls, smul_eq_mul, map_mul, map_pow, apply_ite f, map_one, map_zero]

section Gauss

variable [Algebra ℚ R] [Fintype ι]

/-- The value of the Gaussian alone, as a sum over colourings of struts. -/
theorem gaussScalar_eq_sum (δ : R) (n : ℕ) (Λ : Matrix ι ι R) {N : ℕ}
    (hN : n * Fintype.card ι + 1 ≤ N) :
    gaussScalar δ n Λ = ∑ m ∈ Finset.range N, gaussCoeff R m *
      ∑ p : Fin m → ι × ι, (∏ j, Λ (p j).1 (p j).2) *
        balancedSum constantTerm δ n (strutColour p) (cls R (struts m)) := by
  rw [gaussScalar, gaussValue_eq_sum_range constantTerm δ n Λ _ _ hN]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [gaussTerm_apply, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [balancedSum_emptyLegged_struts, smul_eq_mul]

/-- Maps of rings keep the coefficients of struts. -/
theorem map_gaussCoeff {S : Type} [CommRing S] [Algebra ℚ S] (f : R →+* S) (m : ℕ) :
    f (gaussCoeff R m) = gaussCoeff S m :=
  RingHom.map_rat_algebraMap f _

/-- The value of the Gaussian alone commutes with maps of rings. -/
theorem map_gaussScalar {S : Type} [CommRing S] [Algebra ℚ S] (f : R →+* S) (δ : R) (n : ℕ)
    (Λ : Matrix ι ι R) : f (gaussScalar δ n Λ) = gaussScalar (f δ) n (Λ.map f) := by
  rw [gaussScalar_eq_sum δ n Λ le_rfl, gaussScalar_eq_sum (f δ) n (Λ.map f) le_rfl, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_gaussCoeff, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [map_mul, map_prod]
  refine congrArg _ ?_
  by_cases h : IsBalanced n (strutColour p)
  · rw [balancedSum_of_isBalanced _ _ h, balancedSum_of_isBalanced _ _ h]
    exact map_strutsValue f δ _
  · rw [balancedSum_of_not_isBalanced _ _ h, balancedSum_of_not_isBalanced _ _ h, map_zero]

end Gauss

section Count

variable [DecidableEq ι]

/-- How often `q` takes the value `v`. -/
def colourCount {m : ℕ} (q : Fin m → ι) (v : ι) : ℕ :=
  ∑ i, if q i = v then 1 else 0

/-- The counts, split at one place. -/
theorem colourCount_succ {m : ℕ} (q : Fin (m + 1) → ι) (j : Fin (m + 1)) (v : ι) :
    colourCount q v = (if q j = v then 1 else 0) + colourCount (fun i => q (j.succAbove i)) v :=
  Fin.sum_univ_succAbove _ j

/-- The counts of a colouring with one colour more. -/
theorem colourCount_cons {m : ℕ} (b : ι) (q : Fin m → ι) (v : ι) :
    colourCount (Fin.cons b q) v = (if b = v then 1 else 0) + colourCount q v := by
  simp only [colourCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The count is the size of the fibre. -/
theorem natCard_colourCount {m : ℕ} (q : Fin m → ι) (v : ι) :
    Nat.card {i // q i = v} = colourCount q v := by
  rw [colourCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Struts with ends of one colour are balanced if every colour is taken by `n` struts. -/
theorem isBalanced_strut_iff {n m : ℕ} (q : Fin m → ι) :
    IsBalanced n (fun x : Fin m × Fin 2 => q x.1) ↔ ∀ v, colourCount q v = n := by
  refine forall_congr' fun v => ?_
  rw [← natCard_colourCount,
    Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun i => q i = v)), Nat.card_prod,
    Nat.card_fin]
  omega

variable [Fintype ι]

/-- The product, over the colours, of `δ (δ + 2) ⋯ (δ + 2(r - 1))` for `r` struts of the colour. -/
theorem prod_colourCount_succ (δ : R) {m : ℕ} (q : Fin (m + 1) → ι) (j : Fin (m + 1)) :
    (∏ v, ∏ i ∈ Finset.range (colourCount q v), (δ + 2 * i)) =
      (δ + 2 * colourCount (fun i => q (j.succAbove i)) (q j)) *
        ∏ v, ∏ i ∈ Finset.range (colourCount (fun i => q (j.succAbove i)) v), (δ + 2 * i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (q j)),
    ← Finset.mul_prod_erase _ (fun v => ∏ i ∈ Finset.range
      (colourCount (fun i => q (j.succAbove i)) v), (δ + 2 * i)) (Finset.mem_univ (q j)),
    colourCount_succ q j (q j), if_pos rfl, add_comm 1, Finset.prod_range_succ, ← mul_assoc,
    mul_comm (δ + 2 * _)]
  refine congrArg _ (Finset.prod_congr rfl fun v hv => ?_)
  rw [colourCount_succ q j v, if_neg (Finset.ne_of_mem_erase hv).symm, zero_add]

omit [DecidableEq ι] [Fintype ι] in
/-- One strut set first among the others. -/
theorem strutsValue_succ (δ : R) {m : ℕ} (q : Fin (m + 1) → ι) (j : Fin (m + 1)) :
    strutsValue δ (fun x : Fin (m + 1) × Fin 2 => q x.1) =
      colourSum constantTerm δ
        (Sum.elim (fun _ : Fin 2 => q j) fun x : Fin m × Fin 2 => q (j.succAbove x.1))
        (unionCls R (cls R strut) (cls R (struts m))) := by
  rw [strutsValue, cls_struts_succ j, unionCls_comm (cls R strut), mapLegsCls_trans]
  refine colourSum_mapLegsCls _ _ _ ?_ _
  rintro (k | x) <;> simp [strutSplit]

omit [DecidableEq ι] [Fintype ι] in
/-- Joining the two ends of a strut beside others closes a circle. -/
theorem colourSum_strut_self (δ : R) {m : ℕ} (b : ι) (q : Fin m → ι)
    (h : (Sum.inl 0 : Fin 2 ⊕ Fin m × Fin 2) ≠ .inl 1) :
    colourSum constantTerm δ
        (fun l : {l : Fin 2 ⊕ Fin m × Fin 2 // l ≠ .inl 0 ∧ l ≠ .inl 1} =>
          Sum.elim (fun _ : Fin 2 => b) (fun x : Fin m × Fin 2 => q x.1) l.1)
        (joinPair δ h (unionCls R (cls R strut) (cls R (struts m)))) =
      δ * strutsValue δ (fun x : Fin m × Fin 2 => q x.1) := by
  let f : Empty ≃ {k : Fin 2 // k ≠ 0 ∧ k ≠ 1} :=
    @Equiv.equivOfIsEmpty _ _ _ ⟨fun k => (by decide : ∀ a : Fin 2, ¬ (a ≠ 0 ∧ a ≠ 1)) k.1 k.2⟩
  have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  rw [joinPair_unionCls_left _ _ _ h01, ← mapLegsCls_refl (cls R strut),
    joinPair_strut δ (Equiv.refl _) h01 f, map_smul, LinearMap.smul_apply,
    unionCls_mapLegsCls_left, map_smul, mapLegsCls_trans, emptyLegged_unionCls,
    mapLegsCls_trans, map_smul, smul_eq_mul]
  refine congrArg _ (colourSum_mapLegsCls _ _ _ (fun x => ?_) _)
  rfl

omit [Fintype ι] in
/-- A strut beside others, split at the partner of one of its ends: the other end closes a circle,
and an end of another strut of the colour leaves one strut less. -/
theorem colourSum_strut_unionCls (δ : R) {m : ℕ} (b : ι) (q : Fin (m + 1) → ι) :
    colourSum constantTerm δ (Sum.elim (fun _ : Fin 2 => b) fun x : Fin (m + 1) × Fin 2 => q x.1)
        (unionCls R (cls R strut) (cls R (struts (m + 1)))) =
      δ * strutsValue δ (fun x : Fin (m + 1) × Fin 2 => q x.1) +
        2 * ∑ j, if q j = b then
          strutsValue δ (fun x : Fin (m + 1) × Fin 2 =>
            (Fin.cons b fun i => q (j.succAbove i) : Fin (m + 1) → ι) x.1) else 0 := by
  set C : Fin 2 ⊕ Fin (m + 1) × Fin 2 → ι := Sum.elim (fun _ => b) fun x => q x.1
  rw [colourSum_eq_sum_partner constantTerm δ C (.inl 0)]
  let e : Unit ⊕ {x : Fin (m + 1) × Fin 2 // q x.1 = b} ≃
      {x : Fin 2 ⊕ Fin (m + 1) × Fin 2 // Sum.inl 0 ≠ x ∧ C x = C (.inl 0)} :=
    { toFun := Sum.elim (fun _ => ⟨.inl 1, by simp, rfl⟩) fun x => ⟨.inr x, Sum.inl_ne_inr, x.2⟩
      invFun := fun x => match x with
        | ⟨.inl _, _⟩ => .inl ()
        | ⟨.inr x, hx⟩ => .inr ⟨x, hx.2⟩
      left_inv := by rintro (_ | x) <;> rfl
      right_inv := by
        rintro ⟨k | x, hx⟩
        · fin_cases k
          · exact absurd rfl hx.1
          · rfl
        · rfl }
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact colourSum_strut_self δ b q _
  · refine ((Finset.sum_subtype (p := fun x : Fin (m + 1) × Fin 2 => q x.1 = b)
      (Finset.univ.filter fun x => q x.1 = b)
      (fun x => by simp) (fun x => colourSum constantTerm δ
        (fun l : {l : Fin 2 ⊕ Fin (m + 1) × Fin 2 // l ≠ .inl 0 ∧ l ≠ .inr x} => C l.1)
        (joinPair δ Sum.inl_ne_inr (unionCls R (cls R strut) (cls R (struts (m + 1))))))).symm.trans
      ?_)
    rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : q j = b
    · rw [if_pos hj, Finset.sum_congr rfl fun k _ => if_pos hj]
      have : ∀ k : Fin 2, colourSum constantTerm δ
          (fun l : {l : Fin 2 ⊕ Fin (m + 1) × Fin 2 // l ≠ .inl 0 ∧ l ≠ .inr (j, k)} => C l.1)
          (joinPair δ Sum.inl_ne_inr (unionCls R (cls R strut) (cls R (struts (m + 1))))) =
          strutsValue δ (fun x : Fin (m + 1) × Fin 2 =>
            (Fin.cons b fun i => q (j.succAbove i) : Fin (m + 1) → ι) x.1) := by
        intro k
        rw [joinPair_unionCls_struts, strutsValue_succ δ _ 0]
        refine colourSum_mapLegsCls _ _ _ ?_ _
        rintro (l | x)
        · by_cases hl : l = 0
          · subst hl
            rw [strutsRename_self]
            simp [C, hj]
          · rw [strutsRename_of_ne j k hl]
            simp [C]
        · rw [strutsRename_inr]
          simp [C]
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    · rw [if_neg hj, mul_zero, Finset.sum_eq_zero fun k _ => if_neg hj]

/-- The sum over pairings of struts with ends of one colour: `δ (δ + 2) ⋯ (δ + 2(r - 1))` for
each colour taken by `r` struts. -/
theorem strutsValue_eq_prod (δ : R) {m : ℕ} (q : Fin m → ι) :
    strutsValue δ (fun x : Fin m × Fin 2 => q x.1) =
      ∏ v, ∏ i ∈ Finset.range (colourCount q v), (δ + 2 * i) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      classical
      have hc : ∀ v, colourCount q v = 0 := fun v => Finset.sum_empty
      simp only [hc, Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
      rw [strutsValue, colourSum_apply]
      let σ₀ : ColourPairing (fun x : Fin 0 × Fin 2 => q x.1) :=
        ⟨strutPairing 0, fun l => l.1.elim0⟩
      refine (@Fintype.sum_eq_single _ _ (ColourPairing.fintype _) _ _ σ₀ fun σ h =>
        absurd (Subtype.ext (Subtype.ext (Equiv.ext fun l => l.1.elim0))) h).trans ?_
      rw [mapLegsCls_cls, joinLegsCls_cls, joinValue,
        map_smul, constantTerm_cls, smul_eq_mul]
      have : IsEmpty (Fin 0 × Fin 2) := inferInstance
      rw [numJoinCircles_of_isEmpty, pow_zero, one_mul, if_pos Fintype.card_empty]
    | 1 =>
      rw [strutsValue_succ δ q 0, prod_colourCount_succ δ q 0,
        colourSum_eq_sum_partner constantTerm δ _ (.inl 0)]
      have hc : ∀ v, colourCount (fun i => q ((0 : Fin 1).succAbove i)) v = 0 := fun v =>
        Finset.sum_empty
      simp only [hc, Finset.range_zero, Finset.prod_empty, Finset.prod_const_one, Nat.cast_zero,
        mul_zero, add_zero, mul_one]
      rw [Finset.sum_eq_single ⟨.inl 1, Sum.inl_injective.ne Fin.zero_ne_one, rfl⟩ ?_
        fun h => absurd (Finset.mem_univ _) h]
      · rw [colourSum_strut_self δ (q 0) fun i => q (Fin.succAbove 0 i),
          ih 0 (Nat.lt_succ_self 0) fun i => q (Fin.succAbove 0 i)]
        simp only [hc, Finset.range_zero, Finset.prod_empty, Finset.prod_const_one, mul_one]
      · rintro ⟨k | x, hx, hk⟩ - h
        · fin_cases k
          · exact absurd rfl hx
          · exact absurd rfl h
        · exact x.1.elim0
    | m + 2 =>
      rw [strutsValue_succ δ q 0, colourSum_strut_unionCls δ (q 0) fun i => q (Fin.succAbove 0 i),
        prod_colourCount_succ δ q 0,
        ih (m + 1) (Nat.lt_succ_self _) fun i => q (Fin.succAbove 0 i)]
      set P := ∏ v, ∏ i ∈ Finset.range (colourCount (fun i => q (Fin.succAbove 0 i)) v),
        (δ + 2 * i)
      have h : ∀ j : Fin (m + 1), (if q (Fin.succAbove 0 j) = q 0 then
          strutsValue δ (fun x : Fin (m + 1) × Fin 2 =>
            (Fin.cons (q 0) fun i => q (Fin.succAbove 0 (j.succAbove i)) : Fin (m + 1) → ι) x.1)
          else 0) = (if q (Fin.succAbove 0 j) = q 0 then 1 else 0) * P := by
        intro j
        by_cases hj : q (Fin.succAbove 0 j) = q 0
        · rw [if_pos hj, if_pos hj, one_mul, ih (m + 1) (Nat.lt_succ_self _) _]
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [colourCount_cons, colourCount_succ (fun i => q (Fin.succAbove 0 i)) j v, hj]
        · rw [if_neg hj, if_neg hj, zero_mul]
      rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_mul, add_mul, mul_assoc]
      simp only [colourCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The colourings that take every colour `n` times, counted with their symmetries. -/
theorem card_colourCount (n : ℕ) :
    (Finset.univ.filter fun q : Fin (n * Fintype.card ι) → ι =>
      ∀ v, colourCount q v = n).card * n.factorial ^ Fintype.card ι =
        (n * Fintype.card ι).factorial := by
  set m := n * Fintype.card ι
  have hfib : ∀ v : ι, Nat.card {x : ι × Fin n // x.1 = v} = n := fun v => by
    rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = v)), Nat.card_prod,
      Nat.card_unique, one_mul, Nat.card_fin]
  have hone : ∀ q : Fin m → ι,
      Nat.card {e : Fin m ≃ ι × Fin n // Prod.fst ∘ e = q} =
        if ∀ v, colourCount q v = n then n.factorial ^ Fintype.card ι else 0 := by
    intro q
    let E : {e : Fin m ≃ ι × Fin n // Prod.fst ∘ e = q} ≃
        ∀ v, {i // q i = v} ≃ {x : ι × Fin n // x.1 = v} :=
      { toFun := fun e v => e.1.subtypeEquiv fun i => iff_of_eq
          (congrArg (· = v) (congrFun e.2 i).symm)
        invFun := fun h => ⟨Equiv.ofFiberEquiv h, funext fun i => Equiv.ofFiberEquiv_map h i⟩
        left_inv := fun e => Subtype.ext (Equiv.ext fun i => rfl)
        right_inv := fun h => funext fun v => Equiv.ext fun i => Subtype.ext (by
          obtain ⟨i, rfl⟩ := i
          rfl) }
    rw [Nat.card_congr E, Nat.card_pi]
    split_ifs with hq
    · rw [Finset.prod_congr rfl (g := fun _ => n.factorial) fun v _ => ?_, Finset.prod_const,
        Finset.card_univ]
      have e : {i // q i = v} ≃ {x : ι × Fin n // x.1 = v} :=
        Classical.choice (Finite.card_eq.1 (by rw [hfib, natCard_colourCount, hq]))
      rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, ← Nat.card_eq_fintype_card,
        natCard_colourCount, hq]
    · obtain ⟨v, hv⟩ := not_forall.1 hq
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      have : IsEmpty ({i // q i = v} ≃ {x : ι × Fin n // x.1 = v}) := ⟨fun e => hv (by
        rw [← natCard_colourCount, Nat.card_congr e, hfib])⟩
      exact Nat.card_of_isEmpty
  have e₀ : Fin m ≃ ι × Fin n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
  have hall : Nat.card (Fin m ≃ ι × Fin n) = m.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e₀, Fintype.card_fin]
  rw [← hall, ← Nat.card_congr (Equiv.sigmaFiberEquiv
      fun e : Fin m ≃ ι × Fin n => (Prod.fst ∘ e : Fin m → ι)), Nat.card_sigma,
    Finset.sum_congr rfl fun q _ => hone q, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

end Count

/-- The product `(-2n)(-2n + 2) ⋯ (-2)` is `(-2)^n n!`. -/
theorem prod_neg_even (n : ℕ) :
    ∏ i ∈ Finset.range n, (-(2 * n : R) + 2 * i) = (-2) ^ n * (n.factorial : R) := by
  have h : ∀ i ∈ Finset.range n, (-(2 * n : R) + 2 * i) = -2 * ((n - i : ℕ) : R) := by
    intro i hi
    rw [Nat.cast_sub (Finset.mem_range.1 hi).le]
    ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.cast_prod, ← Finset.prod_range_reflect]
  refine congrArg _ (congrArg Nat.cast ?_)
  rw [← Finset.prod_range_add_one_eq_factorial]
  exact Finset.prod_congr rfl fun i hi => by have := Finset.mem_range.1 hi; omega

variable [Algebra ℚ R] [Fintype ι] [DecidableEq ι]

/-- With a circle counting `-2n` the Gaussian of the identity matrix of size `k` integrates to
`(-1)^(nk)`. -/
theorem gaussScalar_one (n : ℕ) :
    gaussScalar (-(2 * n : R)) n (1 : Matrix ι ι R) = (-1) ^ (n * Fintype.card ι) := by
  classical
  set δ : R := -(2 * n : R)
  set M := n * Fintype.card ι
  have hdiag : ∀ m, (∑ p : Fin m → ι × ι, (∏ j, (1 : Matrix ι ι R) (p j).1 (p j).2) *
      balancedSum constantTerm δ n (strutColour p) (cls R (struts m))) =
      ∑ q : Fin m → ι, balancedSum constantTerm δ n (fun x : Fin m × Fin 2 => q x.1)
        (cls R (struts m)) := by
    intro m
    refine (Finset.sum_bij_ne_zero (fun q _ _ => fun j => (q j, q j)) ?_ ?_ ?_ ?_).symm
    · exact fun _ _ _ => Finset.mem_univ _
    · exact fun q _ _ q' _ _ h => funext fun j => (Prod.ext_iff.1 (congrFun h j)).1
    · intro p _ hp
      have hj : ∀ j, p j = ((p j).1, (p j).1) := fun j => by
        by_contra h
        refine hp (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _)
        exact Matrix.one_apply_ne fun e => h (Prod.ext rfl e.symm)
      refine ⟨fun j => (p j).1, Finset.mem_univ _, fun h => hp ?_, funext fun j => (hj j).symm⟩
      rw [show strutColour p = fun x => (p x.1).1 from funext fun x => by
        rw [strutColour, hj x.1]; exact ite_self _, h, mul_zero]
    · intro q _ _
      rw [Finset.prod_eq_one fun j _ => Matrix.one_apply_eq _, one_mul]
      exact congrArg (fun c => balancedSum constantTerm δ n c (cls R (struts m)))
        (funext fun x => (ite_self _).symm)
  rw [gaussScalar_eq_sum δ n _ le_rfl, Finset.sum_eq_single M]
  · have hq : ∀ q : Fin M → ι, balancedSum constantTerm δ n (fun x : Fin M × Fin 2 => q x.1)
        (cls R (struts M)) = if ∀ v, colourCount q v = n then
          ((-2) ^ n * (n.factorial : R)) ^ Fintype.card ι else 0 := by
      intro q
      split_ifs with h
      · rw [balancedSum_of_isBalanced _ _ ((isBalanced_strut_iff q).2 h)]
        refine (strutsValue_eq_prod δ q).trans ?_
        simp only [h, δ, prod_neg_even, Finset.prod_const, Finset.card_univ]
      · exact balancedSum_of_not_isBalanced _ _ (h ∘ (isBalanced_strut_iff q).1) _
    rw [hdiag, Finset.sum_congr rfl fun q _ => hq q, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_pow, ← pow_mul]
    calc gaussCoeff R M * (_ * ((-2) ^ M * (n.factorial : R) ^ Fintype.card ι))
        = gaussCoeff R M * ((M.factorial : R) * (-2) ^ M) := by
          rw [← card_colourCount (ι := ι) n, Nat.cast_mul, Nat.cast_pow]
          ring
      _ = algebraMap ℚ R (1 / (M.factorial * 2 ^ M) * (M.factorial * (-2) ^ M)) := by
          rw [gaussCoeff, map_mul, map_mul, map_natCast, map_pow, map_neg, map_ofNat]
      _ = (-1) ^ M := by
          rw [show (1 / (M.factorial * 2 ^ M) * (M.factorial * (-2) ^ M) : ℚ) = (-1) ^ M by
            rw [show (-2 : ℚ) ^ M = (-1) ^ M * 2 ^ M by rw [← mul_pow]; norm_num]
            field_simp, map_pow, map_neg, map_one]
  · intro m hm hne
    have hb : ∀ q : Fin m → ι, ¬ IsBalanced n fun x : Fin m × Fin 2 => q x.1 := fun q h => by
      have := card_of_isBalanced h
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc] at this
      exact hne (by omega)
    rw [hdiag, Finset.sum_eq_zero fun q _ => balancedSum_of_not_isBalanced _ _ (hb q) _, mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

end Canon.FiniteType.LeggedGraph

end

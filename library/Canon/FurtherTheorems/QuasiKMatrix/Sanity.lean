/-
Tests for the factors of the universal K-matrix.
-/
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.BarInvolution
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Components
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Factors
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.SlVectorModule
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.SmallPairs
import Canon.FurtherTheorems.QuasiKMatrix
import Canon.QuantumGroup.LusztigOperator.Sanity
import Canon.QuantumGroup.SymmetricPair.Sanity
import Canon.QuantumGroup.UqBar

/-!
# Tests for the factors of the universal K-matrix

* `T_w`: the formulas for `T_i` and `T_i⁻¹` on weight vectors, the conjugation of the generators,
  the values on the vector representation of `sl_(n + 1)`, the order of the letters, and the
  independence of the reduced word;
* the quasi-K-matrix: existence and uniqueness for admissible parameters, the bar involution of
  `B_{c,s}` and the law of the source in terms of it, the support of the components, the identity for
  `X = I`, and the values on the vector representations of `sl₂`, `sl₃` and `sl₄`;
* `ξ`: its values at sums of weights and at the simple roots, the conjugation by `ξ`, its coproduct,
  and examples for `sl₂`.
-/

namespace FurtherTheorems.QuasiKMatrixSanity

open QuantumGroup QuantumGroup.OIntRep QuasiKMatrix SlVectorModule

universe u

section LusztigElement

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- `T_[] = 1` and `T_(v w) = T_v T_w`. -/
theorem lusztigElement_append (v w : List I) :
    lusztigElement C q ([] : List I) = 1 ∧
      lusztigElement C q (v ++ w) = lusztigElement C q v * lusztigElement C q w := by
  simp [lusztigElement]

omit [DecidableEq I] in
/-- An object of `O_int` is the sum of its weight spaces, and `E_i` and `F_i` are locally nilpotent
on it. -/
theorem isInternal_and_nilpotent (M : OIntRep C q) (i : I) : (∀ [DecidableEq ((I →₀ ℤ) →+ ℤ)],
      DirectSum.IsInternal (weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ))) ∧
    (∀ x : RepModule M.ρ, ∃ N : ℕ, Uq.E k q (RootDatum.rootLattice C) i ^ N • x = 0) ∧
      ∀ x : RepModule M.ρ, ∃ N : ℕ, Uq.F k q (RootDatum.rootLattice C) i ^ N • x = 0 := by
  refine ⟨fun {_} => DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_weightSpace hq.out)
      (eq_top_iff.2 (M.iSup_weightSpace.symm.le.trans (iSup_le fun y => le_iSup
        (weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ)) (C.weight y)))), fun x => ?_,
    fun x => ?_⟩
  · exact (M.nilpotent_E i x).imp fun N h => by rw [RepModule.smul_def, map_pow]; exact h
  · exact (M.nilpotent_F i x).imp fun N h => by rw [RepModule.smul_def, map_pow]; exact h

omit [DecidableEq I] in
/-- On an object of `O_int` the element `T_i` is Lusztig's operator `T''_{i,1}`, and `T_i⁻¹` is
`T'_{i,-1}`. -/
theorem lusztigElement_singleton (i : I) (M : OIntRep C q) :
    (lusztigElement C q [i] : completion C q).1 M =
        Uq.lusztigT q (RootDatum.rootLattice C) (RepModule M.ρ) i ∧
      (↑(lusztigElement C q [i])⁻¹ : completion C q).1 M =
        Uq.lusztigTInv q (RootDatum.rootLattice C) (RepModule M.ρ) i := by
  classical
  have hT : (lusztigElement C q [i] : completion C q).1 M =
      Uq.lusztigT q (RootDatum.rootLattice C) (RepModule M.ρ) i := by
    rw [show lusztigElement C q [i] = lusztigUnit C q i from mul_one _]
    rfl
  refine ⟨hT, left_inv_eq_right_inv (a := (lusztigElement C q [i] : completion C q).1 M)
    (congrFun (congrArg Subtype.val (lusztigElement C q [i]).inv_mul) M) ?_⟩
  obtain ⟨hint, hE, hF⟩ := isInternal_and_nilpotent M i
  rw [hT]
  exact Uq.lusztigT_mul_lusztigTInv hq.out hint.submodule_iSup_eq_top i hE hF

omit [DecidableEq I] in
/-- The formula of the source for `T_i⁻¹` on the vectors of weight `λ` of an object of `O_int`:
`x i = λ(h_i)`, and the sum is over the pairs `(a, c)` with `b = a + c - λ(h_i)`. -/
theorem lusztigElement_inv_singleton_apply (i : I) (M : OIntRep C q) (x : I → ℤ) (v : M.V)
    (hv : v ∈ M.weightPiece x) :
    (↑(lusztigElement C q [i])⁻¹ : completion C q).1 M v = ∑ᶠ p : ℕ × ℕ,
      if 0 ≤ (p.1 : ℤ) + p.2 - x i then
        ((-1 : k) ^ ((p.1 : ℤ) + p.2 - x i).toNat *
          (((q ^ C.d i) ^ ((p.1 : ℤ) * p.2 - ((p.1 : ℤ) + p.2 - x i)) : kˣ) : k)) •
          M.ρ (dividedPowerB (q ^ C.d i) (Uq.F k q _ i) p.1 *
            dividedPowerB (q ^ C.d i) (Uq.E k q _ i) ((p.1 : ℤ) + p.2 - x i).toNat *
              dividedPowerB (q ^ C.d i) (Uq.F k q _ i) p.2) v
      else 0 := by
  classical
  obtain ⟨hint, hE, hF⟩ := isInternal_and_nilpotent M i
  rw [(lusztigElement_singleton i M).2]
  refine (LusztigOperatorSanity.lusztigTInv_apply_of_mem_weightSpace_weight C q i hint hE hF x v
    hv).trans (finsum_congr fun p => if_congr Iff.rfl (congrArg _ ?_) rfl)
  rw [map_mul, map_mul]
  rfl

omit [DecidableEq I] in
/-- The formula for `T_i` on the vectors of weight `λ` of an object of `O_int`: `x i = λ(h_i)`, and
the sum is over the pairs `(a, c)` with `b = λ(h_i) + a + c`. -/
theorem lusztigElement_singleton_apply (i : I) (M : OIntRep C q) (x : I → ℤ) (v : M.V)
    (hv : v ∈ M.weightPiece x) :
    (lusztigElement C q [i] : completion C q).1 M v = ∑ᶠ p : ℕ × ℕ,
      if 0 ≤ x i + p.1 + p.2 then
        ((-1 : k) ^ (x i + p.1 + p.2).toNat *
          (((q ^ C.d i) ^ (((x i + p.1 + p.2).toNat : ℤ) - p.1 * p.2) : kˣ) : k)) •
          M.ρ (dividedPowerB (q ^ C.d i) (Uq.E k q _ i) p.1 *
            dividedPowerB (q ^ C.d i) (Uq.F k q _ i) (x i + p.1 + p.2).toNat *
              dividedPowerB (q ^ C.d i) (Uq.E k q _ i) p.2) v
      else 0 := by
  classical
  obtain ⟨hint, hE, hF⟩ := isInternal_and_nilpotent M i
  rw [(lusztigElement_singleton i M).1]
  refine (LusztigOperatorSanity.lusztigT_apply_of_mem_weightSpace hq.out i hint hE hF
    (C.weight x) (x i) (LatticeDatum.weight_rootLattice_root C x i) v hv).trans
      (finsum_congr fun p => if_congr Iff.rfl (congrArg _ ?_) rfl)
  rw [map_mul, map_mul]
  rfl

/-- `T_w` carries the generators to their images under Lusztig's braid automorphisms: `T_i E_i` is
`-F_i K_i T_i`, `T_i F_i` is `-K_i⁻¹ E_i T_i`, `T_w K_μ` is `K_(w μ) T_w`, and `T_w E_j T_w⁻¹` is
the element `T_w (E_j)` of the quantum group. -/
theorem lusztigElement_mul_generators (i : I) (w : List I) (μ : I →₀ ℤ) (j : I) :
    lusztigElement C q [i] * ofUq C q (Uq.E k q _ i) =
        ofUq C q (-(Uq.F k q _ i * Uq.K k q _ (.single i 1))) * lusztigElement C q [i] ∧
      lusztigElement C q [i] * ofUq C q (Uq.F k q _ i) =
        ofUq C q (-(Uq.K k q _ (.single i (-1)) * Uq.E k q _ i)) * lusztigElement C q [i] ∧
      lusztigElement C q w * ofUq C q (Uq.K k q _ μ) =
        ofUq C q (Uq.K k q _ (C.wordProd w μ)) * lusztigElement C q w ∧
      lusztigElement C q w * ofUq C q (Uq.E k q _ j) * (↑(lusztigElement C q w)⁻¹ :
        completion C q) = ofUq C q (Uq.braidImageE k q C w j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [QuasiKMatrix.lusztigElement_mul_ofUq, Uq.braidWord_cons, Uq.braidWord_nil, Uq.braid_E,
      Uq.braidE, if_pos rfl]
  · rw [QuasiKMatrix.lusztigElement_mul_ofUq, Uq.braidWord_cons, Uq.braidWord_nil, Uq.braid_F,
      Uq.braidF, if_pos rfl]
  · rw [QuasiKMatrix.lusztigElement_mul_ofUq, Uq.braidWord_K]
  · rw [QuasiKMatrix.lusztigElement_mul_ofUq, mul_assoc, Units.mul_inv, mul_one,
      Uq.braidImageE_eq_braidWord hC.out hq.out]

/-- `T_w` depends only on the element of the Weyl group of which `w` is a reduced word. -/
theorem lusztigElement_eq_of_isReducedWord [CharZero k] (htr : Transcendental ℚ (q : k))
    {v w : List I} (hv : C.IsReducedWord v) (hw : C.IsReducedWord w)
    (h : C.wordProd v = C.wordProd w) : lusztigElement C q v = lusztigElement C q w := by
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  exact lusztigElement_eq_of_wordProd_eq hσ' hv hw h

omit [DecidableEq I] in
/-- `T_w` carries the vectors of weight `x` to vectors of weight `w x`. -/
theorem lusztigElement_apply_mem (w : List I) {M : OIntRep C q} {x : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) :
    (lusztigElement C q w : completion C q).1 M v ∈ M.weightPiece (C.weightWord w x) := by
  classical
  have hM := M.finiteDimensional
  rw [lusztigElement_apply]
  exact wordOp_mem_weightPiece hC.out w hv

end LusztigElement

section Vector

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- On the vector representation of `sl_(n + 1)` the element `T_i` maps `e_i` to `-q e_(i + 1)` and
`e_(i + 1)` to `e_i`, and fixes the other basis vectors. -/
theorem lusztigElement_basisVector [Fact (CartanDatum.typeA n).IsFiniteType] (i : Fin n)
    (a : Fin (n + 1)) :
    (lusztigElement (CartanDatum.typeA n) q [i] : completion (CartanDatum.typeA n) q).1
        (slVector k n q) (basisVector k n q a) =
      if a = i.castSucc then (-(q : k)) • basisVector k n q i.succ
      else if a = i.succ then basisVector k n q i.castSucc
      else basisVector k n q a := by
  rw [lusztigElement_apply, wordOp_cons, wordOp_nil, mul_one, braidOp_basisVector]

/-- On the vector representation of `sl_(n + 1)` the element `T_i⁻¹` maps `e_i` to `e_(i + 1)` and
`e_(i + 1)` to `-q⁻¹ e_i`, and fixes the other basis vectors. -/
theorem lusztigElement_inv_basisVector [Fact (CartanDatum.typeA n).IsFiniteType] (i : Fin n)
    (a : Fin (n + 1)) :
    (↑(lusztigElement (CartanDatum.typeA n) q [i])⁻¹ : completion (CartanDatum.typeA n) q).1
        (slVector k n q) (basisVector k n q a) =
      if a = i.castSucc then basisVector k n q i.succ
      else if a = i.succ then (-(q : k)⁻¹) • basisVector k n q i.castSucc
      else basisVector k n q a := by
  have h (b : Fin (n + 1)) : (↑(lusztigElement (CartanDatum.typeA n) q [i])⁻¹ :
      completion (CartanDatum.typeA n) q).1 (slVector k n q)
        ((lusztigElement (CartanDatum.typeA n) q [i] : completion (CartanDatum.typeA n) q).1
          (slVector k n q) (basisVector k n q b)) = basisVector k n q b :=
    LinearMap.congr_fun (congrFun (congrArg Subtype.val
      (lusztigElement (CartanDatum.typeA n) q [i]).inv_mul) (slVector k n q)) (basisVector k n q b)
  have h1 := h i.succ
  have h2 := h i.castSucc
  have h3 := h a
  rw [lusztigElement_basisVector] at h1 h2 h3
  rw [if_neg i.castSucc_lt_succ.ne', if_pos rfl] at h1
  rw [if_pos rfl, map_smul] at h2
  split_ifs at h3 ⊢ with h4 h5
  · rw [h4, h1]
  · rw [h5, ← h2, smul_smul, neg_mul_neg, inv_mul_cancel₀ q.ne_zero, one_smul]
  · exact h3

/-- In `T_w` the operator of the last letter acts first: for `sl₃` the element `T_(0 1)` maps `e_2`
to `e_0`, and `T_(1 0)` maps it to `e_1`. -/
theorem lusztigElement_order [Fact (CartanDatum.typeA 2).IsFiniteType] :
    (lusztigElement (CartanDatum.typeA 2) q [0, 1] : completion (CartanDatum.typeA 2) q).1
        (slVector k 2 q) (basisVector k 2 q 2) = basisVector k 2 q 0 ∧
      (lusztigElement (CartanDatum.typeA 2) q [1, 0] : completion (CartanDatum.typeA 2) q).1
        (slVector k 2 q) (basisVector k 2 q 2) = basisVector k 2 q 1 := by
  simp [lusztigElement_apply, wordOp_cons, wordOp_nil, braidOp_basisVector, Fin.ext_iff]

end Vector

section QuasiKMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]
  {X : Set I} {τ : Equiv.Perm I} {σ : {σ : I → k // C.IsTwistingCharacter X τ σ}}
  {c t : {i // i ∉ X} → k} {𝔛 : completion C q}

omit [DecidableEq I] in
/-- A quasi-K-matrix fixes the vectors killed by all `E_i`. -/
theorem isQuasiKMatrix_apply_highest (h : IsQuasiKMatrix X τ σ c t 𝔛) {M : OIntRep C q}
    {v : M.V} (hv : ∀ i, M.ρ (Uq.E k q _ i) v = 0) : 𝔛.1 M v = v :=
  apply_eq_self_of_components h.exists_components hv

omit [DecidableEq I] in
/-- The value of `B_i` on a vector, with `T_{w_X}` written out. -/
theorem coidealElement_apply (i : {i // i ∉ X}) (M : OIntRep C q) (v : M.V) :
    (coidealElement q X τ σ c t i).1 M v = M.ρ (Uq.F k q _ i) v -
      (c i * σ.1 (τ i)) • wordOp M (C.longestWordOf X)
        (M.ρ (Uq.E k q _ (τ i)) ((↑(lusztigElement C q (C.longestWordOf X))⁻¹ :
          completion C q).1 M (M.ρ (Uq.K k q _ (.single i (-1))) v))) +
      t i • M.ρ (Uq.K k q _ (.single i (-1))) v := by
  rw [← lusztigElement_apply]
  rfl

omit [DecidableEq I] in
/-- The value of `B̄_i` on a vector, with `T_{w_X}` written out. -/
theorem coidealElementBar_apply (i : {i // i ∉ X}) (M : OIntRep C q) (v : M.V) :
    (coidealElementBar q X τ σ c t i).1 M v = M.ρ (Uq.F k q _ i) v -
      (c ⟨τ i, mt (σ.2.1.apply_mem_iff i).1 i.2⟩ * σ.1 i *
        ((q ^ (-(RootDatum.rootLattice C).pairing i (C.satakeTheta X τ (.single i 1))) : kˣ) : k)) •
        (↑(lusztigElement C q (C.longestWordOf X))⁻¹ : completion C q).1 M
          (M.ρ (Uq.E k q _ (τ i)) (wordOp M (C.longestWordOf X)
            (M.ρ (Uq.K k q _ (.single i 1)) v))) +
      t i • M.ρ (Uq.K k q _ (.single i 1)) v := by
  rw [← lusztigElement_apply]
  rfl

omit [DecidableEq I] in
/-- The equation `B_i 𝔛 = 𝔛 B̄_i` on a vector. -/
theorem isQuasiKMatrix_apply (h : IsQuasiKMatrix X τ σ c t 𝔛) (i : {i // i ∉ X})
    (M : OIntRep C q) (v : M.V) : (coidealElement q X τ σ c t i).1 M (𝔛.1 M v) =
      𝔛.1 M ((coidealElementBar q X τ σ c t i).1 M v) :=
  LinearMap.congr_fun (congrFun (congrArg Subtype.val (h.coidealElement_mul i)) M) v

omit [DecidableEq I] in
/-- The zero of `𝒰` is no quasi-K-matrix. -/
theorem not_isQuasiKMatrix_zero : ¬ IsQuasiKMatrix X τ σ c t (0 : completion C q) := fun h =>
  one_ne_zero (α := k) (isQuasiKMatrix_apply_highest h (M := unit) (v := (1 : k)) fun i =>
    (congrArg (· * (1 : k)) (Uq.counit_E i)).trans (zero_mul _)).symm

/-- `B_i` is the generator of `B_{c,s}` in the completion. -/
theorem coidealElement_eq_ofUq (i : {i // i ∉ X}) :
    ∃ b ∈ Uq.symmetricPairSubalgebra k q C X τ σ c t,
      b = Uq.F k q (RootDatum.rootLattice C) i +
        (-σ.1 (τ i) * c i) • (Uq.braidImageE k q C (C.longestWordOf X) (τ i) *
          Uq.K k q (RootDatum.rootLattice C) (.single i (-1))) +
        t i • Uq.K k q (RootDatum.rootLattice C) (.single i (-1)) ∧
      coidealElement q X τ σ c t i = ofUq C q b :=
  ⟨_, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), rfl, by
    rw [coidealElement_eq, Uq.coidealGen_of_notMem i.2]⟩

/-- For admissible parameters and `q` transcendental over `ℚ` there is exactly one
quasi-K-matrix. -/
theorem existsUnique_quasiKMatrix [CharZero k] (htr : Transcendental ℚ (q : k))
    (hd : ∀ i, C.d (τ i) = C.d i)
    (hct : C.IsAdmissibleParameters X τ (fun i => -σ.1 (τ i) * c i) t) :
    ∃! 𝔛 : completion C q, IsQuasiKMatrix X τ σ c t 𝔛 := by
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  exact existsUnique_isQuasiKMatrix hσ' hd hct

/-- For `X = I` the quasi-K-matrix is `1`. -/
theorem isQuasiKMatrix_univ_iff [CharZero k] (htr : Transcendental ℚ (q : k))
    (hd : ∀ i, C.d (τ i) = C.d i) {σ : {σ : I → k // C.IsTwistingCharacter Set.univ τ σ}}
    {c t : {i // i ∉ (Set.univ : Set I)} → k} {𝔛 : completion C q} :
    IsQuasiKMatrix Set.univ τ σ c t 𝔛 ↔ 𝔛 = 1 := by
  have h1 : IsQuasiKMatrix Set.univ τ σ c t (1 : completion C q) := by
    refine ⟨⟨Pi.single 0 1, Pi.single_eq_same .., fun μ => ?_, fun M v => ?_⟩,
      fun j _ => by rw [mul_one, one_mul], fun j _ => by rw [mul_one, one_mul],
      fun β _ => by rw [mul_one, one_mul], fun i => absurd (Set.mem_univ _) i.2⟩
    · obtain rfl | h := eq_or_ne μ 0
      · rw [Pi.single_eq_same]
        exact ⟨one_mem _, SetLike.GradedOne.one_mem⟩
      · rw [Pi.single_eq_of_ne h]
        exact ⟨zero_mem _, zero_mem _⟩
    · have h0 : ∀ μ ≠ 0, M.ρ ((Pi.single 0 1 : (I →₀ ℤ) → Uq k q _) μ) v = 0 := fun μ hμ => by
        rw [Pi.single_eq_of_ne hμ, map_zero, LinearMap.zero_apply]
      refine ⟨(Set.finite_singleton 0).subset fun μ hμ => not_not.1 fun h => hμ (h0 μ h), ?_⟩
      rw [finsum_eq_single _ 0 h0, Pi.single_eq_same, map_one]
      rfl
  refine ⟨fun h => (existsUnique_quasiKMatrix htr hd ?_).unique h h1, fun h => h ▸ h1⟩
  exact ⟨fun i => absurd (Set.mem_univ _) i.2, fun i => absurd (Set.mem_univ _) i.2,
    fun i => absurd (Set.mem_univ _) i.2⟩

/-- The quasi-K-matrix is invertible, its components `𝔛_μ` vanish unless `Θ μ = -μ`, and it commutes
with `E_j` for `j` in `X` and with `K_β` for `Θ β = β`. -/
theorem isQuasiKMatrix_isUnit_and_commute [CharZero k] (htr : Transcendental ℚ (q : k))
    (hd : ∀ i, C.d (τ i) = C.d i) (ht : ∀ j, t j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    (h : IsQuasiKMatrix X τ σ c t 𝔛) :
    IsUnit 𝔛 ∧
      (∃ x : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C),
        (∀ μ, x μ ∈ Uq.gradedPart k q _ μ ∧ (x μ ≠ 0 → C.satakeTheta X τ μ = -μ)) ∧
          ∀ (M : OIntRep C q) (v : M.V), 𝔛.1 M v = ∑ᶠ μ, M.ρ (x μ) v) ∧
      (∀ j ∈ X, Commute (ofUq C q (Uq.E k q _ j)) 𝔛) ∧
      ∀ β, C.satakeTheta X τ β = β → Commute (ofUq C q (Uq.K k q _ β)) 𝔛 := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  obtain ⟨x, hx, h1⟩ := (isQuasiKMatrix_iff hσ' hd ht).1 h
  obtain ⟨Z, hZ, hU, -, hE, -, hK, -⟩ := exists_quasiK hC.out hF hw ht hx
  obtain rfl : 𝔛 = Z :=
    Subtype.ext (funext fun M => LinearMap.ext fun v => (h1 M v).trans (hZ M v).symm)
  exact ⟨hU, ⟨x, fun μ => ⟨hx.mem_gradedPart μ, hx.thetaWord_eq_neg hC.out hq.out hF hw ht μ⟩, h1⟩,
    hE, hK⟩

end QuasiKMatrix

section Bar

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]
  {X : Set I} {τ : Equiv.Perm I} {σ : {σ : I → k // C.IsTwistingCharacter X τ σ}}
  {c t : {i // i ∉ X} → k} {𝔛 : completion C q} {b : k →+* k}
  {ψ : Uq k q (RootDatum.rootLattice C) →+* Uq k q (RootDatum.rootLattice C)}

omit [Fintype I] [DecidableEq I] in
/-- The bar involution of the quantum group over `ℚ(q)` is a bar involution in the sense used
here. -/
theorem isBar_barInvolution :
    IsBar ratFuncBar (Uq.barInvolution (RootDatum.rootLattice C)) := by
  have h := (Uq.existsUnique_bar (RootDatum.rootLattice C)).choose_spec.1
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  rw [Units.val_inv_eq_inv_val]
  exact ratFuncBar_X

omit [Fintype I] [DecidableEq I] hq in
/-- A bar involution `ψ` of the quantum group over the conjugation `b` of the field is semilinear,
fixes the `E_i` and `F_i` and inverts the `K_μ`. -/
theorem isBar_iff : IsBar b ψ ↔ b q = (q⁻¹ : kˣ) ∧ (∀ a x, ψ (a • x) = b a • ψ x) ∧
    (∀ i, ψ (Uq.E k q _ i) = Uq.E k q _ i ∧ ψ (Uq.F k q _ i) = Uq.F k q _ i) ∧
      ∀ μ, ψ (Uq.K k q _ μ) = Uq.K k q _ (-μ) :=
  ⟨fun h => ⟨h.map_q, h.map_smul, fun i => ⟨h.map_E i, h.map_F i⟩, h.map_K⟩,
    fun h => ⟨h.1, h.2.1, fun i => (h.2.2.1 i).1, fun i => (h.2.2.1 i).2, h.2.2.2⟩⟩

/-- The conditions of the source under which `B_{c,s}` has a bar involution, for a conjugation `b`
of the field. -/
structure IsBarStable (q : kˣ) (b : k →+* k) (P : Finset (I →₀ ℤ))
    (σ : {σ : I → k // C.IsTwistingCharacter X τ σ}) (c t : {i // i ∉ X} → k) : Prop where
  /-- `P` is the set of the positive roots of `X`, so that `2 ρ_X` is its sum. -/
  mem_iff : ∀ β, β ∈ P ↔ 0 ≤ β ∧ (∀ i ∉ X, β i = 0) ∧ ∃ u i, C.wordProd u (.single i 1) = β
  /-- The conjugation fixes the values of the twisting character. -/
  map_character : ∀ i, b (σ.1 i) = σ.1 i
  /-- The conjugation fixes the parameters `s_i`. -/
  map_t : ∀ i, b (t i) = t i
  /-- `c_(τ i)` is `q ^ (α_i, Θ α_i - 2 ρ_X)` times the conjugate of `c_i`. -/
  apply_perm : ∀ i : {i // i ∉ X}, c ⟨τ i, mt (σ.2.1.apply_mem_iff i).1 i.2⟩ =
    ((q ^ (RootDatum.rootLattice C).pairing i
      (C.satakeTheta X τ (.single i 1) - ∑ β ∈ P, β) : kˣ) : k) * b (c i)

/-- `𝔛` is a sum `∑ 𝔛_μ` with `𝔛_μ` in `U⁺` of degree `μ` and `𝔛_0 = 1`. -/
def HasComponents (𝔛 : completion C q) : Prop :=
  ∃ x : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C),
    x 0 = 1 ∧ (∀ μ, x μ ∈ Uq.posPart k q _ ∧ x μ ∈ Uq.gradedPart k q _ μ) ∧
      ∀ (M : OIntRep C q) (v : M.V), {μ | M.ρ (x μ) v ≠ 0}.Finite ∧ 𝔛.1 M v = ∑ᶠ μ, M.ρ (x μ) v

/-- The subalgebra `M_X U_Θ⁰` of the quantum group, generated by `E_j`, `F_j`, `K_j` for `j` in `X`
and by `K_β` for `Θ β = β`. -/
noncomputable def fixedSubalgebra (k : Type u) [Field k] (q : kˣ) (C : CartanDatum I) (X : Set I)
    (τ : Equiv.Perm I) : Subalgebra k (Uq k q (RootDatum.rootLattice C)) :=
  Algebra.adjoin k ({x | ∃ j ∈ X, x = Uq.E k q (RootDatum.rootLattice C) j ∨ x = Uq.F k q _ j ∨
      x = Uq.K k q _ (.single j 1) ∨ x = Uq.K k q _ (.single j (-1))} ∪
    {x | ∃ β, C.satakeTheta X τ β = β ∧ x = Uq.K k q _ β})

/-- A ring endomorphism `ψB` of `B_{c,s}` is its bar involution over the bar involution `ψ` of the
quantum group. -/
structure IsCoidealBar
    (ψ : Uq k q (RootDatum.rootLattice C) →+* Uq k q (RootDatum.rootLattice C))
    (ψB : Uq.symmetricPairSubalgebra k q C X τ σ c t →+*
      Uq.symmetricPairSubalgebra k q C X τ σ c t) : Prop where
  /-- `ψB` agrees with `ψ` on `M_X U_Θ⁰`. -/
  apply_eq : ∀ x : Uq.symmetricPairSubalgebra k q C X τ σ c t,
    x.1 ∈ fixedSubalgebra k q C X τ → (ψB x).1 = ψ x
  /-- `ψB` fixes the `B_i`. -/
  apply_coidealElement : ∀ i (x : Uq.symmetricPairSubalgebra k q C X τ σ c t),
    ofUq C q x = coidealElement q X τ σ c t i → ψB x = x

variable [CharZero k] (htr : Transcendental ℚ (q : k)) (h : IsBar b ψ) {P : Finset (I →₀ ℤ)}
  (hP : ∀ β, β ∈ P ↔ 0 ≤ β ∧ (∀ i ∉ X, β i = 0) ∧ ∃ u i, C.wordProd u (.single i 1) = β)
include htr h hP

/-- The formula of the source for the bar involution on `T_{w_X} (E_j)`: with the positive roots `P`
of `X` it is `(-1) ^ (2 α_j (ρ_X^∨)) q ^ (-(2 ρ_X, α_j)) T_{w_X}⁻¹ (E_j)`. -/
theorem bar_braidImageE (hX : ∃ w, C.IsLongestWordIn X w) (j : I) :
    ofUq C q (ψ (Uq.braidImageE k q C (C.longestWordOf X) j)) =
      (((-1) ^ (∑ β ∈ P, C.corootPairing (⇑β) (C.simpleRoot j)) *
        q ^ (-(RootDatum.rootLattice C).pairing j (∑ β ∈ P, β)) : kˣ) : k) •
      ((↑(lusztigElement C q (C.longestWordOf X))⁻¹ : completion C q) *
        ofUq C q (Uq.E k q _ j) * lusztigElement C q (C.longestWordOf X)) := by
  have hw : C.IsLongestWordIn X (C.longestWordOf X) :=
    C.isLongestWordIn_longestWordOf hX
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  have h1 := lusztigElement_mul_ofUq (q := q) (C.longestWordOf X)
    ((Uq.braidWord k q hC.out hq.out (C.longestWordOf X)).symm
      (Uq.E k q (RootDatum.rootLattice C) j))
  rw [AlgEquiv.apply_symm_apply, Uq.braidWord_symm_apply, Uq.sigma_E,
    ← Uq.braidImageE_eq_braidWord] at h1
  rw [h.map_braidImageE hσ' hC.out hw, hw.corootSum_eq_sum_positiveRoots P hP,
    rootSum_eq_sum_positiveRoots hw P hP, map_smul, mul_assoc,
    (Units.inv_mul_eq_iff_eq_mul _).2 h1.symm,
    Uq.braidImageE_eq_of_isLongestWordIn hσ' hC.out hw.reverse hw]

omit hP in
/-- `B̄_i` is the image of `B_i` under the bar involution of the quantum group, when the parameters
satisfy the conditions of the source. -/
theorem coidealElementBar_eq_bar (hd : ∀ i, C.d (τ i) = C.d i) (hb : IsBarStable q b P σ c t)
    (i : {i // i ∉ X}) :
    ∃ B ∈ Uq.symmetricPairSubalgebra k q C X τ σ c t, coidealElement q X τ σ c t i = ofUq C q B ∧
      coidealElementBar q X τ σ c t i = ofUq C q (ψ B) := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  refine ⟨_, Algebra.subset_adjoin (Or.inr ⟨i, Uq.coidealGen_of_notMem i.2⟩),
    coidealElement_eq i, ?_⟩
  rw [h.map_coidealGen hσ' hC.out hF hw i.2 ?_ (hb.map_t i), coidealElementBar_eq]
  have hs : σ.1 i = (-1) ^ C.corootSum (C.longestWordOf X) i * σ.1 (τ i) := by
    by_cases hi : τ i = i
    · rw [σ.2.2.2.1 i (Or.inr hi), σ.2.2.2.1 (τ i) (Or.inr (congrArg τ hi)), mul_one,
        (σ.2.1.even_corootSum _ hw i i.2 hi).neg_one_zpow]
    · exact σ.2.2.2.2 i i.2 hi
  rw [Uq.coidealBarCoeff_of_notMem (mt (σ.2.1.apply_mem_iff i).1 i.2), hb.apply_perm,
    rootSum_eq_sum_positiveRoots hw P hb.mem_iff, map_mul, map_neg, hb.map_character]
  change _ * (-σ.1 (τ (τ i)) * _) = -σ.1 (τ i) * b (c i) * _
  have hq1 : q ^ (-(RootDatum.rootLattice C).pairing i (C.satakeTheta X τ (.single i 1))) *
      q ^ (RootDatum.rootLattice C).pairing i (C.satakeTheta X τ (.single i 1) - ∑ β ∈ P, β) =
        q ^ (-(RootDatum.rootLattice C).pairing i (∑ β ∈ P, β)) := by
    rw [map_sub, ← zpow_add, sub_eq_add_neg, neg_add_cancel_left]
  rw [σ.2.1.involutive, hs, Units.val_mul, ← hq1, Units.val_mul, Units.val_zpow_eq_zpow_val (-1),
    Units.val_neg, Units.val_one, CartanDatum.satakeTheta]
  ring

omit [DecidableEq I] [CharZero k] htr hP in
/-- For `x` in `M_X U_Θ⁰` the law of the quasi-K-matrix says that `𝔛` and `ψ x` commute. -/
theorem ofUq_bar_mul (hd : ∀ i, C.d (τ i) = C.d i) (h𝔛 : IsQuasiKMatrix X τ σ c t 𝔛)
    {x : Uq k q (RootDatum.rootLattice C)} (hx : x ∈ fixedSubalgebra k q C X τ) :
    ofUq C q (ψ x) * 𝔛 = 𝔛 * ofUq C q (ψ x) := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl | rfl | rfl | rfl⟩ | ⟨β, hβ, rfl⟩
    · rw [h.map_E, h𝔛.E_mul j hj]
    · rw [h.map_F, h𝔛.F_mul j hj]
    · rw [h.map_K, h𝔛.K_mul]
      exact (map_neg _ _).trans (congrArg Neg.neg (hF.thetaWord_single_of_mem hw hj))
    · rw [h.map_K, ← Finsupp.single_neg, neg_neg, h𝔛.K_mul]
      exact hF.thetaWord_single_of_mem hw hj
    · rw [h.map_K, h𝔛.K_mul]
      exact (map_neg _ _).trans (congrArg Neg.neg hβ)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, h.map_smul, map_one, map_smul, map_one, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
  | add x y _ _ hx hy => rw [map_add, map_add, add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

omit hP in
/-- For the quasi-K-matrix `𝔛` the map `x ↦ 𝔛 ψ(x) 𝔛⁻¹` carries `B_{c,s}` to itself and fixes the
`B_i`. -/
theorem exists_mul_eq_mul_bar (hd : ∀ i, C.d (τ i) = C.d i) (hb : IsBarStable q b P σ c t)
    (h𝔛 : IsQuasiKMatrix X τ σ c t 𝔛) (x : Uq.symmetricPairSubalgebra k q C X τ σ c t) :
    ∃ y : Uq.symmetricPairSubalgebra k q C X τ σ c t,
      ofUq C q y * 𝔛 = 𝔛 * ofUq C q (ψ x) := by
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · refine ⟨⟨ψ x, Algebra.subset_adjoin (Or.inl ?_)⟩,
        ofUq_bar_mul h hd h𝔛 (Algebra.subset_adjoin hx)⟩
      rcases hx with ⟨j, hj, rfl | rfl | rfl | rfl⟩ | ⟨β, hβ, rfl⟩
      · exact Or.inl ⟨j, hj, Or.inl (h.map_E j)⟩
      · exact Or.inl ⟨j, hj, Or.inr (Or.inl (h.map_F j))⟩
      · exact Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inr ((h.map_K _).trans
          (congrArg _ (Finsupp.single_neg _ _).symm))))⟩
      · exact Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inl ((h.map_K _).trans
          (congrArg _ ((Finsupp.single_neg _ _).symm.trans (by rw [neg_neg]))))))⟩
      · exact Or.inr ⟨-β, (map_neg _ _).trans (congrArg Neg.neg hβ), h.map_K β⟩
    · obtain ⟨B, hB1, hB2, hB3⟩ := coidealElementBar_eq_bar htr h hd hb i
      have h2 := (coidealElement_eq (q := q) (σ := σ) (c := c) (t := t) i).symm
      rw [Uq.coidealGen_of_notMem i.2] at h2
      obtain rfl := ofUq_injective two_ne_zero hC.out (hB2.symm.trans h2.symm)
      exact ⟨⟨_, hB1⟩, by rw [← hB3, ← h𝔛.coidealElement_mul, hB2]⟩
  | algebraMap r =>
    refine ⟨⟨algebraMap k _ (b r), Subalgebra.algebraMap_mem _ _⟩, ?_⟩
    have h2 : ψ (algebraMap k _ r) = algebraMap k _ (b r) := by
      rw [Algebra.algebraMap_eq_smul_one, h.map_smul, map_one, Algebra.algebraMap_eq_smul_one]
    rw [h2, AlgHom.commutes, Algebra.commutes]
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [AddMemClass.coe_add, map_add, add_mul, ha, hb, map_add, map_add, mul_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by
      rw [MulMemClass.coe_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, map_mul, map_mul,
        mul_assoc]⟩

omit hP in
/-- For admissible parameters that satisfy the conditions of the source the coideal subalgebra
`B_{c,s}` has a bar involution. -/
theorem exists_isCoidealBar (hd : ∀ i, C.d (τ i) = C.d i) (hb : IsBarStable q b P σ c t)
    (hct : C.IsAdmissibleParameters X τ (fun i => -σ.1 (τ i) * c i) t) :
    ∃ ψB : Uq.symmetricPairSubalgebra k q C X τ σ c t →+*
      Uq.symmetricPairSubalgebra k q C X τ σ c t, IsCoidealBar ψ ψB := by
  obtain ⟨𝔛, h𝔛, -⟩ := existsUnique_quasiKMatrix htr hd hct
  have hU := (isQuasiKMatrix_isUnit_and_commute htr hd (fun j hj => (hct.2.2 j hj).1) h𝔛).1
  choose f hf using exists_mul_eq_mul_bar htr h hd hb h𝔛
  have hf' : ∀ x y : Uq.symmetricPairSubalgebra k q C X τ σ c t,
      ofUq C q y * 𝔛 = 𝔛 * ofUq C q (ψ x) → f x = y := fun x y hy =>
    Subtype.ext (ofUq_injective two_ne_zero hC.out (hU.mul_right_cancel ((hf x).trans hy.symm)))
  refine ⟨{ toFun := f, map_one' := hf' _ _ ?_, map_mul' := fun x y => hf' _ _ ?_,
            map_zero' := hf' _ _ ?_, map_add' := fun x y => hf' _ _ ?_ },
    fun x hx => ?_, fun i x hx => hf' _ _ ?_⟩
  · simp
  · simp only [MulMemClass.coe_mul, map_mul]
    rw [mul_assoc, hf, ← mul_assoc, hf, mul_assoc]
  · simp
  · simp only [AddMemClass.coe_add, map_add, add_mul, mul_add, hf]
  · refine ofUq_injective two_ne_zero hC.out (hU.mul_right_cancel ((hf x).trans ?_))
    exact (ofUq_bar_mul h hd h𝔛 hx).symm
  · obtain ⟨B, hB1, hB2, hB3⟩ := coidealElementBar_eq_bar htr h hd hb i
    rw [ofUq_injective two_ne_zero hC.out (hx.trans hB2), ← hB3, ← hB2, h𝔛.coidealElement_mul]

omit hP in
/-- The definition of the source: for the bar involution `ψB` of `B_{c,s}` the quasi-K-matrix is the
sum `𝔛` of elements of `U⁺` that satisfies `ψB x 𝔛 = 𝔛 ψ x` on `B_{c,s}`. -/
theorem isQuasiKMatrix_iff_bar (hd : ∀ i, C.d (τ i) = C.d i) (hb : IsBarStable q b P σ c t)
    {ψB : Uq.symmetricPairSubalgebra k q C X τ σ c t →+*
      Uq.symmetricPairSubalgebra k q C X τ σ c t} (hψ : IsCoidealBar ψ ψB) :
    IsQuasiKMatrix X τ σ c t 𝔛 ↔ HasComponents 𝔛 ∧
      ∀ x : Uq.symmetricPairSubalgebra k q C X τ σ c t,
        ofUq C q (ψB x) * 𝔛 = 𝔛 * ofUq C q (ψ x) := by
  have hB := coidealElementBar_eq_bar htr h hd hb
  constructor
  · refine fun h𝔛 => ⟨h𝔛.exists_components, fun x => ?_⟩
    obtain ⟨x, hx⟩ := x
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i, rfl⟩
      · have hx' : x ∈ fixedSubalgebra k q C X τ := Algebra.subset_adjoin hx
        rw [hψ.apply_eq _ hx', ofUq_bar_mul h hd h𝔛 hx']
      · obtain ⟨B, hB1, hB2, hB3⟩ := hB i
        have h2 := (coidealElement_eq (q := q) (σ := σ) (c := c) (t := t) i).symm
        rw [Uq.coidealGen_of_notMem i.2] at h2
        obtain rfl := ofUq_injective two_ne_zero hC.out (hB2.symm.trans h2.symm)
        rw [hψ.apply_coidealElement i _ h2, ← hB3, ← h𝔛.coidealElement_mul, h2]
    | algebraMap r =>
      have hx' := Subalgebra.algebraMap_mem (fixedSubalgebra k q C X τ) r
      rw [hψ.apply_eq _ hx', ofUq_bar_mul h hd h𝔛 hx']
    | add x y hx hy hx' hy' =>
      change ofUq C q (ψB (⟨x, hx⟩ + ⟨y, hy⟩)) * 𝔛 = 𝔛 * ofUq C q (ψ (x + y))
      rw [map_add, map_add, map_add, AddMemClass.coe_add, map_add, add_mul, mul_add, hx', hy']
    | mul x y hx hy hx' hy' =>
      change ofUq C q (ψB (⟨x, hx⟩ * ⟨y, hy⟩)) * 𝔛 = 𝔛 * ofUq C q (ψ (x * y))
      rw [map_mul, map_mul, map_mul, MulMemClass.coe_mul, map_mul, mul_assoc, hy', ← mul_assoc, hx',
        mul_assoc]
  · rintro ⟨h1, h2⟩
    have h3 {x : Uq k q (RootDatum.rootLattice C)} (hx : x ∈
        ({x | ∃ j ∈ X, x = Uq.E k q (RootDatum.rootLattice C) j ∨ x = Uq.F k q _ j ∨
            x = Uq.K k q _ (.single j 1) ∨ x = Uq.K k q _ (.single j (-1))} ∪
          {x | ∃ β, C.satakeTheta X τ β = β ∧ x = Uq.K k q _ β} :
            Set (Uq k q (RootDatum.rootLattice C)))) :
        ofUq C q (ψ x) * 𝔛 = 𝔛 * ofUq C q (ψ x) := by
      rw [← h2 ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩, hψ.apply_eq _ (Algebra.subset_adjoin hx)]
    refine ⟨h1, fun j hj => ?_, fun j hj => ?_, fun β hβ => ?_, fun i => ?_⟩
    · have h4 := h3 (Or.inl ⟨j, hj, Or.inl rfl⟩)
      rwa [h.map_E] at h4
    · have h4 := h3 (Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩)
      rwa [h.map_F] at h4
    · have h4 := h3 (Or.inr ⟨-β, (map_neg _ _).trans (congrArg Neg.neg hβ), rfl⟩)
      rwa [h.map_K, neg_neg] at h4
    · obtain ⟨B, hB1, hB2, hB3⟩ := hB i
      rw [hB3, hB2, ← h2 ⟨B, hB1⟩, hψ.apply_coidealElement i _ hB2.symm]

end Bar

section WeightScalar

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {X : Set I} {τ : Equiv.Perm I} {σ : {σ : I → k // C.IsTwistingCharacter X τ σ}}
  {c : {i // i ∉ X} → k}

open Classical in
/-- The factors `ξ` are the elements of `𝒰` that multiply the vectors of weight `λ` by a scalar
`f(λ)` with `f(λ + μ) = f(λ) f(μ) q ^ (-(λ + Θ λ, μ))` and `f(α_i) = γ_i q ^ (-(α_i, Θ α_i))`, where
`γ_i` is `1` for `i` in `X` and `c_i σ (τ i)` for the other `i`. -/
theorem isWeightScalar_iff (hd : ∀ i, C.d (τ i) = C.d i) (ξ : completion C (s ^ C.index)) :
    IsWeightScalar X τ σ c ξ ↔ ∃ f : (I → ℤ) → kˣ,
      (∀ (M : OIntRep C (s ^ C.index)) (x : I → ℤ), ∀ v ∈ M.weightPiece x, ξ.1 M v = f x • v) ∧
      (∀ x y, f (x + y) = f x * f y *
        s ^ (-C.scaledWeightForm (x + C.satakeThetaWeight τ (C.longestWordOf X) x) y)) ∧
      ∀ i, (f (C.simpleRoot i) : k) = (if h : i ∈ X then 1 else c ⟨i, h⟩ * σ.1 (τ i)) *
        ((s ^ C.index) ^ (-(RootDatum.rootLattice C).pairing i
          (C.satakeTheta X τ (.single i 1))) : kˣ) :=
  isWeightScalar_iff_forall hd

open Classical in
/-- Conjugation by `ξ` maps an element `u` of degree `ν` to `ξ(ν) u K_(-(ν + Θ ν))`, where `ξ(α_i)`
is `γ_i q ^ (-(α_i, Θ α_i))`. -/
theorem isWeightScalar_mul_ofUq (hd : ∀ i, C.d (τ i) = C.d i) {ξ : completion C (s ^ C.index)}
    (h : IsWeightScalar X τ σ c ξ) : IsUnit ξ ∧ ∃ f : (I →₀ ℤ) → k,
      (∀ i, f (.single i 1) = (if h : i ∈ X then 1 else c ⟨i, h⟩ * σ.1 (τ i)) *
        ((s ^ C.index) ^ (-(RootDatum.rootLattice C).pairing i
          (C.satakeTheta X τ (.single i 1))) : kˣ)) ∧
      ∀ ν, ∀ u ∈ Uq.gradedPart k (s ^ C.index) (RootDatum.rootLattice C) ν,
        ξ * ofUq C _ u = ofUq C _ (f ν • (u * Uq.K k _ _ (-(ν + C.satakeTheta X τ ν)))) * ξ := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw : C.IsLongestWordIn X (C.longestWordOf X) :=
    C.isLongestWordIn_longestWordOf hF.exists_isLongestWordIn
  obtain ⟨f, h1, h2, h3⟩ := (isWeightScalar_iff hd ξ).1 h
  obtain rfl : ξ = diagonal C _ fun x => (f x : k) :=
    Subtype.ext (funext fun M => ext_weightPiece fun x v hv =>
      (h1 M x v hv).trans (diag_apply (fun x => (f x : k)) hv).symm)
  refine ⟨isUnit_diagonal fun x => (f x).ne_zero, fun ν => f (C.toWeight ν), fun i => ?_,
    fun ν u hu => Subtype.ext (funext fun M =>
      diag_mul_rho (scalar_add_toWeight hF hw h2) M hu)⟩
  have h4 : C.toWeight (Finsupp.single i 1 : I →₀ ℤ) = C.simpleRoot i := by
    rw [Finsupp.single_eq_pi_single, C.toWeight_single]
  exact (congrArg (fun x => (f x : k)) h4).trans (h3 i)

/-- The coproduct of `ξ` is `(ξ ⊗ ξ) κ⁻¹ κ^(-Θ)`: on `v ⊗ w` with `v`, `w` of weights `x`, `y` it is
`q ^ (-(x, y)) q ^ (-(Θ x, y)) ξ v ⊗ ξ w`. -/
theorem isWeightScalar_comul (hd : ∀ i, C.d (τ i) = C.d i) {ξ : completion C (s ^ C.index)}
    (h : IsWeightScalar X τ σ c ξ) {M N : OIntRep C (s ^ C.index)} {x y : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) {w : N.V} (hw : w ∈ N.weightPiece y) :
    (comul C _ ξ).1 M N (v ⊗ₜ w) = ((s ^ (-C.scaledWeightForm x y) *
      s ^ (-C.scaledWeightForm (C.satakeThetaWeight τ (C.longestWordOf X) x) y) : kˣ) : k) •
        (ξ.1 M v ⊗ₜ[k] ξ.1 N w) := by
  obtain ⟨f, h1, h2, h3⟩ := (isWeightScalar_iff hd ξ).1 h
  rw [h1 M x v hv, h1 N y w hw]
  refine (h1 (M.tensor N) _ _ (tmul_mem_weightSpace hv hw)).trans ?_
  change (f (x + y) : k) • (v ⊗ₜ[k] w) = _ • (((f x : k) • v) ⊗ₜ[k] ((f y : k) • w))
  rw [h2, TensorProduct.smul_tmul_smul, smul_smul, C.scaledWeightForm_add_left, neg_add, zpow_add,
    mul_comm, Units.val_mul, Units.val_mul (f x)]

end WeightScalar

section ScalarValues

variable {k : Type u} [Field k] {s : kˣ} [Fact (CartanDatum.typeA 1).IsFiniteType]
  [hq : Fact (∀ m : ℕ, m ≠ 0 → (s ^ (CartanDatum.typeA 1).index) ^ m ≠ 1)]

/-- For `sl₂` with `X = ∅` there is a factor `ξ` that multiplies `e_0` by `a q` and `e_1` by
`(a q)⁻¹`, where `a ^ 2 = c_0`. -/
theorem exists_isWeightScalar_one
    {σ : {σ : Fin 1 → k // (CartanDatum.typeA 1).IsTwistingCharacter ∅ 1 σ}}
    {c : {i // i ∉ (∅ : Set (Fin 1))} → k} {a : kˣ} (ha : (a : k) ^ 2 = c ⟨0, by simp⟩) :
    ∃ ξ : completion (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index),
      IsWeightScalar ∅ 1 σ c ξ ∧
        ξ.1 (slVector k 1 _) (basisVector k 1 _ 0) = ((a * s ^ 2 : kˣ) : k) • basisVector k 1 _ 0 ∧
        ξ.1 (slVector k 1 _) (basisVector k 1 _ 1) =
          (((a * s ^ 2)⁻¹ : kˣ) : k) • basisVector k 1 _ 1 := by
  refine ⟨diagonal _ _ fun x => (((a * s ^ 2) ^ x 0 : kˣ) : k), (isWeightScalar_iff (fun _ => rfl)
    _).2 ⟨fun x => (a * s ^ 2) ^ x 0, fun M x v hv => diag_apply _ hv, fun x y => ?_, fun i => ?_⟩,
      ?_, ?_⟩
  · rw [SmallPairs.scaledWeightForm_empty, neg_zero, zpow_zero, mul_one, ← zpow_add]
    rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 : σ.1 ((1 : Equiv.Perm (Fin 1)) 0) = 1 := σ.2.2.2.1 _ (Or.inr rfl)
    rw [dif_neg (Set.notMem_empty _), h1, SmallPairs.pairing_satakeTheta.1, ← ha,
      show (CartanDatum.typeA 1).index = 2 by decide]
    change (((a * s ^ 2) ^ (2 : ℤ) : kˣ) : k) = _
    rw [mul_one, neg_neg, mul_zpow]
    rfl
  · refine (diag_apply _ (basisVector_mem _)).trans ?_
    rw [show vectorWeight (0 : Fin 2) 0 = 1 by decide, zpow_one]
  · refine (diag_apply _ (basisVector_mem _)).trans ?_
    rw [show vectorWeight (1 : Fin 2) 0 = -1 by decide, zpow_neg_one]

/-- For `sl₂` with `X = I` there is a factor `ξ` that multiplies both `e_0` and `e_1` by `s⁻¹`,
where `s ^ 2 = q`. -/
theorem exists_isWeightScalar_univ
    {σ : {σ : Fin 1 → k // (CartanDatum.typeA 1).IsTwistingCharacter {0} 1 σ}}
    {c : {i // i ∉ ({0} : Set (Fin 1))} → k} :
    ∃ ξ : completion (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index),
      IsWeightScalar {0} 1 σ c ξ ∧ ∀ a, ξ.1 (slVector k 1 _) (basisVector k 1 _ a) =
        ((s⁻¹ : kˣ) : k) • basisVector k 1 _ a := by
  refine ⟨diagonal _ _ fun x => ((s ^ (-(x 0 * x 0)) : kˣ) : k), (isWeightScalar_iff (fun _ => rfl)
    _).2 ⟨fun x => s ^ (-(x 0 * x 0)), fun M x v hv => diag_apply _ hv, fun x y => ?_,
      fun i => ?_⟩, fun a => ?_⟩
  · change s ^ (-((x 0 + y 0) * (x 0 + y 0))) = s ^ (-(x 0 * x 0)) * s ^ (-(y 0 * y 0)) * _
    rw [SmallPairs.scaledWeightForm_full, ← zpow_add, ← zpow_add]
    congr 1
    ring
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [dif_pos (Set.mem_singleton _), SmallPairs.pairing_satakeTheta.2, one_mul,
      show (CartanDatum.typeA 1).index = 2 by decide]
    change ((s ^ (-(2 * 2) : ℤ) : kˣ) : k) = _
    rw [← zpow_mul]
    rfl
  · refine (diag_apply _ (basisVector_mem _)).trans ?_
    have h : vectorWeight a 0 * vectorWeight a 0 = 1 := by
      revert a
      decide
    simp only [h, zpow_neg_one]

/-- For `sl₂` with `X = I` the identity is no factor `ξ`. -/
theorem not_isWeightScalar_one
    {σ : {σ : Fin 1 → k // (CartanDatum.typeA 1).IsTwistingCharacter {0} 1 σ}}
    {c : {i // i ∉ ({0} : Set (Fin 1))} → k} :
    ¬ IsWeightScalar {0} 1 σ c
      (1 : completion (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)) := by
  intro h
  obtain ⟨f, h1, h2, -⟩ := (isWeightScalar_iff (fun _ => rfl) _).1 h
  have hf : ∀ a : Fin 2, f (vectorWeight a) = 1 := fun a => by
    have h := h1 (slVector k 1 _) _ _ (basisVector_mem a)
    have h3 : ((f (vectorWeight a) : k) - 1) • basisVector k 1
        (s ^ (CartanDatum.typeA 1).index) a = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h.symm
    exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right
      (linearIndependent_basisVector.ne_zero a)))
  have h0 : f 0 = 1 := by
    have h := h2 0 0
    rw [SmallPairs.scaledWeightForm_full, Pi.zero_apply, mul_zero, neg_zero, zpow_zero, mul_one,
      add_zero] at h
    exact mul_eq_left.1 h.symm
  have h := h2 (vectorWeight (0 : Fin 2)) (vectorWeight (1 : Fin 2))
  rw [SmallPairs.scaledWeightForm_full, hf, hf,
    show vectorWeight (0 : Fin 2) + vectorWeight 1 = 0 by decide, h0, one_mul, one_mul] at h
  exact hq.out 1 one_ne_zero ((pow_one _).trans h.symm)

end ScalarValues

section Values

variable {k : Type u} [Field k] {q : kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- For `sl₂` with `X = ∅` the quasi-K-matrix maps `e_1` to `e_1 + s_0 (q⁻¹ - q) e_0`. -/
theorem isQuasiKMatrix_one [Fact (CartanDatum.typeA 1).IsFiniteType]
    {σ : {σ : Fin 1 → k // (CartanDatum.typeA 1).IsTwistingCharacter ∅ 1 σ}}
    {c t : {i // i ∉ (∅ : Set (Fin 1))} → k} {𝔛 : completion (CartanDatum.typeA 1) q}
    (h : IsQuasiKMatrix ∅ 1 σ c t 𝔛) :
    𝔛.1 (slVector k 1 q) (basisVector k 1 q 1) = basisVector k 1 q 1 +
      (t ⟨0, by simp⟩ * ((q⁻¹ : kˣ) - q)) • basisVector k 1 q 0 := by
  have h0 : 𝔛.1 (slVector k 1 q) (basisVector k 1 q 0) = basisVector k 1 q 0 :=
    isQuasiKMatrix_apply_highest h fun i => by rw [E_basisVector, if_neg i.succ_ne_zero.symm]
  have h1 := isQuasiKMatrix_apply h ⟨0, by simp⟩ (slVector k 1 q) (basisVector k 1 q 0)
  rw [coidealElement_apply, coidealElementBar_apply] at h1
  have hw := SmallPairs.longestWordOf_empty (C := CartanDatum.typeA 1)
  simp only [h0, hw, wordOp_nil, K_basisVector] at h1
  simp [lusztigElement, E_basisVector, F_basisVector, vectorWeight, h0] at h1
  rw [Units.val_inv_eq_inv_val]
  linear_combination (norm := module) -h1

/-- For `sl₃` with `X = ∅` and the exchange `τ` of the nodes the quasi-K-matrix maps `e_2` to
`e_2 + σ_0 (c_0 - q⁻¹ c_1) e_0`. -/
theorem isQuasiKMatrix_two [Fact (CartanDatum.typeA 2).IsFiniteType]
    {σ : {σ : Fin 2 → k // (CartanDatum.typeA 2).IsTwistingCharacter ∅ (Equiv.swap 0 1) σ}}
    {c : {i // i ∉ (∅ : Set (Fin 2))} → k} {𝔛 : completion (CartanDatum.typeA 2) q}
    (h : IsQuasiKMatrix ∅ (Equiv.swap 0 1) σ c 0 𝔛) :
    𝔛.1 (slVector k 2 q) (basisVector k 2 q 2) = basisVector k 2 q 2 +
      (σ.1 0 * (c ⟨0, by simp⟩ - (q⁻¹ : kˣ) * c ⟨1, by simp⟩)) • basisVector k 2 q 0 := by
  have h0 : 𝔛.1 (slVector k 2 q) (basisVector k 2 q 0) = basisVector k 2 q 0 :=
    isQuasiKMatrix_apply_highest h fun i => by rw [E_basisVector, if_neg i.succ_ne_zero.symm]
  have hw := SmallPairs.longestWordOf_empty (C := CartanDatum.typeA 2)
  have hσ : σ.1 1 = σ.1 0 := SymmetricPairSanity.isTwistingCharacter_empty_apply σ.2 1
  have h1 := isQuasiKMatrix_apply h ⟨0, by simp⟩ (slVector k 2 q) (basisVector k 2 q 0)
  rw [coidealElement_apply, coidealElementBar_apply] at h1
  simp only [h0, hw, wordOp_nil, K_basisVector] at h1
  simp [lusztigElement, E_basisVector, F_basisVector, vectorWeight, Fin.ext_iff] at h1
  have h2 := isQuasiKMatrix_apply h ⟨1, by simp⟩ (slVector k 2 q) (basisVector k 2 q 1)
  rw [coidealElement_apply, coidealElementBar_apply] at h2
  simp only [← h1, hw, wordOp_nil, K_basisVector, SmallPairs.pairing_satakeTheta_two] at h2
  simp [lusztigElement, E_basisVector, F_basisVector, vectorWeight, h0, Fin.ext_iff, hσ] at h2
  rw [Units.val_inv_eq_inv_val]
  have hq0 := q.ne_zero
  rw [smul_smul, smul_smul, mul_assoc _ (q : k)⁻¹ (q : k), inv_mul_cancel₀ hq0] at h2
  linear_combination (norm := module) -h2

/-- For `sl₄` with `X` the middle node and the exchange `τ` of the ends the quasi-K-matrix maps
`e_3` to `e_3 + σ_2 (c_0 - q⁻² c_2) e_0`. -/
theorem isQuasiKMatrix_three [Fact (CartanDatum.typeA 3).IsFiniteType]
    {σ : {σ : Fin 3 → k // (CartanDatum.typeA 3).IsTwistingCharacter {1} (Equiv.swap 0 2) σ}}
    {c : {i // i ∉ ({1} : Set (Fin 3))} → k} {𝔛 : completion (CartanDatum.typeA 3) q}
    (h : IsQuasiKMatrix {1} (Equiv.swap 0 2) σ c 0 𝔛) :
    𝔛.1 (slVector k 3 q) (basisVector k 3 q 3) = basisVector k 3 q 3 +
      (σ.1 2 * (c ⟨0, by simp⟩ - (q⁻¹ : kˣ) ^ 2 * c ⟨2, by simp⟩)) • basisVector k 3 q 0 := by
  have h0 : 𝔛.1 (slVector k 3 q) (basisVector k 3 q 0) = basisVector k 3 q 0 :=
    isQuasiKMatrix_apply_highest h fun i => by rw [E_basisVector, if_neg i.succ_ne_zero.symm]
  have hw := SmallPairs.longestWordOf_singleton (C := CartanDatum.typeA 3) 1
  have hσ : σ.1 0 = - σ.1 2 := by
    have h1 := σ.2.2.2.2 0 (by simp) (by decide)
    rw [hw, SymmetricPairSanity.corootSum_singleton] at h1
    simpa [show (CartanDatum.typeA 3).cartan 1 0 = -1 by decide] using h1
  have h1 := isQuasiKMatrix_apply h ⟨0, by simp⟩ (slVector k 3 q) (basisVector k 3 q 0)
  rw [coidealElement_apply, coidealElementBar_apply] at h1
  simp only [h0, hw, K_basisVector, map_smul] at h1
  simp [E_basisVector, F_basisVector, vectorWeight, Fin.ext_iff, wordOp_cons, wordOp_nil,
    braidOp_basisVector, lusztigElement_inv_basisVector] at h1
  have h2 := (LinearMap.congr_fun (congrFun (congrArg Subtype.val (h.F_mul 1 rfl))
    (slVector k 3 q)) (basisVector k 3 q 1)).symm
  change 𝔛.1 _ ((slVector k 3 q).ρ _ _) = (slVector k 3 q).ρ _ (𝔛.1 _ _) at h2
  rw [← h1, F_basisVector] at h2
  simp at h2
  have h3 := isQuasiKMatrix_apply h ⟨2, by simp⟩ (slVector k 3 q) (basisVector k 3 q 2)
  rw [coidealElement_apply, coidealElementBar_apply] at h3
  simp only [SmallPairs.pairing_satakeTheta_three, hw, h2, K_basisVector, map_smul] at h3
  simp [E_basisVector, F_basisVector, vectorWeight, Fin.ext_iff, wordOp_cons, wordOp_nil,
    braidOp_basisVector, lusztigElement_inv_basisVector, h0, hσ] at h3
  rw [smul_smul _ (q : k), mul_assoc _ (q : k)⁻¹, inv_mul_cancel₀ q.ne_zero] at h3
  rw [Units.val_inv_eq_inv_val]
  linear_combination (norm := module) -h3

variable [CharZero k] (htr : Transcendental ℚ (q : k))
include htr

/-- For `sl₂` with `X = ∅` there is a quasi-K-matrix for all `c_0 ≠ 0` and `s_0`. -/
theorem exists_isQuasiKMatrix_one [Fact (CartanDatum.typeA 1).IsFiniteType]
    {σ : {σ : Fin 1 → k // (CartanDatum.typeA 1).IsTwistingCharacter ∅ 1 σ}}
    {c t : {i // i ∉ (∅ : Set (Fin 1))} → k} (hc : c ⟨0, by simp⟩ ≠ 0) :
    ∃ 𝔛 : completion (CartanDatum.typeA 1) q, IsQuasiKMatrix ∅ 1 σ c t 𝔛 ∧
      𝔛.1 (slVector k 1 q) (basisVector k 1 q 1) = basisVector k 1 q 1 +
        (t ⟨0, by simp⟩ * ((q⁻¹ : kˣ) - q)) • basisVector k 1 q 0 := by
  have hc' : ∀ i, -σ.1 ((1 : Equiv.Perm (Fin 1)) i.1) * c i ≠ 0 := fun i =>
    mul_ne_zero (neg_ne_zero.2 (σ.2.2.1 _)) ((Subsingleton.elim i ⟨0, by simp⟩) ▸ hc)
  obtain ⟨𝔛, h, -⟩ := existsUnique_quasiKMatrix (X := ∅) (τ := 1) (σ := σ) (c := c) (t := t) htr
    (fun _ => rfl) ⟨hc', fun i j _ h => absurd (Subsingleton.elim _ _) h,
      fun j _ => ⟨⟨rfl, fun _ h => absurd h (Set.notMem_empty _)⟩, fun i _ _ h =>
        absurd (Subsingleton.elim _ _) h⟩⟩
  exact ⟨𝔛, h, isQuasiKMatrix_one h⟩

/-- For `sl₃` with `X = ∅` and the exchange of the nodes there is a quasi-K-matrix for all nonzero
`c_0`, `c_1`. -/
theorem exists_isQuasiKMatrix_two [Fact (CartanDatum.typeA 2).IsFiniteType]
    {σ : {σ : Fin 2 → k // (CartanDatum.typeA 2).IsTwistingCharacter ∅ (Equiv.swap 0 1) σ}}
    {c : {i // i ∉ (∅ : Set (Fin 2))} → k} (hc : ∀ i, c i ≠ 0) :
    ∃ 𝔛 : completion (CartanDatum.typeA 2) q, IsQuasiKMatrix ∅ (Equiv.swap 0 1) σ c 0 𝔛 ∧
      𝔛.1 (slVector k 2 q) (basisVector k 2 q 2) = basisVector k 2 q 2 +
        (σ.1 0 * (c ⟨0, by simp⟩ - (q⁻¹ : kˣ) * c ⟨1, by simp⟩)) • basisVector k 2 q 0 := by
  have h1 : ∀ i, -σ.1 (Equiv.swap 0 1 i.1) * c i ≠ 0 := fun i =>
    mul_ne_zero (neg_ne_zero.2 (σ.2.2.1 _)) (hc i)
  have h2 := SymmetricPairSanity.typeA_two_parameters _ _ (h1 ⟨0, by simp⟩) (h1 ⟨1, by simp⟩)
  obtain ⟨𝔛, h, -⟩ := existsUnique_quasiKMatrix (X := ∅) (τ := Equiv.swap 0 1) (σ := σ) (c := c)
    (t := 0) htr (fun _ => rfl) (by
      convert h2 using 1
      funext ⟨i, hi⟩
      fin_cases i <;> rfl)
  exact ⟨𝔛, h, isQuasiKMatrix_two h⟩

/-- For `sl₄` with `X` the middle node and the exchange of the ends there is a quasi-K-matrix for
all nonzero `c_0`, `c_2`. -/
theorem exists_isQuasiKMatrix_three [Fact (CartanDatum.typeA 3).IsFiniteType]
    {σ : {σ : Fin 3 → k // (CartanDatum.typeA 3).IsTwistingCharacter {1} (Equiv.swap 0 2) σ}}
    {c : {i // i ∉ ({1} : Set (Fin 3))} → k} (hc : ∀ i, c i ≠ 0) :
    ∃ 𝔛 : completion (CartanDatum.typeA 3) q, IsQuasiKMatrix {1} (Equiv.swap 0 2) σ c 0 𝔛 ∧
      𝔛.1 (slVector k 3 q) (basisVector k 3 q 3) = basisVector k 3 q 3 +
        (σ.1 2 * (c ⟨0, by simp⟩ - (q⁻¹ : kˣ) ^ 2 * c ⟨2, by simp⟩)) • basisVector k 3 q 0 := by
  have h1 : ∀ i, -σ.1 (Equiv.swap 0 2 i.1) * c i ≠ 0 := fun i =>
    mul_ne_zero (neg_ne_zero.2 (σ.2.2.1 _)) (hc i)
  have h2 := SymmetricPairSanity.typeA_three_parameters_free _ _ (h1 ⟨0, by simp⟩)
    (h1 ⟨2, by simp⟩)
  obtain ⟨𝔛, h, -⟩ := existsUnique_quasiKMatrix (X := {1}) (τ := Equiv.swap 0 2) (σ := σ) (c := c)
    (t := 0) htr (fun _ => rfl) (by
      convert h2 using 1
      funext ⟨i, hi⟩
      fin_cases i
      · rfl
      · exact absurd rfl hi
      · rfl)
  exact ⟨𝔛, h, isQuasiKMatrix_three h⟩

end Values

end FurtherTheorems.QuasiKMatrixSanity

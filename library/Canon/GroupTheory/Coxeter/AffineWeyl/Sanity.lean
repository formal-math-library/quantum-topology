import Canon.GroupTheory.Coxeter.AffineWeyl

noncomputable section

open RootPairing

namespace AffineWeylSanity

/-- `sInf S = 0` in `ℕ∞` forces `0 ∈ S`. -/
theorem zero_mem_of_sInf_eq_zero {S : Set ℕ∞} (h : sInf S = 0) : 0 ∈ S := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, sInf_empty] at h
    simp at h
  · exact h ▸ csInf_mem hS

end AffineWeylSanity

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- If there are positive integral roots, there are simple ones (a root of least height). -/
theorem integralSimpleRoots_nonempty [Finite ι] (l : M) (h : (b.integralPosRoots l).Nonempty) :
    (b.integralSimpleRoots l).Nonempty := by
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ b.height (Set.toFinite _) h
  refine ⟨i, hi, fun j hj k hk hijk ↦ ?_⟩
  have h1 := hmin j hj
  have hk0 : 0 < b.height k := hk.1
  have := b.height_add hijk
  omega

/-- A simple reflection `s_α`, `α ∈ Π_λ`, has `ℓ_λ(s_α) ≤ 1`. -/
theorem integralLength_ofIdx_le_one (l : M) {i : ι} (hi : i ∈ b.integralSimpleRoots l) :
    b.integralLength l (weylGroup.ofIdx P i) ≤ 1 :=
  sInf_le ⟨[i], by simpa using hi, by simp, by simp⟩

/-- `ℓ_λ(w) = 0` forces `w = 1`. -/
theorem eq_one_of_integralLength_eq_zero {l : M} {w : P.weylGroup}
    (h : b.integralLength l w = 0) : w = 1 := by
  obtain ⟨L, -, hL, hlen⟩ := AffineWeylSanity.zero_mem_of_sInf_eq_zero h
  rw [Nat.cast_eq_zero, List.length_eq_zero_iff] at hlen
  subst hlen
  simpa using hL.symm

/-- `n(λ) = 0` if and only if `λ` is antidominant. -/
theorem minAntidominantLength_eq_zero_iff (l : M) :
    b.minAntidominantLength l = 0 ↔ b.IsAntidominant l := by
  constructor
  · intro h
    obtain ⟨w, -, hw, hlen⟩ := AffineWeylSanity.zero_mem_of_sInf_eq_zero h
    have hw1 := b.eq_one_of_integralLength_eq_zero hlen
    subst hw1
    simpa using hw
  · intro h
    refine nonpos_iff_eq_zero.mp (sInf_le ⟨1, one_mem _, by simpa using h, ?_⟩)
    exact nonpos_iff_eq_zero.mp (sInf_le ⟨[], by simp, by simp, by simp⟩)

end RootPairing.Base

namespace AffineWeylSanity

/-- The multiplication pairing `ℚ × ℚ → ℚ` is perfect. -/
instance mulPerfPairQ : (LinearMap.mul ℚ ℚ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩

/-- Roots `±1` of `A₁`. -/
def rootA1 : Fin 2 ↪ ℚ :=
  ⟨![1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

/-- Coroots `±2` of `A₁`. -/
def corootA1 : Fin 2 ↪ ℚ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

@[simp] lemma rootA1_apply (i : Fin 2) : rootA1 i = ![1, -1] i := rfl
@[simp] lemma corootA1_apply (i : Fin 2) : corootA1 i = ![2, -2] i := rfl

/-- The root pairing `A₁` on `h* = h = ℚ`. -/
def pA1 : RootPairing (Fin 2) ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  root := rootA1
  coroot := corootA1
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

/-- The base `{α}` of `A₁`, `α = 1`. -/
def bA1 : pA1.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pA1]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pA1]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pA1]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pA1]⟩)

/-- `s_α(x) = -x` in `A₁`. -/
theorem pA1_reflection (x : ℚ) : pA1.reflection 0 x = -x := by
  rw [RootPairing.reflection_apply]
  show x - (x * 2) • (1 : ℚ) = -x
  rw [smul_eq_mul]
  ring

theorem bA1_isPos_zero : bA1.IsPos 0 := Base.isPos_of_mem_support (Finset.mem_singleton_self 0)

theorem bA1_not_isPos_one : ¬ bA1.IsPos 1 := by
  have h : pA1.root 1 = ∑ j ∈ bA1.support, (fun _ ↦ (-1 : ℤ)) j • pA1.root j := by
    show (-1 : ℚ) = ∑ j ∈ ({0} : Finset (Fin 2)), (-1 : ℤ) • rootA1 j
    simp
  show ¬ 0 < bA1.height 1
  rw [Base.height_eq_sum h]
  show ¬ (0 : ℤ) < ∑ j ∈ ({0} : Finset (Fin 2)), (-1 : ℤ)
  simp

theorem eq_zero_of_mem_integralPosRoots {l : ℚ} {j : Fin 2} (h : j ∈ bA1.integralPosRoots l) :
    j = 0 := by
  fin_cases j
  · rfl
  · exact absurd h.1 bA1_not_isPos_one

/-- In `A₁`, for `λ` with `α̌(λ) ∈ ℤ`, the integral simple roots are `Π_λ = {α}`. -/
theorem integralSimpleRoots_A1 (l : ℚ) (hl : ∃ n : ℤ, l * 2 = n) :
    bA1.integralSimpleRoots l = {0} := by
  ext i
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hi, -⟩
    exact eq_zero_of_mem_integralPosRoots hi
  · rintro rfl
    refine ⟨⟨bA1_isPos_zero, hl⟩, fun j hj k hk ↦ ?_⟩
    rw [eq_zero_of_mem_integralPosRoots hj, eq_zero_of_mem_integralPosRoots hk]
    show (1 : ℚ) ≠ 1 + 1
    norm_num

/-- In `A₁`, for `λ` with `α̌(λ) ∈ ℤ`, `ℓ_λ(s_α) = 1`. -/
theorem integralLength_A1 (l : ℚ) (hl : ∃ n : ℤ, l * 2 = n) :
    bA1.integralLength l (weylGroup.ofIdx pA1 0) = 1 := by
  refine le_antisymm (bA1.integralLength_ofIdx_le_one l ?_) ?_
  · rw [integralSimpleRoots_A1 l hl]
    exact Set.mem_singleton 0
  · rw [Order.one_le_iff_ne_zero]
    intro h
    have h2 := congrArg (fun w : pA1.weylGroup ↦ (w : pA1.Aut) • (1 : ℚ))
      (bA1.eq_one_of_integralLength_eq_zero h)
    change pA1.reflection 0 1 = 1 at h2
    rw [pA1_reflection] at h2
    norm_num at h2

/-- `-ρ = -1/2` is antidominant in `A₁`. -/
theorem isAntidominant_A1_neg_rho : bA1.IsAntidominant (-(1 / 2) : ℚ) := by
  intro i hi n
  fin_cases i
  · show (-(1 / 2) : ℚ) * 2 ≠ ((n + 1 : ℕ) : ℚ)
    have : (0 : ℚ) ≤ n := n.cast_nonneg
    push_cast
    intro h
    linarith
  · exact absurd hi bA1_not_isPos_one

/-- Non-instance: `ρ = 1/2` is not antidominant in `A₁` (`α̌(ρ) = 1`). -/
theorem not_isAntidominant_A1_rho : ¬ bA1.IsAntidominant (1 / 2 : ℚ) := fun h ↦
  h 0 bA1_isPos_zero 0 (by show (1 / 2 : ℚ) * 2 = ((0 + 1 : ℕ) : ℚ); norm_num)

/-- `n(ρ) = 1` in `A₁`: `s_α ρ = -ρ` is antidominant and `ρ` is not. -/
theorem minAntidominantLength_A1_rho : bA1.minAntidominantLength (1 / 2 : ℚ) = 1 := by
  refine le_antisymm
    (sInf_le ⟨weylGroup.ofIdx pA1 0, ?_, ?_, integralLength_A1 _ ⟨1, by norm_num⟩⟩) ?_
  · change pA1.reflection 0 (1 / 2) - 1 / 2 ∈ pA1.rootSpan ℤ
    rw [pA1_reflection, show (-(1 / 2) : ℚ) - 1 / 2 = pA1.root 1 by
      show _ = (-1 : ℚ); norm_num]
    exact Submodule.subset_span ⟨1, rfl⟩
  · change bA1.IsAntidominant (pA1.reflection 0 (1 / 2))
    rw [pA1_reflection]
    exact isAntidominant_A1_neg_rho
  · rw [Order.one_le_iff_ne_zero]
    intro h
    exact not_isAntidominant_A1_rho ((bA1.minAntidominantLength_eq_zero_iff _).mp h)

end AffineWeylSanity

namespace AffineWeylSanity

open CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- `polyAction` is multiplicative. -/
theorem polyAction_mul (y z : W) :
    P.polyAction cs (y * z) = (P.polyAction cs y).comp (P.polyAction cs z) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs (y * z) (SymmetricAlgebra.ι k (Module.Dual k h) φ) =
    P.polyAction cs y (P.polyAction cs z (SymmetricAlgebra.ι k (Module.Dual k h) φ))
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, Module.End.mul_apply]

/-- `polyAction 1 = id`. -/
theorem polyAction_one :
    P.polyAction cs 1 = AlgHom.id k (SymmetricAlgebra k (Module.Dual k h)) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs 1 (SymmetricAlgebra.ι k (Module.Dual k h) φ) =
    SymmetricAlgebra.ι k (Module.Dual k h) φ
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, inv_one, map_one]
  exact congrArg _ (LinearMap.ext fun v ↦ rfl)

theorem polyAction_polyAction_inv (y : W) (r : SymmetricAlgebra k (Module.Dual k h)) :
    P.polyAction cs y (P.polyAction cs y⁻¹ r) = r := by
  rw [← AlgHom.comp_apply, ← polyAction_mul, mul_inv_cancel, polyAction_one, AlgHom.id_apply]

end AffineWeylSanity

namespace CoxeterMatrix.Realization

open TensorProduct

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Module.Dual k h)

/-- `r ↦ r^y` is a right action: `(r^y)^z = r^{yz}`. -/
theorem rightPolyAction_mul (y z : W) (r : 𝓡) :
    P.rightPolyAction cs (y * z) r = P.rightPolyAction cs z (P.rightPolyAction cs y r) := by
  simp only [rightPolyAction, mul_inv_rev, AffineWeylSanity.polyAction_mul, AlgHom.comp_apply]

/-- `r · 1_y = 1_y · r^y` in `R_y`. -/
theorem smul_standardBimoduleOne (y : W) (r : 𝓡) :
    ((r ⊗ₜ[k] (1 : 𝓡)) • P.standardBimoduleOne cs y : P.StandardBimodule cs y) =
      ((1 : 𝓡) ⊗ₜ[k] P.rightPolyAction cs y r) • P.standardBimoduleOne cs y := by
  change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs y) (r ⊗ₜ 1) * 1 =
    Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs y)
      (1 ⊗ₜ P.polyAction cs y⁻¹ r) * 1
  rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
    AffineWeylSanity.polyAction_polyAction_inv]
  simp

/-- `1_e` is `1 ⊗ 1` in `R_e = R`, i.e. `(f ⊗ g) · 1_e = f g`. -/
theorem tmul_smul_standardBimoduleOne_one (f g : 𝓡) :
    ((f ⊗ₜ[k] g) • P.standardBimoduleOne cs 1 : P.StandardBimodule cs 1) = (f * g : 𝓡) := by
  change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs 1) (f ⊗ₜ g) * 1 = f * g
  rw [Algebra.TensorProduct.productMap_apply_tmul, AffineWeylSanity.polyAction_one]
  simp

end CoxeterMatrix.Realization

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem exists_longest_mem_coset [Finite W] (Θ : Set B)
    (C : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Θ))) :
    ∃ w, Quotient.mk _ w = C ∧ ∀ v, Quotient.mk _ v = C → cs.length v ≤ cs.length w := by
  obtain ⟨w, hw, hmax⟩ := Set.exists_max_image {v | Quotient.mk _ v = C} cs.length
    (Set.toFinite _) ⟨C.out, Quotient.out_eq C⟩
  exact ⟨w, hw, fun v hv ↦ hmax v hv⟩

/-- `w_C` lies in `C` (finite `W`). -/
theorem mk_longestCosetRep [Finite W] (Θ : Set B)
    (C : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Θ))) :
    Quotient.mk _ (cs.longestCosetRep Θ C) = C := by
  unfold longestCosetRep
  split_ifs with h
  · exact h.choose_spec.1
  · exact absurd (cs.exists_longest_mem_coset Θ C) h

/-- `w_C` has maximal length in `C` (finite `W`). -/
theorem length_le_longestCosetRep [Finite W] (Θ : Set B)
    (C : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Θ))) (v : W)
    (hv : Quotient.mk _ v = C) : cs.length v ≤ cs.length (cs.longestCosetRep Θ C) := by
  unfold longestCosetRep
  split_ifs with h
  · exact h.choose_spec.2 v hv
  · exact absurd (cs.exists_longest_mem_coset Θ C) h

theorem eq_of_mk_eq_mk_empty {u v : W}
    (h : (Quotient.mk _ u : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup ∅))) =
      Quotient.mk _ v) : u = v := by
  have h' := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  have hbot : cs.parabolicSubgroup ∅ = ⊥ := by
    rw [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]
  rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at h'
  exact h'.symm

theorem longestCosetRep_empty (v : W) : cs.longestCosetRep ∅ (Quotient.mk _ v) = v := by
  unfold longestCosetRep
  split_ifs with h
  · exact cs.eq_of_mk_eq_mk_empty h.choose_spec.1
  · exact (h ⟨v, rfl, fun u hu ↦ by rw [cs.eq_of_mk_eq_mk_empty hu]⟩).elim

/-- Degenerate case `Θ = ∅`: the order on `W_∅\W = W` is the Bruhat order. -/
theorem cosetBruhatLE_empty (v w : W) :
    cs.CosetBruhatLE ∅ (Quotient.mk _ v) (Quotient.mk _ w) ↔ cs.BruhatLE v w := by
  rw [CosetBruhatLE, longestCosetRep_empty, longestCosetRep_empty]

/-- Degenerate case `T = 1`: `Ω = A_W`. -/
theorem affineFundamentalGroup_bot : cs.affineFundamentalGroup ⊥ = cs.diagramAutGroup :=
  inf_eq_left.mpr fun a _ ↦ ⟨1, fun t ht ↦ by rw [Subgroup.mem_bot] at ht; subst ht; simp⟩

/-- An inner automorphism preserving `S` lies in `Ω`. -/
theorem conj_mem_affineFundamentalGroup (T : Subgroup W) [T.Normal] (w : W)
    (hw : MulAut.conj w ∈ cs.diagramAutGroup) : MulAut.conj w ∈ cs.affineFundamentalGroup T :=
  Subgroup.mem_inf.mpr ⟨hw, w, fun t _ ↦ MulAut.conj_apply w t⟩

/-- Extreme case `T = W`: `Ω` is exactly the inner automorphisms in `A_W`, so an automorphism in
`A_W` that is not inner (e.g. a nontrivial diagram automorphism of a finite Coxeter group with
trivial centre) is excluded from `Ω`. -/
theorem affineFundamentalGroup_top :
    cs.affineFundamentalGroup ⊤ = cs.diagramAutGroup ⊓ (MulAut.conj (G := W)).range := by
  ext a
  constructor
  · intro ha
    obtain ⟨h1, w, hw⟩ := Subgroup.mem_inf.mp ha
    exact Subgroup.mem_inf.mpr
      ⟨h1, w, MulEquiv.ext fun t ↦ by rw [MulAut.conj_apply, hw t (Subgroup.mem_top t)]⟩
  · intro ha
    obtain ⟨h1, w, rfl⟩ := Subgroup.mem_inf.mp ha
    exact Subgroup.mem_inf.mpr ⟨h1, w, fun t _ ↦ MulAut.conj_apply w t⟩

end CoxeterSystem

namespace AffineWeylSanity

/-- Degenerate case: the identity has length `0` (`Y_1 = ∅`). -/
theorem affineLength_one (n : ℕ) : Equiv.Perm.affineLength n 1 = 0 :=
  Nat.card_eq_zero.mpr
    (Or.inl ⟨fun q ↦ Quot.ind (β := fun _ ↦ False) (fun p ↦ lt_asymm p.2.1 p.2.2) q⟩)

/-- The periodic transposition `2m + 1 ↔ 2m + 2`. -/
def swapFun (i : ℤ) : ℤ := if i % 2 = 0 then i - 1 else i + 1

theorem swapFun_involutive : Function.Involutive swapFun := by
  intro i
  unfold swapFun
  split_ifs <;> omega

/-- The simple reflection `s₁` of type `Ã₁` (`n = 2`) as a permutation of `ℤ`. -/
def affineS : Equiv.Perm ℤ := swapFun_involutive.toPerm swapFun

theorem mem_affineInversions_affineS (m : ℤ) :
    (1 + 2 * m, 2 + 2 * m) ∈ affineS.affineInversions := by
  refine ⟨show 1 + 2 * m < 2 + 2 * m by omega, ?_⟩
  show swapFun (2 + 2 * m) < swapFun (1 + 2 * m)
  unfold swapFun
  split_ifs <;> omega

/-- The simple reflection `s₁` of `Ã₁` has length `1` (one `τ₂`-orbit of inversions). -/
theorem affineLength_affineS : affineS.affineLength 2 = 1 := by
  rw [Equiv.Perm.affineLength, Nat.card_eq_one_iff_exists]
  refine ⟨Quot.mk _ ⟨_, mem_affineInversions_affineS 0⟩, fun y ↦ ?_⟩
  induction y using Quot.ind with
  | mk p =>
    obtain ⟨⟨i, j⟩, hij, hs⟩ := p
    have hij' : i < j := hij
    have h1 : i % 2 = 1 := by
      change swapFun j < swapFun i at hs
      unfold swapFun at hs
      split_ifs at hs <;> omega
    have h2 : j = i + 1 := by
      change swapFun j < swapFun i at hs
      unfold swapFun at hs
      split_ifs at hs <;> omega
    obtain ⟨m, rfl, rfl⟩ : ∃ m : ℤ, i = 1 + 2 * m ∧ j = 2 + 2 * m := ⟨i / 2, by omega, by omega⟩
    show Quot.mk _ (⟨(1 + 2 * m, 2 + 2 * m), mem_affineInversions_affineS m⟩ :
      affineS.affineInversions) = _
    clear hij hs h1 h2 hij'
    induction m using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [← ih]
      symm
      exact Quot.sound (Prod.ext (by simp only [Prod.fst_add, Nat.cast_ofNat]; ring)
        (by simp only [Prod.snd_add, Nat.cast_ofNat]; ring))
    | pred m ih =>
      rw [← ih]
      exact Quot.sound (Prod.ext (by simp only [Prod.fst_add, Nat.cast_ofNat]; ring)
        (by simp only [Prod.snd_add, Nat.cast_ofNat]; ring))

end AffineWeylSanity

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [Preorder R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {B : Type*} {C : CoxeterMatrix B}
  (L : AddSubgroup M) (cs : CoxeterSystem C P.affineWeylGroup) (b : P.Base)

/-- `θ_0 = 1`. -/
theorem bernsteinLift_zero : P.bernsteinLift L cs b 0 = 1 := by
  unfold bernsteinLift
  split_ifs with h
  · obtain ⟨-, -, h0⟩ := h.choose_spec
    rw [sub_eq_zero.mp h0.symm, mul_inv_cancel]
  · exact (h ⟨(0, 0), fun i _ ↦ by simp, fun i _ ↦ by simp, by simp⟩).elim

/-- For dominant `λ ∈ L`, `θ_λ` maps to the translation `p_λ` under any `B_aff → Ŵ`, `T_w ↦ w`. -/
theorem bernsteinLift_map (φ : P.affineBraidGroup L cs →* P.extendedAffineWeylGroup L)
    (hφ : ∀ w, φ (LengthBraidGroup.of w) = w) {l : L}
    (hl : (l : M) ∈ P.flip.dominantChamber {i | b.IsPos i}) :
    (φ (P.bernsteinLift L cs b l) : M ≃ᵃ[R] M) = AffineEquiv.constVAdd R M (l : M) := by
  unfold bernsteinLift
  split_ifs with h
  · obtain ⟨-, -, hsub⟩ := h.choose_spec
    have hl' : (l : M) = (h.choose.1 : M) - h.choose.2 := by
      rw [← AddSubgroup.coe_sub]
      exact congrArg Subtype.val hsub
    simp only [map_mul, map_inv, translationLift, hφ, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hl', sub_eq_add_neg, AffineEquiv.constVAdd_add, ← AffineEquiv.constVAdd_symm,
      ← AffineEquiv.inv_def, ← AffineEquiv.mul_def]
  · exact (h ⟨(l, 0), hl, fun i _ ↦ by simp, by simp⟩).elim

omit [CharZero R] [Preorder R] in
/-- Every element of `B_aff^{Cox,+}` has nonnegative degree under `T_w ↦ ℓ(w)`. -/
theorem deg_nonneg_of_mem_positiveBraidMonoid
    (deg : P.affineBraidGroup L cs →* Multiplicative ℤ)
    (hdeg : ∀ w, deg (LengthBraidGroup.of w) = Multiplicative.ofAdd (P.extendedLength L cs w : ℤ))
    {x : P.affineBraidGroup L cs} (hx : x ∈ P.positiveBraidMonoid L cs) :
    0 ≤ Multiplicative.toAdd (deg x) := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    rw [hdeg]
    simp
  | one => simp
  | mul y z _ _ hy hz =>
    rw [map_mul, toAdd_mul]
    omega

end RootPairing

namespace RootPairing

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {B : Type*}
  {C : CoxeterMatrix B} (L : AddSubgroup M) (cs : CoxeterSystem C P.affineWeylGroup) (b : P.Base)

/-- `θ_0 = 1` for a Coxeter system tied to `b`. -/
theorem bernsteinElement_zero (hb : P.IsAlcoveWallSystem cs b) :
    P.bernsteinElement L cs b hb 0 = 1 := by
  unfold bernsteinElement bernsteinLift
  split_ifs with h
  · obtain ⟨-, -, h0⟩ := h.choose_spec
    rw [sub_eq_zero.mp h0.symm, mul_inv_cancel]
  · exact (h ⟨(0, 0), fun i _ ↦ by simp, fun i _ ↦ by simp, by simp⟩).elim

/-- For dominant `λ ∈ L`, `θ_λ` maps to the translation `p_λ` under any `B_aff → Ŵ`, `T_w ↦ w`. -/
theorem bernsteinElement_map (hb : P.IsAlcoveWallSystem cs b)
    (φ : P.affineBraidGroup L cs →* P.extendedAffineWeylGroup L)
    (hφ : ∀ w, φ (LengthBraidGroup.of w) = w) {l : L}
    (hl : (l : M) ∈ P.flip.dominantChamber {i | b.IsPos i}) :
    (φ (P.bernsteinElement L cs b hb l) : M ≃ᵃ[R] M) = AffineEquiv.constVAdd R M (l : M) := by
  unfold bernsteinElement bernsteinLift
  split_ifs with h
  · obtain ⟨-, -, hsub⟩ := h.choose_spec
    have hl' : (l : M) = (h.choose.1 : M) - h.choose.2 := by
      rw [← AddSubgroup.coe_sub]
      exact congrArg Subtype.val hsub
    simp only [map_mul, map_inv, translationLift, hφ, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hl', sub_eq_add_neg, AffineEquiv.constVAdd_add, ← AffineEquiv.constVAdd_symm,
      ← AffineEquiv.inv_def, ← AffineEquiv.mul_def]
  · exact (h ⟨(l, 0), hl, fun i _ ↦ by simp, by simp⟩).elim

end RootPairing

namespace AffineWeylSanity

/-- The roots `±1` of `A₁` in `ℚ`. -/
def awRootEmb : Bool ↪ ℚ := ⟨fun b ↦ bif b then 1 else -1, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

/-- The coroots `±2` of `A₁` in `ℚ`. -/
def awCorootEmb : Bool ↪ ℚ := ⟨fun b ↦ bif b then 2 else -2, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

theorem awRootEmb_apply (b : Bool) : awRootEmb b = bif b then 1 else -1 := rfl

theorem awCorootEmb_apply (b : Bool) : awCorootEmb b = bif b then 2 else -2 := rfl

theorem aw_mul_bijective : Function.Bijective (LinearMap.mul ℚ ℚ) := by
  refine ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1, fun f ↦ ⟨f 1, ?_⟩⟩
  ext; simp

/-- The root pairing `A₁` over `ℚ` on `M = N = ℚ`: `α = 1`, `α^∨ = 2`, so `s_{α,m}(x) = m - x`. -/
def awPairing : RootPairing Bool ℚ ℚ ℚ :=
  { toLinearMap := LinearMap.mul ℚ ℚ
    isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ aw_mul_bijective
    root := awRootEmb
    coroot := awCorootEmb
    root_coroot_two := fun i ↦ by cases i <;> norm_num [awRootEmb_apply, awCorootEmb_apply]
    reflectionPerm := fun _ ↦ Equiv.swap true false
    reflectionPerm_root := fun i j ↦ by
      cases i <;> cases j <;>
        norm_num [awRootEmb_apply, awCorootEmb_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
    reflectionPerm_coroot := fun i j ↦ by
      cases i <;> cases j <;>
        norm_num [awRootEmb_apply, awCorootEmb_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right] }

theorem awPairing_root (b : Bool) : awPairing.root b = bif b then 1 else -1 := rfl

theorem awPairing_coroot (b : Bool) : awPairing.coroot b = bif b then 2 else -2 := rfl

theorem awPairing_toLinearMap (x y : ℚ) : awPairing.toLinearMap x y = x * y := rfl

theorem awPairing_coroot' (b : Bool) (x : ℚ) :
    awPairing.coroot' b x = x * (bif b then 2 else -2) := rfl

theorem awPairing_affineReflection (b : Bool) (m : ℤ) (x : ℚ) :
    awPairing.affineReflection b m x = (bif b then (m : ℚ) else -m) - x := by
  cases b <;>
    simp [RootPairing.reflection_apply, awPairing_root, awPairing_coroot,
      awPairing_toLinearMap] <;> ring

theorem awPairing_affineReflection_eq_true (m : ℤ) :
    awPairing.affineReflection false (-m) = awPairing.affineReflection true m := by
  ext x
  simp only [awPairing_affineReflection, Int.cast_neg, neg_neg, cond_false, cond_true]

/-- The base `{α}` of `A₁`. -/
def awBaseStd : awPairing.Base :=
  { support := {true}
    linearIndepOn_root := by
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff, awPairing_root]
      norm_num
    linearIndepOn_coroot := by
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
      show (2 : ℚ) ≠ 0
      norm_num
    root_mem_or_neg_mem := fun i ↦ by
      cases i
      · right; exact AddSubmonoid.subset_closure ⟨true, by simp, by simp [awPairing_root]⟩
      · left; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    coroot_mem_or_neg_mem := fun i ↦ by
      cases i
      · right; exact AddSubmonoid.subset_closure ⟨true, by simp, by
          show (2 : ℚ) = -(-2); norm_num⟩
      · left; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩ }

/-- The opposite base `{-α}` of `A₁`. -/
def awBaseOpp : awPairing.Base :=
  { support := {false}
    linearIndepOn_root := by
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff, awPairing_root]
      norm_num
    linearIndepOn_coroot := by
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
      show (-2 : ℚ) ≠ 0
      norm_num
    root_mem_or_neg_mem := fun i ↦ by
      cases i
      · left; exact AddSubmonoid.subset_closure ⟨false, by simp, rfl⟩
      · right; exact AddSubmonoid.subset_closure ⟨false, by simp, by simp [awPairing_root]⟩
    coroot_mem_or_neg_mem := fun i ↦ by
      cases i
      · left; exact AddSubmonoid.subset_closure ⟨false, by simp, rfl⟩
      · right; exact AddSubmonoid.subset_closure ⟨false, by simp, by
          show (-2 : ℚ) = -2; rfl⟩ }

theorem awBaseStd_isPos_iff (i : Bool) : awBaseStd.IsPos i ↔ i = true := by
  have ht : awBaseStd.IsPos true :=
    RootPairing.Base.isPos_of_mem_support (b := awBaseStd) (by simp [awBaseStd])
  cases i
  · simp only [Bool.false_eq_true, iff_false]
    exact (RootPairing.Base.IsPos.neg_iff_not awBaseStd false).mp ht
  · simpa using ht

theorem awBaseOpp_isPos_iff (i : Bool) : awBaseOpp.IsPos i ↔ i = false := by
  have hf : awBaseOpp.IsPos false :=
    RootPairing.Base.isPos_of_mem_support (b := awBaseOpp) (by simp [awBaseOpp])
  cases i
  · simpa using hf
  · simp only [Bool.true_eq_false, iff_false]
    exact (RootPairing.Base.IsPos.neg_iff_not awBaseOpp true).mp hf

/-- The affine reflection `s_{α,m}` of `A₁` as an element of `W_a`. -/
def awS (m : ℤ) : awPairing.affineWeylGroup :=
  ⟨awPairing.affineReflection true m, Subgroup.subset_closure ⟨(true, m), rfl⟩⟩

theorem awS_apply (m : ℤ) (x : ℚ) :
    ((awS m : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = m - x := by
  show awPairing.affineReflection true m x = _
  rw [awPairing_affineReflection]; rfl

theorem awS_mul_self (m : ℤ) : awS m * awS m = 1 := by
  refine Subtype.ext (AffineEquiv.ext fun x ↦ ?_)
  simp only [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, awS_apply,
    OneMemClass.coe_one, AffineEquiv.coe_one, id_eq]
  ring

/-- The infinite dihedral group `⟨s₀, s₁ | s₀² = s₁² = 1⟩` maps to `W_a`, `s_i ↦ s_{α,i}`. -/
def awToAffine : CoxeterMatrix.infiniteDihedral.Group →* awPairing.affineWeylGroup :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.lift ⟨fun i ↦ awS (i : ℕ), by
    intro i i'
    by_cases h : i = i'
    · subst h; simp [CoxeterMatrix.infiniteDihedral, awS_mul_self]
    · simp [CoxeterMatrix.infiniteDihedral, h]⟩

/-- The simple reflection `s_i` of the infinite dihedral group. -/
abbrev awSimple (i : Fin 2) : CoxeterMatrix.infiniteDihedral.Group :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple i

theorem awToAffine_simple (i : Fin 2) : awToAffine (awSimple i) = awS (i : ℕ) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The translation `t = s₁ s₀`. -/
abbrev awT : CoxeterMatrix.infiniteDihedral.Group := awSimple 1 * awSimple 0

theorem awToAffine_awT_zpow (k : ℤ) (x : ℚ) :
    ((awToAffine (awT ^ k) : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = k + x := by
  have ht : ((awToAffine awT : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) =
      AffineEquiv.constVAdd ℚ ℚ (1 : ℚ) := by
    ext x
    simp only [map_mul, awToAffine_simple, Subgroup.coe_mul, AffineEquiv.coe_mul,
      Function.comp_apply, awS_apply, AffineEquiv.constVAdd_apply, vadd_eq_add]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_zero, Int.cast_one]
    ring
  rw [map_zpow, Subgroup.coe_zpow, ht, ← AffineEquiv.constVAdd_zsmul]
  simp

theorem awToAffine_awT_zpow_mul (k : ℤ) (x : ℚ) :
    ((awToAffine (awT ^ k * awSimple 0) : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = k - x := by
  rw [map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, awToAffine_awT_zpow,
    awToAffine_simple, awS_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Int.cast_zero]
  ring

theorem awSimple_zero_mul_awT_zpow (k : ℤ) : awSimple 0 * awT ^ k = awT ^ (-k) * awSimple 0 := by
  have hs : ∀ i, awSimple i * awSimple i = 1 := fun i ↦ by simp
  have h1 : awSimple 0 * awT * (awSimple 0)⁻¹ = awT⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (hs 0), mul_inv_rev, inv_eq_of_mul_eq_one_right (hs 0),
      inv_eq_of_mul_eq_one_right (hs 1), mul_assoc, mul_assoc, hs 0, mul_one]
  have h0 : (awSimple 0)⁻¹ = awSimple 0 := inv_eq_of_mul_eq_one_right (hs 0)
  have h2 := conj_zpow (a := awSimple 0) (b := awT) (i := k)
  rw [h1, inv_zpow', h0] at h2
  rw [h2, mul_assoc (awSimple 0 * awT ^ k), hs 0, mul_one]

/-- Normal form in the infinite dihedral group: every element is `t^k` or `t^k s₀`. -/
theorem aw_exists_normalForm (w : CoxeterMatrix.infiniteDihedral.Group) :
    ∃ k : ℤ, w = awT ^ k ∨ w = awT ^ k * awSimple 0 := by
  induction w using CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_simple_left w i ih =>
    have hs : ∀ i, awSimple i * awSimple i = 1 := fun i ↦ by simp
    have h1 : awSimple 1 = awT * awSimple 0 := by rw [mul_assoc, hs 0, mul_one]
    obtain ⟨k, rfl | rfl⟩ := ih <;> fin_cases i
    · exact ⟨-k, Or.inr (awSimple_zero_mul_awT_zpow k)⟩
    · refine ⟨1 - k, Or.inr ?_⟩
      show awSimple 1 * awT ^ k = _
      rw [h1, mul_assoc, awSimple_zero_mul_awT_zpow, ← mul_assoc, ← zpow_one_add, sub_eq_add_neg]
    · refine ⟨-k, Or.inl ?_⟩
      show awSimple 0 * (awT ^ k * awSimple 0) = _
      rw [← mul_assoc, awSimple_zero_mul_awT_zpow, mul_assoc, hs 0, mul_one]
    · refine ⟨1 - k, Or.inl ?_⟩
      show awSimple 1 * (awT ^ k * awSimple 0) = _
      rw [h1, mul_assoc awT, ← mul_assoc (awSimple 0) (awT ^ k), awSimple_zero_mul_awT_zpow,
        mul_assoc (awT ^ (-k)), hs 0, mul_one, ← zpow_one_add, sub_eq_add_neg]

theorem awToAffine_injective : Function.Injective awToAffine := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  have hw' : ∀ x : ℚ, ((awToAffine w : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = x := by
    intro x; rw [hw]; rfl
  obtain ⟨k, rfl | rfl⟩ := aw_exists_normalForm w
  · have := hw' 0
    rw [awToAffine_awT_zpow, add_zero, Int.cast_eq_zero] at this
    rw [this, zpow_zero]
  · have h0 := hw' 0
    have h1 := hw' 1
    rw [awToAffine_awT_zpow_mul] at h0 h1
    linarith

theorem awToAffine_surjective : Function.Surjective awToAffine := by
  have hle :
      awPairing.affineWeylGroup ≤ awToAffine.range.map awPairing.affineWeylGroup.subtype := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨b, m⟩, rfl⟩
    refine ⟨awToAffine (awT ^ (bif b then m else -m) * awSimple 0), ⟨_, rfl⟩, ?_⟩
    ext x
    simp only [Subgroup.coe_subtype, awToAffine_awT_zpow_mul, awPairing_affineReflection]
    cases b <;> simp
  intro w
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hle w.2
  exact ⟨g, Subtype.ext hg⟩

/-- The infinite dihedral Coxeter system on the affine Weyl group of `A₁`: `W_a` with the simple
reflections `s_{α,0}(x) = -x` and `s_{α,1}(x) = 1 - x`. -/
def awCoxeterSystem : CoxeterSystem CoxeterMatrix.infiniteDihedral awPairing.affineWeylGroup :=
  ⟨(MulEquiv.ofBijective awToAffine ⟨awToAffine_injective, awToAffine_surjective⟩).symm⟩

theorem awCoxeterSystem_simple (i : Fin 2) :
    ((awCoxeterSystem.simple i : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) =
      awPairing.affineReflection true (i : ℕ) := by
  show ((awToAffine (awSimple i) : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) = _
  rw [awToAffine_simple]; rfl

/-- A point `y` with `⟨y, α^∨⟩ ∈ ℤ` has `2y ∈ ℤ`, whichever root is named. -/
theorem aw_two_mul_eq_int {i : Bool} {m : ℤ} {y : ℚ} (h : awPairing.coroot' i y = m) :
    ∃ k : ℤ, awPairing.coroot' true y = k := by
  rw [awPairing_coroot'] at h
  cases i
  · refine ⟨-m, ?_⟩
    rw [awPairing_coroot']
    simp only [cond_false] at h
    simp only [cond_true, Int.cast_neg]
    linarith
  · exact ⟨m, h⟩

end AffineWeylSanity

namespace AffineWeylSanity

/-- The tie tells bases apart: on affine `A₁` there are a Coxeter system `cs` on `W_a` and two bases
`b, b'` with `cs` tied to `b` and not tied to `b'`. The model: `A₁` over `ℚ`, `cs` with the simple
reflections `s_{α,0}(x) = -x` and `s_{α,1}(x) = 1 - x`; `b = {α}` (alcove `(0, 1/2)`, walls `0` and
`1/2`) is tied; `b' = {-α}` is not: `s_{α,1}` fixes only `1/2`, where `⟨x, (-α)^∨⟩ = -1 < 0`. -/
theorem exists_isAlcoveWallSystem_and_not :
    ∃ (C : CoxeterMatrix (Fin 2)) (P : RootPairing Bool ℚ ℚ ℚ) (b b' : P.Base)
      (cs : CoxeterSystem C P.affineWeylGroup),
      P.IsAlcoveWallSystem cs b ∧ ¬ P.IsAlcoveWallSystem cs b' :=
  ⟨_, awPairing, awBaseStd, awBaseOpp, awCoxeterSystem, by
      intro r
      constructor
      · rintro ⟨s, rfl⟩
        rw [awCoxeterSystem_simple]
        fin_cases s
        · refine ⟨true, 0, 0, by simp, by simp, fun j _ ↦ by simp, fun j n hn ↦ ?_⟩
          have hn0 : n = 0 := by exact_mod_cast (by simpa using hn.symm : (n : ℚ) = 0)
          subst hn0
          cases j
          · simpa using awPairing_affineReflection_eq_true 0
          · rfl
        · refine ⟨true, 1, 1 / 2, by simp, ?_, fun j hj ↦ ?_, fun j n hn ↦ ?_⟩
          · rw [awPairing_coroot']; norm_num
          · obtain rfl := (awBaseStd_isPos_iff j).mp hj
            rw [awPairing_coroot']; norm_num
          · rw [awPairing_coroot'] at hn
            cases j
            · have hn1 : n = -1 := by
                have : (n : ℚ) = -1 := by norm_num at hn; linarith
                exact_mod_cast this
              subst hn1
              simpa using awPairing_affineReflection_eq_true 1
            · have hn1 : n = 1 := by
                have : (n : ℚ) = 1 := by norm_num at hn; linarith
                exact_mod_cast this
              subst hn1
              rfl
      · rintro ⟨i, m, y, rfl, hy, hcl, hgen⟩
        obtain ⟨k, hk⟩ := aw_two_mul_eq_int hy
        obtain ⟨h0, h1⟩ := hcl true ((awBaseStd_isPos_iff true).mpr rfl)
        rw [hk] at h0 h1
        have hk0 : 0 ≤ k := by exact_mod_cast h0
        have hk1 : k ≤ 1 := by exact_mod_cast h1
        rw [← hgen true k hk]
        interval_cases k
        · exact ⟨0, by rw [awCoxeterSystem_simple]; rfl⟩
        · exact ⟨1, by rw [awCoxeterSystem_simple]; rfl⟩, by
      intro h
      obtain ⟨i, m, y, hr, hy, hcl, hgen⟩ :=
        (h (awPairing.affineReflection true 1)).mp ⟨1, awCoxeterSystem_simple 1⟩
      obtain ⟨k, hk⟩ := aw_two_mul_eq_int hy
      have hk1 := congrArg (fun f : ℚ ≃ᵃ[ℚ] ℚ ↦ f 0) (hgen true k hk)
      simp only [awPairing_affineReflection, cond_true, sub_zero] at hk1
      have hk1' : k = 1 := by exact_mod_cast hk1
      obtain ⟨h0, -⟩ := hcl false ((awBaseOpp_isPos_iff false).mpr rfl)
      rw [awPairing_coroot'] at h0 hk
      rw [hk1'] at hk
      simp only [cond_false, cond_true, Int.cast_one] at h0 hk
      linarith⟩

end AffineWeylSanity

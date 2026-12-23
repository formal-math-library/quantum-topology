import Canon.Algebra.Lie.Clifford.Classical
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.QuadraticForm.Dual

noncomputable section

namespace CliffordAlgebra

section General

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M)

/-- `1* = 1`: the empty product, sign `(-1)^0 = 1`. Catches a fold started at `-1` or `0`.
Catalogue: rt-con-main-anti-automorphism-clifford-algebra. -/
theorem superReverse_one : superReverse Q 1 = 1 := by
  simp [superReverse]

/-- `*` is the identity on `V`. Catches a sign flip on vectors.
Catalogue: rt-con-main-anti-automorphism-clifford-algebra. -/
theorem superReverse_ι (m : M) : superReverse Q (ι (-Q) m) = ι Q m := by
  simp [superReverse, foldr_ι]

/-- `(uv)* = -vu`: the order is reversed and the sign is `(-1)^{2·1/2} = -1`. Catches a
non-reversing map and the plain reversal without sign.
Catalogue: rt-con-main-anti-automorphism-clifford-algebra. -/
theorem superReverse_ι_mul_ι (u v : M) :
    superReverse Q (ι (-Q) u * ι (-Q) v) = -(ι Q v * ι Q u) := by
  simp [superReverse, foldr_mul, foldr_ι]

/-- `(uvw)* = -wvu`: the sign `(-1)^{3·2/2} = -1`. Catches the sign pattern `(-1)^{k-1}`.
Catalogue: rt-con-main-anti-automorphism-clifford-algebra. -/
theorem superReverse_ι_mul_ι_mul_ι (u v w : M) :
    superReverse Q (ι (-Q) u * ι (-Q) v * ι (-Q) w) = -(ι Q w * ι Q v * ι Q u) := by
  simp [superReverse, foldr_mul, foldr_ι, mul_assoc]

/-- `x • vacuum` is the class of `x`. -/
theorem smul_vacuum (L : Submodule R M) (x : CliffordAlgebra Q) :
    x • FockSpace.vacuum Q L = Submodule.Quotient.mk x := by
  rw [FockSpace.vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- `L₊` kills the vacuum. Catches a Fock space with fewer (or no) annihilation relations.
Catalogue: rt-con-fermionic-fock-space. -/
theorem ι_smul_vacuum (L : Submodule R M) (l : M) (hl : l ∈ L) :
    ι Q l • FockSpace.vacuum Q L = 0 := by
  rw [smul_vacuum, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

/-- The vacuum lies in `C_0` relative to `L₊`. Catches the index shift `C_a` = killed by products
of `a` operators (then `C_0 = 0`) and operators taken outside `P`.
Catalogue: rt-con-filtration-c-clifford-module-c-relative-open-bounded-lie-sub. -/
theorem vacuum_mem_annihilatorFiltration_zero (L : Submodule R M) :
    FockSpace.vacuum Q L ∈ annihilatorFiltration Q L (FockSpace Q L) 0 := by
  intro l hl
  match l, hl with
  | [p], _ => simpa using ι_smul_vacuum Q L p p.2

/-- `C_a ⊆ C_{a+1}`: the filtration is increasing.
Catalogue: rt-con-filtration-c-clifford-module-c-relative-open-bounded-lie-sub. -/
theorem annihilatorFiltration_mono (P : Submodule R M) (C : Type*) [AddCommGroup C] [Module R C]
    [Module (CliffordAlgebra Q) C] [IsScalarTower R (CliffordAlgebra Q) C] (a : ℕ) :
    annihilatorFiltration Q P C a ≤ annihilatorFiltration Q P C (a + 1) := by
  intro c hc l hl
  match l, hl with
  | p :: l', hl =>
    have h' := hc l' (by simpa using hl)
    simp only [List.map_cons, List.prod_cons, mul_smul, h', smul_zero]

/-- For `P = 0` (the source's `k = g`) every `C_a` is all of `C`: a product of `a + 1 ≥ 1`
operators from `0` is `0`. Catches a filtration counting operators outside `P`.
Catalogue: rt-con-filtration-c-clifford-module-c-relative-open-bounded-lie-sub. -/
theorem annihilatorFiltration_bot (C : Type*) [AddCommGroup C] [Module R C]
    [Module (CliffordAlgebra Q) C] [IsScalarTower R (CliffordAlgebra Q) C] (a : ℕ) :
    annihilatorFiltration Q ⊥ C a = ⊤ := by
  refine eq_top_iff.2 fun c _ l hl => ?_
  match l, hl with
  | p :: l', _ =>
    have hp : (p : M) = 0 := (Submodule.mem_bot R).1 p.2
    simp [hp]

/-- `ι m ∈ Cl_1`. -/
theorem ι_mem_filtration_one (m : M) : ι Q m ∈ filtration Q 1 :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem le_rfl <| by
    rw [pow_one]; exact LinearMap.mem_range_self _ _

/-- `1 ∈ Cl_n`. -/
theorem one_mem_filtration (n : ℕ) : (1 : CliffordAlgebra Q) ∈ filtration Q n :=
  Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem (Nat.zero_le n) <| by
    rw [pow_zero]; exact Submodule.mem_one.2 ⟨1, map_one _⟩

/-- The symbol of a representative equal to `0` is `0`. -/
theorem symbol_eq_zero {n : ℕ} (x : (filtration Q n).toAddSubgroup)
    (hx : (x : CliffordAlgebra Q) = 0) :
    FilteredRing.symbol (fun n => (filtration Q n).toAddSubgroup) n x = 0 := by
  obtain ⟨x, h⟩ := x
  simp only at hx
  subst hx
  rw [FilteredRing.symbol, ← map_zero (RingCon.mk' _)]
  congr 1
  exact Subtype.ext (by simp)

/-- The symbol of a representative equal to `1`, in degree `0`, is `1`. -/
theorem symbol_eq_one {n : ℕ} (hn : n = 0) (x : (filtration Q n).toAddSubgroup)
    (hx : (x : CliffordAlgebra Q) = 1) :
    FilteredRing.symbol (fun n => (filtration Q n).toAddSubgroup) n x = 1 := by
  subst hn
  obtain ⟨x, h⟩ := x
  simp only at hx
  subst hx
  rw [FilteredRing.symbol, ← map_one (RingCon.mk' _)]
  congr 1

/-- `sTr` kills scalars once `dim V ≥ 1` (`1 ∈ Cl_0 ⊆ Cl_{n-1}`). Catches `Cl_{n-1}` replaced
by `0`, i.e. `sTr` the identity.
Catalogue: rt-con-supertrace-clifford-algebra. -/
theorem supertrace_one {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) (h : 0 < Module.finrank k V) : supertrace Q 1 = 0 := by
  rw [supertrace, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem h <| by
    rw [pow_zero]; exact Submodule.mem_one.2 ⟨1, map_one _⟩

end General

/-- For `V = 0` (`n = 0`, `Cl_{-1} = 0`, `det V = k`) the supertrace of `1` is nonzero. Catches
`Cl_{n-1}` computed as `Cl_{n-1}` with `0 - 1 = 0` in `ℕ`, and `Cl_n` in place of `Cl_{n-1}`.
Catalogue: rt-con-supertrace-clifford-algebra. -/
theorem supertrace_one_ne_zero_of_finrank_zero :
    supertrace (0 : QuadraticForm ℚ Unit) 1 ≠ 0 := by
  intro h
  rw [supertrace, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Module.finrank_zero_of_subsingleton] at h
  have h0 : filtrationLT (0 : QuadraticForm ℚ Unit) 0 = ⊥ :=
    eq_bot_iff.2 (iSup₂_le fun m hm => absurd hm m.not_lt_zero)
  rw [h0, Submodule.mem_bot] at h
  have := congrArg (CliffordAlgebraRing.equiv (R := ℚ)) h
  simp at this

/-- In `Cl(ℝ, -x²) ≅ ℂ` (`n = 1`) the top-degree element `ι 1 = i` has nonzero supertrace. Catches
`sTr` valued in `Cl/Cl_n = 0`.
Catalogue: rt-con-supertrace-clifford-algebra. -/
theorem supertrace_ι_ne_zero_complex :
    supertrace CliffordAlgebraComplex.Q (ι CliffordAlgebraComplex.Q 1) ≠ 0 := by
  intro h
  rw [supertrace, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Module.finrank_self] at h
  have hle : filtrationLT CliffordAlgebraComplex.Q 1 ≤ 1 := iSup₂_le fun m hm => by
    obtain rfl : m = 0 := by omega
    rw [pow_zero]
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hle h)
  have := congrArg (fun x => (CliffordAlgebraComplex.toComplex x).im) hr
  simp [CliffordAlgebraComplex.toComplex_ι] at this

/-- The zero form on the zero space, `Cl(0) = ℚ`. -/
abbrev Q0 : QuadraticForm ℚ Unit := 0

/-- Every element of `Cl(0)` is even. -/
theorem decompose_Q0 (x : CliffordAlgebra Q0) (n : ℕ) :
    (DirectSum.decompose (evenOdd Q0) x (n : ZMod 2) : CliffordAlgebra Q0) =
      if (n : ZMod 2) = 0 then x else 0 := by
  have hx : x ∈ evenOdd Q0 0 := by
    have e : x = algebraMap ℚ _ (CliffordAlgebraRing.equiv x) :=
      (CliffordAlgebraRing.equiv (R := ℚ)).injective (by simp)
    rw [e, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.one_le.1 (one_le_evenOdd_zero _))
  split_ifs with hn
  · rw [hn]; exact DirectSum.decompose_of_mem_same _ hx
  · exact DirectSum.decompose_of_mem_ne _ hx (Ne.symm hn)

/-- On `Cl(0)` every bracket of representatives vanishes. -/
theorem poissonBracket_eq_zero_of_unit (p q : ℕ) (a : filtration Q0 p) (b : filtration Q0 q) :
    poissonBracket Q0 p q a b = 0 := by
  unfold poissonBracket
  dsimp only
  split_ifs with h
  · refine symbol_eq_zero Q0 _ ?_
    simp only [decompose_Q0]
    have hc : ∀ x y : CliffordAlgebra Q0, x * y = y * x := fun x y =>
      (CliffordAlgebraRing.equiv (R := ℚ)).injective (by simp [mul_comm])
    split_ifs with hp hq hq
    · rw [(ZMod.natCast_eq_zero_iff_even.1 hp).mul_right q |>.neg_one_pow, one_smul, hc,
        sub_self]
    all_goals simp
  · rfl

/-- Degenerate case: `gr Cl(0) = ℚ` is concentrated in degree `0` and even, so its Poisson bracket
vanishes. Catches a bracket on `gr` that is the product, or any nonzero operation on scalars.
Catalogue: rt-def-classical-limit-clifford-algebra. -/
theorem AssociatedGraded.poissonBracket_unit_eq_zero (x y : AssociatedGraded Q0) :
    AssociatedGraded.poissonBracket Q0 x y = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    poissonBracket_eq_zero_of_unit _ _ _ _

/-- `Q(x) = x²` on `ℚ`. -/
abbrev Qsq : QuadraticForm ℚ ℚ := QuadraticMap.sq

/-- Degenerate case: for `L = ⊤` with `Q` anisotropic and unit-valued (`Q(x) = x²` on `ℚ`) the
Fock space is `0` (`1 = ι(1)²` lies in `Cl · L`). Catches a Fock space not quotiented by `L`.
Catalogue: rt-con-fermionic-fock-space. -/
theorem vacuum_sq_top_eq_zero : FockSpace.vacuum Qsq ⊤ = 0 := by
  rw [FockSpace.vacuum, Submodule.Quotient.mk_eq_zero]
  have h : ι Qsq (1 : ℚ) * ι Qsq 1 = 1 := by
    rw [ι_sq_scalar]; simp
  rw [← h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, trivial, rfl⟩)

/-- Every element of `Cl(ℚ, x²)` is `r + s e`, `e = ι 1`. -/
theorem Qsq_normalForm (x : CliffordAlgebra Qsq) :
    ∃ r s : ℚ, x = algebraMap ℚ _ r + s • ι Qsq 1 := by
  have he : ι Qsq (1 : ℚ) * ι Qsq 1 = 1 := by rw [ι_sq_scalar]; simp
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | ι m => exact ⟨0, m, by rw [← map_smul, smul_eq_mul, mul_one, map_zero, zero_add]⟩
  | add a b ha hb =>
    obtain ⟨r, s, rfl⟩ := ha
    obtain ⟨r', s', rfl⟩ := hb
    exact ⟨r + r', s + s', by rw [map_add, add_smul]; abel⟩
  | mul a b ha hb =>
    obtain ⟨r, s, rfl⟩ := ha
    obtain ⟨r', s', rfl⟩ := hb
    refine ⟨r * r' + s * s', r * s' + s * r', ?_⟩
    simp only [Algebra.smul_def, add_mul, mul_add, map_add, map_mul, mul_assoc]
    rw [← Algebra.commutes r' (ι Qsq 1), ← mul_assoc (ι Qsq 1) (algebraMap ℚ _ s'),
      ← Algebra.commutes s' (ι Qsq 1), mul_assoc (algebraMap ℚ _ s'), he, mul_one]
    abel

/-- `Cl(ℚ, x²)` is commutative. -/
theorem Qsq_commute (x y : CliffordAlgebra Qsq) : Commute x y := by
  obtain ⟨r, s, rfl⟩ := Qsq_normalForm x
  obtain ⟨r', s', rfl⟩ := Qsq_normalForm y
  exact (Algebra.commute_algebraMap_left r _).add_left
    (((Algebra.commute_algebraMap_right r' _).add_right
      ((Commute.refl _).smul_right s')).smul_left s)

/-- `e = ι 1 ≠ 0` in `Cl(ℚ, x²)` (it maps to `1` under `Cl(ℚ, x²) → ℚ`, `e ↦ 1`). -/
theorem ι_Qsq_one_ne_zero : ι Qsq (1 : ℚ) ≠ 0 := by
  intro h
  have := congrArg (lift Qsq ⟨LinearMap.id, fun m => by simp [QuadraticMap.sq_apply]⟩) h
  simp at this

/-- `Cl_0 ⊆ ℚ · 1`. -/
theorem filtration_zero_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) : filtration Q 0 ≤ 1 :=
  iSup₂_le fun m hm => by
    obtain rfl : m = 0 := by omega
    rw [pow_zero]

/-- `Cl_n(ℚ, x²)` is everything once `n ≥ 1`. -/
theorem mem_filtration_Qsq {n : ℕ} (hn : 1 ≤ n) (x : CliffordAlgebra Qsq) :
    x ∈ filtration Qsq n := by
  obtain ⟨r, s, rfl⟩ := Qsq_normalForm x
  refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
  · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (one_mem_filtration _ n)
  · exact Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem hn <| by
      rw [pow_one]; exact LinearMap.mem_range_self _ _

open Polynomial in
/-- An element of the ideal `(z)` of the Rees ring has coefficient `0` zero and
coefficient `1` in `Cl_0`. -/
theorem coeff_of_mem_span_reesX {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) {g : FilteredRing.rees fun n => (filtration Q n).toAddSubgroup}
    (hg : g ∈ TwoSidedIdeal.span {FilteredRing.reesX fun n => (filtration Q n).toAddSubgroup}) :
    g.1.coeff 0 = 0 ∧ g.1.coeff 1 ∈ filtration Q 0 := by
  induction hg using TwoSidedIdeal.span_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨coeff_X_zero, by rw [FilteredRing.reesX, coeff_X_one]; exact one_mem_filtration Q 0⟩
  | zero => exact ⟨coeff_zero 0, by rw [ZeroMemClass.coe_zero, coeff_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    rw [Subring.coe_add, coeff_add, coeff_add, hx.1, hy.1, add_zero]
    exact ⟨rfl, add_mem hx.2 hy.2⟩
  | neg x _ hx =>
    rw [Subring.coe_neg, coeff_neg, coeff_neg, hx.1, neg_zero]
    exact ⟨rfl, neg_mem hx.2⟩
  | left_absorb a x _ hx =>
    rw [Subring.coe_mul, mul_coeff_zero, hx.1, mul_zero, coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    refine ⟨rfl, ?_⟩
    simp only [hx.1, mul_zero, add_zero]
    exact (Submodule.mem_toAddSubgroup _).1
      (SetLike.mul_mem_graded (A := fun n => (filtration Q n).toAddSubgroup) (i := 0) (j := 0)
        (a.2 0) ((Submodule.mem_toAddSubgroup _).2 hx.2))
  | right_absorb b x _ hx =>
    rw [Subring.coe_mul, mul_coeff_zero, hx.1, zero_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    refine ⟨rfl, ?_⟩
    simp only [hx.1, zero_mul, zero_add]
    exact (Submodule.mem_toAddSubgroup _).1
      (SetLike.mul_mem_graded (A := fun n => (filtration Q n).toAddSubgroup) (i := 0) (j := 0)
        ((Submodule.mem_toAddSubgroup _).2 hx.2) (b.2 0))

open Polynomial in
/-- The symbol in degree `m + 1` of an element of `Cl_m` is `0`. -/
theorem symbol_eq_zero_of_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) {n m : ℕ} (hnm : n = m + 1) (x : (filtration Q n).toAddSubgroup)
    (hx : (x : CliffordAlgebra Q) ∈ filtration Q m) :
    FilteredRing.symbol (fun n => (filtration Q n).toAddSubgroup) n x = 0 := by
  subst hnm
  have hm : monomial m (x : CliffordAlgebra Q) ∈
      FilteredRing.rees fun n => (filtration Q n).toAddSubgroup := fun k => by
    rw [coeff_monomial]; split_ifs with h; exacts [h ▸ hx, zero_mem _]
  have e : FilteredRing.symbol (fun n => (filtration Q n).toAddSubgroup) (m + 1) x =
      RingCon.mk' _ (FilteredRing.reesX _ * ⟨_, hm⟩) := by
    rw [FilteredRing.symbol]; congr 1; exact Subtype.ext (X_mul_monomial _ _).symm
  have hz : RingCon.mk' _ (FilteredRing.reesX fun n => (filtration Q n).toAddSubgroup) =
      (0 : FilteredRing.AssociatedGraded fun n => (filtration Q n).toAddSubgroup) := by
    rw [← map_zero (RingCon.mk' _)]
    refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
    rw [sub_zero]; exact TwoSidedIdeal.subset_span rfl
  rw [e, map_mul, hz, zero_mul]

/-- The symbol of a representative equal to `2`, in degree `0`, is `2`. -/
theorem symbol_eq_two {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) {n : ℕ} (hn : n = 0) (x : (filtration Q n).toAddSubgroup)
    (hx : (x : CliffordAlgebra Q) = 2) :
    FilteredRing.symbol (fun n => (filtration Q n).toAddSubgroup) n x = 2 := by
  subst hn
  obtain ⟨x, h⟩ := x
  simp only at hx
  subst hx
  rw [FilteredRing.symbol, ← map_ofNat (RingCon.mk' _) 2]
  congr 1

/-- Off `(1, 1)` the brackets of representatives on `Cl(ℚ, x²)` in degrees `≥ 1`
vanish. -/
theorem poissonBracket_Qsq_eq_zero {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : (i, j) ≠ (1, 1))
    (a : filtration Qsq i) (b : filtration Qsq j) : poissonBracket Qsq i j a b = 0 := by
  unfold poissonBracket
  dsimp only
  split_ifs with h
  · by_cases h4 : 4 ≤ i + j
    · exact symbol_eq_zero_of_mem Qsq (m := i + j - 3) (by omega) _
        (mem_filtration_Qsq (by omega) _)
    · refine symbol_eq_zero Qsq _ ?_
      dsimp only
      have h11 : ¬(i = 1 ∧ j = 1) := fun ⟨h1, h2⟩ => hij (by rw [h1, h2])
      have h2 : i * j = 2 := by
        rcases (by omega : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [h2, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_smul, (Qsq_commute _ _).eq, sub_self]
  · rfl

open Polynomial in
/-- For a Rees element `f` with `f₀ = 0` and `f₁ ∈ e + Cl_0` (a representative of `σ₁ e`)
the sum defining the bracket on `gr Cl(ℚ, x²)` is `2`. -/
theorem sum_poissonBracket_Qsq (f : FilteredRing.rees fun n => (filtration Qsq n).toAddSubgroup)
    (h0 : f.1.coeff 0 = 0) (h1 : f.1.coeff 1 - ι Qsq 1 ∈ filtration Qsq 0) :
    ∑ i ∈ f.1.support, ∑ j ∈ f.1.support,
      poissonBracket Qsq i j ⟨f.1.coeff i, f.2 i⟩ ⟨f.1.coeff j, f.2 j⟩ = 2 := by
  have hdec : (DirectSum.decompose (evenOdd Qsq) (f.1.coeff 1) ((1 : ℕ) : ZMod 2) :
      CliffordAlgebra Qsq) = ι Qsq 1 := by
    rw [show f.1.coeff 1 = ι Qsq 1 + (f.1.coeff 1 - ι Qsq 1) by abel, Nat.cast_one,
      DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ (ι_mem_evenOdd_one _ _),
      DirectSum.decompose_of_mem_ne _
        ((filtration_zero_le Qsq).trans (one_le_evenOdd_zero Qsq) h1) (by decide), add_zero]
  have hmem : 1 ∈ f.1.support := by
    rw [mem_support_iff]; intro h
    rw [h, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at hdec
    exact ι_Qsq_one_ne_zero hdec.symm
  have hpos : ∀ i ∈ f.1.support, 1 ≤ i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd h0 (mem_support_iff.1 hi)
    · exact h
  have h11 : poissonBracket Qsq 1 1 ⟨f.1.coeff 1, f.2 1⟩ ⟨f.1.coeff 1, f.2 1⟩ = 2 := by
    have h2 : ι Qsq 1 * ι Qsq 1 - (-1 : ℚ) ^ (1 * 1) • (ι Qsq 1 * ι Qsq 1) = 2 := by
      rw [ι_sq_scalar]; norm_num
    unfold poissonBracket
    dsimp only
    rw [hdec]
    split_ifs with h
    · exact symbol_eq_two Qsq rfl _ h2
    · refine absurd ?_ h
      rw [h2]
      exact one_add_one_eq_two (R := CliffordAlgebra Qsq) ▸
        add_mem (one_mem_filtration Qsq _) (one_mem_filtration Qsq _)
  rw [Finset.sum_eq_single_of_mem 1 hmem, Finset.sum_eq_single_of_mem 1 hmem, h11]
  · exact fun j hj hj1 => poissonBracket_Qsq_eq_zero le_rfl (hpos j hj) (by simpa using hj1) _ _
  · exact fun i hi hi1 => Finset.sum_eq_zero fun j hj =>
      poissonBracket_Qsq_eq_zero (hpos i hi) (hpos j hj) (by simp [hi1]) _ _

open Polynomial in
/-- On the line `Cl(ℚ, x²)` the bracket on `gr` gives `{σ₁ e, σ₁ e} = 2` (`e = ι 1`,
`ee + ee = 2Q(e)`), whatever Rees representatives it picks. Catches the zero operation, the product
of `gr` (`σ₁ e · σ₁ e = σ₂(1) = 0`) and a bracket of degree `0` in place of `-2`.
Catalogue: rt-def-classical-limit-clifford-algebra. -/
theorem AssociatedGraded.poissonBracket_symbol_ι_one :
    AssociatedGraded.poissonBracket Qsq
      (FilteredRing.symbol (fun n => (filtration Qsq n).toAddSubgroup) 1
        ⟨ι Qsq 1, ι_mem_filtration_one Qsq 1⟩)
      (FilteredRing.symbol (fun n => (filtration Qsq n).toAddSubgroup) 1
        ⟨ι Qsq 1, ι_mem_filtration_one Qsq 1⟩) = 2 := by
  set x := FilteredRing.symbol (fun n => (filtration Qsq n).toAddSubgroup) 1
    ⟨ι Qsq 1, ι_mem_filtration_one Qsq 1⟩ with hx
  have hrel := Quotient.exact (Quotient.out_eq x |>.trans hx)
  obtain ⟨h0, h1⟩ := coeff_of_mem_span_reesX Qsq ((TwoSidedIdeal.rel_iff _ _ _).1 hrel)
  rw [AddSubgroupClass.coe_sub, coeff_sub] at h0 h1
  dsimp only at h0 h1
  simp only [coeff_monomial, Nat.one_ne_zero, if_false, if_true, sub_zero] at h0 h1
  exact sum_poissonBracket_Qsq _ h0 h1

/-- The form of `ℚ* ⊕ ℚ`, `Q(φ, f) = φ(f)` (Mathlib's `QuadraticForm.dualProd`). -/
abbrev Qh : QuadraticForm ℚ (Module.Dual ℚ ℚ × ℚ) := QuadraticForm.dualProd ℚ ℚ

theorem Qh_apply (m : Module.Dual ℚ ℚ × ℚ) : Qh m = m.1 m.2 := rfl

/-- `(φ, f) ↦ ((x, y) ↦ (f y, φ(1) x))`, squaring to `φ(f)`. -/
def rhoLin : (Module.Dual ℚ ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun m v => (m.2 * v.2, m.1 1 * v.1))
    (fun _ _ _ => by ext <;> simp [add_mul]) (fun _ _ _ => by ext <;> simp [mul_assoc])
    (fun _ _ _ => by ext <;> simp [mul_add]) (fun _ _ _ => by ext <;> simp [mul_left_comm])

/-- The representation `Cl(ℚ ⊕ ℚ*) → End(ℚ²)`. -/
def rho : CliffordAlgebra Qh →ₐ[ℚ] Module.End ℚ (ℚ × ℚ) :=
  lift Qh ⟨rhoLin, fun m => by
    have hm : m.1 m.2 = m.2 * m.1 1 := by simpa using m.1.map_smul m.2 1
    ext <;> simp [rhoLin, hm, Module.algebraMap_end_apply]⟩

theorem rho_ι (m : Module.Dual ℚ ℚ × ℚ) (v : ℚ × ℚ) :
    rho (ι Qh m) v = (m.2 * v.2, m.1 1 * v.1) := by
  simp [rho, rhoLin]

/-- `L₊ = 0 ⊕ ℚ` (the copy of `F`). -/
abbrev Lplus : Submodule ℚ (Module.Dual ℚ ℚ × ℚ) := LinearMap.ker (LinearMap.fst ℚ _ ℚ)

theorem rho_apply_eq_zero_of_mem {x : CliffordAlgebra Qh}
    (hx : x ∈ Submodule.span (CliffordAlgebra Qh) (ι Qh '' Lplus)) : rho x (1, 0) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, hm, rfl⟩ := hy
    have hm1 : m.1 = 0 := hm
    simp [rho_ι, hm1]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul c y _ hy => simp [smul_eq_mul, Module.End.mul_apply, hy]

/-- The Fock vacuum of `(ℚ* ⊕ ℚ; 0 ⊕ ℚ)` is nonzero. Catches the quotient by the ideal generated
by all of `V` (which is everything) instead of by `L₊`.
Catalogue: rt-con-fermionic-fock-space. -/
theorem vacuum_ne_zero : FockSpace.vacuum Qh Lplus ≠ 0 := by
  intro h
  rw [FockSpace.vacuum, Submodule.Quotient.mk_eq_zero] at h
  simpa using rho_apply_eq_zero_of_mem h

/-- `f* · vacuum ≠ 0`: `L₋` acts freely on the vacuum. Catches annihilators outside `L₊`.
Catalogue: rt-con-fermionic-fock-space. -/
theorem ι_dual_smul_vacuum_ne_zero :
    ι Qh (LinearMap.id, 0) • FockSpace.vacuum Qh Lplus ≠ 0 := by
  intro h
  rw [smul_vacuum, Submodule.Quotient.mk_eq_zero] at h
  simpa [rho_ι] using rho_apply_eq_zero_of_mem h

/-- `f* · vacuum ∉ C_0`: `f ∈ L₊` sends it to `vacuum ≠ 0`. Catches a `C_0` that is everything.
Catalogue: rt-con-filtration-c-clifford-module-c-relative-open-bounded-lie-sub. -/
theorem ι_dual_smul_vacuum_not_mem_annihilatorFiltration_zero :
    ι Qh (LinearMap.id, 0) • FockSpace.vacuum Qh Lplus ∉
      annihilatorFiltration Qh Lplus (FockSpace Qh Lplus) 0 := by
  intro h
  have h1 := h [⟨(0, 1), by simp⟩] rfl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
  rw [smul_vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero] at h1
  simpa [rho_ι, Module.End.mul_apply] using rho_apply_eq_zero_of_mem h1

/-- `f = (0, 1)`, `f* = (id, 0)`, `f*(f) = 1`. -/
abbrev fv : Module.Dual ℚ ℚ × ℚ := (0, 1)
/-- `f* = (id, 0)`. -/
abbrev fs : Module.Dual ℚ ℚ × ℚ := (LinearMap.id, 0)

theorem decompose_odd {x : CliffordAlgebra Qh} (hx : x ∈ evenOdd Qh 1) :
    (DirectSum.decompose (evenOdd Qh) x ((1 : ℕ) : ZMod 2) : CliffordAlgebra Qh) = x := by
  rw [Nat.cast_one]; exact DirectSum.decompose_of_mem_same _ hx

theorem anticomm_fv_fs :
    ι Qh fv * ι Qh fs - (-1 : ℚ) ^ (1 * 1) • (ι Qh fs * ι Qh fv) = 1 := by
  rw [show (-1 : ℚ) ^ (1 * 1) = -1 by norm_num, neg_one_smul, sub_neg_eq_add, ι_mul_ι_add_swap]
  simp [QuadraticMap.polar]

/-- For `F = ℚ` with basis `f` and dual `f*`, `{f, f*} = 1` in `gr Cl_F`. Catches the
plain commutator (`ff* - f*f ∉ Cl_0`) and a wrong normalisation of the pairing.
Catalogue: rt-def-classical-limit-clifford-algebra. -/
theorem poissonBracket_fv_fs :
    poissonBracket Qh 1 1 ⟨ι Qh fv, ι_mem_filtration_one Qh fv⟩
      ⟨ι Qh fs, ι_mem_filtration_one Qh fs⟩ = 1 := by
  unfold poissonBracket
  dsimp only
  rw [decompose_odd (ι_mem_evenOdd_one _ _), decompose_odd (ι_mem_evenOdd_one _ _)]
  split_ifs with h
  · exact symbol_eq_one Qh rfl _ anticomm_fv_fs
  · exact absurd (by rw [anticomm_fv_fs]; exact one_mem_filtration Qh _) h

/-- `{σ₁(f + 1), f*} = 1`: the bracket sees only the symbol (`f + 1` and `f` have the same symbol in
`Cl_1/Cl_0`). Catches a bracket computed on the representatives without parity projection.
Catalogue: rt-def-classical-limit-clifford-algebra. -/
theorem poissonBracket_fv_add_one_fs :
    poissonBracket Qh 1 1
      ⟨ι Qh fv + 1, add_mem (ι_mem_filtration_one Qh fv) (one_mem_filtration Qh 1)⟩
      ⟨ι Qh fs, ι_mem_filtration_one Qh fs⟩ = 1 := by
  have hdec : (DirectSum.decompose (evenOdd Qh) (ι Qh fv + 1) ((1 : ℕ) : ZMod 2) :
      CliffordAlgebra Qh) = ι Qh fv := by
    rw [Nat.cast_one, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ (ι_mem_evenOdd_one _ _),
      DirectSum.decompose_of_mem_ne _ (Submodule.one_le.1 (one_le_evenOdd_zero _)) (by decide),
      add_zero]
  unfold poissonBracket
  dsimp only
  rw [hdec, decompose_odd (ι_mem_evenOdd_one _ _)]
  split_ifs with h
  · exact symbol_eq_one Qh rfl _ anticomm_fv_fs
  · exact absurd (by rw [anticomm_fv_fs]; exact one_mem_filtration Qh _) h

/-- Degenerate case: `{f, f} = 0` (`Q(f) = 0`, so `ff + ff = 0`). Catches a bracket that does not
vanish on `F`, e.g. `a'b' + b'a'` read as `2Q` of the sum.
Catalogue: rt-def-classical-limit-clifford-algebra. -/
theorem poissonBracket_fv_fv :
    poissonBracket Qh 1 1 ⟨ι Qh fv, ι_mem_filtration_one Qh fv⟩
      ⟨ι Qh fv, ι_mem_filtration_one Qh fv⟩ = 0 := by
  unfold poissonBracket
  dsimp only
  rw [decompose_odd (ι_mem_evenOdd_one _ _)]
  split_ifs with h
  · refine symbol_eq_zero Qh _ ?_
    simp [ι_sq_scalar]
  · rfl

end CliffordAlgebra

namespace BetaGamma

/-- `I_{N,M}` contains `a_{α,n}` for `n ≥ N` and `a*_{β,m}` for `m ≥ M`. Catches the inequalities
reversed and the two bounds exchanged.
Catalogue: rt-con-completed-weyl-algebra-tilde-g. -/
theorem mem_weylIdeal {A Δ : Type*} [Ring A] (a aStar : Δ → ℤ → A) {N M n m : ℤ} (α β : Δ)
    (hn : N ≤ n) (hm : M ≤ m) :
    a α n ∈ weylIdeal a aStar N M ∧ aStar β m ∈ weylIdeal a aStar N M :=
  ⟨Submodule.subset_span ⟨α, n, Or.inl ⟨hn, rfl⟩⟩, Submodule.subset_span ⟨β, m, Or.inr ⟨hm, rfl⟩⟩⟩

/-- `A_g ⊆ Ã_g`: the classes of an element of `A_g` form a compatible family.
Catalogue: rt-con-completed-weyl-algebra-tilde-g. -/
theorem mk_mem_completedWeylAlgebra {A Δ : Type*} [Ring A] (a aStar : Δ → ℤ → A) (x : A) :
    (fun _ => Submodule.Quotient.mk x) ∈ completedWeylAlgebra a aStar :=
  fun _ _ h => Submodule.factor_mk h x

/-- `A_g → Ã_g` is multiplicative: `[x] · [y] = [xy]`. Catches a multiplication of `Ã_g` that is
not the one of `A_g` on classes (e.g. one factor dropped).
Catalogue: rt-con-completed-weyl-algebra-tilde-g. -/
theorem CompletedWeylAlgebra.mk_mul_mk {A Δ : Type*} [Ring A] {a aStar : Δ → ℤ → A}
    (h : IsRightMulContinuous a aStar) (x y : A) :
    CompletedWeylAlgebra.mul h ⟨_, mk_mem_completedWeylAlgebra a aStar x⟩
      ⟨_, mk_mem_completedWeylAlgebra a aStar y⟩ =
      (⟨_, mk_mem_completedWeylAlgebra a aStar (x * y)⟩ : completedWeylAlgebra a aStar) := by
  refine Subtype.ext (funext fun p => ?_)
  simp only [CompletedWeylAlgebra.mul]
  rw [Submodule.Quotient.eq]
  set yp := Function.surjInv (Submodule.mkQ_surjective (weylIdeal a aStar p.1 p.2))
    (Submodule.Quotient.mk y)
  have hyp : yp - y ∈ weylIdeal a aStar p.1 p.2 := by
    rw [← Submodule.Quotient.eq]; exact Function.surjInv_eq (Submodule.mkQ_surjective _) _
  have hx := (h yp p.1 p.2).choose_spec.choose_spec
  set xp := Function.surjInv (Submodule.mkQ_surjective (weylIdeal a aStar
    (h yp p.1 p.2).choose (h yp p.1 p.2).choose_spec.choose)) (Submodule.Quotient.mk x)
  have hxp : xp - x ∈ weylIdeal a aStar (h yp p.1 p.2).choose
      (h yp p.1 p.2).choose_spec.choose := by
    rw [← Submodule.Quotient.eq]; exact Function.surjInv_eq (Submodule.mkQ_surjective _) _
  have e : xp * yp - x * y = (xp - x) * yp + x * (yp - y) := by
    simp only [sub_mul, mul_sub]; abel
  rw [e]
  exact add_mem (hx _ hxp) (Submodule.smul_mem _ x hyp)

/-- Guard for the choices in `CompletedWeylAlgebra.mul` (a lift `ŷ` of `y_{N,M}`, an index
`(N', M')` with `I_{N',M'} · ŷ ⊆ I_{N,M}`, a lift `x̂` of `x_{N',M'}`): such a choice exists, and
every such choice gives the same `(xy)_{N,M} = [x̂ ŷ]`. Catches a product that depends on the lifts
(e.g. `x̂` taken at `(N, M)` itself, with no regard to `ŷ`).
Catalogue: rt-con-completed-weyl-algebra-tilde-g. -/
theorem CompletedWeylAlgebra.mul_apply_eq_mk_mul {A Δ : Type*} [Ring A] {a aStar : Δ → ℤ → A}
    (h : IsRightMulContinuous a aStar) (x y : CompletedWeylAlgebra a aStar) (p : ℤ × ℤ) :
    (∃ (p' : ℤ × ℤ) (xh yh : A), Submodule.Quotient.mk yh = y.1 p ∧
      (∀ z ∈ weylIdeal a aStar p'.1 p'.2, z * yh ∈ weylIdeal a aStar p.1 p.2) ∧
      Submodule.Quotient.mk xh = x.1 p') ∧
    ∀ (p' : ℤ × ℤ) (xh yh : A), Submodule.Quotient.mk yh = y.1 p →
      (∀ z ∈ weylIdeal a aStar p'.1 p'.2, z * yh ∈ weylIdeal a aStar p.1 p.2) →
      Submodule.Quotient.mk xh = x.1 p' →
      (CompletedWeylAlgebra.mul h x y).1 p = Submodule.Quotient.mk (xh * yh) := by
  have anti {N M N' M' : ℤ} (hN : N ≤ N') (hM : M ≤ M') :
      weylIdeal a aStar N' M' ≤ weylIdeal a aStar N M :=
    Submodule.span_mono fun _ ⟨α, n, hx⟩ =>
      ⟨α, n, hx.imp (fun h => ⟨hN.trans h.1, h.2⟩) (fun h => ⟨hM.trans h.1, h.2⟩)⟩
  have lift_sub (s t : ℤ × ℤ) (hst : s.1 ≤ t.1 ∧ s.2 ≤ t.2) (u v : A)
      (hu : Submodule.Quotient.mk u = x.1 s) (hv : Submodule.Quotient.mk v = x.1 t) :
      v - u ∈ weylIdeal a aStar s.1 s.2 := by
    rw [← Submodule.Quotient.eq, hu]
    have hc := x.2 s t (anti hst.1 hst.2)
    rw [← hv] at hc
    exact (Submodule.factor_mk _ v).symm.trans hc
  refine ⟨?_, fun p' xh yh hy hp' hx => ?_⟩
  · obtain ⟨yh, hy⟩ := Submodule.mkQ_surjective _ (y.1 p)
    obtain ⟨N', M', hN⟩ := h yh p.1 p.2
    obtain ⟨xh, hx⟩ := Submodule.mkQ_surjective _ (x.1 (N', M'))
    exact ⟨(N', M'), xh, yh, hy, hN, hx⟩
  simp only [CompletedWeylAlgebra.mul]
  rw [Submodule.Quotient.eq]
  set yt := Function.surjInv (Submodule.mkQ_surjective (weylIdeal a aStar p.1 p.2)) (y.1 p)
  have hyt : Submodule.Quotient.mk yt = y.1 p := Function.surjInv_eq (Submodule.mkQ_surjective _) _
  set pt : ℤ × ℤ := ((h yt p.1 p.2).choose, (h yt p.1 p.2).choose_spec.choose)
  have hpt : ∀ z ∈ weylIdeal a aStar pt.1 pt.2, z * yt ∈ weylIdeal a aStar p.1 p.2 :=
    (h yt p.1 p.2).choose_spec.choose_spec
  set xt := Function.surjInv (Submodule.mkQ_surjective (weylIdeal a aStar pt.1 pt.2)) (x.1 pt)
  have hxt : Submodule.Quotient.mk xt = x.1 pt := Function.surjInv_eq (Submodule.mkQ_surjective _) _
  let r : ℤ × ℤ := (max pt.1 p'.1, max pt.2 p'.2)
  obtain ⟨xr, hxr⟩ := Submodule.mkQ_surjective (weylIdeal a aStar r.1 r.2) (x.1 r)
  have h1 := lift_sub pt r ⟨le_max_left _ _, le_max_left _ _⟩ xt xr hxt hxr
  have h2 := lift_sub p' r ⟨le_max_right _ _, le_max_right _ _⟩ xh xr hx hxr
  have h3 : yt - yh ∈ weylIdeal a aStar p.1 p.2 := by
    rw [← Submodule.Quotient.eq, hyt, hy]
  have e : xt * yt - xh * yh = -((xr - xt) * yt) + xr * (yt - yh) + (xr - xh) * yh := by
    simp only [sub_mul, mul_sub]; abel
  rw [e]
  exact add_mem (add_mem (neg_mem (hpt _ h1)) (Submodule.smul_mem _ xr h3)) (hp' _ h2)

/-- No generators. -/
def aE : Empty → ℤ → ℚ := fun e => e.elim

/-- An incompatible family (`1` at `(0, 0)`, `0` elsewhere, with no generators so that every
`I_{N,M} = 0`) is not in `Ã_g`. Catches the product of the quotients without compatibility.
Catalogue: rt-con-completed-weyl-algebra-tilde-g. -/
theorem single_not_mem_completedWeylAlgebra :
    (Pi.single (0, 0) (Submodule.Quotient.mk 1) :
      ∀ p : ℤ × ℤ, ℚ ⧸ weylIdeal aE aE p.1 p.2) ∉ completedWeylAlgebra aE aE := by
  have hbot : ∀ N M, weylIdeal aE aE N M = ⊥ := fun N M =>
    Submodule.span_eq_bot.2 fun _ ⟨α, _⟩ => α.elim
  intro h
  have h1 := h (0, 0) (1, 1) ((hbot 1 1).trans_le (hbot 0 0).ge)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), map_zero, eq_comm,
    Submodule.Quotient.mk_eq_zero, hbot] at h1
  exact one_ne_zero ((Submodule.mem_bot ℚ).1 h1)

/-- With no generators right multiplication is continuous (every `I_{N,M}` is `0`). -/
theorem isRightMulContinuous_aE : IsRightMulContinuous aE aE := by
  intro _ N M
  refine ⟨N, M, fun y hy => ?_⟩
  have hbot : weylIdeal aE aE N M = ⊥ := Submodule.span_eq_bot.2 fun _ ⟨α, _⟩ => α.elim
  rw [hbot, Submodule.mem_bot] at hy ⊢
  rw [hy, zero_mul]

/-- With no generators (every `I_{N,M} = 0`) the completion of `ℚ` is `ℚ` itself: a point of `Ã`
is determined by, and can take any value at, its coordinate at `(0, 0)`. Catches the bare product
of the quotients (a `ℤ²`-fold power of `ℚ`) and a junk type (`PUnit`, empty).
Catalogue: rt-con-completed-weyl-algebra-tilde-g. -/
theorem CompletedWeylAlgebra.bijective_apply_aE :
    Function.Bijective fun x : CompletedWeylAlgebra aE aE => x.1 (0, 0) := by
  have hbot : ∀ N M, weylIdeal aE aE N M = ⊥ := fun N M =>
    Submodule.span_eq_bot.2 fun _ ⟨α, _⟩ => α.elim
  refine ⟨fun x y hxy => Subtype.ext (funext fun p => ?_), fun c => ?_⟩
  · have hle : weylIdeal aE aE (0, 0).1 (0, 0).2 ≤ weylIdeal aE aE p.1 p.2 :=
      (hbot 0 0).trans_le (hbot p.1 p.2).ge
    rw [← x.2 p (0, 0) hle, ← y.2 p (0, 0) hle]
    exact congrArg (Submodule.factor hle) hxy
  · obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ c
    exact ⟨⟨_, mk_mem_completedWeylAlgebra aE aE r⟩, rfl⟩

/-- Frenkel's product on classes, at a concrete input: in `Ã = ℚ` (no generators),
`[2] · [3] = [6]`. Catches a product that drops a factor (`[2]` or `[3]`) or adds them (`[5]`).
Catalogue: rt-con-completed-weyl-algebra-tilde-g. -/
theorem CompletedWeylAlgebra.mul_two_three :
    CompletedWeylAlgebra.mul isRightMulContinuous_aE
      ⟨fun _ => Submodule.Quotient.mk 2, mk_mem_completedWeylAlgebra aE aE 2⟩
      ⟨fun _ => Submodule.Quotient.mk 3, mk_mem_completedWeylAlgebra aE aE 3⟩ =
      (⟨fun _ => Submodule.Quotient.mk 6, mk_mem_completedWeylAlgebra aE aE 6⟩ :
        completedWeylAlgebra aE aE) := by
  rw [CompletedWeylAlgebra.mk_mul_mk]
  exact Subtype.ext (funext fun _ => by norm_num)

end BetaGamma

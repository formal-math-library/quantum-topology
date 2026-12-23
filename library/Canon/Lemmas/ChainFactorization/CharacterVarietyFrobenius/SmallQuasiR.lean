/-
The quasi-R-matrix at a root of unity is trivial on maps that kill the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Exists
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Unique
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Restricted
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiDivided
import Canon.Lemmas.QuantumGroup.RestrictedOfRootLattice
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.QNumberRootOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The quasi-R-matrix and the small quantum group

At a unit `ζ` with all `ζ_i` primitive of odd order `ℓ > 1`, a component of positive degree of the
quasi-R-matrix vanishes as soon as one of its legs is read through an algebra map that kills the
divided powers `E_i^(n)`, `F_i^(n)` with `n` prime to `ℓ`.  In the expansion in root vectors a
term with an exponent `≥ ℓ` has a coefficient with the factor `[ℓ] = 0`, and any other term has a
root vector, whose degree is not divisible by `ℓ`.

* `ChainFactorization.isQuasiRMatrix_map_left_eq_zero`,
  `ChainFactorization.isQuasiRMatrix_map_right_eq_zero`: the two vanishing statements.
-/

noncomputable section

namespace ChainFactorization

open QuantumGroup TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [Fintype I] [DecidableEq I] in
/-- A multiple `n β` of a root of a word is divisible by `ℓ` in the root lattice only if `ℓ ∣ n`. -/
theorem exists_not_dvd_smul_wordRoot {ℓ n : ℕ} (hn : ¬ ℓ ∣ n) (w : List I) (r : Fin w.length) :
    ∃ i, ¬ (ℓ : ℤ) ∣ (n • C.wordRoot w r) i := by
  by_contra h
  push Not at h
  have key : ∀ (u : List I) (z : I →₀ ℤ), (∃ y, C.wordProd u z = (ℓ : ℤ) • y) →
      ∃ y, z = (ℓ : ℤ) • y := by
    intro u
    induction u with
    | nil => exact fun z ⟨y, hy⟩ => ⟨y, hy⟩
    | cons i u ih =>
      intro z ⟨y, hy⟩
      refine ih z ⟨C.rootLatticeReflection i y, ?_⟩
      have hy' := congrArg (C.rootLatticeReflection i) hy
      simp only [CartanDatum.wordProd, List.foldr_cons, AddMonoidHom.comp_apply,
        CartanDatum.rootLatticeReflection_rootLatticeReflection, map_zsmul] at hy'
      exact hy'
  obtain ⟨y, hy⟩ := key (w.take r) (n • Finsupp.single (w.get r) 1)
    ⟨(n • C.wordRoot w r).mapRange (fun a => a / (ℓ : ℤ)) (Int.zero_ediv _), Finsupp.ext fun i => by
      rw [map_nsmul, Finsupp.smul_apply (b := (ℓ : ℤ)), Finsupp.mapRange_apply, smul_eq_mul,
        Int.mul_ediv_cancel' (h i)]
      rfl⟩
  have h1 := DFunLike.congr_fun hy (w.get r)
  rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul, mul_one,
    smul_eq_mul] at h1
  exact hn (Int.natCast_dvd_natCast.1 ⟨_, h1⟩)

omit [Fintype I] [DecidableEq I] in
variable (C) in
/-- The coefficient of the quasi-R-matrix at monomials in root vectors still lies in
`ℤ[X, X⁻¹]` when one of the two products of factorials is left out. -/
theorem inv_pbwNorm_mul_prod_mem (u : List I) (m : Fin u.length → ℕ) :
    (Uq.pbwNorm (genericParameter ℚ) C u m)⁻¹ *
        (∏ r, qFactorial (genericParameter ℚ ^ C.d (u.get r)) (m r)) ∈
      laurentSubalgebra ℤ ℚ := by
  have hX : ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      (laurentSubalgebra ℤ ℚ).toSubring := Algebra.subset_adjoin (Or.inl rfl)
  have hX' : (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      (laurentSubalgebra ℤ ℚ).toSubring := Algebra.subset_adjoin (Or.inr rfl)
  rw [Uq.pbwNorm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine prod_mem fun r _ => ?_
  set d := C.d (u.get r) with hd
  set e : ℤ := (d : ℤ) - C.dHeight (C.wordRoot u r) with he
  set v : (RatFunc ℚ)ˣ := (genericParameter ℚ ^ d)⁻¹ with hv
  have hvne : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1 := fun n hn h => by
    rw [hv, inv_pow, inv_eq_one, ← pow_mul] at h
    exact genericParameter_pow_ne_one _ (Nat.mul_ne_zero (C.d_pos _).ne' hn) h
  have hvA : (v : RatFunc ℚ) ∈ (laurentSubalgebra ℤ ℚ).toSubring := by
    rw [hv, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem hX' _
  have hvA' : ((v⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ (laurentSubalgebra ℤ ℚ).toSubring := by
    rw [hv, inv_inv, Units.val_pow_eq_pow_val]
    exact pow_mem hX _
  have hcoef : Uq.quasiCoeff (RatFunc ℚ) v (m r) * qFactorial v (m r) ∈
      (laurentSubalgebra ℤ ℚ).toSubring := by
    rw [Uq.quasiCoeff_mul_qFactorial hvne, Units.val_pow_eq_pow_val]
    exact mul_mem (pow_mem hvA _) (pow_mem (sub_mem (one_mem _) (val_zpow_mem _ v hvA hvA' _)) _)
  have hsum : ∀ t : ℕ, (∑ s ∈ Finset.range (t + 1),
      ((genericParameter ℚ ^ (C.pairing (u.get r) (u.get r) * (s : ℤ)) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ)) =
      ∑ s ∈ Finset.range (t + 1), ((v ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ s := by
    intro t
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Units.val_pow_eq_pow_val, hv, inv_zpow', neg_neg, ← zpow_natCast (genericParameter ℚ) d,
      ← zpow_mul, ← zpow_natCast (_ ^ _) s, ← zpow_mul]
    congr 2
    rw [CartanDatum.pairing, C.cartan_diag, hd]
  have hmem : ((genericParameter ℚ ^ (-e) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ m r * (-1) ^ m r *
      (Uq.quasiCoeff (RatFunc ℚ) v (m r) * qFactorial v (m r)) ∈
      (laurentSubalgebra ℤ ℚ).toSubring :=
    mul_mem (mul_mem (pow_mem (val_zpow_mem _ _ hX hX' _) _)
      (pow_mem (neg_mem (one_mem _)) _)) hcoef
  change _ ∈ (laurentSubalgebra ℤ ℚ).toSubring
  convert hmem using 1
  have hq0 : ((genericParameter ℚ ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ =
      ((genericParameter ℚ ^ (-e) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [zpow_neg, Units.val_inv_eq_inv_val]
  have hd2 : (v : RatFunc ℚ) - ((v⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      -1 * (((genericParameter ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((genericParameter ℚ ^ d)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
    rw [hv, inv_inv]
    ring
  have h1 : ((-1 : RatFunc ℚ) ^ m r) * (-1) ^ m r = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hf : qFactorial v (m r) = qFactorial (genericParameter ℚ ^ d) (m r) := by
    rw [hv, qFactorial_inv]
  rw [Finset.prod_congr rfl fun t _ => hsum t, Uq.quasiCoeff, hd2, hf, Words.cst, ← hd, mul_inv,
    ← inv_pow, mul_inv, inv_inv, hq0, mul_pow, mul_pow]
  linear_combination -(((genericParameter ℚ ^ (-e) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ m r *
    (((genericParameter ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ ^ d)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ^ m r *
    (∏ t ∈ Finset.range (m r), ∑ s ∈ Finset.range (t + 1),
      ((v ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ s)⁻¹ *
    qFactorial (genericParameter ℚ ^ d) (m r)) * h1

variable {k : Type*} [Field k] {ζ : kˣ} {ℓ : ℕ}

section Vanishing

variable {A : Type*} [Ring A] [Algebra k A]
  (Ψ : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) →+* A)
  (hsmul : ∀ (a : laurentSubalgebra ℤ ℚ) z,
    Ψ (a • z) = RestrictedUq.specializationHom k ζ a • Ψ z)
  (hgen : ∀ i (n : ℕ), ¬ ℓ ∣ n → Ψ ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n,
      Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ = 0)
include hsmul hgen

omit [Fintype I] in
/-- A homogeneous integral element whose degree is not divisible by `ℓ` goes to zero. -/
theorem eq_zero_of_not_dvd_degree
    (z : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)) {γ : I →₀ ℤ}
    (hz : (z : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ∈
      Uq.gradedPart (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) γ)
    (hγ : ∃ i, ¬ (ℓ : ℤ) ∣ γ i) : Ψ z = 0 := by
  suffices h : ∀ hmem : (z : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ∈
      Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C),
      (∃ i, ¬ (ℓ : ℤ) ∣ γ i) → Ψ ⟨z, hmem⟩ = 0 from h z.2 hγ
  refine (Uq.induction_of_mem_adjoin_gradedPart
    (fun i n => dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n) 1
    (fun i n => ?_)
    (fun γ x => x ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ∧
      ∀ hx : x ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C),
        (∃ i, ¬ (ℓ : ℤ) ∣ γ i) → Ψ ⟨x, hx⟩ = 0)
    (fun γ => ⟨zero_mem _, fun _ _ => map_zero Ψ⟩) ⟨one_mem _, fun _ ⟨i, hi⟩ => ?_⟩
    (fun γ a b ha hb => ⟨add_mem ha.1 hb.1, fun _ h => ?_⟩)
    (fun γ c a ha => ⟨Subalgebra.smul_mem _ ha.1 c, fun _ h => ?_⟩)
    (fun γ i n x hx => ⟨mul_mem (Algebra.subset_adjoin ⟨i, n, rfl⟩) hx.1, fun _ h => ?_⟩)
    z.2 hz).2
  · rw [one_mul, dividedPowerB]
    refine Submodule.smul_mem _ _ ?_
    have h := SetLike.pow_mem_graded n
      (Uq.E_mem_gradedPart (k := RatFunc ℚ) (q := genericParameter ℚ)
        (R := RootDatum.rootLattice C) i)
    rwa [show n • (RootDatum.rootLattice C).root i = Finsupp.single i (n : ℤ) by
      rw [LatticeDatum.rootLattice_root, Finsupp.smul_single, nsmul_one]] at h
  · exact absurd (dvd_zero _) hi
  · exact (map_add Ψ ⟨a, ha.1⟩ ⟨b, hb.1⟩).trans (by rw [ha.2 _ h, hb.2 _ h, add_zero])
  · exact (hsmul c ⟨a, ha.1⟩).trans (by rw [ha.2 _ h, smul_zero])
  · refine (map_mul Ψ ⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ ⟨x, hx.1⟩).trans ?_
    by_cases hn : ℓ ∣ n
    · obtain ⟨j, hj⟩ := h
      rw [hx.2 hx.1 ⟨j, fun hd => hj ?_⟩, mul_zero]
      rw [Finsupp.add_apply]
      refine dvd_add ?_ hd
      rcases eq_or_ne i j with rfl | hij
      · rw [Finsupp.single_eq_same, one_mul]
        exact_mod_cast hn
      · rw [Finsupp.single_eq_of_ne hij.symm]
        exact dvd_zero _
    · rw [hgen i n hn, zero_mul]

/-- A monomial in divided powers of root vectors goes to zero when one exponent is not divisible
by `ℓ`. -/
theorem eq_zero_of_pbwDividedE (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (m : Fin w.length → ℕ) {r : Fin w.length} (hr : ¬ ℓ ∣ m r)
    (z : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C))
    (hz : (z : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) =
      pbwDividedE (genericParameter ℚ) C
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (fun i => Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i 1))
        (fun i => Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i (-1))) w m) : Ψ z = 0 := by
  set X : Fin w.length → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) :=
    rootVectorE (genericParameter ℚ) C
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (fun i => Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (Finsupp.single i 1))
      (fun i => Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (Finsupp.single i (-1))) w with hX
  have hsingle : ∀ (s : Fin w.length) (n : ℕ),
      dividedPowerB (genericParameter ℚ ^ C.d (w.get s)) (X s) n ∈
        Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) := by
    intro s n
    have h := Uq.pbwDividedE_mem_lusztigFormPos hC hw.1 (Pi.single s n)
    have hp : ∀ (t : ℕ) (f : Fin t → Uq (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C)) (s : Fin t), (∀ j, j ≠ s → f j = 1) →
        (List.ofFn f).reverse.prod = f s := by
      intro t
      induction t with
      | zero => exact fun f s => s.elim0
      | succ t ih =>
        intro f s hf
        rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
        rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
        · rw [List.prod_eq_one fun x hx => by
            obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
            exact hf _ (Fin.succ_ne_zero j), one_mul]
        · rw [hf 0 (Fin.succ_ne_zero s).symm, mul_one,
            ih (fun j => f j.succ) s fun j hj => hf _ fun h => hj (Fin.succ_injective _ h)]
    unfold pbwDividedE at h
    rw [hp _ _ s fun j hj => by rw [Pi.single_eq_of_ne hj, dividedPower_zero],
      Pi.single_eq_same] at h
    exact h
  let Y : Fin w.length → Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) :=
    fun s => ⟨_, hsingle s (m s)⟩
  have hzY : z = (List.ofFn Y).reverse.prod := Subtype.ext <| by
    rw [hz, SubmonoidClass.coe_list_prod, List.map_reverse, List.map_ofFn]
    rfl
  rw [hzY, map_list_prod]
  refine List.prod_eq_zero (List.mem_map.2 ⟨Y r, List.mem_reverse.2 (List.mem_ofFn.2 ⟨r, rfl⟩), ?_⟩)
  obtain ⟨hgr, -⟩ := Uq.linearIndependent_pbwMonomial (k := RatFunc ℚ) hC
    Uq.genericParameter_pow_ne_one hw
  refine eq_zero_of_not_dvd_degree Ψ hsmul hgen (Y r) (γ := m r • C.wordRoot w r)
    (Submodule.smul_mem _ _ (SetLike.pow_mem_graded (m r) (hgr r).1))
    (exists_not_dvd_smul_wordRoot hr w r)

end Vanishing

section Main

variable {A : Type*} [Ring A] [Algebra k A]
  (ψ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] A)

/-- An anti-multiplicative linear map `T` on the generic quantum group that maps the integral
positive part into the integral form, followed by `ψ`. -/
def antiReading
    (T : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →ₗ[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (h1 : T 1 = 1) (hmul : ∀ a b, T (a * b) = T b * T a)
    (hmem : ∀ a ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C),
      T a ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) →+* Aᵐᵒᵖ where
  toFun z := MulOpposite.op
    (ψ (RestrictedUq.ofLusztigForm _ k ζ ⟨T z.1, hmem _ z.2⟩))
  map_one' := (congrArg (fun u => MulOpposite.op (ψ (RestrictedUq.ofLusztigForm _ k ζ u)))
    (Subtype.ext h1 : (⟨_, _⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) = 1)).trans
    (by rw [map_one, map_one]; rfl)
  map_mul' z w := by
    rw [← MulOpposite.op_mul, ← map_mul, ← map_mul]
    exact congrArg (fun u => MulOpposite.op (ψ (RestrictedUq.ofLusztigForm _ k ζ u)))
      (Subtype.ext (hmul z.1 w.1))
  map_zero' := (congrArg (fun u => MulOpposite.op (ψ (RestrictedUq.ofLusztigForm _ k ζ u)))
    (Subtype.ext (map_zero T) :
      (⟨_, _⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) = 0)).trans
    (by rw [map_zero, map_zero]; rfl)
  map_add' z w := by
    rw [← MulOpposite.op_add, ← map_add, ← map_add]
    exact congrArg (fun u => MulOpposite.op (ψ (RestrictedUq.ofLusztigForm _ k ζ u)))
      (Subtype.ext (map_add T z.1 w.1))

omit [Fintype I] [DecidableEq I] in
/-- Scalars pass such a reading by specialisation. -/
theorem antiReading_smul
    (T : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →ₗ[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (h1 : T 1 = 1) (hmul : ∀ a b, T (a * b) = T b * T a)
    (hmem : ∀ a ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C),
      T a ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) (a : laurentSubalgebra ℤ ℚ)
    (z : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)) :
    antiReading ψ T h1 hmul hmem (a • z) =
      RestrictedUq.specializationHom k ζ a • antiReading ψ T h1 hmul hmem z := by
  refine (congrArg (fun u => MulOpposite.op (ψ (RestrictedUq.ofLusztigForm _ k ζ u)))
    (Subtype.ext (map_smul T (a : RatFunc ℚ) z.1) :
      (⟨T (a • z).1, hmem _ (a • z).2⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) =
        a • ⟨T z.1, hmem _ z.2⟩)).trans ?_
  rw [RestrictedUq.ofLusztigForm_smul, map_smul, MulOpposite.op_smul]
  rfl

variable (hC : C.IsFiniteType) (hl : 1 < ℓ) (hodd : Odd ℓ)
  (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ)
include hC hl hodd hprim

/-- Every component of positive degree of the quasi-R-matrix is a combination of tensors in which
both legs vanish under maps killing the small quantum group. -/
theorem exists_sum_isQuasiRMatrix_eq
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
      RestrictedUq (RootDatum.rootLattice C) k ζ}
    (hΘ : RestrictedUq.IsQuasiRMatrix C k ζ Θ) {ν : I →₀ ℤ} (hν : ν ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → k)
      (x y : Fin n → RestrictedUq (RootDatum.rootLattice C) k ζ),
      Θ ν = ∑ s, a s • (x s ⊗ₜ[k] y s) ∧ ∀ s, a s = 0 ∨
        ((∀ i (n : ℕ), ¬ ℓ ∣ n → ψ (RestrictedUq.F _ k ζ i n) = 0) → ψ (x s) = 0) ∧
        ((∀ i (n : ℕ), ¬ ℓ ∣ n → ψ (RestrictedUq.E _ k ζ i n) = 0) → ψ (y s) = 0) := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hq := Uq.genericParameter_pow_ne_one
  obtain ⟨Θ₀, hΘ₀, hspec⟩ := hΘ.exists_isSpecialization hC
  have hΘ₀' : Θ₀ = Uq.quasiFamily (genericParameter ℚ) C :=
    hΘ₀.eq hC hq (Uq.isQuasiRMatrix_quasiFamily hC hq)
  obtain ⟨n₁, x₁, y₁, hxy, hsum, hΘν⟩ := hspec ν
  rw [hΘ₀'] at hsum
  have hPle : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    Algebra.adjoin_mono fun _ hx => Or.inl (Or.inl hx)
  have hNle : Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    Algebra.adjoin_mono fun _ hx => Or.inl (Or.inr hx)
  by_cases hν' : ∃ m : Multiset I, Uq.multisetRoot C m = ν
  swap
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, fun s => s.elim0⟩
    refine hΘν.trans ((RestrictedUq.sum_ofLusztigForm_tmul_congr x₁ y₁ Fin.elim0 Fin.elim0
      (fun s => (hxy s).1) (fun s => (hxy s).2.2.1) (fun s => s.elim0) (fun s => s.elim0)
      ?_).trans (by rw [Fin.sum_univ_zero, Fin.sum_univ_zero]))
    rw [← hsum, Uq.quasiFamily_of_forall_ne fun m hm => hν' ⟨m, hm⟩, Fin.sum_univ_zero]
  obtain ⟨l, rfl⟩ := hν'
  let R := RootDatum.rootLattice C
  let q := genericParameter ℚ
  let S := Uq.pbwFiber C w (l.map R.root).sum
  let f : (Fin w.length → ℕ) → RatFunc ℚ := fun m =>
    ∏ r, qFactorial (q ^ C.d (w.get r)) (m r)
  let M : (Fin w.length → ℕ) → Uq.lusztigFormPos ℤ ℚ R := fun m =>
    ⟨_, Uq.pbwDividedE_mem_lusztigFormPos hC hw.1 m⟩
  let D : (Fin w.length → ℕ) → Uq (RatFunc ℚ) q R := fun m =>
    (List.ofFn fun r => rootVectorE q C (Uq.E (RatFunc ℚ) q R) (Uq.F (RatFunc ℚ) q R)
      (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i 1))
        (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i (-1)))
      w r ^ m r).reverse.prod
  have hne : ∀ (i : I) (n : ℕ), qFactorial (q ^ C.d i) n ≠ 0 := fun i n =>
    KBinomial.qFactorial_ne_zero (fun j hj h => by
      rw [← pow_mul] at h
      exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hj) h) n
  have hprod : ∀ (t : ℕ) (c : Fin t → RatFunc ℚ) (z : Fin t → Uq (RatFunc ℚ) q R),
      (List.ofFn fun r => c r • z r).reverse.prod = (∏ r, c r) • (List.ofFn z).reverse.prod := by
    intro t
    induction t with
    | zero => intro c z; simp
    | succ t ih =>
      intro c z
      rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.reverse_cons,
        List.prod_append, List.prod_append, ih, List.prod_singleton, List.prod_singleton,
        Fin.prod_univ_succ, smul_mul_smul_comm, mul_comm (c 0)]
  have hD : ∀ m, D m = f m • (M m).1 := fun m => by
    refine (congrArg (fun g => (List.ofFn g).reverse.prod) (funext fun r =>
      (qFactorial_smul_dividedPower _ _ (hne _ _)).symm)).trans (hprod _ _ _)
  let f' : (Fin w.length → ℕ) → laurentSubalgebra ℤ ℚ := fun m =>
    ∏ r, qFactorial (laurentUnit ℤ ℚ ^ C.d (w.get r)) (m r)
  let g : (Fin w.length → ℕ) → laurentSubalgebra ℤ ℚ := fun m =>
    (-1) ^ l.card * ⟨_, inv_pbwNorm_mul_prod_mem C w m⟩
  have hf' : ∀ m, (f' m : RatFunc ℚ) = f m := fun m => by
    change algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) (f' m) = f m
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_qFactorial, map_pow, map_laurentUnit]
  have hX : ∀ a ∈ Uq.lusztigFormPos ℤ ℚ R, Uq.sigma (RatFunc ℚ) q R
      (Uq.chevalleyHom (RatFunc ℚ) q R a) ∈ Uq.lusztigForm ℤ ℚ R :=
    fun a ha => hNle (Uq.sigma_chevalleyHom_mem_lusztigFormNeg ha)
  have hY : ∀ a ∈ Uq.lusztigFormPos ℤ ℚ R,
      Uq.sigma (RatFunc ℚ) q R a ∈ Uq.lusztigForm ℤ ℚ R :=
    fun a ha => hPle (Uq.sigma_mem_lusztigFormPos ha)
  let X : (Fin w.length → ℕ) → Uq.lusztigForm ℤ ℚ R := fun m => ⟨_, hX _ (M m).2⟩
  let Y : (Fin w.length → ℕ) → Uq.lusztigForm ℤ ℚ R := fun m => ⟨_, hY _ (M m).2⟩
  let e := S.equivFin.symm
  refine ⟨S.card, fun s => RestrictedUq.specializationHom k ζ (g (e s) * f' (e s)),
    fun s => RestrictedUq.ofLusztigForm R k ζ (X (e s)),
    fun s => RestrictedUq.ofLusztigForm R k ζ (Y (e s)), ?_, fun s => ?_⟩
  · refine hΘν.trans ((RestrictedUq.sum_ofLusztigForm_tmul_congr x₁ y₁
      (fun s => (g (e s) * f' (e s)) • X (e s)) (fun s => Y (e s))
      (fun s => (hxy s).1) (fun s => (hxy s).2.2.1)
      (fun s => Subalgebra.smul_mem _ (Uq.sigma_chevalleyHom_mem_lusztigFormNeg (M _).2) _)
      (fun s => Uq.sigma_mem_lusztigFormPos (M _).2) ?_).trans
      (Finset.sum_congr rfl fun s _ => by
        rw [RestrictedUq.ofLusztigForm_smul, TensorProduct.smul_tmul']))
    rw [← hsum, Uq.quasiFamily_multisetRoot, Uq.quasiR_eq_sum_pbwFiber hC hq hw, map_smul,
      map_sum, Finset.smul_sum, ← Finset.sum_coe_sort, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, Algebra.TensorProduct.comm_tmul]
    change (-1 : RatFunc ℚ) ^ l.card • ((Uq.pbwNorm q C w (e s))⁻¹ •
        (Uq.sigma (RatFunc ℚ) q R (Uq.chevalleyHom (RatFunc ℚ) q R (D (e s))) ⊗ₜ[RatFunc ℚ]
          Uq.sigma (RatFunc ℚ) q R (D (e s)))) =
      (((-1 : RatFunc ℚ) ^ l.card * ((Uq.pbwNorm q C w (e s))⁻¹ * f (e s)) *
          (f' (e s) : RatFunc ℚ)) • Uq.sigma (RatFunc ℚ) q R
          (Uq.chevalleyHom (RatFunc ℚ) q R (M (e s)).1)) ⊗ₜ[RatFunc ℚ]
        Uq.sigma (RatFunc ℚ) q R (M (e s)).1
    rw [hf', hD, map_smul, map_smul, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  set m := (e s : Fin w.length → ℕ) with hm
  obtain ⟨r, hr⟩ : ∃ r, m r ≠ 0 := by
    by_contra h
    push Not at h
    have hfib : ∑ r, m r • C.wordRoot w r = Uq.multisetRoot C l :=
      (Uq.mem_pbwFiber hw.1).mp (e s).2
    simp only [h, zero_smul, Finset.sum_const_zero] at hfib
    exact hν hfib.symm
  by_cases hbig : ∃ r, ℓ ≤ m r
  · obtain ⟨r, hrl⟩ := hbig
    refine Or.inl ?_
    change RestrictedUq.specializationHom k ζ (g m * f' m) = 0
    rw [map_mul, map_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ r) ?_)
    rw [map_qFactorial, map_pow, RestrictedUq.map_specializationHom_laurentUnit]
    have hzero : qFactorial (ζ ^ C.d (w.get r)) ℓ = 0 := by
      refine qFactorial_eq_zero_of_pow_eq_one _ ℓ (by omega) (hprim _).pow_eq_one fun h2 => ?_
      have := Nat.le_of_dvd two_pos ((hprim _).dvd_of_pow_eq_one 2 h2)
      obtain ⟨t, ht⟩ := hodd
      omega
    rw [qFactorial] at hzero ⊢
    obtain ⟨t, ht, hzero⟩ := Finset.prod_eq_zero_iff.1 hzero
    exact Finset.prod_eq_zero (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 ht) hrl))
      hzero
  push Not at hbig
  have hrd : ¬ ℓ ∣ m r := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr) (hbig r)
  refine Or.inr ⟨fun hF => ?_, fun hE => ?_⟩
  · exact MulOpposite.op_injective ((eq_zero_of_pbwDividedE
      (antiReading ψ (Uq.sigma (RatFunc ℚ) q R ∘ₗ (Uq.chevalleyHom (RatFunc ℚ) q R).toLinearMap)
        (by simp) (fun a b => by simp [Uq.sigma_mul]) hX)
      (antiReading_smul ψ _ _ _ _)
      (fun i n hn => (congrArg (fun u => MulOpposite.op (ψ (RestrictedUq.ofLusztigForm R k ζ u)))
        (Subtype.ext (show Uq.sigma (RatFunc ℚ) q R (Uq.chevalleyHom (RatFunc ℚ) q R
          (dividedPowerB (q ^ C.d i) (Uq.E (RatFunc ℚ) q R i) n)) = _ by
          rw [map_dividedPower, Uq.chevalleyHom_E, Uq.sigma_dividedPower, Uq.sigma_F]) :
          (⟨_, _⟩ : Uq.lusztigForm ℤ ℚ R) = ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩)).trans
        ((congrArg MulOpposite.op (hF i n hn)).trans MulOpposite.op_zero))
      hC hw m hrd (M m) rfl).trans MulOpposite.op_zero.symm)
  · exact MulOpposite.op_injective ((eq_zero_of_pbwDividedE
      (antiReading ψ (Uq.sigma (RatFunc ℚ) q R) (Uq.sigma_one) Uq.sigma_mul hY)
      (antiReading_smul ψ _ _ _ _)
      (fun i n hn => (congrArg (fun u => MulOpposite.op (ψ (RestrictedUq.ofLusztigForm R k ζ u)))
        (Subtype.ext (show Uq.sigma (RatFunc ℚ) q R
          (dividedPowerB (q ^ C.d i) (Uq.E (RatFunc ℚ) q R i) n) = _ by
          rw [Uq.sigma_dividedPower, Uq.sigma_E]) :
          (⟨_, _⟩ : Uq.lusztigForm ℤ ℚ R) = ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩)).trans
        ((congrArg MulOpposite.op (hE i n hn)).trans MulOpposite.op_zero))
      hC hw m hrd (M m) rfl).trans MulOpposite.op_zero.symm)

/-- A component of positive degree of the quasi-R-matrix vanishes when its first leg is read
through a map that kills the `F_i^(n)`, `ℓ ∤ n`. -/
theorem isQuasiRMatrix_map_left_eq_zero (hψ : ∀ i (n : ℕ), ¬ ℓ ∣ n →
      ψ (RestrictedUq.F _ k ζ i n) = 0) {B : Type*} [Ring B] [Algebra k B]
    (χ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] B)
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
      RestrictedUq (RootDatum.rootLattice C) k ζ}
    (hΘ : RestrictedUq.IsQuasiRMatrix C k ζ Θ) {ν : I →₀ ℤ} (hν : ν ≠ 0) :
    Algebra.TensorProduct.map ψ χ (Θ ν) = 0 := by
  obtain ⟨n, a, x, y, h, hs⟩ := exists_sum_isQuasiRMatrix_eq ψ hC hl hodd hprim hΘ hν
  rw [h, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul]
  rcases hs s with h0 | h0
  · rw [h0, zero_smul]
  · rw [h0.1 hψ, TensorProduct.zero_tmul, smul_zero]

/-- A component of positive degree of the quasi-R-matrix vanishes when its second leg is read
through a map that kills the `E_i^(n)`, `ℓ ∤ n`. -/
theorem isQuasiRMatrix_map_right_eq_zero (hψ : ∀ i (n : ℕ), ¬ ℓ ∣ n →
      ψ (RestrictedUq.E _ k ζ i n) = 0) {B : Type*} [Ring B] [Algebra k B]
    (χ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] B)
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
      RestrictedUq (RootDatum.rootLattice C) k ζ}
    (hΘ : RestrictedUq.IsQuasiRMatrix C k ζ Θ) {ν : I →₀ ℤ} (hν : ν ≠ 0) :
    Algebra.TensorProduct.map χ ψ (Θ ν) = 0 := by
  obtain ⟨n, a, x, y, h, hs⟩ := exists_sum_isQuasiRMatrix_eq ψ hC hl hodd hprim hΘ hν
  rw [h, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul]
  rcases hs s with h0 | h0
  · rw [h0, zero_smul]
  · rw [h0.2 hψ, TensorProduct.tmul_zero, smul_zero]

end Main

end ChainFactorization

end

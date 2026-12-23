/-
The standard representation of the special linear group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearKilling
import Canon.Lemmas.FurtherProofs.BasicBundle.Reductive
import Canon.Lemmas.FurtherProofs.BundleQuotient.AlgebraicBlocks
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BlockSemistable
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The standard representation of the special linear group

The group `SL_n` is reductive. Its standard representation is faithful of determinant one, and
together with its dual it is a representation in two irreducible blocks.

## Main results

* `FurtherNotions.SemistableBundles.isReductive`.
* `FurtherNotions.SemistableBundles.isIrreducible_blocks`.
-/

noncomputable section

open HopfAlgebra SpecialLinearFunctions Matrix BundleQuotient
open scoped TensorProduct

namespace FurtherNotions.SemistableBundles

/-- The functions on `SL_n` form a domain: they embed in the polynomials in the entries of a matrix
with the determinant inverted. -/
theorem isDomain_functions (n : ℕ) : IsDomain (SpecialLinearFunctions ℂ (n + 1)) := by
  let X := Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) ℂ
  let L := Localization.Away X.det
  have : IsDomain L := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Matrix.det_mvPolynomialX_ne_zero _ ℂ))
  let ι := IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) L
  let N := (ι.mapMatrix X).updateRow 0 ((IsLocalization.Away.invSelf X.det : L) • ι.mapMatrix X 0)
  have hN : N.det = 1 := by
    rw [det_updateRow_smul, updateRow_eq_self, ← AlgHom.map_det, mul_comm]
    exact IsLocalization.Away.mul_invSelf X.det
  let e : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ →ₐ[ℂ] SpecialLinearFunctions ℂ (n + 1) :=
    MvPolynomial.aeval fun p ↦ entry ℂ (n + 1) p.1 p.2
  have he : e.mapMatrix X = generic ℂ (n + 1) := by
    ext i j
    simp [e, X, generic]
  have hdet : e X.det = 1 := by rw [AlgHom.map_det, he, det_generic]
  let ev : L →ₐ[ℂ] SpecialLinearFunctions ℂ (n + 1) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers X.det) (f := e) fun y ↦ by
      obtain ⟨i, hi⟩ := y.2
      rw [← hi, map_pow, hdet, one_pow]
      exact isUnit_one
  have hev (x) : ev (ι x) = e x := IsLocalization.lift_eq _ x
  have hinv : ev (IsLocalization.Away.invSelf X.det) = 1 := by
    have h := congrArg ev (IsLocalization.Away.mul_invSelf (S := L) X.det)
    rwa [map_mul, map_one, show ev (algebraMap _ L X.det) = 1 from (hev _).trans hdet,
      one_mul] at h
  have key : ev.comp (lift N hN) = AlgHom.id ℂ _ := algHom_ext fun i j ↦ by
    rw [AlgHom.comp_apply, lift_entry]
    have h (i j) : ev (ι.mapMatrix X i j) = entry ℂ (n + 1) i j :=
      (hev _).trans (congrFun (congrFun he i) j)
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [N, updateRow_self, Pi.smul_apply, smul_eq_mul, map_mul, hinv, one_mul, h]
      rfl
    · simp only [N, updateRow_ne hi, h]
      rfl
  exact Function.LeftInverse.injective (g := ev) (DFunLike.congr_fun key) |>.isDomain
    (lift N hN).toRingHom

/-- The entries generate the functions. -/
theorem adjoin_entry (n : ℕ) : Algebra.adjoin ℂ
    (Set.range fun p : Fin n × Fin n ↦ entry ℂ n p.1 p.2) = ⊤ := by
  have h : Function.Surjective (SpecialLinearFunctions.mk ℂ n) := Ideal.Quotient.mkₐ_surjective ℂ _
  rw [← (AlgHom.range_eq_top _).2 h, ← Algebra.map_top, ← MvPolynomial.adjoin_range_X,
    AlgHom.map_adjoin, ← Set.range_comp]
  rfl

/-- The entries are the coefficients of a comodule. -/
theorem isComatrix_entry (n : ℕ) : FDComod.IsComatrix (k := ℂ) (entry ℂ n) :=
  ⟨fun i j ↦ comulAlg_entry ℂ n i j, fun i j ↦ (counitAlg_entry ℂ n i j).trans (by
    rw [Matrix.one_apply])⟩

/-- The standard representation of `SL_n`. -/
abbrev standard (n : ℕ) : FDComod ℂ (SpecialLinearFunctions ℂ n) :=
  FDComod.ofMatrix (entry ℂ n) (isComatrix_entry n)

/-- Its coefficients. -/
theorem coeff_standard {n : ℕ} (i j : Fin n) :
    FDComod.coeff (standard n) (Pi.basisFun ℂ (Fin n)) i j = entry ℂ n i j := by
  rw [FDComod.coeff, Pi.basisFun_apply, FDComod.ofMatrix_coact_single, map_sum,
    Finset.sum_eq_single i]
  · rw [FDComod.coordTensor_tmul]
    simp
  · intro l _ hl
    rw [FDComod.coordTensor_tmul]
    simp [hl.symm]
  · simp

/-- The coefficients of the dual of the standard representation generate the functions. -/
theorem adjoin_antipode_entry (n : ℕ) : Algebra.adjoin ℂ
    (Set.range fun p : Fin n × Fin n ↦ antipode ℂ (entry ℂ n p.2 p.1)) = ⊤ := by
  have h : Function.Surjective (antipodeAlgHom ℂ (SpecialLinearFunctions ℂ n)) := fun a ↦
    ⟨antipode ℂ a, (antipodeAlgHom_apply _ _ _).trans
      (RightComodule.antipode_antipode_of_commRing a)⟩
  rw [← (AlgHom.range_eq_top _).2 h, ← Algebra.map_top, ← adjoin_entry, AlgHom.map_adjoin,
    ← Set.range_comp, ← (Equiv.prodComm _ _).surjective.range_comp]
  rfl

/-- The coefficients of the dual of the standard representation and of the standard one. -/
def blockEntry (n : ℕ) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → SpecialLinearFunctions ℂ n
  | .inl i, .inl j => antipode ℂ (entry ℂ n j i)
  | .inr i, .inr j => entry ℂ n i j
  | _, _ => 0

/-- The two representations are dual. -/
theorem sum_blockEntry_mul_swap (n : ℕ) (p q : Fin n ⊕ Fin n) :
    ∑ l, blockEntry n p l * blockEntry n q l.swap = if q = p.swap then 1 else 0 := by
  have hc := isComatrix_entry n
  rw [Fintype.sum_sum_type]
  rcases p with i | i <;> rcases q with j | j
  · simp [blockEntry]
  · simpa [blockEntry, mul_comm] using hc.sum_mul_antipode j i
  · simpa [blockEntry, eq_comm] using hc.sum_mul_antipode i j
  · simp [blockEntry]

/-- The coefficients of the sum of the two representations. -/
theorem comul_blockEntry (n : ℕ) (p q : Fin n ⊕ Fin n) : Coalgebra.comul (R := ℂ)
    (blockEntry n p q) = ∑ l, blockEntry n p l ⊗ₜ[ℂ] blockEntry n l q := by
  have hc := isComatrix_entry n
  have hc' := hc.transpose_antipode
  rw [Fintype.sum_sum_type]
  rcases p with i | i <;> rcases q with j | j
  · simpa [blockEntry] using hc'.1 i j
  · simp [blockEntry]
  · simp [blockEntry]
  · simpa [blockEntry] using hc.1 i j

/-- The coefficients of the sum of the two representations at the unit. -/
theorem counit_blockEntry (n : ℕ) (p q : Fin n ⊕ Fin n) : Coalgebra.counit (R := ℂ)
    (blockEntry n p q) = if p = q then 1 else 0 := by
  have hc := isComatrix_entry n
  have hc' := hc.transpose_antipode
  rcases p with i | i <;> rcases q with j | j
  · simpa [blockEntry] using hc'.2 i j
  · simp [blockEntry]
  · simp [blockEntry]
  · simpa [blockEntry] using hc.2 i j

/-- The sum of the standard representation of `SL_n` and its dual. -/
def blocks (n : ℕ) : BlockRepresentation ℂ (SpecialLinearFunctions ℂ n) where
  n := n + n
  c i j := blockEntry n (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  σ := finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  block i := (finSumFinEquiv.symm i).elim (fun _ ↦ 0) fun _ ↦ 1
  isComatrix := ⟨fun i j ↦ (comul_blockEntry n _ _).trans (finSumFinEquiv.symm.sum_comp
      fun l ↦ blockEntry n _ l ⊗ₜ[ℂ] blockEntry n l _).symm,
    fun i j ↦ (counit_blockEntry n _ _).trans
      (if_congr finSumFinEquiv.symm.injective.eq_iff rfl rfl)⟩
  isSelfPairing i j := by
    have h : j = finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv) i ↔
        finSumFinEquiv.symm j = (finSumFinEquiv.symm i).swap := finSumFinEquiv.symm_apply_eq.symm
    rw [if_congr h rfl rfl, ← sum_blockEntry_mul_swap, ← finSumFinEquiv.symm.sum_comp]
    simp
  adjoin_eq_top := by
    refine eq_top_iff.2 ((adjoin_entry n).ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨(finSumFinEquiv (.inr i), finSumFinEquiv (.inr j)), ?_⟩
    simp only [Equiv.symm_apply_apply, blockEntry]
  eq_zero_of_block_ne i j hij := by
    rcases hi : finSumFinEquiv.symm i with a | a <;>
      rcases hj : finSumFinEquiv.symm j with b | b <;> rw [hi, hj] at hij
    exacts [(hij rfl).elim, rfl, rfl, (hij rfl).elim]

/-- The coordinates of the dual of the standard representation. -/
theorem block_inl (n : ℕ) (a : Fin n) : (blocks n).block (finSumFinEquiv (.inl a)) = 0 :=
  congrArg (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) (finSumFinEquiv.symm_apply_apply (Sum.inl a))

/-- The coordinates of the standard representation. -/
theorem block_inr (n : ℕ) (a : Fin n) : (blocks n).block (finSumFinEquiv (.inr a)) = 1 :=
  congrArg (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) (finSumFinEquiv.symm_apply_apply (Sum.inr a))

/-- The coefficients of the first block are those of the dual of the standard representation. -/
theorem exists_blockIndex (n : ℕ) : ∃ f : Fin n ≃
    Fin (Fintype.card {i // (blocks n).block i = 0}), ∀ i l,
      antipode ℂ (entry ℂ n l i) = (blocks n).blockCoeff 0 (f i) (f l) := by
  let φ (a : Fin n) : {i // (blocks n).block i = 0} := ⟨finSumFinEquiv (.inl a), block_inl n a⟩
  have hφ : φ.Bijective := by
    refine ⟨fun a b h ↦ Sum.inl_injective (finSumFinEquiv.injective (congrArg Subtype.val h)),
      fun ⟨i, hi⟩ ↦ ?_⟩
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i
    · exact ⟨a, rfl⟩
    · exact absurd ((block_inr n a).symm.trans hi) one_ne_zero
  refine ⟨(Equiv.ofBijective φ hφ).trans ((blocks n).blockIndex 0).symm, fun i l ↦ ?_⟩
  rw [BundleQuotient.BlockRepresentation.blockCoeff, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (congrArg₂ (blockEntry n) (finSumFinEquiv.symm_apply_apply (Sum.inl i))
    (finSumFinEquiv.symm_apply_apply (Sum.inl l))).symm

/-- The entries are linearly independent. -/
theorem linearIndependent_entry (n : ℕ) :
    LinearIndependent ℂ fun p : Fin n × Fin n ↦ entry ℂ n p.1 p.2 := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have h (N : Matrix (Fin n) (Fin n) ℂ) (hN : N.det = 1) :
      ∑ p : Fin n × Fin n, x p * N p.1 p.2 = 0 := by
    have := congrArg (lift (k := ℂ) N hN) hx
    simpa using this
  have h1 := h 1 det_one
  have hs (i j) : ∑ p : Fin n × Fin n, x p * Matrix.single i j (1 : ℂ) p.1 p.2 = x (i, j) := by
    rw [Fintype.sum_eq_single (i, j) fun p hp ↦ by
      rw [Matrix.single_apply, if_neg fun hp' ↦ hp (Prod.ext hp'.1.symm hp'.2.symm), mul_zero]]
    simp
  have hoff (i j) (hij : i ≠ j) : x (i, j) = 0 := by
    have := h (transvection i j 1) (det_transvection_of_ne i j hij 1)
    simpa only [transvection, Matrix.add_apply, mul_add, Finset.sum_add_distrib, h1, zero_add,
      hs] using this
  rintro ⟨i, j⟩
  by_cases hij : i = j
  · subst hij
    by_cases hj : ∃ j, i ≠ j
    · obtain ⟨j, hij⟩ := hj
      have := h (transvection i j 1 * transvection j i 1) (by
        rw [det_mul, det_transvection_of_ne i j hij, det_transvection_of_ne j i hij.symm, one_mul])
      have e : transvection i j (1 : ℂ) * transvection j i 1 =
          1 + Matrix.single j i 1 + Matrix.single i j 1 + Matrix.single i i 1 := by
        simp only [transvection, mul_add, add_mul, mul_one, one_mul, single_mul_single_same]
        abel
      simpa only [e, Matrix.add_apply, mul_add, Finset.sum_add_distrib, h1, zero_add, hs,
        hoff _ _ hij, hoff _ _ hij.symm] using this
    · push Not at hj
      rw [Fintype.sum_eq_single (i, i) fun p hp ↦
        (hp (Prod.ext (hj _).symm (hj _).symm)).elim] at h1
      simpa using h1
  · exact hoff i j hij

/-- The standard representation of `SL_n` and its dual are irreducible under the Lie algebra. -/
theorem isIrreducible_blocks (n : ℕ) : (blocks (n + 1)).IsIrreducible := by
  have := isDomain_functions n
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 1))) :=
    ComplexAlgebraicGroup.SpecialLinearLie.isKilling
  have hinv : Function.Injective (antipode ℂ (A := SpecialLinearFunctions ℂ (n + 1))) :=
    Function.LeftInverse.injective RightComodule.antipode_antipode_of_commRing
  have hl := linearIndependent_entry (n + 1)
  have hl' : LinearIndependent ℂ fun p : Fin (n + 1) × Fin (n + 1) ↦
      antipode ℂ (entry ℂ (n + 1) p.2 p.1) :=
    (hl.comp _ Prod.swap_injective).map' _ (LinearMap.ker_eq_bot.2 hinv)
  have key {b : ℕ} {s : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1)}
      (hs : ∀ i, (blocks (n + 1)).block i = b → ∃ a, finSumFinEquiv.symm i = s a)
      (h : LinearIndependent ℂ fun p : Fin (n + 1) × Fin (n + 1) ↦
        blockEntry (n + 1) (s p.1) (s p.2)) :
      LinearIndependent ℂ fun p : {i // (blocks (n + 1)).block i = b} ×
        {i // (blocks (n + 1)).block i = b} ↦ (blocks (n + 1)).c p.1 p.2 := by
    choose φ hφ using hs
    have hφ' : Function.Injective fun i : {i // (blocks (n + 1)).block i = b} ↦ φ i i.2 :=
      fun i j hij ↦ Subtype.ext (finSumFinEquiv.symm.injective
        ((hφ i i.2).trans ((congrArg s hij).trans (hφ j j.2).symm)))
    convert! h.comp _ (hφ'.prodMap hφ') using 1
    exact funext fun p ↦ congrArg₂ (blockEntry (n + 1)) (hφ _ p.1.2) (hφ _ p.2.2)
  refine BlockRepresentation.isIrreducible_of_linearIndependent fun b ↦ ?_
  by_cases hb : b = 0
  · refine key (s := .inl) (fun i hi ↦ ?_) hl'
    rcases h : finSumFinEquiv.symm i with a | a
    · exact ⟨a, rfl⟩
    · exact absurd (hi.trans hb) (by simp [blocks, h])
  · refine key (s := .inr) (fun i hi ↦ ?_) hl
    rcases h : finSumFinEquiv.symm i with a | a
    · exact absurd (hi.symm.trans (by simp [blocks, h])) hb
    · exact ⟨a, rfl⟩

/-- The special linear group is reductive. -/
theorem isReductive (n : ℕ) : IsReductive ℂ (SpecialLinearFunctions ℂ (n + 1)) := by
  have := isDomain_functions n
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 1))) :=
    ComplexAlgebraicGroup.SpecialLinearLie.isKilling
  exact isReductive_of_isKilling

end FurtherNotions.SemistableBundles

end

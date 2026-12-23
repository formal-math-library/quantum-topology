/-
The braiding of a dual module is the transposed braiding of the other part of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.DualModule
import Canon.Lemmas.QuantumInvariant.BraidingTwoModules
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixBraiding
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The braiding of the dual module

Let `W` be a module of the quantum group of the other part of the library with a basis of weight vectors and
`R` the action of its R-matrix on `W ⊗ W`. On a sum of highest weight modules the braiding of
this library is determined by commuting with the lowering operators and by its values on `z ⊗ y`
with `y` singular, and the transpose of the matrix of `R` followed by the exchange has both
properties in the dual module.

## Main statements

* `QuantumGroup.braiding_dualRep_eq`: the braiding of the dual module is that transpose.
-/

noncomputable section

open scoped Matrix Kronecker TensorProduct
open Canon (evalLaurent LusztigSpecialisation)
open Canon.LusztigSpecialisation

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  [CharZero K] (s : Kˣ) (hs : Function.Injective (evalLaurent (s ^ C.index)))
  {W : Type*} [AddCommGroup W] [Module K W]
  [Module (LusztigSpecialisation C.toOther (s ^ C.index)) W]
  [IsScalarTower K (LusztigSpecialisation C.toOther (s ^ C.index)) W]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι K W} {wt : ι → I → ℤ}

include hs in
/-- The parameter `v = s ^ D` is not a root of unity. -/
theorem pow_index_pow_ne_one_of_injective (n : ℕ) (hn : n ≠ 0) : (s ^ C.index) ^ n ≠ 1 :=
  fun h => hn (Int.ofNat_inj.1
    (Canon.zpow_injective_of_evalLaurent hs (a₁ := (n : ℤ)) (a₂ := 0) (by simpa using h)))

/-- The functional on `W` with the coordinates of a vector of the dual module. -/
private def functional (b : Module.Basis ι K W) (y : ι → K) : W →ₗ[K] K :=
  b.constr K y

/-- A coordinate at which a weight vector of the dual module is not zero has the opposite
weight. -/
theorem wt_eq_neg_of_isWeightVector
    (hb : ∀ a, b a ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) W (wt a))
    {μ : I → ℤ} {z : ι → K} (hz : IsWeightVector C s (dualRep C s hs b) μ z) {a : ι}
    (ha : z a ≠ 0) : wt a = -μ := by
  funext i
  have h := congrFun (hz i) a
  rw [dualRep_K_eq_diagonal C s hs hb, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  have e := Canon.zpow_injective_of_evalLaurent hs (Units.ext (mul_right_cancel₀ ha h))
  rw [Canon.CartanDatum.weightPairing_single, one_mul, CartanDatum.toOther_d, ← mul_neg] at e
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [Pi.neg_apply, ← mul_left_cancel₀ hd e, neg_neg]

/-- The functional of a singular vector of the dual module vanishes on the image of every
`E_i`. -/
private theorem functional_E_eq_zero
    (hb : ∀ a, b a ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) W (wt a))
    {y : ι → K} (hy : IsSingular C s (dualRep C s hs b) y) (i : I) (x : W) :
    functional b y (genericAction C.toOther hs W (Canon.QuantumGroup.E i) x) = 0 := by
  suffices h : functional b y ∘ₗ genericAction C.toOther hs W (Canon.QuantumGroup.E i) = 0 from
    LinearMap.congr_fun h x
  refine b.ext fun c => ?_
  have h := congrFun (hy i) c
  rw [dualRep_E, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    Module.End.mul_apply, genericAction_K_apply hs (hb c), map_smul, Finsupp.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
  rw [LinearMap.comp_apply, LinearMap.zero_apply, functional, Module.Basis.constr_apply_fintype]
  exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)

omit [CharZero K] in
/-- A list product of endomorphisms, each the identity or with values killed by a functional, is
the identity with all its factors or has values killed by the functional. -/
private theorem prod_eq_one_or_comp_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] K) :
    ∀ {l : List (Module.End K V)}, (∀ T ∈ l, T = 1 ∨ f ∘ₗ T = 0) →
      (∀ T ∈ l, T = 1) ∨ f ∘ₗ l.prod = 0
  | [], _ => Or.inl (by simp)
  | T :: l, h => by
    rcases h T List.mem_cons_self with rfl | hT
    · rcases prod_eq_one_or_comp_eq_zero f (fun S hS => h S (List.mem_cons_of_mem _ hS)) with
        hl | hl
      · exact Or.inl (List.forall_mem_cons.2 ⟨rfl, hl⟩)
      · exact Or.inr (by rw [List.prod_cons, one_mul, hl])
    · exact Or.inr (by rw [List.prod_cons, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hT,
        LinearMap.zero_comp])

/-- A monomial of positive degree in the root vectors has values killed by the functional of a
singular vector of the dual module. -/
private theorem functional_monomial_eq_zero
    (hb : ∀ a, b a ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) W (wt a))
    {y : ι → K} (hy : IsSingular C s (dualRep C s hs b) y)
    (hD : C.toOther.IsFiniteType) {w : List I} (hw : C.toOther.IsReducedWord w)
    {m : Fin w.length → ℕ} (hm : m ≠ 0) (x : W) :
    functional b y (genericAction C.toOther hs W
      (Canon.QuantumGroup.rMatrixMonomialE C.toOther.rootLattice Canon.qVar w m) x) = 0 := by
  set f := functional b y
  have hroot : ∀ r, f ∘ₗ genericAction C.toOther hs W
      (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice Canon.qVar w r) = 0 := by
    intro r
    obtain ⟨B⟩ := Canon.QuantumGroup.nonempty_wordBasis (k := RatFunc ℚ) (q := Canon.qVar)
      Canon.NegativeHalf.qVar_pow_ne_one hD hw
    rw [← B.posHom_vec]
    have hd := B.mem_degree r
    generalize B.vec r = e at hd
    induction hd using Submodule.span_induction with
    | mem e he =>
      obtain ⟨u, hu, rfl⟩ := he
      rcases u with _ | ⟨l, u⟩
      · exact absurd hu.symm
          (by simpa using Canon.CartanDatum.wordRoot_ne_zero (D := C.toOther) w r)
      · exact LinearMap.ext fun v => by simp [f, functional_E_eq_zero C s hs hb hy]
    | zero => simp
    | add p q _ _ hp hq => rw [map_add, map_add, LinearMap.comp_add, hp, hq, add_zero]
    | smul c p _ hp => rw [map_smul, genericAction_smul, LinearMap.comp_smul, hp, smul_zero]
  rw [Canon.QuantumGroup.rMatrixMonomialE, genericAction_prod_ofFn_smul, LinearMap.smul_apply,
    map_smul]
  set l := List.ofFn fun r => genericAction C.toOther hs W
    (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice Canon.qVar w r) ^ m r with hl
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  rcases prod_eq_one_or_comp_eq_zero f (l := l) fun T hT => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hT
      rcases Nat.eq_zero_or_eq_succ_pred (m t) with ht | ht
      · exact Or.inl (by rw [ht, pow_zero])
      · exact Or.inr (by rw [ht, pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
          hroot t, LinearMap.zero_comp]) with h | h
  · have hone := h _ (List.mem_ofFn.2 ⟨r, rfl⟩)
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hr
    have hf : f = 0 := by
      rw [← LinearMap.comp_id f, ← Module.End.one_eq_id, ← hone, he, pow_succ',
        Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hroot r, LinearMap.zero_comp]
    simp [hf]
  · rw [← LinearMap.comp_apply, h, LinearMap.zero_apply, smul_zero]

/-- **The braiding of the dual module.** It is the transpose of the matrix of the R-matrix of the
other part of the library followed by the exchange of the factors. Here `t ^ L = s ^ D` for the denominator
`L` of the form. -/
theorem braiding_dualRep_eq
    (hb : ∀ a, b a ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) W (wt a))
    {col : ι → I → ℤ}
    (hcol : QuantumInvariant.IsLinkValue.IsHighestWeightSum C s (dualRep C s hs b) col)
    {w : List I} (hw : C.IsLongestWord w) (hd : ∃ i, C.d i = 1) {t : Kˣ}
    (ht : t = s ^ (C.index / C.toOther.weightDenominator)) {word : List I}
    {R : W ⊗[K] W →ₗ[K] W ⊗[K] W}
    (hR : IsRMatrixAction C.toOther (s ^ C.index) t word W W R) :
    braiding C s (dualRep C s hs b) (dualRep C s hs b) w =
      (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)
        ((TensorProduct.comm K W W).toLinearMap ∘ₗ R))ᵀ := by
  have : FiniteDimensional K W := Module.Finite.of_basis b
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw
  have hD := C.isFiniteType_toOther hC
  set ρ := dualRep C s hs b
  set B := b.tensorProduct b
  set T : Module.End K (W ⊗[K] W) := (TensorProduct.comm K W W).toLinearMap ∘ₗ R with hT
  have hq := pow_index_pow_ne_one_of_injective C s hs
  have hsup := iSup_weightVectors_dualRep C s hs hb
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq hsup hw
  obtain ⟨hTF, hTK⟩ := hR.commute_square hs hD
  refine eq_of_mul_tensorF_of_mulVec C s ρ ρ hq hsup col hcol hbr.2.1 (fun i => ?_)
    fun κ ν z y hz hy hys => ?_
  · have h : ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
        (1 : Matrix ι ι K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
        -(LinearMap.toMatrix B B (squareK C.toOther hs W (Finsupp.single i 1) *
          squareF C.toOther hs W i))ᵀ := by
      have hsq : squareK C.toOther hs W (Finsupp.single i 1) * squareF C.toOther hs W i =
          TensorProduct.map
            (genericAction C.toOther hs W (Canon.QuantumGroup.K (Finsupp.single i 1)) *
              genericAction C.toOther hs W (Canon.QuantumGroup.F i))
            (genericAction C.toOther hs W (Canon.QuantumGroup.K (Finsupp.single i 1))) +
          TensorProduct.map 1
            (genericAction C.toOther hs W (Canon.QuantumGroup.K (Finsupp.single i 1)) *
              genericAction C.toOther hs W (Canon.QuantumGroup.F i)) := by
        refine TensorProduct.ext' fun x x' => ?_
        simp only [squareK, squareF, Module.End.mul_apply, LinearMap.add_apply, map_add,
          LinearMap.rTensor_tmul, TensorProduct.map_tmul, Module.End.one_apply]
        rw [← Module.End.mul_apply (genericAction C.toOther hs W (Canon.QuantumGroup.K _))
          (genericAction C.toOther hs W (Canon.QuantumGroup.K _)), ← map_mul,
          Canon.QuantumGroup.K_mul_K_neg, map_one, Module.End.one_apply]
      rw [hsq, map_add, TensorProduct.toMatrix_map, TensorProduct.toMatrix_map,
        Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
        Module.End.one_eq_id, LinearMap.toMatrix_id, Matrix.transpose_one, dualRep_F, dualRep_K,
        neg_neg, neg_add]
      ext ⟨p, q⟩ ⟨p', q'⟩
      simp [Matrix.kroneckerMap_apply]
    rw [h, mul_neg, neg_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
      ((hTK (Finsupp.single i 1)).mul_right (hTF i)).eq]
  rw [hbr.2.2.2 κ ν z y hz hy hys]
  funext ⟨p, q⟩
  set Φ : W ⊗[K] W →ₗ[K] K :=
    LinearMap.mul' K K ∘ₗ TensorProduct.map (functional b z) (functional b y) with hΦ
  have hΦB : ∀ u : W ⊗[K] W, ∑ pq : ι × ι, B.repr u pq * (z pq.1 * y pq.2) = Φ u := by
    intro u
    conv_rhs => rw [← B.sum_repr u]
    simp [hΦ, B, functional, Module.Basis.tensorProduct_apply']
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  rw [hΦB, Module.Basis.tensorProduct_apply', hΦ, LinearMap.comp_apply, hT, LinearMap.comp_apply]
  obtain ⟨-, hword, -, -, hterm⟩ := hR
  obtain ⟨hfin, hsum⟩ := hterm (wt p) (wt q) (b p) (hb p) (b q) (hb q)
  rw [hsum, ← LinearMap.comp_apply, ← LinearMap.comp_apply, map_finsum _ hfin,
    finsum_eq_single _ 0 fun m hm => ?_]
  · have hone : ∀ u : Canon.lusztigForm C.toOther, (u : Canon.GenericQuantumGroup C.toOther) = 1 →
        u = 1 := fun u h => Subtype.ext h
    rw [rMatrixTerm, hone (formMonomialE C.toOther word 0) (by simp),
      hone (formMonomialF C.toOther word 0) (by simp), map_one, one_smul, one_smul, map_smul]
    simp only [rMatrixCoefficient, monomialWeight, Pi.zero_apply, zero_nsmul,
      Finset.sum_const_zero, add_zero, sub_zero, zero_mul, Nat.zero_div, pow_zero,
      Canon.qFactorial_zero, one_mul, mul_one, Finset.prod_const_one, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply, functional, Module.Basis.constr_basis, smul_eq_mul]
    rcases eq_or_ne (y p * z q) 0 with h0 | h0
    · rw [h0, mul_zero, mul_comm (z q) (y p), h0, mul_zero]
    rw [mul_comm (z q) (y p), wt_eq_neg_of_isWeightVector C s hs hb hy (left_ne_zero_of_mul h0),
      wt_eq_neg_of_isWeightVector C s hs hb hz (right_ne_zero_of_mul h0), ht, ← zpow_mul,
      C.weightExponent_mul_index_div hC hd, C.scaledWeightForm_neg_left,
      C.scaledWeightForm_neg_right, neg_neg, C.scaledWeightForm_comm]
  · rw [rMatrixTerm, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      ← genericAction_coe hs (formMonomialE C.toOther word m) (b p), coe_formMonomialE,
      functional_monomial_eq_zero C s hs hb hys hD hword.1 hm, mul_zero, smul_zero]

end QuantumGroup

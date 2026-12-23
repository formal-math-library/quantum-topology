/-
The transposed module of a module of the quantum group of the other part of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.Antipode
import Canon.QuantumInvariant.LinkValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.ToGeneric
import Canon.Other.Proofs.Lemmas.QuantumGroup.VectorSquare

/-!
# The transposed module

Let `W` be a module with a basis over the quantum group of the other part of the library at the parameter
`v = s ^ D`, transcendental over `ℚ`. Transposing the matrices of the antipode gives a matrix
module of this library, the dual of `W`: a basis vector of weight `μ` gives one of weight `-μ`,
and a vector of least weight in a simple summand gives a highest weight vector.

## Main definitions and results

* `QuantumGroup.dualRep`: the matrix module.
* `QuantumGroup.iSup_weightVectors_dualRep`: it is the sum of its weight spaces.
* `QuantumGroup.isHighestWeightSum_dualRep`: when `W` is a sum of simple modules, it is a sum of
  highest weight modules of this library.
-/

noncomputable section

open scoped Matrix
open Canon (evalLaurent LusztigSpecialisation)
open Canon.LusztigSpecialisation

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  [CharZero K] (s : Kˣ) (hs : Function.Injective (evalLaurent (s ^ C.index)))
  {W : Type*} [AddCommGroup W] [Module K W]
  [Module (LusztigSpecialisation C.toOther (s ^ C.index)) W]
  [IsScalarTower K (LusztigSpecialisation C.toOther (s ^ C.index)) W]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K W)

/-- An element of the quantum group acting on a module of the other part of the library through the antipode,
as a linear map. -/
def dualAction :
    Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₗ[K] Module.End K W :=
  (Algebra.lsmul K K W).toLinearMap ∘ₗ (fieldHom C.toOther hs).toLinearMap ∘ₗ
    Uq.antiOther C (s ^ C.index)

/-- The action through the antipode reverses products. -/
theorem dualAction_mul (x y : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    dualAction C s hs (W := W) (x * y) =
      dualAction C s hs (W := W) y * dualAction C s hs x := by
  simp [dualAction, Uq.antiOther_mul]

/-- The dual module: the transposed matrices of the action through the antipode. -/
def dualRep : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K :=
  AlgHom.ofLinearMap
    ((Matrix.transposeLinearEquiv ι ι K K).toLinearMap ∘ₗ (LinearMap.toMatrix b b).toLinearMap ∘ₗ
      dualAction C s hs)
    (by simp [dualAction, Module.End.one_eq_id])
    (fun x y => by simp [dualAction_mul, LinearMap.toMatrix_mul])

/-- The matrix of an element in the dual module. -/
theorem dualRep_apply (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    dualRep C s hs b u = (LinearMap.toMatrix b b (dualAction C s hs u))ᵀ :=
  rfl

/-- The matrix of `E_i` in the dual module. -/
theorem dualRep_E (i : I) :
    dualRep C s hs b (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
      -(LinearMap.toMatrix b b
        (genericAction C.toOther hs W (Canon.QuantumGroup.E i) *
          genericAction C.toOther hs W (Canon.QuantumGroup.K (-Finsupp.single i 1))))ᵀ := by
  rw [dualRep_apply, dualAction, LinearMap.comp_apply, LinearMap.comp_apply, Uq.antiOther_E]
  simp only [map_neg, AlgHom.toLinearMap_apply, map_mul, fieldHom_E, fieldHom_K,
    Matrix.transpose_neg]
  rfl

/-- The matrix of `F_i` in the dual module. -/
theorem dualRep_F (i : I) :
    dualRep C s hs b (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
      -(LinearMap.toMatrix b b
        (genericAction C.toOther hs W (Canon.QuantumGroup.K (Finsupp.single i 1)) *
          genericAction C.toOther hs W (Canon.QuantumGroup.F i)))ᵀ := by
  rw [dualRep_apply, dualAction, LinearMap.comp_apply, LinearMap.comp_apply, Uq.antiOther_F]
  simp only [map_neg, AlgHom.toLinearMap_apply, map_mul, fieldHom_F, fieldHom_K,
    Matrix.transpose_neg]
  rfl

/-- The matrix of `K_γ` in the dual module. -/
theorem dualRep_K (γ : I →₀ ℤ) :
    dualRep C s hs b (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) =
      (LinearMap.toMatrix b b
        (genericAction C.toOther hs W (Canon.QuantumGroup.K (-γ))))ᵀ := by
  rw [dualRep_apply, dualAction, LinearMap.comp_apply, LinearMap.comp_apply, Uq.antiOther_K]
  simp only [AlgHom.toLinearMap_apply, fieldHom_K]
  rfl

variable {b} {wt : ι → I → ℤ}
  (hb : ∀ a, b a ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) W (wt a))

include hb

/-- In a basis of weight vectors `K_γ` is diagonal in the dual module. -/
theorem dualRep_K_eq_diagonal (γ : I →₀ ℤ) :
    dualRep C s hs b (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) =
      Matrix.diagonal fun a =>
        (((s ^ C.index) ^ (-C.toOther.weightPairing (wt a) γ) : Kˣ) : K) := by
  rw [dualRep_K]
  ext a c
  simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, genericAction_K_apply hs (hb a),
    map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Matrix.diagonal_apply, map_neg]

/-- A basis vector of the dual module has the opposite weight. -/
theorem isWeightVector_single (a : ι) :
    IsWeightVector C s (dualRep C s hs b) (-wt a) (Pi.single a 1) := by
  intro i
  rw [dualRep_K_eq_diagonal C s hs hb, Matrix.mulVec_single_one]
  ext c
  rcases eq_or_ne c a with rfl | h
  · simp
  · simp [h]

/-- The dual module is the sum of its weight spaces. -/
theorem iSup_weightVectors_dualRep :
    ⨆ μ, weightVectors C s (dualRep C s hs b) μ = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [Pi.basisFun_apply]
  exact Submodule.mem_iSup_of_mem (-wt a) (isWeightVector_single C s hs hb a)

omit [DecidableEq ι] in
/-- An entry of `E_i` on a basis of weight vectors raises the weight by the simple root. -/
theorem weight_of_repr_E_ne_zero {i : I} {a c : ι}
    (h : b.repr (genericAction C.toOther hs W (Canon.QuantumGroup.E i) (b c)) a ≠ 0) :
    wt a = wt c + C.toOther.weightLattice.rootHom (Finsupp.single i 1) := by
  have : FiniteDimensional K W := Module.Finite.of_basis b
  have hW : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) W := by
    refine eq_top_iff.2 (b.span_eq.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (hb x)
  refine eq_of_repr_ne_zero hs b hb (mem_weightSpace.1
    (genericAction_mem_weightSpace hs hW (fun j => ?_) (hb c))).1 h
  rw [Canon.QuantumGroup.K_mul_E, Canon.CartanDatum.weightLattice_rootHom_apply,
    Canon.QuantumGroup.rootLattice_exponent, Canon.QuantumGroup.rootLattice_exponent,
    Canon.CartanDatum.form_comm]

/-- A basis vector to which no `E_i` maps is singular in the dual module. -/
theorem isSingular_single {a : ι}
    (ha : ∀ i c, b.repr (genericAction C.toOther hs W (Canon.QuantumGroup.E i) (b c)) a = 0) :
    IsSingular C s (dualRep C s hs b) (Pi.single a 1) := by
  intro i
  rw [dualRep_E, Matrix.mulVec_single_one]
  funext c
  simp only [Matrix.col_apply, Matrix.neg_apply, Matrix.transpose_apply, Pi.zero_apply,
    neg_eq_zero, LinearMap.toMatrix_apply, Module.End.mul_apply,
    genericAction_K_apply hs (hb c), map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero]
  exact Or.inr (ha i c)

open QuantumInvariant.IsLinkValue in
/-- The dual module of a sum of simple modules is a sum of highest weight modules: `col` names
the summands, the summand of colour `μ` has a basis vector of weight `-μ` to which no `E_i`
maps, the summands are stable, and each vector that is not zero generates its summand. -/
theorem isHighestWeightSum_dualRep {col : ι → I → ℤ}
    (hblock : ∀ (x : LusztigSpecialisation C.toOther (s ^ C.index)) a c,
      col a ≠ col c → b.repr (x • b c) a = 0)
    (hlow : ∀ a, ∃ a', col a' = col a ∧ wt a' = -col a ∧
      ∀ i c, b.repr (genericAction C.toOther hs W (Canon.QuantumGroup.E i) (b c)) a' = 0)
    (hsimple : ∀ (a : ι) (v : W), v ≠ 0 → (∀ c, col c ≠ col a → b.repr v c = 0) →
      ∀ c, col c = col a → ∃ x : LusztigSpecialisation C.toOther (s ^ C.index), x • v = b c) :
    IsHighestWeightSum C s (dualRep C s hs b) col := by
  have hentry : ∀ (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) a c,
      dualRep C s hs b u a c =
        b.repr (fieldHom C.toOther hs (Uq.antiOther C (s ^ C.index) u) • b a) c := fun u a c => by
    rw [dualRep_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
    rfl
  refine ⟨fun u a c h => by rw [hentry]; exact hblock _ _ _ (Ne.symm h), fun a => ⟨?_, ?_⟩⟩
  · obtain ⟨a', hcol, hwt, ha'⟩ := hlow a
    refine ⟨Pi.single a' 1, by simp, fun c hc => ?_, ?_, isSingular_single C s hs hb ha'⟩
    · rw [Pi.single_apply, if_neg]
      rintro rfl
      exact hc hcol
    · simpa [hwt] using isWeightVector_single C s hs hb a'
  intro y hy hy0 t ht
  set M : Submodule K (ι → K) :=
    LinearMap.range ((Matrix.mulVecBilin K K).flip y ∘ₗ (dualRep C s hs b).toLinearMap) with hM
  by_contra hnot
  obtain ⟨φ, hφt, hφM⟩ := Submodule.exists_le_ker_of_notMem (p := M) (v := t) fun h => by
    obtain ⟨u, hu⟩ := h
    exact hnot ⟨u, hu⟩
  -- the functional `φ` gives a vector of the summand, on whose orbit `y` vanishes
  classical
  set v : W := ∑ c, (if col c = col a then φ (Pi.single c 1) else 0) • b c with hv
  have hvc : ∀ c, b.repr v c = if col c = col a then φ (Pi.single c 1) else 0 := fun c => by
    rw [hv, b.repr_sum_self]
  have hexp : ∀ (x : LusztigSpecialisation C.toOther (s ^ C.index)) c, b.repr (x • v) c =
      ∑ d, (if col d = col a then φ (Pi.single d 1) else 0) * b.repr (x • b d) c := fun x c => by
    rw [hv, Finset.smul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hkill : ∀ u, ∑ c, y c * b.repr
      (fieldHom C.toOther hs (Uq.antiOther C (s ^ C.index) u) • v) c = 0 := by
    intro u
    have h0 : φ ((dualRep C s hs b u).mulVec y) = 0 := hφM ⟨u, rfl⟩
    rw [← Finset.univ_sum_single ((dualRep C s hs b u).mulVec y), map_sum] at h0
    rw [← h0]
    simp only [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_one ((dualRep C s hs b u).mulVec y d), ← smul_eq_mul, Pi.single_smul', φ.map_smul,
      smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hentry]
    by_cases hd : col d = col a
    · rw [if_pos hd]; ring
    · by_cases hc : col c = col a
      · rw [hentry, hblock _ _ _ (fun h => hd (h ▸ hc))]; simp
      · rw [hy0 c hc]; simp
  have hv0 : v ≠ 0 := fun h => hφt <| by
    rw [← Finset.univ_sum_single t, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : col c = col a
    · have e := hvc c
      rw [h, map_zero, Finsupp.zero_apply, if_pos hc] at e
      rw [← mul_one (t c), ← smul_eq_mul, Pi.single_smul', map_smul, ← e, smul_zero]
    · rw [ht c hc, Pi.single_zero, map_zero]
  refine hy (funext fun c => ?_)
  by_cases hc : col c = col a
  · obtain ⟨x, hx⟩ := hsimple a v hv0 (fun d hd => by rw [hvc, if_neg hd]) c hc
    obtain ⟨z, rfl⟩ := fieldHom_surjective hs x
    obtain ⟨u, rfl⟩ := Uq.antiOther_surjective C (s ^ C.index) z
    simpa [hx, Finsupp.single_apply] using hkill u
  · exact hy0 c hc

end QuantumGroup

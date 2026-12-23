import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.Syzygies
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.Twist

/-!
# The restriction to a point does not depend on the coefficients

The restriction of DG modules from the derived zero locus of `f_j` to a point `z` is made from
polynomials `g_ji` with `f_j = ∑ g_ji (x_i - z_i)`. For two choices of these polynomials the Koszul
duals of the restrictions are isomorphic, naturally in the module.
-/

universe u v w

open TensorProduct AlgebraicGeometry.QuasiSmooth

namespace ComplementaryLemmas.KoszulDuality

section Contraction

variable (k : Type*) [CommRing k] {σ : Type*}

/-- The contraction with the `i`-th coordinate. -/
noncomputable def contract (i : σ) : ExteriorAlgebra k (σ → k) →ₗ[k] ExteriorAlgebra k (σ → k) :=
  CliffordAlgebra.contractLeft (LinearMap.proj i)

variable {k}

/-- Contraction twice with the same coordinate is zero. -/
theorem contract_self (i : σ) (s : ExteriorAlgebra k (σ → k)) : contract k i (contract k i s) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ s

/-- Contractions anticommute. -/
theorem contract_comm (i l : σ) (s : ExteriorAlgebra k (σ → k)) :
    contract k i (contract k l s) = -contract k l (contract k i s) :=
  CliffordAlgebra.contractLeft_comm _ _ s

/-- Contracting with the same coordinate again after another one gives zero. -/
theorem contract_contract_self (i l : σ) (s : ExteriorAlgebra k (σ → k)) :
    contract k i (contract k l (contract k i s)) = 0 := by
  rw [contract_comm, contract_self, map_zero, neg_zero]

/-- Contractions anticommute with the parity automorphism. -/
theorem contract_involute (i : σ) (s : ExteriorAlgebra k (σ → k)) :
    contract k i (CliffordAlgebra.involute s) = -CliffordAlgebra.involute (contract k i s) :=
  contractLeft_involute _ s

/-- Contraction is a derivation up to sign. -/
theorem contract_ι_mul [Fintype σ] [DecidableEq σ] (i l : σ) (s : ExteriorAlgebra k (σ → k)) :
    contract k i (ExteriorAlgebra.ι k (Pi.basisFun k σ l) * s) =
      (if i = l then s else 0) - ExteriorAlgebra.ι k (Pi.basisFun k σ l) * contract k i s := by
  rw [contract, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, LinearMap.proj_apply,
    Pi.basisFun_apply, Pi.single_apply]
  simp only [ite_smul, one_smul, zero_smul]

end Contraction

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype σ] [Fintype τ] [DecidableEq σ]
  [DecidableEq τ] {f : τ → MvPolynomial σ k} (P : RelativePointRestriction f) {M : Type w}
  [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M]
  (A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M)

omit [DecidableEq σ] [DecidableEq τ] in
/-- The action of a generator on the restriction to a point. -/
theorem act_restrict_tmul (l : τ) (s : ExteriorAlgebra k (σ → k)) (m : M) :
    (A.restrict P).act (ExteriorAlgebra.ι k (Pi.basisFun k τ l)) (s ⊗ₜ m) =
      CliffordAlgebra.involute s ⊗ₜ A.act (ExteriorAlgebra.ι _ fun j =>
        MvPolynomial.C (Pi.basisFun k τ l j)) m - ∑ i, contract k i s ⊗ₜ (P.coeff l i • m) := by
  classical
  rw [KoszulModule.restrict, ExteriorAlgebra.lift_ι_apply, KoszulModule.restrictAct_tmul,
    sub_right_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj])
    fun hl => absurd (Finset.mem_univ l) hl]
  simp [contract]

/-- The coefficients of the `j`-th function changed by a relation between two coordinates. -/
noncomputable def elementaryChange (j : τ) (a b : σ) (r : MvPolynomial σ k) :
    RelativePointRestriction f where
  point := P.point
  coeff := P.coeff + Pi.single j
    (r • elementarySyzygy (fun i => MvPolynomial.X i - MvPolynomial.C (P.point i)) a b)
  sum_coeff l := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, P.sum_coeff, add_eq_left]
    by_cases hl : l = j
    · subst hl
      simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        sum_elementarySyzygy_mul, mul_zero]
    · simp [Pi.single_eq_of_ne hl]

/-- The double contraction with two coordinates, times a polynomial. -/
noncomputable def doubleContract (a b : σ) (r : MvPolynomial σ k) :
    ExteriorAlgebra k (σ → k) ⊗[k] M →ₗ[k] ExteriorAlgebra k (σ → k) ⊗[k] M :=
  TensorProduct.map (contract k b ∘ₗ contract k a) (Algebra.lsmul k k M r)

omit [Fintype σ] [DecidableEq σ] in
/-- The double contraction of a pure tensor. -/
theorem doubleContract_tmul (a b : σ) (r : MvPolynomial σ k) (s : ExteriorAlgebra k (σ → k))
    (m : M) : doubleContract a b r (s ⊗ₜ m) = contract k b (contract k a s) ⊗ₜ (r • m) :=
  rfl

/-- Adding an elementary relation to the coefficients changes the action on the restriction by the
commutator of the differential with a double contraction. -/
theorem isTwist_doubleContract (j : τ) (a b : σ) (r : MvPolynomial σ k) :
    IsTwist (Pi.basisFun k τ) (A.restrict P) (A.restrict (elementaryChange P j a b r)) j
      (doubleContract a b r) where
  grade_eq := rfl
  d_eq := rfl
  act_eq l := by
    refine TensorProduct.ext' fun s m => ?_
    rw [LinearMap.add_apply, act_restrict_tmul, act_restrict_tmul, sub_add, sub_right_inj]
    simp only [elementaryChange, Pi.add_apply, add_smul, tmul_add, Finset.sum_add_distrib]
    rw [sub_eq_add_neg, add_right_inj]
    by_cases hl : l = j
    · subst hl
      have h₁ (t : σ → MvPolynomial σ k) : ∑ i, contract k i s ⊗ₜ[k]
          ((r • elementarySyzygy t a b) i • m) =
          contract k a s ⊗ₜ (r • t b • m) - contract k b s ⊗ₜ (r • t a • m) := by
        simp only [elementarySyzygy, Pi.smul_apply, Pi.sub_apply, smul_assoc, sub_smul, smul_sub,
          tmul_sub, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul, smul_ite,
          smul_zero, tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have h₂ (i : σ) : (MvPolynomial.X i - MvPolynomial.C (P.point i)) • r • m =
        r • (MvPolynomial.X i - MvPolynomial.C (P.point i)) • m := smul_comm _ _ _
      rw [if_pos rfl, Pi.single_eq_same, h₁]
      simp only [KoszulModule.restrict, LinearMap.sub_apply, LinearMap.comp_apply,
        KoszulModule.restrictD_tmul, doubleContract_tmul, map_add, map_sum, contract_involute,
        map_neg, neg_neg, contract_ι_mul, map_sub, map_smul, h₂, apply_ite (contract k b), map_zero,
        sub_tmul, ite_tmul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      abel
    · rw [Pi.single_eq_of_ne hl, if_neg hl]
      simp
  act_comp l := by
    refine TensorProduct.ext' fun s m => ?_
    simp only [LinearMap.comp_apply, act_restrict_tmul, doubleContract_tmul, map_sub, map_sum,
      contract_involute, map_neg, neg_neg, map_smul, sub_right_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [contract_comm i b, contract_comm i a, map_neg, neg_neg, smul_smul, smul_smul, mul_comm]
  map_grade n := by
    rw [Submodule.map_le_iff_le_comap, KoszulModule.restrict, Submodule.span_le]
    rintro _ ⟨p, s, m, hs, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, doubleContract_tmul, contract, contract]
    obtain _ | _ | p := p
    · rw [contractLeft_eq_zero _ hs, map_zero, zero_tmul]
      exact zero_mem _
    · rw [contractLeft_eq_zero _ (contractLeft_mem _ hs), zero_tmul]
      exact zero_mem _
    · refine Submodule.subset_span ⟨p, _, _, contractLeft_mem _ (contractLeft_mem _ hs), ?_, rfl⟩
      convert Submodule.smul_mem _ r hm using 2
      push_cast
      ring
  comp_self := by
    refine TensorProduct.ext' fun s m => ?_
    rw [LinearMap.comp_apply, doubleContract_tmul, doubleContract_tmul, contract_comm a b,
      map_neg, contract_self, neg_zero, zero_tmul, LinearMap.zero_apply]
  comp_d_comp := by
    refine TensorProduct.ext' fun s m => ?_
    simp only [KoszulModule.restrict, LinearMap.comp_apply, doubleContract_tmul,
      KoszulModule.restrictD_tmul, map_add, map_sum, contract_involute, contract_ι_mul, apply_ite,
      contract_contract_self, contract_self, map_zero, neg_zero, zero_tmul, mul_zero,
      sub_zero, ite_self, Finset.sum_const_zero, add_zero, LinearMap.zero_apply]

/-- A natural isomorphism between the Koszul duals of the restrictions that two choices of
coefficients give. -/
structure FiberIso (P P' : RelativePointRestriction f) where
  /-- The isomorphism for one module. -/
  equiv {M : Type w} [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M]
    (A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M) :
    (SymmetricAlgebra k (Module.Dual k (τ → k)) ⊗[k] (ExteriorAlgebra k (σ → k) ⊗[k] M)) ≃ₗ[
      SymmetricAlgebra k (Module.Dual k (τ → k))]
    (SymmetricAlgebra k (Module.Dual k (τ → k)) ⊗[k] (ExteriorAlgebra k (σ → k) ⊗[k] M))
  map_grade {M : Type w} [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M]
    (A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M) (n : ℤ) :
    ((P.koszulFiber A).grade n).map ((equiv A).toLinearMap.restrictScalars k) =
      (P'.koszulFiber A).grade n
  comp_d {M : Type w} [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M]
    (A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M) :
    (equiv A).toLinearMap ∘ₗ (P.koszulFiber A).d = (P'.koszulFiber A).d ∘ₗ (equiv A).toLinearMap
  naturality {M M' : Type w} [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M] [AddCommGroup M'] [Module k M']
    [Module (MvPolynomial σ k) M'] [IsScalarTower k (MvPolynomial σ k) M']
    {A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M}
    {A' : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M'} (φ : A.Hom A') :
    (equiv A').toLinearMap ∘ₗ (P.koszulFiberMap φ).toLinearMap =
      (P'.koszulFiberMap φ).toLinearMap ∘ₗ (equiv A).toLinearMap

namespace FiberIso

omit [DecidableEq σ] [DecidableEq τ]

/-- The identity. -/
noncomputable def refl : FiberIso.{u, v, w} P P where
  equiv _ := LinearEquiv.refl _ _
  map_grade _ _ := Submodule.map_id _
  comp_d _ := rfl
  naturality _ := rfl

variable {P} {P' P'' : RelativePointRestriction f}

/-- The composite of two natural isomorphisms. -/
noncomputable def trans (e : FiberIso.{u, v, w} P P') (e' : FiberIso.{u, v, w} P' P'') :
    FiberIso.{u, v, w} P P'' where
  equiv A := (e.equiv A).trans (e'.equiv A)
  map_grade A n := by
    rw [← e'.map_grade, ← e.map_grade, ← Submodule.map_comp]
    rfl
  comp_d A := by
    rw [LinearEquiv.coe_trans, LinearMap.comp_assoc, e.comp_d, ← LinearMap.comp_assoc, e'.comp_d,
      LinearMap.comp_assoc]
  naturality φ := by
    rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.comp_assoc, e.naturality,
      ← LinearMap.comp_assoc, e'.naturality, LinearMap.comp_assoc]

end FiberIso

/-- An elementary change of the coefficients does not matter. -/
noncomputable def fiberIsoElementaryChange (j : τ) (a b : σ) (r : MvPolynomial σ k) :
    FiberIso.{u, v, w} P (elementaryChange P j a b r) where
  equiv A := (isTwist_doubleContract P A j a b r).equiv
  map_grade A := (isTwist_doubleContract P A j a b r).map_grade_equiv
  comp_d A := (isTwist_doubleContract P A j a b r).hom.comp_d
  naturality {M M' _ _ _ _ _ _ _ _ A A'} φ := by
    refine AlgebraTensorModule.ext fun s x => ?_
    have h : doubleContract a b r ((φ.toLinearMap.restrictScalars k).lTensor _ x) =
        (φ.toLinearMap.restrictScalars k).lTensor (ExteriorAlgebra k (σ → k))
          (doubleContract a b r x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s m => simp [doubleContract_tmul]
      | add x y hx hy => simp [hx, hy]
    have h₁ (P : RelativePointRestriction f) (s) (x : ExteriorAlgebra k (σ → k) ⊗[k] M) :
        (P.koszulFiberMap φ).toLinearMap (s ⊗ₜ x) =
          s ⊗ₜ (φ.toLinearMap.restrictScalars k).lTensor _ x := rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, h₁,
      IsTwist.equiv_tmul, IsTwist.equiv_tmul, h, map_add, h₁, h₁]

omit [DecidableEq σ] [DecidableEq τ] in
/-- **The Koszul dual of the restriction to a point depends on the point alone**: two choices of the
coefficients give naturally isomorphic functors. -/
theorem nonempty_fiberIso {P P' : RelativePointRestriction f} (h : P'.point = P.point) :
    Nonempty (FiberIso.{u, v, w} P P') := by
  classical
  let t (i : σ) : MvPolynomial σ k := MvPolynomial.X i - MvPolynomial.C (P.point i)
  let S : Set (τ → σ → MvPolynomial σ k) :=
    Set.range fun p : τ × σ × σ => Pi.single p.1 (elementarySyzygy t p.2.1 p.2.2)
  have h₁ : P'.coeff - P.coeff ∈ Submodule.span (MvPolynomial σ k) S := by
    rw [← Finset.univ_sum_single (P'.coeff - P.coeff)]
    refine sum_mem fun j _ => ?_
    have h₂ := Submodule.mem_map_of_mem (f := LinearMap.single (MvPolynomial σ k)
      (fun _ : τ => σ → MvPolynomial σ k) j) (mem_span_elementarySyzygy_of_sum_eq_zero P.point
        ((P'.coeff - P.coeff) j) (by
          have h₃ := P'.sum_coeff j
          rw [h] at h₃
          simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h₃, P.sum_coeff, sub_self]))
    rw [Submodule.map_span] at h₂
    refine Submodule.span_mono ?_ h₂
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨(j, p), rfl⟩
  have h₂ (c : τ → σ → MvPolynomial σ k) (hc : c ∈ Submodule.span (MvPolynomial σ k) S) :
      ∀ Q : RelativePointRestriction f, Q.point = P.point →
        ∃ Q' : RelativePointRestriction f, Q'.point = P.point ∧ Q'.coeff = Q.coeff + c ∧
          Nonempty (FiberIso.{u, v, w} Q Q') := by
    induction hc using Submodule.closure_induction with
    | zero => exact fun Q hQ => ⟨Q, hQ, (add_zero _).symm, ⟨.refl Q⟩⟩
    | add x y _ _ hx hy =>
      intro Q hQ
      obtain ⟨Q₁, hQ₁, hx', ⟨e₁⟩⟩ := hx Q hQ
      obtain ⟨Q₂, hQ₂, hy', ⟨e₂⟩⟩ := hy Q₁ hQ₁
      exact ⟨Q₂, hQ₂, by rw [hy', hx', add_assoc], ⟨e₁.trans e₂⟩⟩
    | smul_mem r x hx =>
      intro Q hQ
      obtain ⟨⟨j, a, b⟩, rfl⟩ := hx
      refine ⟨elementaryChange Q j a b r, hQ, ?_, ⟨fiberIsoElementaryChange Q j a b r⟩⟩
      simp only [elementaryChange, hQ, t, Pi.single_smul]
  obtain ⟨Q, hQ, hQ', e⟩ := h₂ _ h₁ P rfl
  obtain rfl : Q = P' := by
    cases Q
    cases P'
    simp only at h hQ hQ'
    simp [h, hQ, hQ']
  exact e

end ComplementaryLemmas.KoszulDuality

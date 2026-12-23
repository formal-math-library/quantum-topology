import Canon.BMW.RootOfUnity
import Canon.Published3.YangBaxter.VectorOperator

/-!
# The parameter of a classical group and its vector representation

* `Published3.KauffmanBraiding.kink_eq`: a crossing has one kink value in the Kauffman relations.
* `BWMAlgebra.ClassicalGroup.eq_parameter_iff`: the parameter `r` of a classical group is the one
  for which the vector representation of its quantum group satisfies the Kauffman relations.
-/

open TensorProduct

namespace Published3.KauffmanBraiding

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q r r' : Kˣ}

/-- For `q² ≠ 1` the crossing on a space that is not zero determines the kink value. -/
theorem kink_eq [Nontrivial V] (hq : (q : K) ^ 2 ≠ 1) (B : KauffmanBraiding K V q r)
    (D : KauffmanBraiding K V q r') (h : B.crossing = D.crossing) : r = r' := by
  have hz : (q : K) - (q : K)⁻¹ ≠ 0 := fun h0 => hq <| by
    rw [sq]
    nth_rewrite 2 [sub_eq_zero.1 h0]
    exact mul_inv_cancel₀ q.ne_zero
  have key : ∀ x, B.cap x • B.cup = D.cap x • D.cup := fun x => by
    have h1 := B.skein x
    rw [h, D.skein x] at h1
    exact (sub_right_injective (smul_right_injective _ hz h1)).symm
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hcup : B.cup ≠ 0 := fun h0 => hv <| by
    rw [← B.capRight_cup v, h0, zero_tmul, map_zero]
  obtain ⟨x, hx⟩ : ∃ x, B.cap x ≠ 0 := by
    by_contra! h0
    refine hv ?_
    rw [← B.capRight_cup v, show B.cap = 0 from LinearMap.ext h0]
    simp [capRight]
  have h2 : (r : K)⁻¹ • (B.cap x • B.cup) = (r' : K)⁻¹ • (B.cap x • B.cup) := by
    rw [smul_comm, ← B.crossing_cup, ← map_smul, key, map_smul, h, D.crossing_cup, smul_comm]
  exact Units.ext (inv_injective (smul_left_injective K (smul_ne_zero hx hcup) h2))

end Published3.KauffmanBraiding

namespace BWMAlgebra.ClassicalGroup

/-- The parameter `r` of a classical group at `q`, for `q² ≠ 1`, is the only `r` with which the
braiding of the vector representation of the quantum group satisfies the Kauffman relations. -/
theorem eq_parameter_iff (t : ClassicalGroup) (ht : t.dim ≠ 0) {q : ℂˣ} (hq : (q : ℂ) ^ 2 ≠ 1)
    (r : ℂˣ) : r = t.parameter q ↔
      ∃ B : Published3.KauffmanBraiding ℂ (Fin t.dim → ℂ) q r, LinearMap.toMatrix
        ((Pi.basisFun ℂ (Fin t.dim)).tensorProduct (Pi.basisFun ℂ (Fin t.dim)))
        ((Pi.basisFun ℂ (Fin t.dim)).tensorProduct (Pi.basisFun ℂ (Fin t.dim)))
        B.crossing.toLinearMap =
          YangBaxter.vectorBraiding (if t.isSymplectic then -1 else 1) t.dim (q : ℂ) := by
  have : NeZero t.dim := ⟨ht⟩
  have hε : (if t.isSymplectic then -1 else 1 : ℤˣ) = 1 ∨ Even t.dim := by
    split_ifs with h
    · exact .inr (t.even_dim h)
    · exact .inl rfl
  have hr : Published3.vectorTwist (if t.isSymplectic then -1 else 1) t.dim q = t.parameter q := by
    obtain ⟨s, m, hm⟩ := t
    cases s with
    | true =>
      change Published3.signUnit ℂ (-1) * q ^ ((m : ℤ) - -1) = -q ^ (m + 1)
      rw [show Published3.signUnit ℂ (-1) = -1 from Units.ext (by simp [Published3.signUnit]),
        sub_neg_eq_add, neg_one_mul, ← zpow_natCast, Nat.cast_add, Nat.cast_one]
    | false =>
      change Published3.signUnit ℂ 1 * q ^ ((m : ℤ) - 1) = q ^ (m - 1)
      rw [← zpow_natCast, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 ht), Nat.cast_one,
        Published3.signUnit, map_one, one_mul]
  have hM := LinearMap.toMatrix_toLin
    ((Pi.basisFun ℂ (Fin t.dim)).tensorProduct (Pi.basisFun ℂ (Fin t.dim)))
    ((Pi.basisFun ℂ (Fin t.dim)).tensorProduct (Pi.basisFun ℂ (Fin t.dim)))
    (YangBaxter.vectorBraiding (if t.isSymplectic then -1 else 1) t.dim (q : ℂ))
  refine ⟨?_, fun ⟨B, hB⟩ => ?_⟩
  · rintro rfl
    exact hr ▸ ⟨Published3.vectorKauffman _ t.dim q hε, hM⟩
  · rw [← hr]
    exact B.kink_eq hq (Published3.vectorKauffman _ t.dim q hε) <|
      LinearEquiv.toLinearMap_injective <| (LinearMap.toMatrix _ _).injective (hB.trans hM.symm)

end BWMAlgebra.ClassicalGroup

import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.Lemmas.KhovanovStudies.WebsterCapScalar.AsymmetricParameters
import Canon.Lemmas.RootSystem.LongestWords

/-!
# The scalar of a strand under a cap is forced

A strand that passes under a cap to its left and back is the straight one times
`FoamCat.Webster.capScalar`, by the local relations and those of the box alone (Webster,
Lemma 7.16). So in a quotient of `T^λ ⊗ T^{λ⁺}` in which these relations hold and a strand passes
to the left with the scalar `1`, it passes to the right with the scalar `capScalar`, or the caps
are zero there.

The printed scalar has the two indices of the coefficients `t` exchanged. When these are not
symmetric it is another one, and with it the bimodule of a coevaluation can vanish.

## Main results

* `FurtherNotions.WebsterCapScalar.eq_capScalar_or_mem`: the scalar is forced.
* `FurtherNotions.WebsterCapScalar.eq_top_of_ne_capScalar`: with another scalar everything is zero.
* `FurtherNotions.WebsterCapScalar.eq_top_of_exchanged_indices`: the case of the printed scalar for
  `𝔰𝔩₃`.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace FurtherNotions.WebsterCapScalar

open FoamCat.Webster FloerLinks.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}
  {J : Submodule (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))}

omit [Fintype I] [DecidableEq I] in
/-- A left ideal with the relations of the box contains all that the box kills below a maximum. -/
theorem capTensor_mem_of_mem_boxKilled
    (hJ : ∀ (x : CapPlace lamPlus j ν) v, boxElement C Q D w v = 0 →
      capTensor C Q w 1 x (insertDiagram x v) ∈ J)
    {x : CapPlace lamPlus j ν} {z} (hz : z ∈ boxKilled C Q D w x) :
    capTensor C Q w 1 x z ∈ J := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨v, hv, rfl⟩
    · rw [capTensor_sub, capTensor, capTensor, mul_one, capIdem_mul_self, sub_self]
      exact zero_mem _
    · exact hJ x v ((boxElement_eq_zero_iff v).2 hv)
  | zero => simp [capTensor]
  | add z z' _ _ h h' =>
    rw [capTensor, mul_add, map_add, TensorProduct.tmul_add]
    exact add_mem h h'
  | smul c z _ h =>
    rw [MulOpposite.smul_eq_mul_unop, ← one_tmul_mul_capTensor]
    exact Submodule.smul_mem _ _ h

/-- In a left ideal with the relations of the box and of the strand that passes under the cap to
the left, a strand that passes to the right with the scalar `t` has `t = capScalar`, unless the
caps at both places lie in the ideal. -/
theorem eq_capScalar_or_mem (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc))
    (hJ : ∀ (x : CapPlace lamPlus j ν) v, boxElement C Q D w v = 0 →
      capTensor C Q w 1 x (insertDiagram x v) ∈ J)
    {x y : CapPlace lamPlus j ν} {b : Fin (Multiset.card ν)} (hy : y.triple = x.triple)
    (hp : x.Passes y b)
    (hR : capTensor C Q w 1 x (chainFromRight C Q w x y) - capTensor C Q w 1 y 1 ∈ J) {t : k}
    (hL : capTensor C Q w 1 y (chainFromLeft C Q w x) - t • capTensor C Q w 1 x 1 ∈ J) :
    t = capScalar C Q w lamPlus j (x.triple.seq b) ∨
      capTensor C Q w 1 x 1 ∈ J ∧ capTensor C Q w 1 y 1 ∈ J := by
  set s := capScalar C Q w lamPlus j (x.triple.seq b)
  have step : ∀ {J' : Submodule (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))} {t' : k},
      capTensor C Q w 1 x (chainFromRight C Q w x y) - capTensor C Q w 1 y 1 ∈ J' →
      capTensor C Q w 1 y (chainFromLeft C Q w x) - t' • capTensor C Q w 1 x 1 ∈ J' →
      capTensor C Q w 1 x (chainFromRight C Q w x y * chainFromLeft C Q w x - t' • 1) ∈ J' := by
    intro J' t' h₁ h₂
    have h := add_mem (Submodule.smul_mem J'
      ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
        TensorProductAlgebra.flip Q lamPlus (chainFromLeft C Q w x)) h₁) h₂
    rw [smul_eq_mul, mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, one_mul,
      sub_add_sub_cancel, ← capTensor_smul, ← capTensor_sub] at h
    exact h
  have hs := (hasCapModules_of_isLongestWord C Q D w lamPlus j hw hdual ν x).1 _ |>.1 <|
    step (t' := s) ?_ ?_
  · have h := sub_mem (capTensor_mem_of_mem_boxKilled hJ hs) (step hR hL)
    rw [← capTensor_sub, sub_sub_sub_cancel_left, capTensor_sub, capTensor_smul, capTensor_smul,
      ← sub_smul] at h
    refine or_iff_not_imp_left.2 fun hne => ?_
    have hx : capTensor C Q w 1 x 1 ∈ J := by
      have := Submodule.smul_of_tower_mem J (t - s)⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
    refine ⟨hx, ?_⟩
    have := sub_mem (Submodule.smul_mem J
      ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
        TensorProductAlgebra.flip Q lamPlus (chainFromRight C Q w x y)) hx) hR
    rwa [smul_eq_mul, one_tmul_mul_capTensor, one_mul, sub_sub_cancel] at this
  · have := mem_capRelations D (IsCapRelation.fromRight (C := C) (Q := Q) (w := w) x y b hy hp 1)
    rwa [map_one, map_one, one_mul] at this
  · have := mem_capRelations D
      (IsCapRelation.fromLeft (C := C) (Q := Q) (w := w) y x b hy.symm hp 1)
    rw [map_one, map_one, one_mul, hy] at this
    exact this

/-- With one red strand on the left of the cap and one black strand beside it, a left ideal with
the relations of the cap, but for a scalar `t` that is not `capScalar`, is everything. -/
theorem eq_top_of_ne_capScalar {lamPlus : Fin 3 → I → ℕ} {i : I}
    {J : Submodule (TensorProductAlgebra Q (lamPlus ∘ gapSkip 1) ({i} : Multiset I) ⊗[k]
        TensorProductAlgebra Q lamPlus ({i} + capContent C w lamPlus 1))
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip 1) ({i} : Multiset I) ⊗[k]
        TensorProductAlgebra Q lamPlus ({i} + capContent C w lamPlus 1))}
    (hw : C.IsLongestWord w) (hdual : lamPlus 2 = dualWeight C w (lamPlus 1))
    (hunit : 1 - ∑ᶠ x : CapPlace lamPlus 1 {i}, capTensor C Q w 1 x 1 ∈ J)
    (hbox : ∀ (x : CapPlace lamPlus 1 {i}) v, boxElement C Q D w v = 0 →
      capTensor C Q w 1 x (insertDiagram x v) ∈ J) {t : k}
    (hpass : ∀ x y : CapPlace lamPlus 1 {i}, y.triple = x.triple → x.Passes y 0 →
      capTensor C Q w 1 x (chainFromRight C Q w x y) - capTensor C Q w 1 y 1 ∈ J ∧
        capTensor C Q w 1 y (chainFromLeft C Q w x) - t • capTensor C Q w 1 x 1 ∈ J)
    (ht : t ≠ capScalar C Q w lamPlus 1 i) : J = ⊤ := by
  have hcard : Multiset.card ({i} : Multiset I) = 1 := Multiset.card_singleton i
  have key : ∀ x : CapPlace lamPlus 1 {i}, capTensor C Q w 1 x 1 ∈ J := by
    intro x
    by_cases hk : (x.triple.kappa 0 : ℕ) = 0
    · have hplace : ∀ p ≤ 1, ∃ y : CapPlace lamPlus 1 {i}, y.triple = x.triple ∧ y.pos = p :=
        fun p hp => exists_place x.triple (hp.trans_eq hcard.symm)
          (fun m _ => by rw [Subsingleton.elim m 0, hk]; exact Nat.zero_le p) fun m h => by
            have := m.isLt
            simp at h
      obtain ⟨x₀, h₀, p₀⟩ := hplace 0 zero_le_one
      obtain ⟨x₁, h₁, p₁⟩ := hplace 1 le_rfl
      let b : Fin (Multiset.card ({i} : Multiset I)) := ⟨0, by simp⟩
      have hp : x₀.Passes x₁ b := ⟨p₀, p₁⟩
      have hb : x₀.triple.seq.1 b = i := by
        have := Multiset.mem_map_of_mem x₀.triple.seq.1 (Finset.mem_univ_val b)
        rwa [x₀.triple.seq.2, Multiset.mem_singleton] at this
      obtain ⟨hR, hL⟩ := hpass x₀ x₁ (h₁.trans h₀.symm) hp
      have h := (eq_capScalar_or_mem hw hdual hbox (h₁.trans h₀.symm) hp hR hL).resolve_left
        (by rwa [hb])
      have hx : x.pos = 0 ∨ x.pos = 1 := by
        have := x.1.2.isLt
        show (x.1.2 : ℕ) = 0 ∨ (x.1.2 : ℕ) = 1
        omega
      rcases hx with hx | hx
      · rw [capPlace_ext h₀.symm (hx.trans p₀.symm)]
        exact h.1
      · rw [capPlace_ext h₁.symm (hx.trans p₁.symm)]
        exact h.2
    · have hv : x.triple.IsViolated := ⟨⟨0, by simp⟩, fun m => by
        rw [Subsingleton.elim m 0]
        exact Nat.pos_of_ne_zero hk⟩
      rw [capTensor, TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ hv, mul_zero,
        TensorProduct.zero_tmul]
      exact zero_mem J
  have hfin : Finite (CapPlace lamPlus 1 ({i} : Multiset I)) := by unfold CapPlace; infer_instance
  let _ := Fintype.ofFinite (CapPlace lamPlus 1 ({i} : Multiset I))
  have h := add_mem hunit (finsum_eq_sum_of_fintype (fun x : CapPlace lamPlus 1 {i} =>
    capTensor C Q w 1 x 1) ▸ sum_mem (S := J) fun x _ => key x)
  rw [sub_add_cancel] at h
  exact (Ideal.eq_top_iff_one J).2 h

open KhovanovStudies.WebsterCapScalar in
/-- For `𝔰𝔩₃`, the parameters `u + b v` with `b ≠ 0, 1`, the red strands `ω₁`, `ω₁`, `ω₂` with a
cap on the last two and one strand of label `0` beside it, the relations of the cap with
`- t 1 0 = -b` in place of its scalar `- t 0 1 = -1` make everything zero. -/
theorem eq_top_of_exchanged_indices {k : Type v} [Field k] {b : k} (h1 : b ≠ 1)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 2) (asymmetricDatum b))] {D : ℕ} :
    let Q := asymmetricDatum b
    let C := CartanDatum.typeA 2
    let w : List (Fin 2) := [0, 1, 0]
    let lamPlus : Fin 3 → Fin 2 → ℕ := ![![1, 0], ![1, 0], ![0, 1]]
    ∀ J : Submodule (TensorProductAlgebra Q (lamPlus ∘ gapSkip 1) ({0} : Multiset (Fin 2)) ⊗[k]
        TensorProductAlgebra Q lamPlus ({0} + capContent C w lamPlus 1))
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip 1) ({0} : Multiset (Fin 2)) ⊗[k]
        TensorProductAlgebra Q lamPlus ({0} + capContent C w lamPlus 1)),
      1 - ∑ᶠ x : CapPlace lamPlus 1 {0}, capTensor C Q w 1 x 1 ∈ J →
      (∀ (x : CapPlace lamPlus 1 {0}) v, boxElement C Q D w v = 0 →
        capTensor C Q w 1 x (insertDiagram x v) ∈ J) →
      (∀ x y : CapPlace lamPlus 1 {0}, y.triple = x.triple → x.Passes y 0 →
        capTensor C Q w 1 x (chainFromRight C Q w x y) - capTensor C Q w 1 y 1 ∈ J ∧
          capTensor C Q w 1 y (chainFromLeft C Q w x) -
            (-(Q 1 0).coeff (Finsupp.single 0 1)) • capTensor C Q w 1 x 1 ∈ J) → J = ⊤ := by
  intro Q C w lamPlus J hunit hbox hpass
  refine eq_top_of_ne_capScalar CartanDatum.isLongestWord_typeA_two (by decide) hunit hbox hpass
    fun h => h1 ?_
  have e : capContent C w lamPlus 1 = ({0, 1} : Multiset (Fin 2)) := by decide
  rw [capScalar, e] at h
  simpa [Q, C, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
    (coeff_asymmetricDatum b).1, (coeff_asymmetricDatum b).2] using h

end FurtherNotions.WebsterCapScalar

end

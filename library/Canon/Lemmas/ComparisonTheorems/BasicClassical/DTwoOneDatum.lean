import Canon.Lemmas.LieSuper.DTwoOne
import Canon.Lemmas.LieSuper.Kac.ComplexTable
import Canon.Lemmas.LieSuper.Kac.DTwoOneBase
import Canon.Lemmas.LieSuper.Kac.Isomorphism
import Canon.Lemmas.LieSuper.Ladder.DTwoOneCoord

/-!
# Chevalley generators and recognition of `D(2,1;α)`

The model `LieSuperalgebraB.dTwoOne σ₁ σ₂ σ₃` of `D(2,1;α)`, for non-zero parameters that add up to
zero, has Chevalley generators whose matrix is, up to a rescaling of its rows, the Gram matrix
`LieSuperalgebraB.gramDTwoOne σ₂ σ₃`.  By the isomorphism theorem a simple Lie superalgebra with
such Chevalley generators is a `D(2,1;α)`.

The raising generators are the tensor `e₀ ⊗ e₁ ⊗ e₁`, which is odd, and the upper triangular
matrix units of the second and of the third copy of `sl(2)`.

## Main results

* `ComparisonTheorems.BasicClassical.exists_cartanDatum_dTwoOne`: the Chevalley generators of the model.
* `ComparisonTheorems.BasicClassical.isDTwoOneAlpha_of_hasGram`: the recognition of `D(2,1;α)`.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L}

/-- Chevalley generators with the Gram matrix `gramDTwoOne b c` from three pairs `e i`, `f i` of
elements with `h i = [e i, f i]`, the first pair being odd. -/
theorem exists_cartanDatum_of_bracket [CharZero K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b + c ≠ 0) {e₀ e₁ e₂ f₀ f₁ f₂ h₀ h₁ h₂ : L}
    (he : e₀ ∈ g.part 1 ∧ e₁ ∈ g.part 0 ∧ e₂ ∈ g.part 0)
    (hf : f₀ ∈ g.part 1 ∧ f₁ ∈ g.part 0 ∧ f₂ ∈ g.part 0)
    (hne : e₀ ≠ 0 ∧ e₁ ≠ 0 ∧ e₂ ≠ 0)
    (hh : g.bracket e₀ f₀ = h₀ ∧ g.bracket e₁ f₁ = h₁ ∧ g.bracket e₂ f₂ = h₂)
    (hz : g.bracket e₀ f₁ = 0 ∧ g.bracket e₀ f₂ = 0 ∧ g.bracket e₁ f₀ = 0 ∧ g.bracket e₁ f₂ = 0 ∧
      g.bracket e₂ f₀ = 0 ∧ g.bracket e₂ f₁ = 0)
    (hhh : ∀ x ∈ ({h₀, h₁, h₂} : Set L), ∀ y ∈ ({h₀, h₁, h₂} : Set L), g.bracket x y = 0)
    (he₀ : g.bracket h₀ e₀ = 0 ∧ g.bracket h₀ e₁ = (2 * b) • e₁ ∧ g.bracket h₀ e₂ = (2 * c) • e₂)
    (he₁ : g.bracket h₁ e₀ = -e₀ ∧ g.bracket h₁ e₁ = (2 : K) • e₁ ∧ g.bracket h₁ e₂ = 0)
    (he₂ : g.bracket h₂ e₀ = -e₀ ∧ g.bracket h₂ e₁ = 0 ∧ g.bracket h₂ e₂ = (2 : K) • e₂)
    (hf₀ : g.bracket h₀ f₀ = 0 ∧ g.bracket h₀ f₁ = -(2 * b) • f₁ ∧
      g.bracket h₀ f₂ = -(2 * c) • f₂)
    (hf₁ : g.bracket h₁ f₀ = f₀ ∧ g.bracket h₁ f₁ = -(2 : K) • f₁ ∧ g.bracket h₁ f₂ = 0)
    (hf₂ : g.bracket h₂ f₀ = f₀ ∧ g.bracket h₂ f₁ = 0 ∧ g.bracket h₂ f₂ = -(2 : K) • f₂)
    (htop : ∀ N : Submodule K L, e₀ ∈ N → e₁ ∈ N → e₂ ∈ N → f₀ ∈ N → f₁ ∈ N → f₂ ∈ N →
      (∀ x ∈ ({e₀, e₁, e₂, f₀, f₁, f₂} : Set L), ∀ y ∈ N, g.bracket x y ∈ N) → N = ⊤) :
    ∃ d : g.CartanDatum (Fin 3), d.HasGram (gramDTwoOne b c) (parityAt 3 0) := by
  let A : Matrix (Fin 3) (Fin 3) K := !![0, 2 * b, 2 * c; -1, 2, 0; -1, 0, 2]
  have hA : A.det ≠ 0 := by
    have h : A.det = 4 * (b + c) := by
      rw [Matrix.det_fin_three]
      simp [A]
      ring
    rw [h]
    exact mul_ne_zero (by norm_num) hbc
  have hhe : ∀ i j, g.bracket ((![h₀, h₁, h₂] : Fin 3 → L) i) ((![e₀, e₁, e₂] : Fin 3 → L) j) =
      A i j • (![e₀, e₁, e₂] : Fin 3 → L) j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, he₀, he₁, he₂]
  refine ⟨{ A := A
            p := parityAt 3 0
            h := ![h₀, h₁, h₂]
            e := ![e₀, e₁, e₂]
            f := ![f₀, f₁, f₂]
            e_mem := ?_
            f_mem := ?_
            bracket_e_f := ?_
            bracket_e_f_ne := ?_
            bracket_h_h := ?_
            bracket_h_e := hhe
            bracket_h_f := ?_
            linearIndependent_h := ComplexTable.linearIndependent_of_bracket_eq_smul _ _ A hhe ?_ hA
            det_ne_zero := hA
            lieSpan_eq_top := ?_ }, rfl, ![-2, b⁻¹, c⁻¹], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [parityAt, he]
  · intro i
    fin_cases i <;> simp [parityAt, hf]
  · intro i
    fin_cases i <;> simp [hh]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hz] at hij ⊢
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hhh]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A, hf₀, hf₁, hf₂]
  · intro i
    fin_cases i <;> simp [hne]
  · have hS : ∀ x ∈ ({e₀, e₁, e₂, f₀, f₁, f₂} : Set L),
        x ∈ Set.range ![e₀, e₁, e₂] ∪ Set.range ![f₀, f₁, f₂] := by
      simp [Matrix.range_cons, Matrix.range_empty]
    refine htop _ ?_ ?_ ?_ ?_ ?_ ?_ fun x hx y hy => g.bracket_mem_lieSpan (hS x hx) hy <;>
      exact g.subset_lieSpan _ (hS _ (by simp))
  · intro i
    fin_cases i <;> simp [hb, hc]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A, gramDTwoOne, hb, hc] <;> field_simp

/-! ### The model -/

section Model

variable {σ₁ σ₂ σ₃ : K}

/-- The eigenvalues of the triple `(a₁ h, a₂ h, a₃ h)` of diagonal matrices on the seventeen basis
vectors of `D(2,1;α)`. -/
def dTwoOneWeight (a₁ a₂ a₃ : K) : Fin 17 → K :=
  ![2 * a₁, -2 * a₁, 0, 2 * a₂, -2 * a₂, 0, 2 * a₃, -2 * a₃, 0, a₁ + a₂ + a₃, a₁ + a₂ - a₃,
    a₁ - a₂ + a₃, a₁ - a₂ - a₃, -a₁ + a₂ + a₃, -a₁ + a₂ - a₃, -a₁ - a₂ + a₃, -a₁ - a₂ - a₃]

/-- The coordinates of the bracket of a triple of diagonal matrices with any element. -/
theorem dTwoOneBracketCoord_diag (a₁ a₂ a₃ : K) (v : Fin 17 → K) :
    dTwoOneBracketCoord σ₁ σ₂ σ₃ ![0, 0, a₁, 0, 0, a₂, 0, 0, a₃, 0, 0, 0, 0, 0, 0, 0, 0] v =
      fun k => dTwoOneWeight a₁ a₂ a₃ k * v k := by
  simp only [dTwoOneBracketCoord]
  funext k
  fin_cases k <;> simp [dTwoOneWeight] <;> ring

/-- A Lie superalgebra with the coordinates and the brackets of `D(2,1;α)`, for three non-zero
parameters, has Chevalley generators with the Gram matrix `gramDTwoOne σ₂ σ₃`. -/
theorem exists_cartanDatum_of_coord [CharZero K] (hσ : σ₁ + σ₂ + σ₃ = 0) (h₁ : σ₁ ≠ 0)
    (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0) (c : L ≃ₗ[K] (Fin 17 → K))
    (hc : ∀ x y, c (g.bracket x y) = dTwoOneBracketCoord σ₁ σ₂ σ₃ (c x) (c y))
    (hp : ∀ i : Fin 17, c.symm (Pi.single i 1) ∈ g.part (if i.val < 9 then 0 else 1)) :
    ∃ d : g.CartanDatum (Fin 3), d.HasGram (gramDTwoOne σ₂ σ₃) (parityAt 3 0) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 17 → L, ∀ i, c (v i) = Pi.single i 1 :=
    ⟨fun i => c.symm (Pi.single i 1), fun i => c.apply_symm_apply _⟩
  obtain ⟨D, hD⟩ : ∃ D : K → K → K → L, ∀ a₁ a₂ a₃, c (D a₁ a₂ a₃) =
      ![0, 0, a₁, 0, 0, a₂, 0, 0, a₃, 0, 0, 0, 0, 0, 0, 0, 0] :=
    ⟨fun a₁ a₂ a₃ => c.symm ![0, 0, a₁, 0, 0, a₂, 0, 0, a₃, 0, 0, 0, 0, 0, 0, 0, 0],
      fun _ _ _ => c.apply_symm_apply _⟩
  have hvp : ∀ i : Fin 17, v i ∈ g.part (if i.val < 9 then 0 else 1) := fun i => by
    have h := hp i
    rwa [← hv, c.symm_apply_apply] at h
  have hw : ∀ (a₁ a₂ a₃ t : K) (j : Fin 17), dTwoOneWeight a₁ a₂ a₃ j = t →
      g.bracket (D a₁ a₂ a₃) (v j) = t • v j := by
    intro a₁ a₂ a₃ t j h
    apply c.injective
    rw [hc, hD, dTwoOneBracketCoord_diag, map_smul, hv]
    funext k
    by_cases hk : k = j
    · rw [hk, Pi.smul_apply, smul_eq_mul, h]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hk, mul_zero, smul_zero]
  have hdiag : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : K, g.bracket (D a₁ a₂ a₃) (D b₁ b₂ b₃) = 0 := by
    intro a₁ a₂ a₃ b₁ b₂ b₃
    apply c.injective
    rw [hc, hD, hD, dTwoOneBracketCoord_diag, map_zero]
    funext k
    fin_cases k <;> simp [dTwoOneWeight]
  have hne : ∀ i, v i ≠ 0 := fun i hi => by
    have h := congrFun (congrArg c hi) i
    rw [hv, Pi.single_eq_same, map_zero] at h
    exact one_ne_zero h
  have hb : ∀ (i j : Fin 17) (w : L),
      dTwoOneBracketCoord σ₁ σ₂ σ₃ (Pi.single i 1) (Pi.single j 1) = c w →
      g.bracket (v i) (v j) = w := fun i j w h => c.injective (by rw [hc, hv, hv, h])
  -- the brackets of the raising with the lowering generators
  have hz : g.bracket (v 12) (v 4) = 0 ∧ g.bracket (v 12) (v 7) = 0 ∧
      g.bracket (v 3) (v 13) = 0 ∧ g.bracket (v 3) (v 7) = 0 ∧ g.bracket (v 6) (v 13) = 0 ∧
      g.bracket (v 6) (v 4) = 0 := by
    refine ⟨hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_⟩ <;>
      rw [map_zero] <;> simp [dTwoOneBracketCoord]
  have hd : g.bracket (v 12) (v 13) = D (-σ₁) σ₂ σ₃ ∧ g.bracket (v 3) (v 4) = D 0 1 0 ∧
      g.bracket (v 6) (v 7) = D 0 0 1 := by
    refine ⟨hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_⟩ <;> rw [hD] <;> simp [dTwoOneBracketCoord]
  -- brackets of the generators that give the other basis vectors
  have hs : g.bracket (v 3) (v 12) = (1 : K) • v 10 ∧ g.bracket (v 6) (v 12) = (1 : K) • v 11 ∧
      g.bracket (v 6) (v 10) = (1 : K) • v 9 ∧ g.bracket (v 4) (v 13) = (1 : K) • v 15 ∧
      g.bracket (v 7) (v 13) = (1 : K) • v 14 ∧ g.bracket (v 7) (v 15) = (1 : K) • v 16 ∧
      g.bracket (v 12) (v 9) = (σ₁ * 2) • v 0 ∧ g.bracket (v 13) (v 16) = (-(σ₁ * 2)) • v 1 := by
    refine ⟨hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_, hb _ _ _ ?_,
      hb _ _ _ ?_, hb _ _ _ ?_⟩ <;> rw [map_smul, hv] <;> simp [dTwoOneBracketCoord] <;>
      funext k <;> fin_cases k <;> simp
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
  obtain ⟨d1, d2, d3⟩ := hd
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hs
  refine exists_cartanDatum_of_bracket h₂ h₃ ?_ ⟨hvp 12, hvp 3, hvp 6⟩ ⟨hvp 13, hvp 4, hvp 7⟩
    ⟨hne 12, hne 3, hne 6⟩ ⟨d1, d2, d3⟩ ⟨z1, z2, z3, z4, z5, z6⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    exact h₁ (by linear_combination hσ - h)
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> exact hdiag ..
  · refine ⟨(hw _ _ _ 0 12 ?_).trans (zero_smul K _), hw _ _ _ _ 3 ?_, hw _ _ _ _ 6 ?_⟩ <;>
      simp [dTwoOneWeight]
    linear_combination -hσ
  · refine ⟨(hw _ _ _ (-1) 12 ?_).trans (neg_one_smul K _), hw _ _ _ _ 3 ?_,
      (hw _ _ _ 0 6 ?_).trans (zero_smul K _)⟩ <;> simp [dTwoOneWeight]
  · refine ⟨(hw _ _ _ (-1) 12 ?_).trans (neg_one_smul K _),
      (hw _ _ _ 0 3 ?_).trans (zero_smul K _), hw _ _ _ _ 6 ?_⟩ <;> simp [dTwoOneWeight]
  · refine ⟨(hw _ _ _ 0 13 ?_).trans (zero_smul K _), hw _ _ _ _ 4 ?_, hw _ _ _ _ 7 ?_⟩ <;>
      simp [dTwoOneWeight]
    linear_combination hσ
  · refine ⟨(hw _ _ _ 1 13 ?_).trans (one_smul K _), hw _ _ _ _ 4 ?_,
      (hw _ _ _ 0 7 ?_).trans (zero_smul K _)⟩ <;> simp [dTwoOneWeight]
  · refine ⟨(hw _ _ _ 1 13 ?_).trans (one_smul K _),
      (hw _ _ _ 0 4 ?_).trans (zero_smul K _), hw _ _ _ _ 7 ?_⟩ <;> simp [dTwoOneWeight]
  · intro N n12 n3 n6 n13 n4 n7 hN
    have m10 : v 10 ∈ N := by simpa [c1] using hN (v 3) (by simp) _ n12
    have m11 : v 11 ∈ N := by simpa [c2] using hN (v 6) (by simp) _ n12
    have m9 : v 9 ∈ N := by simpa [c3] using hN (v 6) (by simp) _ m10
    have m15 : v 15 ∈ N := by simpa [c4] using hN (v 4) (by simp) _ n13
    have m14 : v 14 ∈ N := by simpa [c5] using hN (v 7) (by simp) _ n13
    have m16 : v 16 ∈ N := by simpa [c6] using hN (v 7) (by simp) _ m15
    have m0 : v 0 ∈ N := by
      have h := N.smul_mem (σ₁ * 2)⁻¹ (hN (v 12) (by simp) _ m9)
      rwa [c7, inv_smul_smul₀ (mul_ne_zero h₁ two_ne_zero)] at h
    have m1 : v 1 ∈ N := by
      have h := N.smul_mem (-(σ₁ * 2))⁻¹ (hN (v 13) (by simp) _ m16)
      rwa [c8, inv_smul_smul₀ (neg_ne_zero.2 (mul_ne_zero h₁ two_ne_zero))] at h
    have hDv : ∀ a₁ a₂ a₃, D a₁ a₂ a₃ = a₁ • v 2 + a₂ • v 5 + a₃ • v 8 := fun a₁ a₂ a₃ => by
      apply c.injective
      rw [hD, map_add, map_add, map_smul, map_smul, map_smul, hv, hv, hv]
      funext k
      fin_cases k <;> simp
    have m5 : v 5 ∈ N := by simpa [d2, hDv] using hN (v 3) (by simp) _ n4
    have m8 : v 8 ∈ N := by simpa [d3, hDv] using hN (v 6) (by simp) _ n7
    have m2 : v 2 ∈ N := by
      have h := hN (v 12) (by simp) _ n13
      rw [d1, hDv] at h
      have h' := N.sub_mem (N.sub_mem h (N.smul_mem σ₃ m8)) (N.smul_mem σ₂ m5)
      rw [add_sub_cancel_right, add_sub_cancel_right] at h'
      have h'' := N.smul_mem (-σ₁)⁻¹ h'
      rwa [inv_smul_smul₀ (neg_ne_zero.2 h₁)] at h''
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = ∑ i, c x i • v i := by
      apply c.injective
      rw [map_sum]
      simp only [map_smul, hv]
      exact pi_eq_sum_univ' (c x)
    rw [hx]
    refine N.sum_mem fun i _ => N.smul_mem _ ?_
    fin_cases i <;> assumption

/-- **Chevalley generators of `D(2,1;α)`.** The model `dTwoOne σ₁ σ₂ σ₃` with non-zero parameters
has Chevalley generators whose matrix is, up to a rescaling of its rows, the Gram matrix
`gramDTwoOne σ₂ σ₃`, with one odd node, the node `0`. -/
theorem exists_cartanDatum_dTwoOne [CharZero K] (hσ : σ₁ + σ₂ + σ₃ = 0) (h₁ : σ₁ ≠ 0)
    (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0) :
    ∃ d : (dTwoOne σ₁ σ₂ σ₃ hσ).CartanDatum (Fin 3),
      d.HasGram (gramDTwoOne σ₂ σ₃) (parityAt 3 0) := by
  refine exists_cartanDatum_of_coord hσ h₁ h₂ h₃ (dTwoOneCoord K)
    (dTwoOneCoord_bracket σ₁ σ₂ σ₃ hσ) fun i => ?_
  have h := (dTwoOneBasis σ₁ σ₂ σ₃ hσ).mem_part i
  rwa [dTwoOneBasis_basis, dTwoOneBasis_degree] at h

end Model

/-- **Recognition of `D(2,1;α)`.** A simple Lie superalgebra with Chevalley generators whose matrix
is, up to a rescaling of its rows, the Gram matrix `gramDTwoOne b c` with `b`, `c`, `b + c` not
zero, with one odd node, the node `0`, is isomorphic to `D(2,1;α)` for `α = c / b`. -/
theorem isDTwoOneAlpha_of_hasGram [CharZero K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b + c ≠ 0) (d : g.CartanDatum (Fin 3)) (hs : g.IsSimple)
    (hd : d.HasGram (gramDTwoOne b c) (parityAt 3 0)) :
    c / b ≠ 0 ∧ c / b ≠ -1 ∧ g.IsDTwoOneAlpha (c / b) := by
  have h0 : c / b ≠ 0 := div_ne_zero hc hb
  have h1 : c / b ≠ -1 := fun h => hbc (by
    rw [div_eq_iff hb] at h
    linear_combination h)
  have hσ : 1 + c / b + -1 + -(c / b) = 0 := by ring
  have h1' : 1 + c / b ≠ 0 := fun h => h1 (by linear_combination h)
  obtain ⟨d', hd'⟩ := exists_cartanDatum_dTwoOne hσ h1' (neg_ne_zero.2 one_ne_zero)
    (neg_ne_zero.2 h0)
  have hG : ∀ i j, gramDTwoOne b c i j = -b * gramDTwoOne (-1) (-(c / b)) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [gramDTwoOne] <;> field_simp
  refine ⟨h0, h1, (dTwoOne_isSubquotientOf _ _ _ hσ).of_isIsomorphic
    (d'.isIsomorphic_of_hasGram d (dTwoOne_isSimple two_ne_zero _ _ _ hσ h1'
      (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 h0)) hs hd' ?_)⟩
  obtain ⟨hp, t, ht, hA⟩ := hd
  exact ⟨hp, fun i => t i * -b, fun i => mul_ne_zero (ht i) (neg_ne_zero.2 hb), fun i j => by
    rw [hA, hG, mul_assoc]⟩

end ComparisonTheorems.BasicClassical

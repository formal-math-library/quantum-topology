/-
Tests for coloured invariants of braids at a value of the parameter.
-/
import Canon.Export.Invariant.ColouredBraidInvariant
import Canon.Lemmas.Export.Invariant.HopfLink
import Canon.Lemmas.YangBaxter.Stabilisation
import Canon.RootSystem.Form.Sanity
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix
import Canon.Lemmas.Tilting.RankOneTrace
import Canon.Lemmas.Tilting.RankOneWeightProj
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.Braid.ExponentSum

/-!
# Tests for coloured invariants of braids

The exponent is `x y` in type `A₁` and `x₀ y₀ + x₀ y₁ + x₁ y₀ + 2 x₁ y₁` in type `B₂`, where the
denominator is `1` and the determinant `2`.  The quantum trace has at most one value, has none
without a longest word, is `1` without strands, and on one strand is the trace of `K_{2ρ}` on the
module of the strand; so the coloured invariant of the unknot coloured `n` in type `A₁` is the
quantum integer `[n + 1]`.  On highest weight vectors the crossing multiplies by
`s ^ L (x, y)` and exchanges, and `K_{2ρ}` multiplies by `ζ ^ n`.  The operator of a concatenation
of words is the product, and a letter cancels with its inverse.  The identity braid on two
strands has the product of the two traces, and the unknot with one kink, the closure of a crossing
of sign `e` on two strands coloured `n`, has the invariant `s ^ (e n (n + 2)) [n + 1]`.  The quantum
trace and the coloured invariant have no value unless `s ^ L = ζ` and the colours are constant on
components, and the coloured invariant none for a colour that is not dominant.

In every finite type the exponent is the only bilinear form with the values `L d i a i j` at the
simple roots, and in type `A_n` it is `(n + 1) min(i, j) - i j` at the fundamental weights.  Every
braid with dominant colours has exactly one invariant, for all words and reduced words at once; a
kink multiplies it by the twist and a split strand by its own value.  The unknot follows Weyl's
formula for the quantum dimension, the Hopf link with two colours is a quotient of alternating sums
over the Weyl group, `[(m + 1) (n + 1)]` in type `A₁`, and the vector modules of type `A₂` give
explicit values in rank two.
-/

namespace Export.ColouredBraidSanity

open TensorProduct QuantumGroup Export.ColouredBraid Tilting

section Exponent

/-- In type `A₁` the exponent is the product of the coordinates. -/
theorem pairingExponent_typeA_one (x y : Fin 1 → ℤ) :
    pairingExponent (CartanDatum.typeA 1) x y = x 0 * y 0 := by
  have hi : (CartanDatum.typeA 1).index = 2 := CartanDatum.index_typeA_one
  rw [pairingExponent, CartanDatum.formDenominator_typeA1, CartanDatum.scaledWeightForm_typeA_one,
    hi]
  omega

/-- In type `B₂` the exponent is the value of the form, whose denominator is `1`. -/
theorem pairingExponent_typeB2 (x y : Fin 2 → ℤ) :
    pairingExponent CartanDatum.typeB2 x y = x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
  have hc : CartanDatum.typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : CartanDatum.typeB2.d = ![1, 2] := rfl
  have hi : CartanDatum.typeB2.index = 2 := by
    simp [CartanDatum.index, hc, Matrix.det_fin_two]
  have hs : CartanDatum.typeB2.scaledWeightForm x y =
      2 * x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 + 4 * x 1 * y 1 := by
    simp [CartanDatum.scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]
    ring
  rw [pairingExponent, CartanDatum.formDenominator_typeB2, hs, hi,
    show ((1 : ℕ) : ℤ) * (2 * x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 + 4 * x 1 * y 1) =
      2 * (x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1) by push_cast; ring,
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-- With a symmetriser equal to `1` the exponent is `L` times the normalised form. -/
theorem pairingExponent_eq_mul_weightForm {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (i : I) (hd : C.d i = 1) (hi : C.index ≠ 0) (x y : I → ℤ) :
    (pairingExponent C x y : ℚ) = C.formDenominator * C.weightForm x y := by
  obtain ⟨m, hm⟩ := C.exists_formDenominator_mul_weightForm x y
  have h := hm
  rw [C.weightForm_eq_div ⟨i, hd⟩] at h
  have hq : (C.index : ℚ) ≠ 0 := by exact_mod_cast hi
  field_simp at h
  have h' : (C.formDenominator : ℤ) * C.scaledWeightForm x y = C.index * m := by exact_mod_cast h
  rw [hm, pairingExponent, h', Int.mul_ediv_cancel_left m hi]

/-- For a datum of finite type the determinant of the Cartan matrix divides `L` times the scaled
form, so that the exponent is the exact quotient. -/
theorem index_mul_pairingExponent {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (x y : I → ℤ) :
    C.index * pairingExponent C x y = C.formDenominator * C.scaledWeightForm x y :=
  Export.index_mul_pairingExponent hC x y

/-- At two simple roots the exponent is `L (α_i, α_j) = L d i a i j`. -/
theorem pairingExponent_simpleRoot {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (i j : I) :
    pairingExponent C (C.simpleRoot i) (C.simpleRoot j) =
      C.formDenominator * (C.d i * C.cartan i j) :=
  pairingExponent_simpleRoot_left hC i _

/-- The simple roots and the fundamental weights are dual up to the symmetriser:
`L (α_i, ϖ_j)` is `L d i` for `i = j` and zero otherwise. -/
theorem pairingExponent_simpleRoot_single {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} (hC : C.IsFiniteType) (i j : I) :
    pairingExponent C (C.simpleRoot i) (Pi.single j 1) =
      if i = j then (C.formDenominator : ℤ) * C.d i else 0 := by
  rw [pairingExponent_simpleRoot_left hC, Pi.single_apply]
  split_ifs <;> simp

/-- The values at the simple roots determine the exponent among the bilinear forms. -/
theorem pairingExponent_unique {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (B : (I → ℤ) →ₗ[ℤ] (I → ℤ) →ₗ[ℤ] ℤ)
    (hB : ∀ i j, B (C.simpleRoot i) (C.simpleRoot j) =
      C.formDenominator * (C.d i * C.cartan i j)) (x y : I → ℤ) :
    B x y = pairingExponent C x y :=
  eq_pairingExponent hC B hB x y

/-- The denominator `L` divides the determinant of the Cartan matrix when some symmetriser is
`1`. -/
theorem formDenominator_dvd_index {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (i : I)
    (hd : C.d i = 1) : (C.formDenominator : ℤ) ∣ C.index :=
  C.formDenominator_dvd_index_of_weightForm_eq (C.weightForm_eq_div ⟨i, hd⟩)

/-- In type `A_n` the exponent at the fundamental weights number `i` and `j`, counted from `1`, is
`(n + 1) min(i, j) - i j`, with `L = n + 1`. -/
theorem pairingExponent_typeA_single {n : ℕ} (i j : Fin n) :
    pairingExponent (CartanDatum.typeA n) (Pi.single i 1) (Pi.single j 1) =
      (n + 1) * (min i j + 1) - (i + 1) * (j + 1) := by
  have h : ∀ i : Fin n, CartanDatum.typeAWeight n (fun p => if (p : ℕ) ≤ i then 1 else 0) =
      Pi.single i 1 := fun i => by
    funext q
    rw [CartanDatum.typeAWeight_apply, Pi.single_apply]
    rcases lt_trichotomy (q : ℕ) i with hq | hq | hq
    · simp [hq.le, Nat.succ_le_of_lt hq, Fin.ext_iff, hq.ne]
    · simp [hq, Fin.ext_iff]
    · simp [hq.not_ge, Fin.ext_iff, hq.ne']
      omega
  have hs : ∀ i : Fin n, ∑ p : Fin (n + 1), (if (p : ℕ) ≤ i then 1 else 0 : ℤ) = i + 1 := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun p => (if p ≤ (i : ℕ) then 1 else 0 : ℤ)) (n + 1),
      Finset.sum_boole, show {p ∈ Finset.range (n + 1) | p ≤ (i : ℕ)} = Finset.range (i + 1) by
        ext p; simp; omega, Finset.card_range]
    push_cast
    rfl
  have hm : ∀ p : Fin (n + 1), (if (p : ℕ) ≤ i then 1 else 0 : ℤ) * (if (p : ℕ) ≤ j then 1 else 0) =
      if (p : ℕ) ≤ (min i j : Fin n) then 1 else 0 := fun p => by
    have hij : ((min i j : Fin n) : ℕ) = min (i : ℕ) j := by
      rcases le_total i j with h | h <;> simp [h, Fin.le_def.1 h]
    rw [hij]
    split_ifs <;> omega
  rw [← h i, ← h j, pairingExponent_typeAWeight, hs, hs]
  simp only [hm, hs]

end Exponent

section Trace

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type} [CommRing k]
  {ζ : kˣ} {s : kˣ} {J : Type} {V : J → Type} [∀ j, AddCommGroup (V j)]
  [∀ j, Module k (V j)]
  {a : ∀ j, RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V j)}

/-- A representing word of a braid exists. -/
theorem exists_word {n : ℕ} (β : Braid.BraidGroup n) :
    ∃ L : List (Fin (n - 1) × Bool), Braid.BraidGroup.mk n (FreeGroup.mk L) = β := by
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective (Braid.artinRelators n) β
  obtain ⟨L, rfl⟩ := Quot.exists_rep g
  exact ⟨L, rfl⟩

section Trivial

variable [Module.Free k (∀ j, V j)] [Module.Finite k (∀ j, V j)]

/-- The quantum trace of a braid has at most one value. -/
theorem isBraidQuantumTrace_unique {n : ℕ} {β : Braid.BraidGroup n} {colour : Fin n → J}
    {x y : k} (hx : IsBraidQuantumTrace C s a β colour x)
    (hy : IsBraidQuantumTrace C s a β colour y) : x = y := by
  obtain ⟨w, hw⟩ := hx.2.2.1.exists_isLongestWord
  obtain ⟨L, hL⟩ := exists_word β
  rw [(hx.2.2.2 w hw).2 L hL, (hy.2.2.2 w hw).2 L hL]

/-- The operator of a concatenation of words is the product of their operators, and a letter
followed by its inverse acts as the identity when the crossing is invertible. -/
theorem wordOperator_append {n : ℕ} (w : List I) (L L' : List (Fin (n - 1) × Bool)) :
    wordOperator C s a w (L ++ L') = wordOperator C s a w L * wordOperator C s a w L' := by
  simp [wordOperator]

/-- A letter and its inverse cancel when the crossing is invertible. -/
theorem wordOperator_cancel {n : ℕ} (w : List I) (hu : IsUnit (crossing C s a w))
    (i : Fin (n - 1)) : wordOperator C s a w [(i, true), (i, false)] = 1 := by
  simp only [wordOperator, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    letterOperator, ← map_mul, Ring.mul_inverse_cancel _ hu, map_one]

/-- Without a reduced word of the longest element no scalar is a quantum trace. -/
theorem not_isBraidQuantumTrace (hC : ¬ C.IsFiniteType) {n : ℕ} (β : Braid.BraidGroup n)
    (colour : Fin n → J) (x : k) : ¬ IsBraidQuantumTrace C s a β colour x := by
  rintro ⟨-, -, hC', -⟩
  exact hC hC'

end Trivial

variable [Fintype J] [∀ j, Module.Free k (V j)] [∀ j, Module.Finite k (V j)]

/-- The quantum trace of the braid on no strand is `1`. -/
theorem isBraidQuantumTrace_zero_strands_iff (hC : C.IsFiniteType)
    (hu : ∀ w, C.IsLongestWord w → IsUnit (crossing C s a w))
    (hs : s ^ C.formDenominator = ζ)
    (β : Braid.BraidGroup 0) (colour : Fin 0 → J) (x : k) :
    IsBraidQuantumTrace C s a β colour x ↔ x = 1 := by
  have : Subsingleton (Braid.BraidGroup 0) := Braid.BraidGroup.subsingleton_of_le_one zero_le_one
  have key : ∀ (w : List I) (L : List (Fin (0 - 1) × Bool)),
      LinearMap.trace k (⨂[k]^0 (∀ j, V j))
        (wordOperator C s a w L *
          PiTensorProduct.map fun p => pivot C a (colour p)) = 1 := by
    intro w L
    obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun l _ => l.1.elim0
    have h1 : (PiTensorProduct.map fun p : Fin 0 => pivot C a (colour p)) =
        (LinearMap.id : Module.End k (⨂[k]^0 (∀ j, V j))) :=
      PiTensorProduct.ext (MultilinearMap.ext fun v => by
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
          LinearMap.id_apply]
        exact congrArg _ (Subsingleton.elim _ _))
    rw [wordOperator, List.map_nil, List.prod_nil, one_mul, h1,
      ← LinearMap.trace_conj' LinearMap.id (PiTensorProduct.isEmptyEquiv (R := k) (Fin 0)),
      LinearEquiv.conj_id, LinearMap.trace_eq_matrix_trace k (Module.Basis.singleton Unit k),
      LinearMap.toMatrix_id, Matrix.trace_one, Fintype.card_unit, Nat.cast_one]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hC.exists_isLongestWord
    obtain ⟨L, hL⟩ := exists_word β
    rw [(h.2.2.2 w hw).2 L hL]
    exact key w L
  · rintro rfl
    exact ⟨hs, fun p => congrArg colour (Subsingleton.elim _ _), hC,
      fun w hw => ⟨hu w hw, fun L _ => (key w L).symm⟩⟩

/-- The quantum trace of the braid on one strand is the trace of `K_{2ρ}` on its module. -/
theorem isBraidQuantumTrace_one_strand_iff (hC : C.IsFiniteType)
    (hu : ∀ w, C.IsLongestWord w → IsUnit (crossing C s a w))
    (hs : s ^ C.formDenominator = ζ)
    (β : Braid.BraidGroup 1) (colour : Fin 1 → J) (x : k) :
    IsBraidQuantumTrace C s a β colour x ↔ x = LinearMap.trace k (V (colour 0))
      (a (colour 0) (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) := by
  classical
  have : Subsingleton (Braid.BraidGroup 1) := Braid.BraidGroup.subsingleton_of_le_one le_rfl
  have key : ∀ (w : List I) (L : List (Fin (1 - 1) × Bool)),
      LinearMap.trace k (⨂[k]^1 (∀ j, V j))
        (wordOperator C s a w L *
          PiTensorProduct.map fun p => pivot C a (colour p)) = LinearMap.trace k (V (colour 0))
      (a (colour 0) (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) := by
    intro w L
    obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun l _ => l.1.elim0
    rw [wordOperator, List.map_nil, List.prod_nil, one_mul,
      show (fun p : Fin 1 => pivot C a (colour p)) = fun _ => pivot C a (colour 0) from
        funext fun p => by rw [Subsingleton.elim p 0],
      ← LinearMap.trace_conj' (PiTensorProduct.map fun _ : Fin 1 => pivot C a (colour 0))
        (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => ∀ j, V j) 0),
      show (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => ∀ j, V j) 0).conj
          (PiTensorProduct.map fun _ : Fin 1 => pivot C a (colour 0)) = pivot C a (colour 0) from
        LinearMap.ext fun v => by
          rw [LinearEquiv.conj_apply_apply, PiTensorProduct.subsingletonEquiv_symm_apply',
            PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod],
      pivot, LinearMap.trace_comp_comm',
      LinearMap.comp_assoc]
    congr 1
    ext v
    simp
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hC.exists_isLongestWord
    obtain ⟨L, hL⟩ := exists_word β
    rw [(h.2.2.2 w hw).2 L hL]
    exact key w L
  · rintro rfl
    exact ⟨hs, fun p => congrArg colour (Subsingleton.elim _ _), hC,
      fun w hw => ⟨hu w hw, fun L _ => (key w L).symm⟩⟩

/-- The quantum trace of the identity braid on two strands is the product of the traces of
`K_{2ρ}` on their modules. -/
theorem isBraidQuantumTrace_two_strands_trivial (colour : Fin 2 → J) (x : k)
    (hx : IsBraidQuantumTrace C s a 1 colour x) :
    x = LinearMap.trace k (V (colour 0))
        (a (colour 0) (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) *
      LinearMap.trace k (V (colour 1))
        (a (colour 1) (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) := by
  classical
  obtain ⟨-, -, hC, h⟩ := hx
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hP : ∀ j, LinearMap.trace k (∀ j, V j) (pivot C a j) = LinearMap.trace k (V j)
      (a j (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) := by
    intro j
    rw [pivot, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    congr 1
    ext v
    simp
  have hj : (YangBaxter.joinLast k (∀ j, V j) 1).conj
      (TensorProduct.map (PiTensorProduct.map fun _ : Fin 1 => pivot C a (colour 0))
        (pivot C a (colour 1))) = PiTensorProduct.map fun p => pivot C a (colour p) :=
    LinearMap.ext fun z => by
      obtain ⟨z, rfl⟩ := (YangBaxter.joinLast k (∀ j, V j) 1).surjective z
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      refine LinearMap.congr_fun (?_ : (YangBaxter.joinLast k (∀ j, V j) 1).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.map fun _ : Fin 1 => pivot C a (colour 0))
          (pivot C a (colour 1)) = (PiTensorProduct.map fun p => pivot C a (colour p)) ∘ₗ
          (YangBaxter.joinLast k (∀ j, V j) 1).toLinearMap) z
      refine YangBaxter.hom_ext_tprod_tmul fun v u => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        PiTensorProduct.map_tprod, YangBaxter.joinLast_tprod_tmul,
        YangBaxter.joinLast_tprod_tmul, PiTensorProduct.map_tprod]
      congr 1
      funext q
      cases q using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_last]; rfl
      | cast i => rw [Subsingleton.elim i 0, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
  have h1 : (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => ∀ j, V j) 0).conj
      (PiTensorProduct.map fun _ : Fin 1 => pivot C a (colour 0)) = pivot C a (colour 0) :=
    LinearMap.ext fun v => by
      rw [LinearEquiv.conj_apply_apply, PiTensorProduct.subsingletonEquiv_symm_apply',
        PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
  have : Module.Free k (⨂[k]^1 (∀ j, V j)) := Module.Free.of_equiv
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => ∀ j, V j) 0).symm
  have : Module.Finite k (⨂[k]^1 (∀ j, V j)) := Module.Finite.equiv
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => ∀ j, V j) 0).symm
  rw [(h w hw).2 [] (map_one _), wordOperator, List.map_nil, List.prod_nil, one_mul, ← hj]
  refine (LinearMap.trace_conj' (M := (⨂[k]^1 (∀ j, V j)) ⊗[k] (∀ j, V j))
    (N := ⨂[k]^2 (∀ j, V j)) _ (YangBaxter.joinLast k (∀ j, V j) 1)).trans ?_
  rw [LinearMap.trace_tensorProduct',
    ← LinearMap.trace_conj' (PiTensorProduct.map fun _ : Fin 1 => pivot C a (colour 0))
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => ∀ j, V j) 0), h1, hP, hP]

end Trace

section RankOne

variable {k : Type} [CommRing k] (ζ s : kˣ) (n : ℕ)

/-- The Weyl module of highest weight `n` of type `A₁`, as a family with one member. -/
noncomputable abbrev weylFamily : Unit → RestrictedUq (RootDatum.rootLattice
    (CartanDatum.typeA 1)) k ζ →ₐ[k]
      Module.End k (WeylModule (CartanDatum.typeA 1) k ζ ![(n : ℤ)]) :=
  fun _ => WeylModule.action (CartanDatum.typeA 1) k ζ ![(n : ℤ)]

/-- The vector `F^(j) v` of weight `n - 2 j` of the Weyl module of highest weight `n`. -/
noncomputable abbrev coordVector (j : Fin (n + 1)) :
    WeylModule (CartanDatum.typeA 1) k ζ ![(n : ℤ)] :=
  (WeylModule.rankOneCoord (CartanDatum.typeA 1) k ζ ![(n : ℤ)] n rfl).symm (Pi.single j 1)

/-- The crossing multiplies the tensor of a highest weight vector and a vector of weight
`n - 2 j` by `s ^ (n (n - 2 j))` and exchanges the factors. -/
theorem crossing_highestWeight (j : Fin (n + 1)) :
    crossing (CartanDatum.typeA 1) s (weylFamily ζ n) [0]
        ((fun _ => WeylModule.highestWeightVector (CartanDatum.typeA 1) k ζ ![(n : ℤ)]) ⊗ₜ[k]
          fun _ => coordVector ζ n j) =
      ((s ^ ((n : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ))) : kˣ) : k) •
        ((fun _ => coordVector ζ n j) ⊗ₜ[k]
          fun _ => WeylModule.highestWeightVector (CartanDatum.typeA 1) k ζ ![(n : ℤ)]) := by
  classical
  set C := CartanDatum.typeA 1
  set ρ := WeylModule.action C k ζ ![(n : ℤ)]
  set v := WeylModule.highestWeightVector C k ζ ![(n : ℤ)]
  set u := coordVector ζ n j
  have hv := WeylModule.highestWeightVector_mem_weightSpace C k ζ ![(n : ℤ)]
  have hu := Tilting.rankOneCoord_symm_single_mem_weightSpace C k ζ ![(n : ℤ)] n rfl j
  have hc : ∀ y, IsCompl (RestrictedUq.weightSpace ρ y)
      (⨆ z : {z : Fin 1 → ℤ // z ≠ y}, RestrictedUq.weightSpace ρ z) := fun y =>
    WeylModule.isCompl_weightSpace_rankOne C k ζ _ n rfl y
  have hf := WeylModule.finite_support_weightProj_rankOne C k ζ ![(n : ℤ)] n rfl
  have hP : ∀ {x : Fin 1 → ℤ} {z} (_ : z ∈ RestrictedUq.weightSpace ρ x) (y : Fin 1 → ℤ),
      diagonal (fun _ : Unit => RestrictedUq.weightProj ρ y) (fun _ => z) =
        if y = x then (fun _ => z) else (0 : Unit → WeylModule C k ζ ![(n : ℤ)]) := by
    intro x z hz y
    funext t
    simp only [diagonal, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    split_ifs with h
    · rw [h]
      exact RestrictedUq.weightProj_apply_of_mem ρ (hc x) hz
    · exact RestrictedUq.weightProj_apply_of_mem_of_ne ρ (Ne.symm h) hz
  have hsum : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (M := Unit → WeylModule C k ζ ![(n : ℤ)]) (N := Unit → WeylModule C k ζ ![(n : ℤ)])
      (∑ᶠ z : (Fin 1 → ℤ) × (Fin 1 → ℤ), ((s ^ pairingExponent C z.1 z.2 : kˣ) : k) •
        (diagonal (fun _ : Unit => RestrictedUq.weightProj ρ z.1) ⊗ₜ[k]
          diagonal (fun _ : Unit => RestrictedUq.weightProj ρ z.2)))
      ((fun _ => v) ⊗ₜ[k] fun _ => u) =
        ((s ^ pairingExponent C ![(n : ℤ)] (fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) : kˣ) : k) •
          ((fun _ => v) ⊗ₜ[k] fun _ => u) := by
    let S := hf.toFinset ∪ {![(n : ℤ)], fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ)}
    have hz : ∀ y, y ∉ S → diagonal (fun _ : Unit => RestrictedUq.weightProj ρ y) = 0 := by
      intro y hy
      have : RestrictedUq.weightProj ρ y = 0 := by
        by_contra h
        exact hy (Finset.mem_union_left _ (hf.mem_toFinset.mpr h))
      ext z t
      simp [diagonal, this]
    rw [WeightData.finsum_prod_eq_sum _ S S (by
      rintro a b (h | h) <;> rw [hz _ h] <;> simp)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
      hP (z := v) hv, hP (z := u) hu,
      TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero, Finset.sum_ite_eq']
    simp [S]
  have he : ∀ t : ℕ, t ≠ 0 → ∀ i : Fin 1,
      diagonal (fun _ : Unit => ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i t))
        (fun _ : Unit => v) = 0 := by
    intro t ht i
    funext r
    exact WeylModule.E_smul_highestWeightVector C k ζ _ i ht
  rw [crossing, LinearMap.comp_apply]
  simp only [rMatrixFormula, List.length_singleton, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, map_mul, Module.End.mul_apply, Fin.val_zero,
    List.take_zero, List.get_eq_getElem, List.getElem_cons_zero, braidConj, List.foldr_nil]
  rw [RestrictedUq.endTensorEnd_finsum_smul_tmul_apply_tmul _ _ _ (n + 1) _
    (RestrictedUq.coeff_zero _) _ _ (fun t ht => he t ht _), hsum, map_smul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, pairingExponent_typeA_one]
  · rfl
  · intro t ht
    ext z r
    have h := WeylModule.action_E_of_lt C k ζ ![(n : ℤ)] n rfl 0 (show n < t by omega)
    simp [diagonal, ρ]
    exact LinearMap.congr_fun h _
  · ext z r
    simp [diagonal, RestrictedUq.E_zero, ρ]
  · ext z r
    simp [diagonal, RestrictedUq.F_zero]

/-- `K_{2ρ}` multiplies a highest weight vector of weight `n` by `ζ ^ n`. -/
theorem pivot_highestWeight :
    pivot (CartanDatum.typeA 1) (weylFamily ζ n) ()
        (fun _ => WeylModule.highestWeightVector (CartanDatum.typeA 1) k ζ ![(n : ℤ)]) =
      fun _ => ((ζ ^ (n : ℤ) : kˣ) : k) •
        WeylModule.highestWeightVector (CartanDatum.typeA 1) k ζ ![(n : ℤ)] := by
  funext r
  simp only [pivot, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
    Pi.single_eq_same]
  rw [CartanDatum.twoRho_typeA_one, ← WeylModule.smul_eq_action,
    WeylModule.K_root_smul_highestWeightVector]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one]
  rfl

/-- The invariant of the unknot coloured `n` in type `A₁` is the quantum integer `[n + 1]`. -/
theorem isColouredBraidInvariant_unknot_iff (hs : s ^ 2 = ζ) (β : Braid.BraidGroup 1) (x : k) :
    IsColouredBraidInvariant (CartanDatum.typeA 1) ζ s β (fun _ => ![(n : ℤ)]) x ↔
      x = QuantumGroup.qInt ζ ((n : ℤ) + 1) := by
  have hn : ∀ c : Set.range (fun _ : Fin 1 => ![(n : ℤ)]), (c : Fin 1 → ℤ) default = n := by
    rintro ⟨c, p, rfl⟩
    rfl
  have (c : Set.range (fun _ : Fin 1 => ![(n : ℤ)])) :
      Module.Free k (WeylModule (CartanDatum.typeA 1) k ζ c) :=
    Module.Free.of_equiv (WeylModule.rankOneCoord _ k ζ _ n (hn c)).symm
  have (c : Set.range (fun _ : Fin 1 => ![(n : ℤ)])) :
      Module.Finite k (WeylModule (CartanDatum.typeA 1) k ζ c) :=
    Module.Finite.equiv (WeylModule.rankOneCoord _ k ζ _ n (hn c)).symm
  have hq : LinearMap.trace k (WeylModule (CartanDatum.typeA 1) k ζ ![(n : ℤ)])
      (WeylModule.action (CartanDatum.typeA 1) k ζ ![(n : ℤ)]
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
          (CartanDatum.typeA 1).twoRho)) = QuantumGroup.qInt ζ ((n : ℤ) + 1) := by
    rw [CartanDatum.twoRho_typeA_one, LinearMap.trace_eq_matrix_trace k
      (Module.Basis.ofEquivFun
        (WeylModule.rankOneCoord (CartanDatum.typeA 1) k ζ ![(n : ℤ)] n rfl)),
      Matrix.trace]
    have hd : (CartanDatum.typeA 1).d default = 1 := rfl
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, QuantumGroup.qInt_natCast,
      Finset.sum_congr rfl (g := fun j : Fin (n + 1) =>
        ((ζ ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : kˣ) : k)) fun j _ => ?_,
      Fin.sum_univ_eq_sum_range
        (fun j => ((ζ ^ ((n : ℤ) - 2 * (j : ℤ)) : kˣ) : k)) (n + 1)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      push_cast
      ring
    · rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
        Module.Basis.coe_ofEquivFun, ← WeylModule.smul_eq_action]
      beta_reduce
      erw [K_root_smul_rankOneCoord_symm_single (CartanDatum.typeA 1) k ζ ![(n : ℤ)] n rfl 0 j]
      rw [map_smul, LinearEquiv.apply_symm_apply,
        Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hd, pow_one]
  have hC := CartanDatum.isFiniteType_typeA_one
  have hl : ∀ (c : Set.range fun _ : Fin 1 => ![(n : ℤ)]) (i : Fin 1),
      0 ≤ (c : Fin 1 → ℤ) i := by
    rintro ⟨c, p, rfl⟩ i
    simp
  have hL : s ^ (CartanDatum.typeA 1).formDenominator = ζ := by
    rw [CartanDatum.formDenominator_typeA1]
    exact hs
  have := Fintype.ofFinite (Set.range fun _ : Fin 1 => ![(n : ℤ)])
  have hu : ∀ w, (CartanDatum.typeA 1).IsLongestWord w → IsUnit (crossing (CartanDatum.typeA 1) s
      (fun c : Set.range (fun _ : Fin 1 => ![(n : ℤ)]) =>
        WeylModule.action (CartanDatum.typeA 1) k ζ c) w) := fun w _ => by
    classical
    rw [crossing_eq_weylCrossing]
    exact isUnit_weylCrossing hC hl hL w
  have key := isBraidQuantumTrace_one_strand_iff hC hu hL β
    (Set.rangeFactorization fun _ : Fin 1 => ![(n : ℤ)]) x
  rw [Set.rangeFactorization_coe] at key
  exact ⟨fun ⟨_, _, h⟩ => (key.1 h).trans hq,
    fun h => ⟨hC, hl, key.2 (h.trans hq.symm)⟩⟩

/-- The closure of one crossing of sign `e` on two strands coloured `n`, the unknot with a kink,
has the invariant `[n + 1] s ^ (e n (n + 2))` in type `A₁`. -/
theorem isColouredBraidInvariant_kink (hs : s ^ 2 = ζ) (e : ℤˣ) :
    IsColouredBraidInvariant (CartanDatum.typeA 1) ζ s
      (Braid.BraidGroup.σ (n := 2) 0 ^ (e : ℤ)) (fun _ => ![(n : ℤ)])
      (QuantumGroup.qInt ζ ((n : ℤ) + 1) *
        ((s ^ ((e : ℤ) * ((n : ℤ) * ((n : ℤ) + 2))) : kˣ) : k)) := by
  have hL : s ^ (CartanDatum.typeA 1).formDenominator = ζ := by
    rw [CartanDatum.formDenominator_typeA1]
    exact hs
  have h1 := ((isColouredBraidInvariant_unknot_iff ζ s n hs 1 _).2 rfl).2.2
  have hpos : ∀ (c : Set.range fun _ : Fin 1 => ![(n : ℤ)]) (i : Fin 1), 0 ≤ (c : Fin 1 → ℤ) i := by
    rintro ⟨c, p, rfl⟩ i
    simp
  have hr : Set.range (fun _ : Fin 1 => ![(n : ℤ)]) = Set.range fun _ : Fin 2 => ![(n : ℤ)] := by
    rw [Set.range_const, Set.range_const]
  have hpos' : ∀ (c : Set.range fun _ : Fin 2 => ![(n : ℤ)]) (i : Fin 1),
      0 ≤ (c : Fin 1 → ℤ) i := by
    rintro ⟨c, p, rfl⟩ i
    simp
  have hC := CartanDatum.isFiniteType_typeA_one
  have := free_weylModules hC (k := k) ζ hpos
  have := finite_weylModules hC (k := k) ζ hpos
  have := free_weylModules hC (k := k) ζ hpos'
  have := finite_weylModules hC (k := k) ζ hpos'
  have := Fintype.ofFinite (Set.range fun _ : Fin 1 => ![(n : ℤ)])
  have h2 := (h1.stabilisation (CartanDatum.isFiniteType_typeA_one) hpos hL e).congr_set hr
    (col' := Set.rangeFactorization fun _ : Fin 2 => ![(n : ℤ)]) fun p => by
      induction p using Fin.lastCases with
      | last => rw [Fin.snoc_last]; rfl
      | cast i => rw [Fin.snoc_castSucc]; rfl
  rw [map_one, one_mul, pairingExponent_typeA_one] at h2
  exact ⟨hC, hpos', h2⟩

/-- Nothing is an invariant unless `s ^ L = ζ`. -/
theorem not_isColouredBraidInvariant (hs : s ^ 2 ≠ ζ) {m : ℕ} (β : Braid.BraidGroup m)
    (colour : Fin m → Fin 1 → ℤ) (x : k) :
    ¬ IsColouredBraidInvariant (CartanDatum.typeA 1) ζ s β colour x := by
  rintro ⟨_, _, h⟩
  exact hs (CartanDatum.formDenominator_typeA1 ▸ h.1)

/-- No scalar is a quantum trace, in any modules, unless `s ^ L = ζ`. -/
theorem not_isBraidQuantumTrace_root (hs : s ^ 2 ≠ ζ) {m : ℕ} (β : Braid.BraidGroup m)
    (colour : Fin m → Unit) (x : k)
    [Module.Free k (Unit → WeylModule (CartanDatum.typeA 1) k ζ ![(n : ℤ)])]
    [Module.Finite k (Unit → WeylModule (CartanDatum.typeA 1) k ζ ![(n : ℤ)])] :
    ¬ IsBraidQuantumTrace (CartanDatum.typeA 1) s (weylFamily ζ n) β colour x :=
  fun h => hs (CartanDatum.formDenominator_typeA1 ▸ h.1)

/-- The colours must be dominant: the unknot coloured by a negative weight has no invariant. -/
theorem not_isColouredBraidInvariant_negative (β : Braid.BraidGroup 1) (x : k) :
    ¬ IsColouredBraidInvariant (CartanDatum.typeA 1) ζ s β (fun _ => ![-1]) x := by
  rintro ⟨_, hl, -⟩
  simpa using hl ⟨_, 0, rfl⟩ 0

/-- The colours must be constant on the components of the closure. -/
theorem not_isColouredBraidInvariant_colour (x : k) :
    ¬ IsColouredBraidInvariant (CartanDatum.typeA 1) ζ s (Braid.BraidGroup.σ (n := 2) 0)
      ![![0], ![1]] x := by
  rintro ⟨_, _, h⟩
  have h0 := congrArg Subtype.val (h.2.1 0)
  simp [Braid.BraidGroup.toPerm, Braid.BraidGroup.adjSwap, Set.rangeFactorization] at h0

/-- A quantum trace asks the colours to be constant on the cycles of the braid: the two strands
of a crossing cannot carry two different modules. -/
theorem not_isBraidQuantumTrace_colour {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {J : Type} {V : J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    [Module.Free k (∀ j, V j)] [Module.Finite k (∀ j, V j)]
    (a : ∀ j, RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V j)) {j j' : J}
    (hj : j ≠ j') (x : k) :
    ¬ IsBraidQuantumTrace C s a (Braid.BraidGroup.σ (n := 2) 0) ![j, j'] x := fun h => by
  have h0 := h.2.1 0
  simp [Braid.BraidGroup.toPerm, Braid.BraidGroup.adjSwap] at h0
  exact hj h0.symm

end RankOne

section Links

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type} [CommRing k]
  {ζ s : kˣ}

section Trace

variable {J : Type} [Fintype J] {g : J → I → ℤ}
  [Module.Free k (∀ j, WeylModule C k ζ (g j))] [Module.Finite k (∀ j, WeylModule C k ζ (g j))]

/-- **Existence.** In every finite type and over every ring each braid has a quantum trace in
Weyl modules of dominant weights: one scalar is the trace for all words of the braid and all
reduced words of the longest element. -/
theorem exists_isBraidQuantumTrace_weylModule (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i)
    (hs : s ^ C.formDenominator = ζ) {n : ℕ} (β : Braid.BraidGroup n) (colour : Fin n → J)
    (hcol : ∀ p, colour (Braid.BraidGroup.toPerm n β p) = colour p) :
    ∃! x : k, IsBraidQuantumTrace C s (fun j => WeylModule.action C k ζ (g j)) β colour x :=
  have ⟨x, hx⟩ := exists_isBraidQuantumTrace hC hg hs β colour hcol
  ⟨x, hx, fun _ hy => isBraidQuantumTrace_unique hy hx⟩

/-- **The first Reidemeister move.** A kink of sign `e` on the last strand, of colour `x`,
multiplies the quantum trace by the twist `s ^ (e L (x, x + 2ρ))`, in every finite type. -/
theorem isBraidQuantumTrace_kink (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i)
    (hs : s ^ C.formDenominator = ζ) {n : ℕ} {β : Braid.BraidGroup (n + 1)}
    {colour : Fin (n + 1) → J} {x : k}
    (hx : IsBraidQuantumTrace C s (fun j => WeylModule.action C k ζ (g j)) β colour x) (e : ℤˣ) :
    IsBraidQuantumTrace C s (fun j => WeylModule.action C k ζ (g j))
      (Braid.BraidGroup.inclSucc (n + 1) β *
        Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n) ^ (e : ℤ))
      (Fin.snoc (α := fun _ => J) colour (colour (Fin.last n)))
      (x * ((s ^ ((e : ℤ) * pairingExponent C (g (colour (Fin.last n)))
        (fun i => g (colour (Fin.last n)) i + 2)) : kˣ) : k)) := by
  classical
  exact hx.stabilisation hC hg hs e

/-- **Split strands.** A further strand away from the others, of the colour `j`, multiplies the
quantum trace by the trace of that strand alone. -/
theorem isBraidQuantumTrace_split (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i) {n : ℕ}
    {β : Braid.BraidGroup (n + 1)} {colour : Fin (n + 1) → J} {x : k}
    (hx : IsBraidQuantumTrace C s (fun j => WeylModule.action C k ζ (g j)) β colour x) {j : J}
    {d : k} (hd : IsBraidQuantumTrace C s (fun j => WeylModule.action C k ζ (g j))
      (1 : Braid.BraidGroup 1) (fun _ => j) d) :
    IsBraidQuantumTrace C s (fun j => WeylModule.action C k ζ (g j))
      (Braid.BraidGroup.inclSucc (n + 1) β) (Fin.snoc (α := fun _ => J) colour j) (d * x) := by
  classical
  have hx' : IsBraidQuantumTrace C s (fun j => WeylModule.action C k ζ (g j)) β
      (fun i => Fin.snoc (α := fun _ => J) colour j i.castSucc) x := by
    simpa only [Fin.snoc_castSucc] using hx
  have h := hx'.split hC hg
  rwa [Fin.snoc_last, isBraidQuantumTrace_unique
    (isBraidQuantumTrace_one_strand hC hg hx.1 fun _ => j) hd] at h

end Trace

/-- **Existence.** Every braid with dominant colours that are constant on the components of its
closure has exactly one coloured invariant, in every finite type and over every ring. -/
theorem existsUnique_isColouredBraidInvariant (hC : C.IsFiniteType)
    (hs : s ^ C.formDenominator = ζ) {n : ℕ} (β : Braid.BraidGroup n) (colour : Fin n → I → ℤ)
    (hdom : ∀ p i, 0 ≤ colour p i)
    (hcol : ∀ p, colour (Braid.BraidGroup.toPerm n β p) = colour p) :
    ∃! x : k, IsColouredBraidInvariant C ζ s β colour x := by
  have hl : ∀ c : Set.range colour, ∀ i, 0 ≤ (c : I → ℤ) i := by
    rintro ⟨_, p, rfl⟩
    exact hdom p
  have := free_weylModules hC (k := k) ζ hl
  have := finite_weylModules hC (k := k) ζ hl
  have := Fintype.ofFinite (Set.range colour)
  obtain ⟨x, hx, hu⟩ := exists_isBraidQuantumTrace_weylModule (k := k) hC hl hs β
    (Set.rangeFactorization colour) fun p => Subtype.ext (hcol p)
  exact ⟨x, ⟨hC, hl, hx⟩, fun y hy => hu y hy.2.2⟩

/-- The coloured invariant has at most one value. -/
theorem isColouredBraidInvariant_unique {n : ℕ} {β : Braid.BraidGroup n} {colour : Fin n → I → ℤ}
    {x y : k} (hx : IsColouredBraidInvariant C ζ s β colour x)
    (hy : IsColouredBraidInvariant C ζ s β colour y) : x = y := by
  have := free_weylModules hx.1 (k := k) ζ hx.2.1
  have := finite_weylModules hx.1 (k := k) ζ hx.2.1
  exact isBraidQuantumTrace_unique hx.2.2 hy.2.2

/-- The unknot has the value at `ρ` of the character of its colour. -/
theorem isColouredBraidInvariant_unknot (hC : C.IsFiniteType) (hs : s ^ C.formDenominator = ζ)
    {x : I → ℤ} (hx : ∀ i, 0 ≤ x i) :
    IsColouredBraidInvariant C ζ s (1 : Braid.BraidGroup 1) (fun _ => x)
      (characterValue C s x C.rho) := by
  have hl : ∀ c : Set.range fun _ : Fin 1 => x, ∀ i, 0 ≤ (c : I → ℤ) i := by
    rintro ⟨_, p, rfl⟩
    exact hx
  have := free_weylModules hC (k := k) ζ hl
  have := finite_weylModules hC (k := k) ζ hl
  have := Fintype.ofFinite (Set.range fun _ : Fin 1 => x)
  exact ⟨hC, hl, isBraidQuantumTrace_one_strand (g := fun c : Set.range fun _ : Fin 1 => x =>
    (c : I → ℤ)) hC hl hs _⟩

/-- **Weyl's formula.** Over a field the invariant `a` of the unknot with the colour `x` is the
quantum dimension of its Weyl module: `a ∏ (ζ ^ (β, ρ) - ζ ^ (-(β, ρ)))` is
`∏ (ζ ^ (β, x + ρ) - ζ ^ (-(β, x + ρ)))`, the products over the positive roots `β`. -/
theorem isColouredBraidInvariant_unknot_mul {F : Type} [Field F] {ζ s : Fˣ} {x : I → ℤ} {a : F}
    (ha : IsColouredBraidInvariant C ζ s (1 : Braid.BraidGroup 1) (fun _ => x) a) :
    a * C.qWeylProduct ζ C.rho = C.qWeylProduct ζ (x + C.rho) := by
  rw [isColouredBraidInvariant_unique ha (isColouredBraidInvariant_unknot ha.1 ha.2.2.1
      fun i => ha.2.1 ⟨x, 0, rfl⟩ i), characterValue_rho_mul_qWeylProduct ha.1 ha.2.2.1]

/-- **Two colours.** The unlink of two components has the product of the values of its
components. -/
theorem isColouredBraidInvariant_unlink_mul {x y : I → ℤ} {a b : k}
    (ha : IsColouredBraidInvariant C ζ s (1 : Braid.BraidGroup 1) (fun _ => x) a)
    (hb : IsColouredBraidInvariant C ζ s (1 : Braid.BraidGroup 1) (fun _ => y) b) :
    IsColouredBraidInvariant C ζ s (1 : Braid.BraidGroup 2) ![x, y] (a * b) := by
  have hx := fun i => ha.2.1 ⟨x, 0, rfl⟩ i
  have hy := fun i => hb.2.1 ⟨y, 0, rfl⟩ i
  have hs := ha.2.2.1
  rw [isColouredBraidInvariant_unique ha (isColouredBraidInvariant_unknot ha.1 hs hx),
    isColouredBraidInvariant_unique hb (isColouredBraidInvariant_unknot ha.1 hs hy), mul_comm]
  exact isColouredBraidInvariant_unlink ha.1 hs hx hy

/-- **The Hopf link with two colours**, in every finite type: its value `a` with the colours `x`,
`y` is a quotient of alternating sums over the Weyl group, of the powers
`s ^ (2 L (w (x + ρ), y + ρ))` and of the same for `x = y = 0`. -/
theorem isColouredBraidInvariant_hopf_mul {x y : I → ℤ} {a : k}
    (ha : IsColouredBraidInvariant C ζ s (Braid.BraidGroup.σ (n := 2) 0 ^ 2) ![x, y] a) :
    alternantValue C s C.rho C.rho * a = alternantValue C s (x + C.rho) (y + C.rho) := by
  rw [isColouredBraidInvariant_unique ha (isColouredBraidInvariant_hopf ha.1 ha.2.2.1
    (fun i => ha.2.1 ⟨x, 0, rfl⟩ i) fun i => ha.2.1 ⟨y, 1, rfl⟩ i), alternantValue_mul_hopf ha.1]

/-- The Hopf link with the colours `m` and `n` in type `A₁` has the value `[(m + 1) (n + 1)]`. -/
theorem isColouredBraidInvariant_hopf_typeA1 (hs : s ^ 2 = ζ) (m n : ℕ) :
    IsColouredBraidInvariant (CartanDatum.typeA 1) ζ s (Braid.BraidGroup.σ (n := 2) 0 ^ 2)
      ![fun _ => m, fun _ => n] (qInt ζ ((m + 1) * (n + 1))) :=
  isColouredBraidInvariant_hopf_typeA_one hs m n

/-- Rank two: the unknot coloured by the vector module of type `A₂` has the value
`[3] = ζ ^ 2 + 1 + ζ ^ (-2)`. -/
theorem isColouredBraidInvariant_unknot_typeA2 (hs : s ^ 3 = ζ) :
    IsColouredBraidInvariant (CartanDatum.typeA 2) ζ s (1 : Braid.BraidGroup 1)
      (fun _ => ![1, 0]) (qInt ζ 3) := by
  have h := isColouredBraidInvariant_unknot (C := CartanDatum.typeA 2) (ζ := ζ) (s := s)
    (CartanDatum.isFiniteType_typeA 2) (by rw [formDenominator_typeA]; exact hs)
    (x := ![1, 0]) (by decide)
  have h3 : qInt ζ 3 = ((s ^ (6 : ℤ) : kˣ) : k) + 1 + ((s ^ (-6 : ℤ) : kˣ) : k) := by
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, qInt_natCast, ← hs, ← zpow_natCast]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← zpow_mul]
    norm_num
  rw [characterValue_typeA_two] at h
  rw [h3]
  simpa [CartanDatum.rho] using h

/-- Rank two: the Hopf link with both strands coloured by the vector module of type `A₂` has the
value `(s ^ 10 + s ^ (-2) + s ^ (-8)) [3]`. -/
theorem isColouredBraidInvariant_hopf_typeA2 (hs : s ^ 3 = ζ) :
    IsColouredBraidInvariant (CartanDatum.typeA 2) ζ s (Braid.BraidGroup.σ (n := 2) 0 ^ 2)
      ![![1, 0], ![1, 0]] ((((s ^ (10 : ℤ) : kˣ) : k) + ((s ^ (-2 : ℤ) : kˣ) : k) +
        ((s ^ (-8 : ℤ) : kˣ) : k)) * qInt ζ 3) :=
  isColouredBraidInvariant_hopf_typeA_two hs

end Links

end Export.ColouredBraidSanity

import Canon.Lemmas.QuantumGroup.ParameterOne
import Canon.Lemmas.RootSystem.LongestWords
import Canon.RingTheory.HopfAlgebra.Pointed.Lifting
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Root vectors of type `A₁`

The root system of type `A₁`, Lusztig's root vector for `sl₂`, and a linking datum of type `A₁` over
the group of ninth roots of unity, for which the power of the character in the root vector relation
is trivial, but the power of the group element is not.

## Main definitions

* `ComplementaryLemmas.TypeA1.rootPairing`, `ComplementaryLemmas.TypeA1.base`: the root system and its base.
* `ComplementaryLemmas.TypeA1.rootVectors`: Lusztig's root vector.
* `ComplementaryLemmas.TypeA1.linkingDatum`: the linking datum.
-/

open QuantumGroup

namespace ComplementaryLemmas.TypeA1

/-- The root system `A₁` on `ℚ`, with the roots `±1`. -/
def rootPairing : RootPairing Bool ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := by
    have h : Function.Bijective (LinearMap.mul ℚ ℚ) := by
      refine ⟨fun x y h => by simpa using LinearMap.congr_fun h 1, fun f => ⟨f 1, ?_⟩⟩
      ext
      simp
    refine ⟨h, ?_⟩
    convert h using 1
    ext
    simp
  root := ⟨fun b => if b then 1 else -1, by
    intro a b h
    revert h
    cases a <;> cases b <;> norm_num⟩
  coroot := ⟨fun b => if b then 2 else -2, by
    intro a b h
    revert h
    cases a <;> cases b <;> norm_num⟩
  root_coroot_two i := by
    cases i
    · exact (by norm_num : (-1 : ℚ) * -2 = 2)
    · exact (by norm_num : (1 : ℚ) * 2 = 2)
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j
    · exact (by norm_num : (-1 : ℚ) - (-1 * -2) * -1 = 1)
    · exact (by norm_num : (1 : ℚ) - (1 * -2) * -1 = -1)
    · exact (by norm_num : (-1 : ℚ) - (-1 * 2) * 1 = 1)
    · exact (by norm_num : (1 : ℚ) - (1 * 2) * 1 = -1)
  reflectionPerm_coroot i j := by
    cases i <;> cases j
    · exact (by norm_num : (-2 : ℚ) - (-1 * -2) * -2 = 2)
    · exact (by norm_num : (2 : ℚ) - (-1 * 2) * -2 = -2)
    · exact (by norm_num : (-2 : ℚ) - (1 * -2) * 2 = 2)
    · exact (by norm_num : (2 : ℚ) - (1 * 2) * 2 = -2)

instance : rootPairing.IsRootSystem where
  span_root_eq_top := by
    refine eq_top_iff.2 fun x _ => ?_
    have h : (1 : ℚ) ∈ rootPairing.rootSpan ℚ := Submodule.subset_span ⟨true, rfl⟩
    exact (mul_one x) ▸ Submodule.smul_mem _ x h
  span_coroot_eq_top := by
    refine eq_top_iff.2 fun x _ => ?_
    have h : (2 : ℚ) ∈ rootPairing.corootSpan ℚ := Submodule.subset_span ⟨true, rfl⟩
    exact (div_mul_cancel₀ x two_ne_zero) ▸ Submodule.smul_mem _ (x / 2) h

instance : rootPairing.IsCrystallographic :=
  ⟨fun i j => by
    cases i <;> cases j
    · exact ⟨2, (by norm_num : ((2 : ℤ) : ℚ) = -1 * -2)⟩
    · exact ⟨-2, (by norm_num : ((-2 : ℤ) : ℚ) = -1 * 2)⟩
    · exact ⟨-2, (by norm_num : ((-2 : ℤ) : ℚ) = 1 * -2)⟩
    · exact ⟨2, (by norm_num : ((2 : ℤ) : ℚ) = 1 * 2)⟩⟩

instance : rootPairing.IsReduced :=
  ⟨fun i j _ => by
    cases i <;> cases j
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr (neg_neg (1 : ℚ)).symm
    · exact .inl rfl⟩

/-- The base of `A₁`. -/
def base : rootPairing.Base where
  support := {true}
  linearIndepOn_root := by
    simpa only [Finset.coe_singleton] using LinearIndepOn.singleton (R := ℚ)
      (v := rootPairing.root) (i := true) (rootPairing.ne_zero true)
  linearIndepOn_coroot := by
    simpa only [Finset.coe_singleton] using LinearIndepOn.singleton (R := ℚ)
      (v := rootPairing.coroot) (i := true) (rootPairing.ne_zero' true)
  root_mem_or_neg_mem j := by
    rw [Finset.coe_singleton, Set.image_singleton]
    cases j
    · exact .inr (AddSubmonoid.subset_closure (neg_neg (1 : ℚ)))
    · exact .inl (AddSubmonoid.subset_closure rfl)
  coroot_mem_or_neg_mem j := by
    rw [Finset.coe_singleton, Set.image_singleton]
    cases j
    · exact .inr (AddSubmonoid.subset_closure (neg_neg (2 : ℚ)))
    · exact .inl (AddSubmonoid.subset_closure rfl)

/-- The only simple root of `A₁`. -/
def baseEquiv : base.support ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨true, Finset.mem_singleton_self _⟩
  left_inv x := Subtype.ext (Finset.mem_singleton.1 x.2).symm
  right_inv _ := Subsingleton.elim _ _

/-- The only positive root of `A₁` is the simple one. -/
theorem eq_true_of_isPos {j : Bool} (hj : base.IsPos j) : j = true := by
  let := rootPairing.indexNeg
  have h1 : base.IsPos true := base.isPos_of_mem_support (Finset.mem_singleton_self true)
  have h2 := RootPairing.Base.IsPos.neg_iff_not base true
  cases j
  · exact absurd h1 (h2.1 hj)
  · rfl

/-- Lusztig's root vector for `sl₂` is the generator `E`. -/
noncomputable def rootVectors {k : Type*} [Field k] (v : kˣ) (hv : ¬IsOfFinOrder v) :
    LusztigRootVectors (Matrix.of fun _ _ => ((v ^ 2 : kˣ) : k))
      (Matrix.diagonal fun _ => 2) base baseEquiv where
  cartanMatrix_eq i j := by
    rw [Subsingleton.elim j i, RootPairing.Base.cartanMatrix_apply_same, Matrix.diagonal_apply_eq]
  datum := .typeA 1
  datum_cartan := by decide
  parameter := v
  not_isOfFinOrder_parameter := hv
  braiding_eq i j := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  root _ := Pi.single 0 1
  root_eq_sum := by
    rintro ⟨j, hj⟩
    obtain rfl := eq_true_of_isPos hj
    rw [Fin.sum_univ_one]
    exact (one_smul _ _).symm
  longestWord := [0]
  isLongestWord := CartanDatum.isLongestWord_typeA_one
  word _ := .of 0
  scalar _ := 1
  degree_word _ := rfl
  smul_braidedBracket_word _ := ⟨(0 : Fin 1), fun i => by
    rw [Subsingleton.elim i 0]
    simp [CartanDatum.wordRoot, CartanDatum.wordProd_nil], by
    rw [Uq.posRootVector_singleton, Units.val_one, one_smul]
    rfl⟩

/-- The number two is not a root of unity. -/
theorem not_isOfFinOrder_two : ¬IsOfFinOrder (Units.mk0 (2 : ℂ) two_ne_zero) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h1 : (2 : ℂ) ^ n = 1 := congrArg Units.val h
  exact (Nat.one_lt_two_pow hn.ne').ne' (by exact_mod_cast h1)

/-- A primitive ninth root of unity. -/
noncomputable def root : rootsOfUnity 9 ℂ :=
  (Complex.isPrimitiveRoot_exp 9 (by norm_num)).toRootsOfUnity

/-- The character `χ(h) = h³` of the group of ninth roots of unity. -/
noncomputable def character : rootsOfUnity 9 ℂ →* ℂˣ :=
  (powMonoidHom 3).comp (rootsOfUnity 9 ℂ).subtype

/-- The order of the primitive ninth root of unity. -/
theorem orderOf_root : orderOf root = 9 := by
  rw [← Subgroup.orderOf_coe, ← orderOf_units]
  exact (Complex.isPrimitiveRoot_exp 9 (by norm_num)).eq_orderOf.symm

/-- The value of the character at the primitive ninth root of unity has the order three. -/
theorem orderOf_character : orderOf (character root) = 3 := by
  change orderOf ((root : ℂˣ) ^ 3) = 3
  rw [orderOf_pow' _ three_ne_zero, Subgroup.orderOf_coe, orderOf_root]
  rfl

/-- The cube of the character is trivial. -/
theorem character_pow : character ^ 3 = 1 := by
  refine MonoidHom.ext fun h => ?_
  change ((h : ℂˣ) ^ 3) ^ 3 = 1
  rw [← pow_mul]
  exact h.2

/-- The linking datum of type `A₁` over the group of ninth roots of unity, with a generator `g` and
the character `χ(h) = h³`. So `χ(g)` has the order `3`, `χ³ = 1` and `g³ ≠ 1`. -/
noncomputable def linkingDatum :
    LinkingDatumOfFiniteCartanType (Matrix.diagonal fun _ : Fin 1 => (2 : ℤ))
      (rootsOfUnity 9 ℂ) ℂ where
  g _ := root
  χ _ := character
  realization i j := by
    rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq]
    exact (sq _).symm
  finite := inferInstance
  cartan := ⟨by decide, fun i j hij => absurd (Subsingleton.elim i j) hij, fun i j => by
    rw [Subsingleton.elim i j]⟩
  cartan_det_pos s := by
    rw [Matrix.submatrix_diagonal _ _ Subtype.coe_injective, Matrix.det_diagonal]
    exact Finset.prod_pos fun _ _ => by norm_num
  ne_one _ h := by
    have h1 := orderOf_character
    rw [h, orderOf_one] at h1
    norm_num at h1
  odd_orderOf _ _ := by
    rw [orderOf_character]
    decide
  coprime_three i j h := by
    rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq] at h
    norm_num at h
  linking := ⟨fun _ _ => 0, fun _ _ _ => rfl⟩

end ComplementaryLemmas.TypeA1

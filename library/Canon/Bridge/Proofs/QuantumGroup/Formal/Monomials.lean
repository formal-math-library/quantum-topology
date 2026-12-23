/-
Root vectors and monomials of `U_√h` in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Hopf
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Braid

/-!
# Root vectors and monomials of `U_√h` in the two parts of the library

Lusztig's symmetries descend to `U_ℏ`, so the substitutions of this library along a word compute
the other part of the library's root vectors.  The monomials `e_h(n)` of this library are then its PBW
monomials.

## Main statements

* `Bridge.UhFormal.posRootVector_eq`, `Bridge.UhFormal.negRootVector_eq`: the root vectors.
* `Bridge.UhFormal.pbwElement_eq`: the monomials.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {C : CartanDatum I}

/-- `ofFormal` is semilinear along `ℏ ↦ X ^ 2`. -/
theorem ofFormal_algebraMap (r : k⟦X⟧) :
    ofFormal C (algebraMap k⟦X⟧ (Canon.FormalQuantumGroup C.toOther.a (scaling k C)) r) =
      algebraMap k⟦X⟧ (U k C) (Canon.HAdic.squareParameter (k := k) r) :=
  (single k C).injective <| by rw [single_ofFormal, rootLeg_algebraMap, AlgEquiv.commutes]

/-- `ofFormal` is semilinear along `ℏ ↦ X ^ 2`. -/
theorem ofFormal_smul (r : k⟦X⟧) (x : Canon.FormalQuantumGroup C.toOther.a (scaling k C)) :
    ofFormal C (r • x) = Canon.HAdic.squareParameter (k := k) r • ofFormal C x := by
  rw [Algebra.smul_def, map_mul, ofFormal_algebraMap, ← Algebra.smul_def]

/-- The parameter of a letter, to an integer power. -/
theorem squareParameter_q_zpow (i : I) (z : ℤ) :
    Canon.HAdic.squareParameter (k := k)
        ((q (scaling k C) i ^ z : k⟦X⟧ˣ) : k⟦X⟧) =
      (((QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d i) ^ z : k⟦X⟧ˣ) : k⟦X⟧) := by
  change (Canon.HAdic.squareParameter (k := k) (A := k)).toRingHom _ = _
  rw [QuantumGroup.map_val_zpow]
  exact congrArg (fun u : k⟦X⟧ˣ => ((u ^ z : k⟦X⟧ˣ) : k⟦X⟧))
    (Units.ext (squareParameter_q C i))

/-- The inverse quantum factorial. -/
theorem squareParameter_invFactorial (i : I) (n : ℕ) :
    Canon.HAdic.squareParameter (k := k) (invFactorial (scaling k C) i n) =
      Ring.inverse (QuantumGroup.qFactorial
        (QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d i) n) := by
  rw [invFactorial, QuantumGroup.otherQFactorial_eq]
  change (Canon.HAdic.squareParameter (k := k) (A := k)).toRingHom _ = _
  rw [← QuantumGroup.ringInverse_map_of_isUnit _ (by
      rw [← QuantumGroup.otherQFactorial_eq]; exact isUnit_qFactorial_q _ i n),
    QuantumGroup.map_qFactorial]
  exact congrArg (fun u : k⟦X⟧ˣ => Ring.inverse (QuantumGroup.qFactorial u n))
    (Units.ext (squareParameter_q C i))

variable [Fintype I]

/-- `K i` is the element of the simple root. -/
theorem formal_K_single [DecidableEq I] (i : I) :
    K C.toOther.a (scaling k C) (Finsupp.single i (1 : ℤ)) =
      Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (kSeries (scaling k C) i (freeH i)) := by
  rw [K, kSeries, Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
    (by simp)]
  simp

/-- The inverse of `K i` is the element of the negative simple root. -/
theorem formal_K_single_neg [DecidableEq I] (i : I) :
    K C.toOther.a (scaling k C) (Finsupp.single i (-1 : ℤ)) =
      Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (kSeries (scaling k C) i (-freeH i)) := by
  rw [K, kSeries, Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
    (by simp)]
  simp

section Symbols

variable [DecidableEq I]
  (ρ : Canon.FormalQuantumGroup C.toOther.a (scaling k C) →+* U k C)

/-- The values on the four kinds of symbols of a map out of `U_ℏ`. -/
def symbolLift : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I) →ₐ[k⟦X⟧] U k C :=
  FreeAlgebra.lift k⟦X⟧ (Sum.elim (fun j => ρ (E C.toOther.a (scaling k C) j))
    (Sum.elim (fun j => ρ (F C.toOther.a (scaling k C) j))
      (Sum.elim (fun j => ρ (K C.toOther.a (scaling k C) (Finsupp.single j (1 : ℤ))))
        fun j => ρ (K C.toOther.a (scaling k C) (Finsupp.single j (-1 : ℤ))))))

variable
  (hρ : ∀ (r : k⟦X⟧) x, ρ (r • x) = Canon.HAdic.squareParameter (k := k) r • ρ x)

omit [Fintype I] [DecidableEq I] in
include hρ in
/-- A summand of the value of a symmetry. -/
theorem map_summand (c : k⟦X⟧) (x y : Free I k) (n m : ℕ) :
    ρ (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (scalarSeries c * PowerSeries.C (x ^ n * y * x ^ m))) =
      Canon.HAdic.squareParameter (k := k) c •
        (ρ (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) (PowerSeries.C x)) ^ n *
          ρ (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) (PowerSeries.C y)) *
          ρ (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) (PowerSeries.C x)) ^ m) := by
  rw [mk_scalarSeries_mul, hρ]
  simp only [map_mul, map_pow]

include hρ in
/-- The substitution at a letter is the symmetry of the letter. -/
theorem symbolLift_comp_braidSubst (i : I)
    (T : Canon.FormalQuantumGroup C.toOther.a (scaling k C) →ₐ[k⟦X⟧]
      Canon.FormalQuantumGroup C.toOther.a (scaling k C))
    (hT : ∀ u, T (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) u) =
      Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (Canon.HAdic.extend (braidSymmetry C.toOther.a (scaling k C) i) u)) :
    (symbolLift ρ).comp
        (QuantumGroup.braidSubst k⟦X⟧ (QuantumGroup.UhB.q k (UhSqrt.parameter k)) C i) =
      symbolLift (ρ.comp T.toRingHom) := by
  have hK : ∀ (γ : I →₀ ℤ), T (K C.toOther.a (scaling k C) γ) =
      K C.toOther.a (scaling k C) (C.toOther.rootLattice.reflection i γ) :=
    braidSymmetry_K hT (fun l => scaling_val k C l)
  have hrefl : ∀ (j : I) (e : ℤ), C.toOther.rootLattice.reflection i (Finsupp.single j e) =
      Finsupp.single j e - Finsupp.single i (C.cartan i j * e) := fun j e => by
    rw [← Canon.CartanDatum.simpleReflection,
      QuantumGroup.CartanDatum.simpleReflection_toOther_apply,
      QuantumGroup.CartanDatum.rootLatticeReflection_apply]
    simp [QuantumGroup.CartanDatum.simpleCoroot, mul_comm]
  refine FreeAlgebra.hom_ext (funext fun z => ?_)
  simp only [Function.comp_apply, AlgHom.comp_apply, QuantumGroup.braidSubst,
    FreeAlgebra.lift_ι_apply]
  rcases z with j | j | j | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [show symbolLift (ρ.comp T.toRingHom) (FreeAlgebra.ι k⟦X⟧ (Sum.inl j)) =
        ρ (T (E C.toOther.a (scaling k C) j)) by simp [symbolLift]]
    rw [E, hT, Canon.HAdic.extend_apply_C,
      (braidSymmetry_generators C.toOther.a (scaling k C) i j).2.1]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl, map_neg, map_mul, map_neg, map_neg, map_mul, map_mul,
        ← formal_K_single]
      simp [symbolLift, F]
    · rw [if_neg hji, if_neg hji, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_summand ρ hρ]
      simp only [QuantumGroup.dividedPowerB, map_mul, map_smul, map_pow, symbolLift,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, smul_mul_assoc, mul_smul_comm, smul_smul,
        squareParameter_q_zpow, squareParameter_invFactorial, map_neg, map_one, E]
      congr 1
      simp only [QuantumGroup.CartanDatum.toOther_a]
      ring
  · rw [show symbolLift (ρ.comp T.toRingHom) (FreeAlgebra.ι k⟦X⟧ (Sum.inr (Sum.inl j))) =
        ρ (T (F C.toOther.a (scaling k C) j)) by simp [symbolLift]]
    rw [F, hT, Canon.HAdic.extend_apply_C,
      (braidSymmetry_generators C.toOther.a (scaling k C) i j).2.2]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl, map_neg, map_mul, map_neg, map_neg, map_mul, map_mul,
        ← formal_K_single_neg]
      simp [symbolLift, E]
    · rw [if_neg hji, if_neg hji, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_summand ρ hρ]
      simp only [QuantumGroup.dividedPowerB, map_mul, map_smul, map_pow, symbolLift,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, smul_mul_assoc, mul_smul_comm,
        smul_smul, squareParameter_q_zpow, squareParameter_invFactorial, map_neg, map_one, F]
      congr 1
      simp only [QuantumGroup.CartanDatum.toOther_a]
      ring
  all_goals
    simp only [symbolLift, map_mul, map_pow, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hK, hrefl, ← map_pow,
      ← map_pow, ← map_mul, ← map_mul, K_pow, K_pow, K_mul_K, K_mul_K]
    congr 2
    ext l
    by_cases hl : l = i
    · subst hl
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        smul_eq_mul]
      omega
    · simp [Finsupp.single_eq_of_ne hl]

include hρ in
/-- The substitutions along a word compute the composite symmetry of the word. -/
theorem symbolLift_foldr (hC : C.IsFiniteType) (w : List I) (j : I) :
    symbolLift ρ (w.foldr
        (fun i x =>
          QuantumGroup.braidSubst k⟦X⟧ (QuantumGroup.UhB.q k (UhSqrt.parameter k)) C i x)
        (FreeAlgebra.ι k⟦X⟧ (Sum.inl j))) =
      ρ (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (braidWord C.toOther.a (scaling k C) w (freeE j))) ∧
    symbolLift ρ (w.foldr
        (fun i x =>
          QuantumGroup.braidSubst k⟦X⟧ (QuantumGroup.UhB.q k (UhSqrt.parameter k)) C i x)
        (FreeAlgebra.ι k⟦X⟧ (Sum.inr (Sum.inl j)))) =
      ρ (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (braidWord C.toOther.a (scaling k C) w (freeF j))) := by
  induction w generalizing ρ with
  | nil => simp [symbolLift, braidWord, Canon.constSeries, E, F]
  | cons i w ih =>
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling (d := scaling k C) (D := C.toOther)
      (C.isFiniteType_toOther hC) one_ne_zero (fun l => by simp) i
    have e := ih (ρ.comp T.toRingHom) fun r x => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, hρ]
    constructor <;>
      rw [List.foldr_cons, ← AlgHom.comp_apply, symbolLift_comp_braidSubst ρ hρ i T hT]
    · rw [e.1]
      exact congrArg ρ (hT _)
    · rw [e.2]
      exact congrArg ρ (hT _)

end Symbols

variable [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The element `H_(α_j) = d_j H_j`, as an element of `U_ℏ`. -/
theorem simpleRootH_eq (j : I) :
    QuantumGroup.UhB.simpleRootH k C (UhSqrt.parameter k) j =
      ofFormal C ((scaling k C j : k) • H C.toOther.a (scaling k C) j) := by
  rw [← algebraMap_smul k⟦X⟧ (scaling k C j : k), ofFormal_smul, scaling_val,
    QuantumGroup.UhB.simpleRootH]
  refine (single k C).injective ?_
  rw [map_nsmul, map_smul, single_ofFormal, single_apply, legHom_H, map_natCast, map_natCast,
    Nat.cast_smul_eq_nsmul]

/-- The monomial in the Cartan elements of the simple roots. -/
theorem cartanMonomial_eq (n : I →₀ ℕ) :
    QuantumGroup.UhB.cartanMonomial k C (UhSqrt.parameter k) n =
      ofFormal C (Canon.FormalQuantumGroup.cartanMonomial C.toOther.a (scaling k C) n) := by
  refine Eq.trans ?_ (Finset.map_noncommProd _ _ _ (ofFormal C)).symm
  refine Eq.trans ?_ (Finset.noncommProd_congr (s₁ := Finset.univ)
    (s₂ := n.support ∪ (Finset.univ \ n.support))
    (g := fun j => QuantumGroup.UhB.simpleRootH k C (UhSqrt.parameter k) j ^ n j)
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    (fun j _ => by rw [map_pow, simpleRootH_eq]) _).symm
  refine Eq.trans ?_ (Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff _ _).symm
  rw [
    Finset.noncommProd_eq_pow_card (Finset.univ \ n.support) _ _ 1 (fun j hj => by
      rw [Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hj).2, pow_zero]), one_pow, mul_one]
  rfl

/-- The symbols at `ofFormal` are the generators. -/
theorem symbolLift_ofFormal :
    symbolLift (ofFormal C : Canon.FormalQuantumGroup C.toOther.a (scaling k C) →+* U k C) =
      FreeAlgebra.lift k⟦X⟧ (Sum.elim (QuantumGroup.UhB.E k C (UhSqrt.parameter k))
        (Sum.elim (QuantumGroup.UhB.F k C (UhSqrt.parameter k))
          (Sum.elim (fun i => (QuantumGroup.UhB.K k C (UhSqrt.parameter k) i : U k C))
            fun i =>
              (((QuantumGroup.UhB.K k C (UhSqrt.parameter k) i)⁻¹ : (U k C)ˣ) : U k C)))) := by
  refine FreeAlgebra.hom_ext (funext fun z => (single k C).injective ?_)
  rcases z with j | j | j | j <;>
    simp only [symbolLift, Function.comp_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
      Sum.elim_inr, formal_K_single, formal_K_single_neg, single_ofFormal] <;>
    simp [single_apply, legHom_E, legHom_F, legHom_K, legHom_K_inv]

/-- The root vector `E_γ`. -/
theorem posRootVector_eq (hC : C.IsFiniteType) (w : List I) (r : Fin w.length) :
    QuantumGroup.UhB.posRootVector k C (UhSqrt.parameter k) w r =
      ofFormal C (Canon.FormalQuantumGroup.rootVectorE C.toOther.a (scaling k C) w r) := by
  rw [Canon.FormalQuantumGroup.rootVectorE,
    ← (symbolLift_foldr (ofFormal C) ofFormal_smul hC _ _).1, symbolLift_ofFormal]
  rfl

/-- The root vector `F_γ`. -/
theorem negRootVector_eq (hC : C.IsFiniteType) (w : List I) (r : Fin w.length) :
    QuantumGroup.UhB.negRootVector k C (UhSqrt.parameter k) w r =
      ofFormal C (Canon.FormalQuantumGroup.rootVectorF C.toOther.a (scaling k C) w r) := by
  rw [Canon.FormalQuantumGroup.rootVectorF,
    ← (symbolLift_foldr (ofFormal C) ofFormal_smul hC _ _).2, symbolLift_ofFormal]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- A divided power of an element of `U_ℏ`. -/
theorem dividedPowerB_ofFormal (i : I)
    (x : Canon.FormalQuantumGroup C.toOther.a (scaling k C)) (n : ℕ) :
    QuantumGroup.dividedPowerB (QuantumGroup.UhB.q k (UhSqrt.parameter k) ^ C.d i)
        (ofFormal C x) n =
      ofFormal C (algebraMap k⟦X⟧ _ (invFactorial (scaling k C) i n) * x ^ n) := by
  rw [← Algebra.smul_def, ofFormal_smul, squareParameter_invFactorial, map_pow]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The roots of a word. -/
theorem wordRoot_toOther (w : List I) (r : Fin w.length) :
    C.toOther.wordRoot w r = C.wordRoot w r := by
  rw [Canon.CartanDatum.wordRoot, QuantumGroup.CartanDatum.wordRoot,
    QuantumGroup.CartanDatum.wordProd_toOther_apply]

/-- The monomials `e_h(n)`. -/
theorem pbwElement_eq (hC : C.IsFiniteType) (w : List I)
    (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) :
    QuantumGroup.UhB.pbwElement k C (UhSqrt.parameter k) w n =
      ofFormal C (pbwMonomial C.toOther (scaling k C) w n.1 n.2.1 n.2.2) := by
  rw [QuantumGroup.UhB.pbwElement, pbwMonomial, map_mul, map_mul, map_mul, cartanMonomial_eq,
    rootK_eq_ofFormal, map_list_prod, map_list_prod, List.map_reverse, List.map_reverse,
    List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, ← dividedPowerB_ofFormal, ← posRootVector_eq hC,
    ← negRootVector_eq hC]
  simp only [wordRoot_toOther]
  rfl

end Bridge.UhFormal

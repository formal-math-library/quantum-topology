import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.Signs
import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.Uniqueness
import Canon.Lemmas.FurtherNotions.MathlibLinks.CartanRootSystem
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.PositiveRoots

/-!
# Weight multiplicities and the Weyl character of a Cartan datum

For the root pairing of a Cartan datum of finite type the weight multiplicities that Weyl's formula
gives are the coefficients of the Weyl character of the datum, and so the dimensions of the weight
spaces of the simple modules of the quantum group.
-/

open LaurentPolynomial RootPairing QuantumGroup QuantumGroup.CartanDatum
open FurtherNotions.QuantumGroup.CartanDatum (coe_simpleIndex dotProductEquiv_simpleRoot_single)
open FurtherNotions

namespace ComplementaryLemmas

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)

/-- The simple roots of a Cartan datum of finite type, as a base of its root pairing over the
integers. -/
noncomputable abbrev simpleBase : (hC.rootPairing ℤ).Base :=
  hC.baseOf _ (dotProductEquiv_simpleRoot_single ℤ)

variable [Fintype C.roots]

open scoped Classical in
/-- The sum of the positive roots is twice the Weyl vector. -/
theorem sum_isPos_root : ∑ β with (simpleBase hC).IsPos β, (hC.rootPairing ℤ).root β =
    2 • C.rho := by
  rw [← hC.finsum_toWeight_positiveRoots, finsum_mem_eq_finite_toFinset_sum _
    hC.finite_positiveRoots]
  refine Finset.sum_bij (fun β _ => β.1) (fun β hβ => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun β hβ => ?_) fun β _ => ?_
  · exact (Set.Finite.mem_toFinset _).2 ((hC.isPos_baseOf_iff _ _ β).1 (Finset.mem_filter.1 hβ).2)
  · have h := (Set.Finite.mem_toFinset _).1 hβ
    exact ⟨⟨β, h.1⟩, Finset.mem_filter.2
      ⟨Finset.mem_univ _, (hC.isPos_baseOf_iff _ _ _).2 h⟩, rfl⟩
  · funext i
    exact (hC.rootPairing_root_apply β i).trans Int.cast_id

/-- The dot action of the Weyl group on the weights, `w (l + ρ) - ρ`. -/
theorem weylDot_simpleBase (w : (hC.rootPairing ℤ).weylGroup) (l : I → ℤ) :
    (simpleBase hC).weylDot w l =
      Equiv.weightHom (hC.rootPairing ℤ) w (l + C.rho) - C.rho := by
  have h := two_nsmul_weylDot_zero (simpleBase hC) w
  rw [sum_isPos_root hC, smul_comm, ← smul_sub] at h
  have h' := smul_right_injective _ (two_ne_zero (α := ℕ)) h
  rw [weylDot_eq, h', map_add, add_sub_assoc]
  rfl

/-- The sign given by the number of inversions is the determinant. -/
theorem neg_one_pow_inversionSet_simpleBase (w : (hC.rootPairing ℤ).weylGroup) :
    (-1 : ℤˣ) ^ ((simpleBase hC).inversionSet w).ncard =
      LinearEquiv.det (Equiv.weightHom (hC.rootPairing ℤ) w) := by
  have hs (i : I) : Equiv.weightHom (hC.rootPairing ℤ)
      (weylGroup.ofIdx (hC.rootPairing ℤ) (C.simpleIndex i)) = C.simpleReflectionEquiv i := by
    refine C.eq_simpleReflectionEquiv fun x => ?_
    refine (hC.rootPairing_reflection_apply (C.simpleIndex i) x).trans ?_
    rw [coe_simpleIndex, corootPairing_single_left, toWeight_single]
    rfl
  have hw : Equiv.weightHom (hC.rootPairing ℤ) w ∈ C.weylGroup :=
    hC.range_weylGroup_weightHom.le ⟨w, rfl⟩
  refine C.weylGroup_induction (p := fun g => ∀ w : (hC.rootPairing ℤ).weylGroup,
    Equiv.weightHom (hC.rootPairing ℤ) w = g →
      (-1 : ℤˣ) ^ ((simpleBase hC).inversionSet w).ncard = LinearEquiv.det g) ?_ ?_ hw w rfl
  · intro w h
    obtain rfl : w = 1 := Subtype.ext (Equiv.weightHom_injective _ (h.trans (map_one _).symm))
    have h₁ : (simpleBase hC).inversionSet 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi => hi.2 (by simpa using hi.1)
    rw [h₁, Set.ncard_empty, pow_zero, map_one]
  · intro i g _ hg w h
    have h₁ := hg ((weylGroup.ofIdx (hC.rootPairing ℤ) (C.simpleIndex i))⁻¹ * w) (by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hs, h, inv_mul_cancel_left])
    have h₂ := neg_one_pow_inversionSet_mul (A := ℤˣ) (simpleBase hC)
      (weylGroup.ofIdx (hC.rootPairing ℤ) (C.simpleIndex i))
      ((weylGroup.ofIdx (hC.rootPairing ℤ) (C.simpleIndex i))⁻¹ * w)
    rw [mul_inv_cancel_left, h₁,
      inversionSet_ofIdx _ (Finset.mem_map_of_mem _ (Finset.mem_univ i)),
      Set.ncard_singleton, pow_one] at h₂
    rw [h₂, map_mul, C.det_simpleReflectionEquiv]

/-- The alternant of the root pairing is the alternant of the Cartan datum, up to the shift by the
Weyl vector. -/
theorem weylAlternant_simpleBase (l : I → ℤ) : (simpleBase hC).weylAlternant l =
    AddMonoidAlgebra.single (-C.rho) 1 * AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℤ[T;T⁻¹])
      (C.weylAlternant (l + C.rho)) := by
  have := hC.finite_weylGroup
  let e (w : (hC.rootPairing ℤ).weylGroup) : C.weylGroup :=
    ⟨Equiv.weightHom (hC.rootPairing ℤ) w, hC.range_weylGroup_weightHom.le ⟨w, rfl⟩⟩
  have he : Function.Bijective e := by
    refine ⟨fun w w' h => Subtype.ext (Equiv.weightHom_injective _ (congrArg Subtype.val h)), ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨w, rfl⟩ := hC.range_weylGroup_weightHom.ge hg
    exact ⟨w, rfl⟩
  let φ := (AddMonoidHom.mulLeft (AddMonoidAlgebra.single (-C.rho) (1 : ℤ[T;T⁻¹]))).comp
    (AddMonoidAlgebra.mapRingHom (I → ℤ) (Int.castRingHom ℤ[T;T⁻¹])).toAddMonoidHom
  refine Eq.trans ?_ (φ.map_finsum (Set.toFinite _)).symm
  refine finsum_eq_of_bijective e he fun w => ?_
  change _ = AddMonoidAlgebra.single (-C.rho) (1 : ℤ[T;T⁻¹]) *
    AddMonoidAlgebra.mapRingHom (I → ℤ) (Int.castRingHom ℤ[T;T⁻¹]) (AddMonoidAlgebra.single _ _)
  rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.single_mul_single, one_mul,
    weylDot_simpleBase, sub_eq_neg_add, ← neg_one_pow_inversionSet_simpleBase]
  refine congrArg (AddMonoidAlgebra.single _) ?_
  simp

/-- The Weyl character of a Cartan datum of finite type solves Weyl's formula for its root
pairing. -/
theorem isWeylCharacter_coeff_weylCharacter {l : I → ℤ} (hl : C.IsDominant l) :
    IsWeylCharacter (simpleBase hC) l (C.weylCharacter l).coeff := by
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hβ
    have h := hC.rootPairing_coroot'_intCast (R := ℤ) (C.simpleIndex i) l
    rw [coe_simpleIndex, corootPairing_single_left] at h
    exact h.ge.trans' (hl i)
  · have h : ((C.weylCharacter l).coeff.sum fun μ n =>
        AddMonoidAlgebra.single μ (n : ℤ[T;T⁻¹])) =
        AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℤ[T;T⁻¹]) (C.weylCharacter l) := by
      ext μ : 2
      rw [coeff_character, AddMonoidAlgebra.coeff_mapRingHom]
      rfl
    rw [h, weylAlternant_simpleBase, weylAlternant_simpleBase, zero_add, mul_left_comm, ← map_mul,
      mul_comm (C.weylCharacter l), hC.weylAlternant_rho_mul_weylCharacter]

/-- **The weight multiplicities are the coefficients of the Weyl character** of the Cartan
datum. -/
theorem weightMultiplicity_eq_coeff_weylCharacter {l : I → ℤ} (hl : C.IsDominant l) (μ : I → ℤ) :
    weightMultiplicity (simpleBase hC) l μ = (C.weylCharacter l).coeff μ :=
  (isWeylCharacter_coeff_weylCharacter hC hl).weightMultiplicity_eq μ

/-- **The weight multiplicities are the dimensions of the weight spaces** of the simple module of
the quantum group, for a parameter that is not a root of unity. -/
theorem weightMultiplicity_eq_finrank {k : Type*} [Field k] {q : kˣ}
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {l : I → ℤ} (hl : C.IsDominant l) (μ : I → ℤ) :
    weightMultiplicity (simpleBase hC) l μ =
      Module.finrank k (weightSpace q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight l)) (C.weight μ)) := by
  rw [weightMultiplicity_eq_coeff_weylCharacter hC hl, hC.coeff_weylCharacter hq hl]

end ComplementaryLemmas

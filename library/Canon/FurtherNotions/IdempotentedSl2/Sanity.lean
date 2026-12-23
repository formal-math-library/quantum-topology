/-
Tests for Lusztig's canonical basis of idempotented quantum `sl₂`.
-/
import Canon.Lemmas.ComparisonTheorems.Sl2Dot.CanonicalBasis
import Canon.Lemmas.ComparisonTheorems.Sl2Dot.Embedding
import Canon.Lemmas.ComparisonTheorems.Sl2Dot.IntegralForm
import Canon.FurtherNotions.IdempotentedSl2

/-!
# Tests for `ComparisonTheorems.Sl2Dot.canonicalBasis`

* The element `E^(a) F^(b) 1_n` of the definition is the product `E^a F^b 1_n` of generators divided
  by `[a]! [b]!`.
* The whole basis is computed: it consists of the elements `E^(a) F^(b) 1_n` with `n ≤ b - a` and
  `F^(b) E^(a) 1_n` with `n ≥ b - a`, and in the other usual form of the elements
  `E^(a) 1_{-n} F^(b)` and `F^(b) 1_n E^(a)` with `n ≥ a + b`; for `n = b - a` the two forms agree.
* The idempotents `1_n` and the divided powers `E^(a) 1_n`, `F^(b) 1_n` belong to it, and for
  `a, b ≥ 1` the element `E^(a) F^(b) 1_n` does only if `n ≤ b - a`.
* It is a basis of `U̇` over `ℚ(q)`, and the integral form `AU̇` is its span over `ℤ[q, q⁻¹]`.
* Of the multiples `c x` of an element of it only `x` belongs to it, and of the combinations
  `x + c y` of two elements only those with `c = 0`.  The elements `-1_0`, `E F 1_1`,
  `E F 1_0 + q 1_0` and `E F 1_0 + 1_0 / (q + q⁻¹)` lie outside; each of them satisfies all
  conditions of the definition but one.
* It agrees with the canonical basis `QuantumGroup.AUdot.canonicalBasis` of the idempotented quantum
  group of a root datum, taken at the root datum of `sl₂`, and corresponds to the list
  `QuantumGroup.Sl2Dot.canonicalBasis`.
-/

namespace ComparisonTheorems.Sl2Dot.Sanity

open QuantumGroup QuantumGroup.UdotSl2 ComparisonTheorems.Sl2Dot.Embedding
open QuantumGroup.Sl2Dot (q qUnit Uext E F idem canonicalFamily divPow_zero divPow_one divPow_eq
  divPow_E_mul_idem divPow_F_mul_idem idem_mul_idem qFactorial_qUnit qFact_q_ne_zero qNum qNum_two
  qNum_q_ne_zero q_ne_zero q_sub_inv_ne_zero)

/-- In the algebra with idempotents adjoined the element `E^(a) F^(b) 1_n` of the definition is the
element of the same name. -/
theorem intoUext_divEF (a b : ℕ) (n : ℤ) :
    intoUext (divEF a b n) = dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n := by
  refine (intoUext_of _ _ _).trans
    ((incl_toUdot_divWord CartanDatum.slTwo rfl [(1, 0, a), (-1, 0, b)] n _ rfl).trans ?_)
  simp [letter_one, letter_neg_one]

/-- In the algebra with idempotents adjoined the product of `F^(b) 1_{n+2a}` and `E^(a) 1_n` is
`F^(b) E^(a) 1_n`. -/
theorem intoUext_divFE (a b : ℕ) (n : ℤ) :
    intoUext (divEF 0 b (n + 2 * a) * divEF a 0 n) =
      dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n := by
  rw [intoUext_mul, intoUext_divEF, intoUext_divEF, divPow_zero, divPow_zero, one_mul, mul_one,
    divPow_E_mul_idem, mul_assoc, ← mul_assoc (idem _), idem_mul_idem, ← divPow_E_mul_idem,
    mul_assoc]

/-- Value. The product `[a]! [b]!` times `E^(a) F^(b) 1_n` is the product `E^a F^b 1_n` of
generators. -/
theorem qFactorial_smul_divEF (a b : ℕ) (n : ℤ) :
    (qFactorial qUnit a * qFactorial qUnit b) • divEF a b n =
      Udot.signedMonomial CartanDatum.slTwo root coroot
        (List.replicate a (1, 0) ++ List.replicate b (-1, 0)) n := by
  refine intoUext_injective ?_
  rw [map_smul, intoUext_divEF]
  refine Eq.trans ?_ (intoUext_signedMonomial _ n).symm
  rw [List.map_append, List.map_replicate, List.map_replicate, List.prod_append,
    List.prod_replicate, List.prod_replicate, letter_one, letter_neg_one, divPow_eq, divPow_eq,
    qFactorial_qUnit, qFactorial_qUnit, smul_mul_smul_comm, smul_mul_assoc, smul_smul, ← mul_inv,
    mul_inv_cancel₀ (mul_ne_zero (qFact_q_ne_zero a) (qFact_q_ne_zero b)), one_smul]

/-- Value. The element `E^(a) F^(b) 1_n` is the product of `E^(a) 1_{n-2b}` and `F^(b) 1_n`. -/
theorem divEF_eq_mul (a b : ℕ) (n : ℤ) :
    divEF a b n = divEF a 0 (n - 2 * b) * divEF 0 b n := by
  have h : idem (n - 2 * b) * (dividedPowerB qUnit F b * idem n) =
      dividedPowerB qUnit F b * idem n := by
    rw [divPow_F_mul_idem, ← mul_assoc, idem_mul_idem]
  refine intoUext_injective ?_
  rw [intoUext_mul, intoUext_divEF, intoUext_divEF, intoUext_divEF, divPow_zero, divPow_zero,
    one_mul, mul_one, mul_assoc, mul_assoc, h]

/-- The condition on the leading term of an element of `1_m U̇ 1_n` says the same in the direct sum
`U̇` of the weight spaces and in the space `U̇ 1_n`. -/
theorem of_sub_divEF_mem_span_iff (n m : ℤ) (x : Udot.Hom CartanDatum.slTwo root coroot n m)
    (a b : ℕ) :
    DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo root coroot p.1 p.2) (n, m) x -
          divEF a b n ∈
        Submodule.span (RatFunc ℚ) {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = divEF a' b' n} ↔
      x.1 - classEF CartanDatum.slTwo n a b ∈ Submodule.span (RatFunc ℚ)
        {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = classEF CartanDatum.slTwo n a' b'} := by
  have h : ∀ c d : ℕ, intoUext (divEF c d n) =
      fromMap CartanDatum.slTwo rfl n (classEF CartanDatum.slTwo n c d) := fun c d =>
    intoUext_of _ _ _
  refine mem_span_iff_of_image_eq intoUext_injective (fromMap_injective CartanDatum.slTwo rfl n)
    ?_ (by rw [map_sub, map_sub, intoUext_of, h])
  ext y
  constructor
  · rintro ⟨_, ⟨a', b', ha, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a', b', ha, hb, rfl⟩, (h a' b').symm⟩
  · rintro ⟨_, ⟨a', b', ha, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a', b', ha, hb, rfl⟩, h a' b'⟩

/-- Property. The canonical basis of `U̇(sl₂)` is the union, over all pairs of weights, of the
canonical bases of the weight spaces of the idempotented quantum group of a root datum, taken at the
root datum of `sl₂`. -/
theorem mem_iff_mem_rootDatum (x : Udot.Total CartanDatum.slTwo root coroot) :
    x ∈ canonicalBasis ↔
      ∃ n m : ℤ, ∃ β ∈ AUdot.canonicalBasis CartanDatum.slTwo root coroot n m,
        x = DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo root coroot p.1 p.2)
          (n, m) β.1 := by
  constructor
  · rintro ⟨n, m, β, rfl, hbar, hnorm, a, b, hlead⟩
    exact ⟨n, m, β, (mem_canonicalBasis_iff _ rfl β).2
      ⟨hbar, hnorm, a, b, (of_sub_divEF_mem_span_iff n m β.1 a b).1 hlead⟩, rfl⟩
  · rintro ⟨n, m, β, hβ, rfl⟩
    obtain ⟨hbar, hnorm, a, b, hlead⟩ := (mem_canonicalBasis_iff _ rfl β).1 hβ
    exact ⟨n, m, β, rfl, hbar, hnorm, a, b, (of_sub_divEF_mem_span_iff n m β.1 a b).2 hlead⟩

/-- Property. An element of a weight space of the integral form belongs to the canonical basis of
`U̇` exactly when it belongs to the canonical basis of this weight space. -/
theorem of_mem_iff {n m : ℤ} (β : AUdot.Hom CartanDatum.slTwo root coroot n m) :
    DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo root coroot p.1 p.2) (n, m) β.1 ∈
        canonicalBasis ↔
      β ∈ AUdot.canonicalBasis CartanDatum.slTwo root coroot n m := by
  refine ⟨fun h => ?_, fun h => (mem_iff_mem_rootDatum _).2 ⟨n, m, β, h, rfl⟩⟩
  obtain ⟨n', m', β', hβ', h⟩ := (mem_iff_mem_rootDatum _).1 h
  rcases (DFinsupp.single_eq_single_iff _ _ _ _).1 h with ⟨hp, hx⟩ | ⟨-, h0⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rwa [Subtype.ext (eq_of_heq hx)]
  · have h1 := ((mem_canonicalBasis_iff _ rfl β').1 hβ').2.1.ne_zero
    exact absurd (by rw [h0, map_zero]) h1

/-- In the algebra with idempotents adjoined the canonical basis is the family
`QuantumGroup.Sl2Dot.canonicalFamily` of the elements `E^(a) F^(b) 1_n` with `n ≤ b - a` and
`F^(b) E^(a) 1_n` with `n > b - a`. -/
theorem mem_iff_intoUext (x : Udot.Total CartanDatum.slTwo root coroot) :
    x ∈ canonicalBasis ↔ intoUext x ∈ Set.range canonicalFamily := by
  rw [mem_iff_mem_rootDatum, ← QuantumGroup.Sl2Dot.image_incl_canonicalBasis,
    ← image_toUdot_canonicalBasis CartanDatum.slTwo rfl]
  constructor
  · rintro ⟨n, m, β, hβ, rfl⟩
    exact ⟨_, ⟨n, m, β, hβ, rfl⟩, (intoUext_of n m β.1).symm⟩
  · rintro ⟨_, ⟨n, m, β, hβ, rfl⟩, h⟩
    exact ⟨n, m, β, hβ, intoUext_injective (h.symm.trans (intoUext_of n m β.1).symm)⟩

/-- Value. For `n = b - a` the two kinds of elements agree: `E^(a) F^(b) 1_n = F^(b) E^(a) 1_n`,
where `F^(b) E^(a) 1_n` is the product of `F^(b) 1_{n+2a}` and `E^(a) 1_n`. -/
theorem divEF_sub (a b : ℕ) :
    divEF a b ((b : ℤ) - a) = divEF 0 b ((b : ℤ) - a + 2 * a) * divEF a 0 ((b : ℤ) - a) := by
  have hq : ∀ i : ℕ, qNum q ((i : ℤ) + 1) ≠ 0 := fun i => qNum_q_ne_zero (by omega)
  refine intoUext_injective ?_
  rw [intoUext_divEF, intoUext_divFE, divPow_eq, divPow_eq]
  exact QuantumGroup.Sl2Dot.rels.divPow_e_mul_divPow_f_mul_p_sub q_ne_zero q_sub_inv_ne_zero hq a b

/-- Value. The whole canonical basis: it consists of the elements `E^(a) F^(b) 1_n` with
`n ≤ b - a` and the elements `F^(b) E^(a) 1_n = (F^(b) 1_{n+2a}) (E^(a) 1_n)` with `n ≥ b - a`. -/
theorem mem_iff_divEF (x : Udot.Total CartanDatum.slTwo root coroot) :
    x ∈ canonicalBasis ↔ ∃ (a b : ℕ) (n : ℤ),
      n ≤ (b : ℤ) - a ∧ x = divEF a b n ∨
      (b : ℤ) - a ≤ n ∧ x = divEF 0 b (n + 2 * a) * divEF a 0 n := by
  rw [mem_iff_intoUext]
  constructor
  · rintro ⟨⟨b, a, n⟩, h⟩
    refine ⟨a, b, n, ?_⟩
    by_cases hn : n ≤ (b : ℤ) - a
    · rw [canonicalFamily, if_pos hn, ← intoUext_divEF] at h
      exact Or.inl ⟨hn, (intoUext_injective h).symm⟩
    · rw [canonicalFamily, if_neg hn, ← intoUext_divFE] at h
      exact Or.inr ⟨(not_le.1 hn).le, (intoUext_injective h).symm⟩
  · rintro ⟨a, b, n, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩
    · exact ⟨(b, a, n), by rw [canonicalFamily, if_pos hn, intoUext_divEF]⟩
    · rcases hn.eq_or_lt with rfl | hn
      · exact ⟨(b, a, (b : ℤ) - a), by
          rw [← divEF_sub, intoUext_divEF, canonicalFamily, if_pos le_rfl]⟩
      · exact ⟨(b, a, n), by rw [canonicalFamily, if_neg (not_le.2 hn), intoUext_divFE]⟩

/-- Value. The canonical basis in its other form: the elements `E^(a) 1_{-n} F^(b)` and
`F^(b) 1_n E^(a)` for natural numbers `a`, `b`, `n` with `n ≥ a + b`.  Here
`1_{-n} F^(b) = F^(b) 1_{2b-n}` and `1_n E^(a) = E^(a) 1_{n-2a}`. -/
theorem mem_iff_of_nat (x : Udot.Total CartanDatum.slTwo root coroot) :
    x ∈ canonicalBasis ↔ ∃ a b n : ℕ, a + b ≤ n ∧
      (x = divEF a 0 (-n) * divEF 0 b (2 * b - n) ∨ x = divEF 0 b n * divEF a 0 (n - 2 * a)) := by
  rw [mem_iff_divEF]
  constructor
  · rintro ⟨a, b, n, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩
    · refine ⟨a, b, (2 * (b : ℤ) - n).toNat, by omega, Or.inl ?_⟩
      rw [divEF_eq_mul, show (-((2 * (b : ℤ) - n).toNat : ℤ)) = n - 2 * b by omega,
        show 2 * (b : ℤ) - ((2 * (b : ℤ) - n).toNat : ℤ) = n by omega]
    · refine ⟨a, b, (n + 2 * (a : ℤ)).toNat, by omega, Or.inr ?_⟩
      rw [show ((n + 2 * (a : ℤ)).toNat : ℤ) = n + 2 * a by omega, add_sub_cancel_right]
  · rintro ⟨a, b, n, hn, rfl | rfl⟩
    · refine ⟨a, b, 2 * b - n, Or.inl ⟨by omega, ?_⟩⟩
      rw [divEF_eq_mul a b, show 2 * (b : ℤ) - n - 2 * b = -n by ring]
    · refine ⟨a, b, n - 2 * a, Or.inr ⟨by omega, ?_⟩⟩
      rw [sub_add_cancel]

/-- Value. In the boundary case `n = a + b` the elements `E^(a) 1_{-n} F^(b)` and
`F^(b) 1_n E^(a)` of the canonical basis are the same. -/
theorem exists_mem_eq_and_eq (a b : ℕ) : ∃ x ∈ canonicalBasis,
    x = divEF a 0 (-(a + b)) * divEF 0 b (b - a) ∧ x = divEF 0 b (a + b) * divEF a 0 (b - a) := by
  refine ⟨divEF a b (b - a), (mem_iff_divEF _).2 ⟨a, b, _, Or.inl ⟨le_rfl, rfl⟩⟩, ?_, ?_⟩
  · rw [divEF_eq_mul, show (b : ℤ) - a - 2 * b = -(a + b) by ring]
  · rw [divEF_sub, show (b : ℤ) - a + 2 * a = a + b by ring]

/-- Example. Every idempotent `1_n` belongs to the canonical basis. -/
theorem signedMonomial_nil_mem (n : ℤ) :
    Udot.signedMonomial CartanDatum.slTwo root coroot [] n ∈ canonicalBasis := by
  refine (mem_iff_intoUext _).2 ⟨(0, 0, n), ?_⟩
  refine Eq.trans ?_ (intoUext_signedMonomial [] n).symm
  simp [canonicalFamily]

/-- Example. The divided powers `E^(a) 1_n` belong to the canonical basis. -/
theorem divEF_zero_right_mem (a : ℕ) (n : ℤ) : divEF a 0 n ∈ canonicalBasis := by
  refine (mem_iff_intoUext _).2 ⟨(0, a, n), ?_⟩
  simp [canonicalFamily, intoUext_divEF]

/-- Example. The divided powers `F^(b) 1_n` belong to the canonical basis. -/
theorem divEF_zero_left_mem (b : ℕ) (n : ℤ) : divEF 0 b n ∈ canonicalBasis := by
  refine (mem_iff_intoUext _).2 ⟨(b, 0, n), ?_⟩
  simp [canonicalFamily, intoUext_divEF]

/-- Value. For `a, b ≥ 1` the element `E^(a) F^(b) 1_n` belongs to the canonical basis exactly when
`n ≤ b - a`; so `E F 1_1` does not. -/
theorem divEF_mem_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℤ) :
    divEF a b n ∈ canonicalBasis ↔ n ≤ (b : ℤ) - a := by
  refine ⟨fun h => ?_, fun h => (mem_iff_divEF _).2 ⟨a, b, n, Or.inl ⟨h, rfl⟩⟩⟩
  have h1 := ((mem_canonicalBasis_iff _ rfl _).1 ((of_mem_iff _).1 h)).2.1
  by_contra hn
  rw [Udot.form_eq_lusztigForm (coroot_root CartanDatum.slTwo)] at h1
  exact Udot.TensorRep.not_isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac CartanDatum.slTwo
    coroot n 0 ha hb (not_le.mp hn) h1

/-- Property. The isomorphism to the algebra cut out of `U_q(sl₂)` with idempotents adjoined maps
the canonical basis onto the list of elements `QuantumGroup.Sl2Dot.canonicalBasis`. -/
theorem image_canonicalBasis :
    totalMap CartanDatum.slTwo rfl '' canonicalBasis =
      (fun x : QuantumGroup.Sl2Dot.integralForm => (x : QuantumGroup.Sl2Dot.Udot)) ''
        QuantumGroup.Sl2Dot.canonicalBasis := by
  rw [← image_toUdot_canonicalBasis CartanDatum.slTwo rfl]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, m, β, hβ, rfl⟩ := (mem_iff_mem_rootDatum x).1 hx
    exact ⟨n, m, β, hβ, (totalMap_of CartanDatum.slTwo rfl n m β.1).symm⟩
  · rintro ⟨n, m, β, hβ, rfl⟩
    exact ⟨_, (mem_iff_mem_rootDatum _).2 ⟨n, m, β, hβ, rfl⟩,
      totalMap_of CartanDatum.slTwo rfl n m β.1⟩

/-- Property. The canonical basis is linearly independent over `ℚ(q)`. -/
theorem linearIndepOn_canonicalBasis : LinearIndepOn (RatFunc ℚ) id canonicalBasis := by
  have h1 : LinearIndependent (RatFunc ℚ) fun y : Set.range canonicalFamily => (y : Uext) :=
    QuantumGroup.Sl2Dot.linearIndependent_canonicalFamily.linearIndepOn_id
  have hg : Function.Injective fun x : canonicalBasis =>
      (⟨intoUext x, (mem_iff_intoUext _).1 x.2⟩ : Set.range canonicalFamily) :=
    fun x y hxy => Subtype.ext (intoUext_injective
      (congrArg (fun z : Set.range canonicalFamily => (z : Uext)) hxy))
  exact LinearIndependent.of_comp intoUext (h1.comp _ hg)

/-- Property. The canonical basis spans `U̇` over `ℚ(q)`. -/
theorem span_canonicalBasis : Submodule.span (RatFunc ℚ) canonicalBasis = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  refine (mem_span_iff_of_image_eq (totalMap_injective CartanDatum.slTwo rfl)
    (g := LinearMap.id) Function.injective_id ?_ rfl).2
    (QuantumGroup.Sl2Dot.span_canonicalBasis ▸ Submodule.mem_top)
  rw [image_canonicalBasis, LinearMap.id_coe, Set.image_id]

/-- Property. The canonical basis is a basis of `U̇` over `ℚ(q)`. -/
theorem exists_basis_canonicalBasis :
    ∃ B : Module.Basis canonicalBasis (RatFunc ℚ) (Udot.Total CartanDatum.slTwo root coroot),
      ∀ x : canonicalBasis, B x = x :=
  ⟨Module.Basis.mk (v := fun x : canonicalBasis => (x : Udot.Total CartanDatum.slTwo root coroot))
      linearIndepOn_canonicalBasis.linearIndependent
      (by rw [Subtype.range_coe, span_canonicalBasis]),
    fun x => Module.Basis.mk_apply _ _ x⟩

/-- Property. The integral form `AU̇` consists of the combinations of elements of the canonical
basis with coefficients in `ℤ[q, q⁻¹]`. -/
theorem integralSubalgebra_eq_span :
    (AUdot.integralSubalgebra CartanDatum.slTwo root coroot :
        Set (Udot.Total CartanDatum.slTwo root coroot)) =
      Submodule.span (LaurentPolynomial ℤ) canonicalBasis := by
  have hsmul : ∀ (c : LaurentPolynomial ℤ) (x : Udot.Total CartanDatum.slTwo root coroot),
      c • x = UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate c • x := fun _ _ =>
    DFinsupp.ext fun _ => rfl
  have hmem : ∀ x, x ∈ AUdot.integralSubalgebra CartanDatum.slTwo root coroot ↔
      totalMap CartanDatum.slTwo rfl x ∈ QuantumGroup.Sl2Dot.integralForm := fun x => by
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, ← image_integralSubalgebra CartanDatum.slTwo rfl,
      (totalMap_injective CartanDatum.slTwo rfl).mem_set_image]
  ext x
  rw [SetLike.mem_coe, hmem, SetLike.mem_coe]
  constructor
  · intro hx
    have key : ∀ z ∈ Submodule.span (Subring.closure {q, q⁻¹})
        ((fun x : QuantumGroup.Sl2Dot.integralForm => (x : QuantumGroup.Sl2Dot.Udot)) ''
          QuantumGroup.Sl2Dot.canonicalBasis),
        ∃ y ∈ Submodule.span (LaurentPolynomial ℤ) canonicalBasis,
          totalMap CartanDatum.slTwo rfl y = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rw [← image_canonicalBasis] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨y, Submodule.subset_span hy, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add z z' _ _ hz hz' =>
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨y', hy', rfl⟩ := hz'
        exact ⟨y + y', add_mem hy hy', map_add _ _ _⟩
      | smul c z _ hz =>
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨p, hp⟩ := range_laurentEval.ge c.2
        refine ⟨p • y, Submodule.smul_mem _ p hy, ?_⟩
        rw [hsmul, map_smul, hp]
        rfl
    obtain ⟨y, hy, h⟩ := key _ (QuantumGroup.Sl2Dot.coe_integralForm_eq_span_canonicalBasis.le hx)
    exact totalMap_injective CartanDatum.slTwo rfl h ▸ hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, -, hy⟩ := image_canonicalBasis.le ⟨x, hx, rfl⟩
      exact hy ▸ y.2
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [hsmul, map_smul]
      exact QuantumGroup.Sl2Dot.smul_mem_integralForm (range_laurentEval ▸ ⟨c, rfl⟩) hx

/-- A linear functional on `U̇` takes the value `1` on every element of the canonical basis. -/
theorem exists_linearMap_eq_one :
    ∃ ε : Udot.Total CartanDatum.slTwo root coroot →ₗ[RatFunc ℚ] RatFunc ℚ,
      ∀ x ∈ canonicalBasis, ε x = 1 := by
  obtain ⟨B, hB⟩ := exists_basis_canonicalBasis
  refine ⟨B.constr ℕ fun _ => 1, fun x hx => ?_⟩
  have h := B.constr_basis ℕ (fun _ => (1 : RatFunc ℚ)) ⟨x, hx⟩
  rwa [hB] at h

/-- Non-example. Of the multiples `c x` of an element `x` of the canonical basis only `x` belongs
to it; so `0`, `-1_n` and `q 1_n` do not. -/
theorem smul_mem_iff {x : Udot.Total CartanDatum.slTwo root coroot} (hx : x ∈ canonicalBasis)
    (c : RatFunc ℚ) : c • x ∈ canonicalBasis ↔ c = 1 := by
  obtain ⟨ε, hε⟩ := exists_linearMap_eq_one
  refine ⟨fun h => ?_, fun h => by rwa [h, one_smul]⟩
  have h1 := hε _ h
  rwa [map_smul, hε x hx, smul_eq_mul, mul_one] at h1

/-- Non-example. A combination `x + c y` of two elements `x`, `y` of the canonical basis belongs to
it only for `c = 0`; so sums such as `1_0 + 1_2` and `E F 1_1 = F E 1_1 + 1_1` do not. -/
theorem add_smul_mem_iff {x y : Udot.Total CartanDatum.slTwo root coroot} (hx : x ∈ canonicalBasis)
    (hy : y ∈ canonicalBasis) (c : RatFunc ℚ) : x + c • y ∈ canonicalBasis ↔ c = 0 := by
  obtain ⟨ε, hε⟩ := exists_linearMap_eq_one
  refine ⟨fun h => ?_, fun h => by rwa [h, zero_smul, add_zero]⟩
  have h1 := hε _ h
  rwa [map_add, map_smul, hε x hx, hε y hy, smul_eq_mul, mul_one, add_eq_left] at h1

/-- Non-example. The element `-1_0` is fixed by the bar involution and has square length `1`, but
its leading term has the wrong sign. -/
theorem neg_divEF_zero_notMem : -divEF 0 0 0 ∉ canonicalBasis := by
  rw [← neg_one_smul (RatFunc ℚ), smul_mem_iff (divEF_zero_left_mem 0 0)]
  norm_num

/-- Non-example. The element `E F 1_0 + q 1_0` has its square length in `1 + q ℤ[[q]]` and the
leading term `E F 1_0`, but it is not fixed by the bar involution. -/
theorem divEF_add_X_smul_notMem :
    divEF 1 1 0 + (RatFunc.X : RatFunc ℚ) • divEF 0 0 0 ∉ canonicalBasis := by
  rw [add_smul_mem_iff ((divEF_mem_iff one_ne_zero one_ne_zero 0).2 le_rfl)
    (divEF_zero_left_mem 0 0)]
  exact RatFunc.X_ne_zero

/-- Non-example. The element `E F 1_0 + 1_0 / (q + q⁻¹)` is fixed by the bar involution and has its
square length in `1 + q ℤ[[q]]` and the leading term `E F 1_0`, but it does not lie in the integral
form. -/
theorem divEF_add_inv_smul_notMem :
    divEF 1 1 0 + (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ)⁻¹ • divEF 0 0 0 ∉ canonicalBasis := by
  rw [add_smul_mem_iff ((divEF_mem_iff one_ne_zero one_ne_zero 0).2 le_rfl)
    (divEF_zero_left_mem 0 0), inv_eq_zero]
  exact (qNum_two q_ne_zero q_sub_inv_ne_zero).symm.trans_ne (qNum_q_ne_zero two_ne_zero)

/-- Example. The element `F E 1_1 = E F 1_1 - 1_1` belongs to the canonical basis. -/
theorem divEF_sub_divEF_mem : divEF 1 1 1 - divEF 0 0 1 ∈ canonicalBasis := by
  refine (mem_iff_divEF _).2 ⟨1, 1, 1, Or.inr ⟨by norm_num, intoUext_injective ?_⟩⟩
  have h := comm_mul_idem 1
  rw [qInt_one, one_smul, sub_mul] at h
  rw [intoUext_divFE, map_sub, intoUext_divEF, intoUext_divEF, divPow_zero, divPow_zero, divPow_one,
    divPow_one, one_mul, one_mul]
  exact sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 h)

end ComparisonTheorems.Sl2Dot.Sanity

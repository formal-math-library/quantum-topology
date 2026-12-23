import Canon.AlgebraicGeometry.Group.PositiveDivisor
import Canon.Lemmas.AlgebraicGeometry.LaurentPoint

/-!
# Tests for `AlgebraicGeometry.SplitTorus.IsPositiveDivisor`

Throughout `Λ` is the group of characters of the torus `Spec ℚ[Λ]`, and the multiplicative group
is the torus of `Λ = ℤ`, the spectrum of the ring `ℚ[T;T⁻¹]` of Laurent polynomials.

* Sums of characters: the characters and `1` are sums of characters, sums and products of sums
  of characters are sums of characters, and they are exactly the sums of the non-empty finite
  families of characters (`isCharacterSum_iff_exists_multiset`); zero, half of a character and
  `x - 1` are not.
* Positive functions: they are closed under sums, products and inverses and are not zero; half
  of a character is positive; a regular function which is positive has positive values at the
  points with positive coordinates (`map_pos_of_isPositiveFunction`), so `x - 1` is not positive.
* Positive divisors form a group: zero (`isPositiveDivisor_zero`), sums
  (`isPositiveDivisor_add`) and opposites (`isPositiveDivisor_neg`).
* A positive divisor is supported in codimension one
  (`coheight_eq_one_of_isPositiveDivisor`), and it is positive exactly when its coefficients
  are the orders of vanishing of one positive function (`isPositiveDivisor_iff_exists_ord`).
* A positive divisor does not pass through the points with positive coordinates
  (`apply_eq_zero_of_isPositiveDivisor`).
* On the multiplicative group: the point `x = -1` is a positive divisor, the divisor of `x + 1`
  (`exists_isPositiveDivisor_single`), and so is its opposite, which is not effective
  (`exists_isPositiveDivisor_neg_single`); the point `x = c` for `c > 0`, the divisor of
  `x - c`, is effective and principal but not positive (`not_isPositiveDivisor_single_of_pos`);
  a point which is not of codimension one is not a positive divisor
  (`not_isPositiveDivisor_single_of_coheight_ne_one`).
-/

namespace AlgebraicGeometry.SplitTorus

namespace PositiveDivisorSanity

open AddMonoidAlgebra LaurentPolynomial CategoryTheory

/-- The field of rational functions of the torus `Spec ℚ[Λ]` as an algebra over `ℚ[Λ]`. -/
noncomputable local instance (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] :
    Algebra (AddMonoidAlgebra ℚ Λ) (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField :=
  instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))

section CharacterSum

variable {Λ : Type} [AddCommGroup Λ]

/-! ### Sums of characters -/

/-- A character is a sum of characters. -/
theorem isCharacterSum_single (v : Λ) : IsCharacterSum Λ (single v 1) :=
  ⟨single_ne_zero.mpr one_ne_zero, fun w => by simpa using exists_natCast_coeff_single v 1 w⟩

/-- The constant function `1`, the trivial character, is a sum of characters. -/
theorem isCharacterSum_one : IsCharacterSum Λ 1 :=
  ⟨one_ne_zero, exists_natCast_coeff_one⟩

/-- The sum of two sums of characters is a sum of characters. -/
theorem isCharacterSum_add {f g : AddMonoidAlgebra ℚ Λ} (hf : IsCharacterSum Λ f)
    (hg : IsCharacterSum Λ g) : IsCharacterSum Λ (f + g) := by
  refine ⟨fun h => ?_, exists_natCast_coeff_add hf.2 hg.2⟩
  obtain ⟨w, hw⟩ : ∃ w, f.coeff w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf.1 (coeff_eq_zero.mp (Finsupp.ext hc))
  obtain ⟨a, ha⟩ := hf.2 w
  obtain ⟨b, hb⟩ := hg.2 w
  have h0 : (f + g).coeff w = 0 := by rw [h]; rfl
  rw [coeff_add, Finsupp.add_apply, ha, hb] at h0
  rw [ha] at hw
  have ha0 : a ≠ 0 := fun h => hw (by rw [h, Nat.cast_zero])
  have : (a : ℚ) + b ≠ 0 := by positivity
  exact this h0

/-- The sums of characters are the sums of the non-empty finite families of characters,
repetitions allowed. -/
theorem isCharacterSum_iff_exists_multiset (f : AddMonoidAlgebra ℚ Λ) :
    IsCharacterSum Λ f ↔
      ∃ s : Multiset Λ, s ≠ 0 ∧ f = (s.map fun v => (single v 1 : AddMonoidAlgebra ℚ Λ)).sum := by
  constructor
  · rintro ⟨hf, hn⟩
    choose a ha using hn
    let F : Multiset Λ →+ AddMonoidAlgebra ℚ Λ :=
      (Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom fun v => single v 1)
    have hF : F (∑ v ∈ f.coeff.support, Multiset.replicate (a v) v) = f := by
      rw [map_sum]
      conv_rhs => rw [← sum_coeff_single f]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun v _ => ?_
      change ((Multiset.replicate (a v) v).map fun v => (single v 1 : AddMonoidAlgebra ℚ Λ)).sum = _
      rw [Multiset.map_replicate, Multiset.sum_replicate, ha, nsmul_eq_mul, natCast_def,
        single_mul_single, zero_add, mul_one]
    refine ⟨∑ v ∈ f.coeff.support, Multiset.replicate (a v) v, fun h0 => hf ?_, hF.symm⟩
    rw [← hF, h0, map_zero]
  · rintro ⟨s, hs, rfl⟩
    induction s using Multiset.induction_on with
    | empty => exact absurd rfl hs
    | cons v t ih =>
      rw [Multiset.map_cons, Multiset.sum_cons]
      by_cases ht : t = 0
      · subst ht
        simpa using isCharacterSum_single v
      · exact isCharacterSum_add (isCharacterSum_single v) (ih ht)

/-- Zero, the empty sum, is not a sum of characters. -/
theorem not_isCharacterSum_zero : ¬ IsCharacterSum Λ 0 := fun h => h.1 rfl

/-- Half of a character is not a sum of characters: its coefficient is not an integer. -/
theorem not_isCharacterSum_single_half (v : Λ) : ¬ IsCharacterSum Λ (single v (1 / 2)) := by
  rintro ⟨-, h⟩
  obtain ⟨n, hn⟩ := h v
  rw [coeff_single, Finsupp.single_eq_same] at hn
  have h2 : (2 : ℚ) * n = 1 := by rw [← hn]; norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- On the multiplicative group the function `x - 1` is not a sum of characters: its constant
coefficient is negative. -/
theorem not_isCharacterSum_T_sub_one : ¬ IsCharacterSum ℤ (T 1 - 1 : ℚ[T;T⁻¹]) := by
  rintro ⟨-, h⟩
  obtain ⟨n, hn⟩ := h 0
  have h1 : (T 1 - 1 : ℚ[T;T⁻¹]).coeff 0 = -1 := by
    rw [coeff_sub, Finsupp.sub_apply]
    change (single (1 : ℤ) (1 : ℚ)).coeff 0 - (single (0 : ℤ) (1 : ℚ)).coeff 0 = -1
    rw [coeff_single, coeff_single, Finsupp.single_eq_same, Finsupp.single_apply,
      if_neg (by norm_num)]
    norm_num
  rw [h1] at hn
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  linarith

end CharacterSum

section PositiveFunction

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

/-! ### Positive rational functions -/

/-- The product of two sums of characters is a sum of characters. -/
theorem isCharacterSum_mul {f g : AddMonoidAlgebra ℚ Λ} (hf : IsCharacterSum Λ f)
    (hg : IsCharacterSum Λ g) : IsCharacterSum Λ (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, exists_natCast_coeff_mul hf.2 hg.2⟩

/-- A sum of characters is not zero as a rational function. -/
theorem algebraMap_ne_zero_of_isCharacterSum {f : AddMonoidAlgebra ℚ Λ} (hf : IsCharacterSum Λ f) :
    algebraMap (AddMonoidAlgebra ℚ Λ)
      (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField f ≠ 0 :=
  Spec.algebraMap_functionField_ne_zero (R := CommRingCat.of (AddMonoidAlgebra ℚ Λ)) hf.1

/-- A sum of characters is a positive rational function. -/
theorem isPositiveFunction_algebraMap {f : AddMonoidAlgebra ℚ Λ} (hf : IsCharacterSum Λ f) :
    IsPositiveFunction Λ (algebraMap (AddMonoidAlgebra ℚ Λ) _ f) :=
  ⟨f, 1, hf, isCharacterSum_one, by rw [map_one, div_one]⟩

/-- The constant function `1` is positive. -/
theorem isPositiveFunction_one : IsPositiveFunction Λ 1 :=
  ⟨1, 1, isCharacterSum_one, isCharacterSum_one, by rw [map_one, div_one]⟩

/-- A positive rational function is not zero. -/
theorem ne_zero_of_isPositiveFunction
    {f : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField}
    (hf : IsPositiveFunction Λ f) : f ≠ 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hf
  exact div_ne_zero (algebraMap_ne_zero_of_isCharacterSum ha)
    (algebraMap_ne_zero_of_isCharacterSum hb)

/-- Zero is not a positive rational function. -/
theorem not_isPositiveFunction_zero : ¬ IsPositiveFunction Λ 0 :=
  fun h => ne_zero_of_isPositiveFunction h rfl

/-- The product of two positive rational functions is positive. -/
theorem isPositiveFunction_mul {f g : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField}
    (hf : IsPositiveFunction Λ f) (hg : IsPositiveFunction Λ g) : IsPositiveFunction Λ (f * g) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hf
  obtain ⟨c, d, hc, hd, rfl⟩ := hg
  exact ⟨a * c, b * d, isCharacterSum_mul ha hc, isCharacterSum_mul hb hd,
    by rw [map_mul, map_mul, div_mul_div_comm]⟩

/-- The inverse of a positive rational function is positive. -/
theorem isPositiveFunction_inv {f : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField}
    (hf : IsPositiveFunction Λ f) : IsPositiveFunction Λ f⁻¹ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hf
  exact ⟨b, a, hb, ha, by rw [inv_div]⟩

/-- The sum of two positive rational functions is positive. -/
theorem isPositiveFunction_add {f g : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField}
    (hf : IsPositiveFunction Λ f) (hg : IsPositiveFunction Λ g) : IsPositiveFunction Λ (f + g) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hf
  obtain ⟨c, d, hc, hd, rfl⟩ := hg
  refine ⟨a * d + b * c, b * d, isCharacterSum_add (isCharacterSum_mul ha hd)
    (isCharacterSum_mul hb hc), isCharacterSum_mul hb hd, ?_⟩
  rw [div_add_div _ _ (algebraMap_ne_zero_of_isCharacterSum hb)
    (algebraMap_ne_zero_of_isCharacterSum hd), map_add, map_mul, map_mul, map_mul]

/-- Half of a character is a positive rational function, the quotient of the character by
`1 + 1`, although it is not a sum of characters. -/
theorem isPositiveFunction_algebraMap_single_half (v : Λ) :
    IsPositiveFunction Λ (algebraMap (AddMonoidAlgebra ℚ Λ) _ (single v (1 / 2))) := by
  refine ⟨single v 1, 1 + 1, isCharacterSum_single v,
    isCharacterSum_add isCharacterSum_one isCharacterSum_one, ?_⟩
  rw [eq_div_iff (algebraMap_ne_zero_of_isCharacterSum
    (isCharacterSum_add isCharacterSum_one isCharacterSum_one)), ← map_mul]
  congr 1
  rw [mul_add, mul_one, ← single_add]
  norm_num

/-- A regular function which is positive as a rational function has a positive value at every
point of the torus with positive coordinates in an ordered field: a ring homomorphism from
`ℚ[Λ]` to the field which is positive on the characters. -/
theorem map_pos_of_isPositiveFunction {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (φ : AddMonoidAlgebra ℚ Λ →+* K) (hφ : ∀ v, 0 < φ (single v 1))
    {g : AddMonoidAlgebra ℚ Λ}
    (hg : IsPositiveFunction Λ (algebraMap (AddMonoidAlgebra ℚ Λ) _ g)) : 0 < φ g := by
  obtain ⟨a, b, ha, hb, h⟩ := hg
  rw [eq_div_iff (algebraMap_ne_zero_of_isCharacterSum hb), ← map_mul] at h
  have h1 : g * b = a :=
    Spec.algebraMap_functionField_injective (R := CommRingCat.of (AddMonoidAlgebra ℚ Λ)) h
  have ha0 := map_pos_of_natCast_coeff φ hφ ha.1 ha.2
  have hb0 := map_pos_of_natCast_coeff φ hφ hb.1 hb.2
  rw [← h1, map_mul] at ha0
  exact (pos_iff_pos_of_mul_pos ha0).mpr hb0

/-- The evaluation of Laurent polynomials at a positive rational number is positive on the
characters of the multiplicative group. -/
theorem eval₂_single_pos (c : ℚˣ) (hc : 0 < (c : ℚ)) (v : ℤ) :
    0 < eval₂ (RingHom.id ℚ) c (single v 1) := by
  change 0 < eval₂ (RingHom.id ℚ) c (T v)
  rw [eval₂_T, Units.val_zpow_eq_zpow_val]
  exact zpow_pos hc v

/-- On the multiplicative group the function `x - 1` is not positive: it vanishes at `x = 1`. -/
theorem not_isPositiveFunction_T_sub_one :
    ¬ IsPositiveFunction ℤ (algebraMap ℚ[T;T⁻¹] _ (T 1 - 1)) := by
  intro h
  have h1 := map_pos_of_isPositiveFunction (eval₂ (RingHom.id ℚ) 1)
    (eval₂_single_pos 1 (by norm_num)) h
  rw [map_sub, map_one, eval₂_T] at h1
  norm_num at h1

end PositiveFunction

section PositiveDivisor

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-! ### Positive divisors -/

/-- The zero divisor is positive: it is the divisor of the constant function `1`. -/
theorem isPositiveDivisor_zero : IsPositiveDivisor Λ 0 :=
  ⟨fun _ hz => absurd rfl hz, 1, isPositiveFunction_one, fun z _ => (Scheme.ord_one z).symm⟩

/-- The sum of two positive divisors is positive: it is the divisor of the product. -/
theorem isPositiveDivisor_add {D E : AlgebraicCycle (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) ℤ}
    (hD : IsPositiveDivisor Λ D) (hE : IsPositiveDivisor Λ E) : IsPositiveDivisor Λ (D + E) := by
  obtain ⟨hD1, f, hf, hDf⟩ := hD
  obtain ⟨hE1, g, hg, hEg⟩ := hE
  refine ⟨fun z hz => ?_, f * g, isPositiveFunction_mul hf hg, fun z hz => ?_⟩
  · by_contra hc
    have h1 : D z = 0 := by_contra fun h => hc (hD1 z h)
    have h2 : E z = 0 := by_contra fun h => hc (hE1 z h)
    exact hz (by rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, h1, h2, add_zero])
  · rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hDf z hz, hEg z hz,
      Scheme.ord_mul (ne_zero_of_isPositiveFunction hf) (ne_zero_of_isPositiveFunction hg)]

/-- The opposite of a positive divisor is positive: it is the divisor of the inverse. A positive
divisor need not be effective. -/
theorem isPositiveDivisor_neg {D : AlgebraicCycle (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) ℤ}
    (hD : IsPositiveDivisor Λ D) : IsPositiveDivisor Λ (-D) := by
  obtain ⟨hD1, f, hf, hDf⟩ := hD
  refine ⟨fun z hz => hD1 z fun h => hz ?_, f⁻¹, isPositiveFunction_inv hf, fun z hz => ?_⟩
  · rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, h, neg_zero]
  · rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, hDf z hz,
      Scheme.ord_inv (ne_zero_of_isPositiveFunction hf)]

/-- A positive divisor is a divisor: its coefficients vanish away from the points of codimension
one. -/
theorem coheight_eq_one_of_isPositiveDivisor
    {D : AlgebraicCycle (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) ℤ}
    (hD : IsPositiveDivisor Λ D) {z : Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))}
    (hz : D z ≠ 0) : Order.coheight z = 1 :=
  hD.1 z hz

/-- With the order of vanishing of Mathlib, which is zero at the points that are not of
codimension one, a cycle is a positive divisor exactly when its coefficient at every point is
the order of vanishing of one positive rational function. -/
theorem isPositiveDivisor_iff_exists_ord
    (D : AlgebraicCycle (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) ℤ) :
    IsPositiveDivisor Λ D ↔ ∃ f, IsPositiveFunction Λ f ∧ ∀ z, D z = Scheme.ord f z := by
  constructor
  · rintro ⟨hD1, f, hf, hDf⟩
    refine ⟨f, hf, fun z => ?_⟩
    by_cases hz : Order.coheight z = 1
    · exact hDf z hz
    · rw [Scheme.ord_eq_zero_of_coheight_neq_one hz]
      exact by_contra fun h => hz (hD1 z h)
  · rintro ⟨f, hf, hDf⟩
    refine ⟨fun z hz => by_contra fun hc => hz ?_, f, hf, fun z _ => hDf z⟩
    rw [hDf z, Scheme.ord_eq_zero_of_coheight_neq_one hc]

/-- A positive divisor does not pass through a point of the torus with positive coordinates in
an ordered field: if a ring homomorphism from `ℚ[Λ]` to the field is positive on the characters,
the coefficient of the divisor is zero at every point whose prime ideal lies in its kernel. -/
theorem apply_eq_zero_of_isPositiveDivisor {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (φ : AddMonoidAlgebra ℚ Λ →+* K) (hφ : ∀ v, 0 < φ (single v 1))
    {D : AlgebraicCycle (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) ℤ}
    (hD : IsPositiveDivisor Λ D) {z : Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))}
    (hz : z.asIdeal ≤ RingHom.ker φ) : D z = 0 := by
  obtain ⟨hD1, f, ⟨a, b, ha, hb, rfl⟩, hDf⟩ := hD
  by_contra hne
  have hmem : ∀ {g : AddMonoidAlgebra ℚ Λ}, IsCharacterSum Λ g → g ∉ z.asIdeal := fun hg hgz =>
    (map_pos_of_natCast_coeff φ hφ hg.1 hg.2).ne' (RingHom.mem_ker.mp (hz hgz))
  apply hne
  rw [hDf z (hD1 z hne), Scheme.ord_div (algebraMap_ne_zero_of_isCharacterSum ha)
    (algebraMap_ne_zero_of_isCharacterSum hb),
    Spec.ord_algebraMap_eq_zero (R := CommRingCat.of (AddMonoidAlgebra ℚ Λ)) z (hmem ha),
    Spec.ord_algebraMap_eq_zero (R := CommRingCat.of (AddMonoidAlgebra ℚ Λ)) z (hmem hb), sub_zero]

open Classical in
/-- A point which is not of codimension one, with multiplicity one, is not a positive divisor:
it is not a divisor. -/
theorem not_isPositiveDivisor_single_of_coheight_ne_one
    {z : Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))} (hz : Order.coheight z ≠ 1) :
    ¬ IsPositiveDivisor Λ (Function.locallyFinsuppWithin.single z 1) := fun h =>
  hz (h.1 z (by rw [Function.locallyFinsuppWithin.single_apply, if_pos rfl]; exact one_ne_zero))

/-! ### The multiplicative group -/

open Classical in
/-- On the multiplicative group the point `x = -1` is a positive divisor, the divisor of the
positive function `x + 1`. -/
theorem exists_isPositiveDivisor_single :
    ∃ z : Spec (CommRingCat.of ℚ[T;T⁻¹]),
      z.asIdeal = RingHom.ker (eval₂ (RingHom.id ℚ) (-1)) ∧
        IsPositiveDivisor ℤ (Function.locallyFinsuppWithin.single z 1) := by
  refine ⟨gmPoint (-1), rfl, fun z hz => ?_,
    algebraMap ℚ[T;T⁻¹] (Spec (CommRingCat.of ℚ[T;T⁻¹])).functionField (T 1 + 1),
    isPositiveFunction_algebraMap
      (isCharacterSum_add (isCharacterSum_single (1 : ℤ)) isCharacterSum_one),
    fun z _ => ?_⟩
  · rw [Function.locallyFinsuppWithin.single_apply] at hz
    split_ifs at hz with h
    · rw [h]
      exact coheight_gmPoint (-1)
    · exact absurd rfl hz
  · have h := ord_T_sub_C (-1) z
    rw [Units.val_neg, Units.val_one, map_neg, map_one, sub_neg_eq_add] at h
    rw [Function.locallyFinsuppWithin.single_apply]
    exact h.symm

open Classical in
/-- On the multiplicative group the opposite of the point `x = -1` is a positive divisor, the
divisor of `1 / (x + 1)`: a positive divisor which is not effective. -/
theorem exists_isPositiveDivisor_neg_single :
    ∃ z : Spec (CommRingCat.of ℚ[T;T⁻¹]),
      z.asIdeal = RingHom.ker (eval₂ (RingHom.id ℚ) (-1)) ∧
        IsPositiveDivisor ℤ (-Function.locallyFinsuppWithin.single z 1) := by
  obtain ⟨z, hz, h⟩ := exists_isPositiveDivisor_single
  exact ⟨z, hz, isPositiveDivisor_neg h⟩

open Classical in
/-- On the multiplicative group the point `x = c` for a positive rational number `c` is the
divisor of the function `x - c`, an effective principal divisor, and is not a positive
divisor. -/
theorem not_isPositiveDivisor_single_of_pos (c : ℚˣ) (hc : 0 < (c : ℚ))
    (z : Spec (CommRingCat.of ℚ[T;T⁻¹]))
    (hz : z.asIdeal = RingHom.ker (eval₂ (RingHom.id ℚ) c)) :
    (∀ w, Function.locallyFinsuppWithin.single z (1 : ℤ) w =
      Scheme.ord (algebraMap ℚ[T;T⁻¹] (Spec (CommRingCat.of ℚ[T;T⁻¹])).functionField
        (T 1 - C (c : ℚ))) w) ∧
      ¬ IsPositiveDivisor ℤ (Function.locallyFinsuppWithin.single z 1) := by
  refine ⟨fun w => ?_, fun h => ?_⟩
  · rw [Function.locallyFinsuppWithin.single_apply, eq_gmPoint hz]
    exact (ord_T_sub_C c w).symm
  · have h0 := apply_eq_zero_of_isPositiveDivisor (eval₂ (RingHom.id ℚ) c)
      (eval₂_single_pos c hc) h hz.le
    rw [Function.locallyFinsuppWithin.single_apply, if_pos rfl] at h0
    exact one_ne_zero h0

end PositiveDivisor

end PositiveDivisorSanity

end AlgebraicGeometry.SplitTorus

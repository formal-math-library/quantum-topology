import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas

/-!
# The one-chart atlas of the standard torus and its tropical points

The standard torus `𝔾_mⁿ` with the identity as its only chart is a positive atlas. A vector `x`
of an ordered group `R` gives a point of it with values in the max-plus semifield of `R`: a
positive function `a / b`, with `a` and `b` Laurent polynomials with non-negative coefficients,
is sent to the difference of the max-plus values of `a` and `b` at `x`. The values of this
point at the coordinate functions are the entries of `x`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace StandardTorusAtlas

/-- The coordinate map of the identity chart of the standard torus is the inclusion of the
Laurent polynomial ring into the function field. -/
theorem coordinates_refl (n : ℕ) :
    (Scheme.PartialIso.refl (standardTorus n)).coordinates =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ := by
  have key : ∀ {R S : CommRingCat} (f : R ⟶ S),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom = f := by
    intro R S f; simp
  have h : (Scheme.PartialIso.refl (standardTorus n)).symm.toRationalMap.fromFunctionField =
      (standardTorus n).fromSpecStalk (genericPoint _) := by
    simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem]
    change (⊤ : (standardTorus n).Opens).fromSpecStalkOfMem (genericPoint _) _ ≫ 𝟙 _ ≫
      (⊤ : (standardTorus n).Opens).ι = _
    rw [Category.id_comp]
    exact Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  rw [Scheme.PartialIso.coordinates, h, Spec.fromSpecStalk_eq']
  exact congrArg CommRingCat.Hom.hom (key _)

/-- The one-chart positive atlas of the standard torus `𝔾_mⁿ`: its only chart is the identity. -/
def tautAtlas (n : ℕ) : PositiveAtlas (standardTorus n) n where
  Index := Unit
  nonempty := inferInstance
  chart _ := .refl _
  isPositiveFraction_coordinates _ _ j := by
    rw [coordinates_refl]
    refine ⟨AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ), 1, by simp,
      one_ne_zero, fun m => ?_, fun m => ?_, by simp⟩
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num
  exists_positive_basicOpen_le_domain _ := ⟨1, one_ne_zero, fun m => by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num, by
    rw [map_one, Scheme.basicOpen_one]
    exact (Scheme.PartialIso.refl _).toPartialMap.le_domain_toRationalMap⟩

/-- The function field of the standard torus is the fraction field of the Laurent polynomial
ring. -/
instance (n : ℕ) :
    IsFractionRing (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))

/-- A sum of two Laurent polynomials with non-negative coefficients is non-zero as soon as the
first summand is. -/
theorem add_ne_zero_of_coeff_nonneg {n : ℕ} {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (h : a ≠ 0) (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) : a + b ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, a.coeff m ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext hc))
  intro e
  have h0 := congrArg (fun x : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) => x.coeff m) e
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h0
  have hpos : 0 < a.coeff m := lt_of_le_of_ne (ha m) (Ne.symm hm)
  have h1 := add_pos_of_pos_of_nonneg hpos (hb m)
  rw [h0] at h1
  exact lt_irrefl _ (h1.trans_eq (by simp))

/-- A product of Laurent polynomials with non-negative coefficients has non-negative
coefficients. -/
theorem coeff_mul_nonneg {n : ℕ} {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) (m : Fin n →₀ ℤ) :
    0 ≤ (a * b).coeff m := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact mul_nonneg (ha i) (hb k)
  · exact le_rfl

section MaxPlus

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- The max-plus value of a Laurent polynomial at `x ∈ Rⁿ`: the largest `∑ j, m j • x j` over
its monomials `X^m`, and `⊥` for the zero polynomial. -/
def tropEval (x : Fin n → R) (a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) : WithBot R :=
  a.coeff.support.sup fun m => ((∑ j, m j • x j : R) : WithBot R)

omit [LinearOrder R] in
/-- The linear form `m ↦ ∑ j, m j • x j` is additive in the exponent `m`. -/
theorem tropEval_linear_add (x : Fin n → R) (m₁ m₂ : Fin n →₀ ℤ) :
    (∑ j, (m₁ + m₂) j • x j) = (∑ j, m₁ j • x j) + ∑ j, m₂ j • x j := by
  simp only [Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

/-- No cancellation: the monomials of a sum of two polynomials with non-negative coefficients
are those of the two summands. -/
theorem support_add_of_coeff_nonneg {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) :
    (a + b).coeff.support = a.coeff.support ∪ b.coeff.support := by
  classical
  ext m
  simp only [Finsupp.mem_support_iff, Finset.mem_union, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, ne_eq]
  rw [add_eq_zero_iff_of_nonneg (ha m) (hb m)]
  tauto

/-- Each monomial of a product is the product of a monomial of each factor. -/
theorem exists_add_eq_of_mem_support_mul {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    {m : Fin n →₀ ℤ}
    (hm : m ∈ (a * b).coeff.support) :
    ∃ p ∈ a.coeff.support, ∃ q ∈ b.coeff.support, p + q = m := by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hm
  simp only [Finsupp.sum] at hm
  obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨q, hq, hq'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
  refine ⟨p, hp, q, hq, ?_⟩
  by_contra h
  exact hq' (if_neg h)

/-- The max-plus value of a sum of polynomials with non-negative coefficients is the larger of
the two values. -/
theorem tropEval_add (x : Fin n → R) {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) :
    tropEval x (a + b) = tropEval x a ⊔ tropEval x b := by
  classical
  rw [tropEval, support_add_of_coeff_nonneg ha hb, Finset.sup_union]
  rfl

/-- The max-plus value of a product of non-zero polynomials with non-negative coefficients is
the sum of the two values. -/
theorem tropEval_mul [IsOrderedAddMonoid R] (x : Fin n → R)
    {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    tropEval x (a * b) = tropEval x a + tropEval x b := by
  classical
  let L : (Fin n →₀ ℤ) → WithBot R := fun m => ((∑ j, m j • x j : R) : WithBot R)
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_eq_of_mem_support_mul hm
    rw [tropEval_linear_add, WithBot.coe_add]
    exact add_le_add (Finset.le_sup (f := L) hp) (Finset.le_sup (f := L) hq)
  · have hsa : a.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h0 => ha0 (AddMonoidAlgebra.coeff_eq_zero.mp h0))
    have hsb : b.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h0 => hb0 (AddMonoidAlgebra.coeff_eq_zero.mp h0))
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image a.coeff.support
      (fun m => ∑ j, m j • x j) hsa
    obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image b.coeff.support
      (fun m => ∑ j, m j • x j) hsb
    have hA : tropEval x a = L p :=
      le_antisymm (Finset.sup_le fun m hm => WithBot.coe_le_coe.mpr (hpmax m hm))
        (Finset.le_sup (f := L) hp)
    have hB : tropEval x b = L q :=
      le_antisymm (Finset.sup_le fun m hm => WithBot.coe_le_coe.mpr (hqmax m hm))
        (Finset.le_sup (f := L) hq)
    have hpos : 0 < a.coeff p * b.coeff q :=
      mul_pos (lt_of_le_of_ne (ha p) (Ne.symm (Finsupp.mem_support_iff.mp hp)))
        (lt_of_le_of_ne (hb q) (Ne.symm (Finsupp.mem_support_iff.mp hq)))
    have hle : a.coeff p * b.coeff q ≤ (a * b).coeff (p + q) := by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum]
      calc a.coeff p * b.coeff q
          = (if p + q = p + q then a.coeff p * b.coeff q else 0) := by rw [if_pos rfl]
        _ ≤ ∑ m₂ ∈ b.coeff.support,
              (if p + m₂ = p + q then a.coeff p * b.coeff m₂ else 0) :=
          Finset.single_le_sum
            (f := fun m₂ => if p + m₂ = p + q then a.coeff p * b.coeff m₂ else 0)
            (fun i _ => by
              split_ifs
              · exact mul_nonneg (ha p) (hb i)
              · exact le_rfl) hq
        _ ≤ ∑ m₁ ∈ a.coeff.support, ∑ m₂ ∈ b.coeff.support,
              (if m₁ + m₂ = p + q then a.coeff m₁ * b.coeff m₂ else 0) :=
          Finset.single_le_sum
            (f := fun m₁ => ∑ m₂ ∈ b.coeff.support,
              (if m₁ + m₂ = p + q then a.coeff m₁ * b.coeff m₂ else 0))
            (fun i _ => Finset.sum_nonneg fun k _ => by
              split_ifs
              · exact mul_nonneg (ha i) (hb k)
              · exact le_rfl) hp
    have hpq : p + q ∈ (a * b).coeff.support :=
      Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le hpos hle))
    rw [hA, hB]
    change ((∑ j, p j • x j : R) : WithBot R) + ((∑ j, q j • x j : R) : WithBot R) ≤ _
    rw [← WithBot.coe_add, ← tropEval_linear_add]
    exact Finset.le_sup (f := L) hpq

/-- The max-plus value as an element of `R`, with the value `0` for the zero polynomial. -/
def tropValue (x : Fin n → R) (a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) : R :=
  WithBot.unbotD 0 (tropEval x a)

/-- For a non-zero polynomial the max-plus value lies in `R`. -/
theorem tropEval_eq_coe (x : Fin n → R) {a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha0 : a ≠ 0) :
    tropEval x a = ((tropValue x a : R) : WithBot R) := by
  classical
  have hsa : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h0 => ha0 (AddMonoidAlgebra.coeff_eq_zero.mp h0))
  obtain ⟨m, hm⟩ := hsa
  have hle : ((∑ j, m j • x j : R) : WithBot R) ≤ tropEval x a :=
    Finset.le_sup (f := fun m => ((∑ j, m j • x j : R) : WithBot R)) hm
  have hne : tropEval x a ≠ ⊥ := by
    intro h
    rw [h] at hle
    exact absurd hle (not_le.mpr (WithBot.bot_lt_coe _))
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hne
  simp only [tropValue, ← hr, WithBot.unbotD_coe]

/-- The value in `R` of a product of non-zero polynomials with non-negative coefficients is the
sum of the two values. -/
theorem tropValue_mul [IsOrderedAddMonoid R] (x : Fin n → R)
    {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    tropValue x (a * b) = tropValue x a + tropValue x b := by
  have h := tropEval_mul x ha hb ha0 hb0
  rw [tropEval_eq_coe x (mul_ne_zero ha0 hb0), tropEval_eq_coe x ha0, tropEval_eq_coe x hb0,
    ← WithBot.coe_add] at h
  exact WithBot.coe_injective h

/-- The value in `R` of a sum of non-zero polynomials with non-negative coefficients is the
larger of the two values. -/
theorem tropValue_add (x : Fin n → R) {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    tropValue x (a + b) = max (tropValue x a) (tropValue x b) := by
  have h := tropEval_add x ha hb
  rw [tropEval_eq_coe x (add_ne_zero_of_coeff_nonneg ha0 ha hb), tropEval_eq_coe x ha0,
    tropEval_eq_coe x hb0, ← WithBot.coe_max] at h
  exact WithBot.coe_injective h

/-- The coordinate map of the chart of the one-chart atlas is injective. -/
theorem coordinates_tautAtlas_injective :
    Function.Injective ((tautAtlas n).chart ()).coordinates := by
  change Function.Injective (Scheme.PartialIso.refl (standardTorus n)).coordinates
  rw [coordinates_refl]
  exact IsFractionRing.injective _ _

/-- The difference of the max-plus values of numerator and denominator does not depend on the
fraction by which a positive function is written. -/
theorem tropValue_sub_eq [IsOrderedAddMonoid R] (x : Fin n → R)
    {f : (standardTorus n).functionField} {a b a' b' : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m)
    (ha0' : a' ≠ 0) (hb0' : b' ≠ 0) (ha' : ∀ m, 0 ≤ a'.coeff m)
    (hb' : ∀ m, 0 ≤ b'.coeff m)
    (e : f * ((tautAtlas n).chart ()).coordinates b = ((tautAtlas n).chart ()).coordinates a)
    (e' : f * ((tautAtlas n).chart ()).coordinates b' =
      ((tautAtlas n).chart ()).coordinates a') :
    tropValue x a - tropValue x b = tropValue x a' - tropValue x b' := by
  have key : a * b' = a' * b := coordinates_tautAtlas_injective
    (by rw [map_mul, map_mul, ← e, ← e']; ring)
  have h := congrArg (tropValue x) key
  rw [tropValue_mul x ha hb' ha0 hb0', tropValue_mul x ha' hb ha0' hb0] at h
  rw [sub_eq_sub_iff_add_eq_add]
  exact h

/-- The value of the tropical point at a positive function can be computed from any fraction
that represents the function. -/
theorem pointValue_eq [IsOrderedAddMonoid R] (x : Fin n → R)
    (f : (tautAtlas n).positiveSemifield) {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m)
    (e : (f : (standardTorus n).functionField) * ((tautAtlas n).chart ()).coordinates b =
      ((tautAtlas n).chart ()).coordinates a) :
    tropValue x (f.2 ()).choose - tropValue x (f.2 ()).choose_spec.choose =
      tropValue x a - tropValue x b := by
  obtain ⟨ha0', hb0', ha', hb', -, e'⟩ := (f.2 ()).choose_spec.choose_spec
  exact tropValue_sub_eq x ha0' hb0' ha' hb' ha0 hb0 ha hb e' e

/-- The tropical point of `𝔾_mⁿ` with prescribed values `x` at the coordinate functions: a
positive function `a / b` is sent to the difference of the max-plus values of `a` and `b`
at `x`. -/
def pointOfCoordinates [IsOrderedAddMonoid R] (x : Fin n → R) :
    (tautAtlas n).laminationSpace R where
  toFun f := Tropical.trop (OrderDual.toDual
    (tropValue x (f.2 ()).choose - tropValue x (f.2 ()).choose_spec.choose))
  map_add' f g h e := by
    obtain ⟨ha0, hb0, ha, hb, -, ef⟩ := (f.2 ()).choose_spec.choose_spec
    obtain ⟨hc0, hd0, hc, hd, -, eg⟩ := (g.2 ()).choose_spec.choose_spec
    set a := (f.2 ()).choose
    set b := (f.2 ()).choose_spec.choose
    set c := (g.2 ()).choose
    set d := (g.2 ()).choose_spec.choose
    have had := coeff_mul_nonneg ha hd
    have hcb := coeff_mul_nonneg hc hb
    have eh : (h : (standardTorus n).functionField) *
        ((tautAtlas n).chart ()).coordinates (b * d) =
        ((tautAtlas n).chart ()).coordinates (a * d + c * b) := by
      rw [e, map_mul, map_add, map_mul, map_mul, ← ef, ← eg]
      ring
    have hv := pointValue_eq x h
      (add_ne_zero_of_coeff_nonneg (mul_ne_zero ha0 hd0) had hcb) (mul_ne_zero hb0 hd0)
      (fun m => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact add_nonneg (had m) (hcb m))
      (coeff_mul_nonneg hb hd) eh
    apply Tropical.untrop_injective
    rw [Tropical.untrop_add, Tropical.untrop_trop, Tropical.untrop_trop, Tropical.untrop_trop,
      ← toDual_max]
    congr 1
    rw [hv, tropValue_add x had hcb (mul_ne_zero ha0 hd0) (mul_ne_zero hc0 hb0),
      tropValue_mul x ha hd ha0 hd0, tropValue_mul x hc hb hc0 hb0,
      tropValue_mul x hb hd hb0 hd0, ← max_sub_sub_right]
    congr 1 <;> abel
  map_mul' f g h e := by
    obtain ⟨ha0, hb0, ha, hb, -, ef⟩ := (f.2 ()).choose_spec.choose_spec
    obtain ⟨hc0, hd0, hc, hd, -, eg⟩ := (g.2 ()).choose_spec.choose_spec
    set a := (f.2 ()).choose
    set b := (f.2 ()).choose_spec.choose
    set c := (g.2 ()).choose
    set d := (g.2 ()).choose_spec.choose
    have eh : (h : (standardTorus n).functionField) *
        ((tautAtlas n).chart ()).coordinates (b * d) =
        ((tautAtlas n).chart ()).coordinates (a * c) := by
      rw [e, map_mul, map_mul, ← ef, ← eg]
      ring
    have hv := pointValue_eq x h (mul_ne_zero ha0 hc0) (mul_ne_zero hb0 hd0)
      (coeff_mul_nonneg ha hc) (coeff_mul_nonneg hb hd) eh
    apply Tropical.untrop_injective
    rw [Tropical.untrop_mul, Tropical.untrop_trop, Tropical.untrop_trop, Tropical.untrop_trop,
      ← toDual_add]
    congr 1
    rw [hv, tropValue_mul x ha hc ha0 hc0, tropValue_mul x hb hd hb0 hd0]
    abel

/-- The max-plus value of a monomial `c X^m` is `∑ j, m j • x j`. -/
theorem tropEval_single (x : Fin n → R) (m : Fin n →₀ ℤ) {c : ℚ} (hc : c ≠ 0) :
    tropEval x (AddMonoidAlgebra.single m c) = ((∑ j, m j • x j : R) : WithBot R) := by
  classical
  rw [tropEval, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc,
    Finset.sup_singleton]

/-- The coordinate function `X_j` of the one-chart atlas is a positive function. -/
theorem x_mem_positiveSemifield (j : Fin n) :
    ((tautAtlas n).chart ()).coordinates
        (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) ∈
      (tautAtlas n).positiveSemifield :=
  fun β => (tautAtlas n).isPositiveFraction_coordinates β () j

/-- The tropical point built from `x` takes the value `x j` at the coordinate function `X_j`. -/
theorem pointOfCoordinates_x [IsOrderedAddMonoid R] (x : Fin n → R) (j : Fin n) :
    (pointOfCoordinates x).toFun ⟨_, x_mem_positiveSemifield j⟩ =
      Tropical.trop (OrderDual.toDual (x j)) := by
  classical
  have h1 : ∀ m, 0 ≤ (1 : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).coeff m := fun m => by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hx : ∀ m, 0 ≤ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)).coeff m :=
      fun m => by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hne : (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) ≠ 0 := by simp
  have e : (((⟨_, x_mem_positiveSemifield j⟩ : (tautAtlas n).positiveSemifield)) :
      (standardTorus n).functionField) * ((tautAtlas n).chart ()).coordinates 1 =
        ((tautAtlas n).chart ()).coordinates
          (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) := by
    rw [map_one, mul_one]
  have hv := pointValue_eq x ⟨_, x_mem_positiveSemifield j⟩ hne one_ne_zero hx h1 e
  change Tropical.trop (OrderDual.toDual (tropValue x _ - tropValue x _)) = _
  rw [hv, tropValue, tropValue, AddMonoidAlgebra.one_def, tropEval_single x _ one_ne_zero,
    tropEval_single x _ one_ne_zero, WithBot.unbotD_coe, WithBot.unbotD_coe]
  simp [Finsupp.single_apply]

end MaxPlus

end StandardTorusAtlas

import Canon.AlgebraicGeometry.Prestack.Conventions.ReesBlowup

universe u

namespace AlgebraicGeometry.ReesBlowupSanity

open Polynomial CategoryTheory

/-- `2·X`, an element of the Rees algebra of `(2) ⊆ ℤ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def twoX : reesAlgebra (Ideal.span {(2 : ℤ)}) :=
  ⟨monomial 1 2, reesAlgebra.monomial_mem.mpr (by
    rw [pow_one]; exact Ideal.mem_span_singleton_self 2)⟩

/-- `2·X` lies in degree one of the Rees grading of `(2) ⊆ ℤ`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem twoX_mem_reesGrading_one : twoX ∈ (Ideal.span {(2 : ℤ)}).reesGrading 1 :=
  ⟨2, rfl⟩

/-- Degree two of the Rees grading of `(2) ⊆ ℤ` holds no `2·X²`: `reesAlgebra (2)` itself holds
none, as `2 ∉ (2)² = 4ℤ` (the bound is Mathlib's; the degree hypothesis is not used).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem not_exists_mem_reesGrading_two_eq_monomial_two_two :
    ¬ ∃ p ∈ (Ideal.span {(2 : ℤ)}).reesGrading 2, (p : ℤ[X]) = monomial 2 2 := by
  rintro ⟨p, -, hp⟩
  have h := p.2 2
  change (p : ℤ[X]).coeff 2 ∈ Ideal.span {(2 : ℤ)} ^ 2 at h
  rw [hp, coeff_monomial, if_pos rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  norm_num at h

/-- The grading is multiplicative: `(2X)·(2X) = 4X²` has degree `1 + 1 = 2`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem twoX_mul_twoX :
    twoX * twoX ∈ (Ideal.span {(2 : ℤ)}).reesGrading 2 ∧
      ((twoX * twoX : reesAlgebra (Ideal.span {(2 : ℤ)})) : ℤ[X]) = monomial 2 4 := by
  have h2 := SetLike.GradedMul.mul_mem twoX_mem_reesGrading_one twoX_mem_reesGrading_one
  rw [one_add_one_eq_two] at h2
  refine ⟨h2, ?_⟩
  have ht : (twoX : ℤ[X]) = monomial 1 2 := rfl
  rw [MulMemClass.coe_mul, ht, monomial_mul_monomial]
  norm_num

/-- The decomposition of the Rees algebra of `(2) ⊆ ℤ`: the degree-one part of `1 + 2X` is `2X`
and its degree-zero part is `1`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem proj_one_add_twoX :
    GradedRing.proj (Ideal.span {(2 : ℤ)}).reesGrading 1 (1 + twoX) = twoX ∧
      GradedRing.proj (Ideal.span {(2 : ℤ)}).reesGrading 0 (1 + twoX) = 1 := by
  have h1 : (1 : reesAlgebra (Ideal.span {(2 : ℤ)})) ∈ (Ideal.span {(2 : ℤ)}).reesGrading 0 :=
    SetLike.GradedOne.one_mem
  constructor
  · rw [GradedRing.proj_apply, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_ne _ h1 zero_ne_one,
      DirectSum.decompose_of_mem_same _ twoX_mem_reesGrading_one, zero_add]
  · rw [GradedRing.proj_apply, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ h1,
      DirectSum.decompose_of_mem_ne _ twoX_mem_reesGrading_one one_ne_zero, add_zero]

/-- The degree-zero piece of the Rees grading is `I⁰ = A`: `A → (⨁ₙ Iⁿ)₀` is bijective, so the
blow-up lies over `Spec A`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem bijective_algebraMap_reesGrading_zero {A : Type u} [CommRing A] (I : Ideal A) :
    Function.Bijective (algebraMap A (I.reesGrading 0)) := by
  constructor
  · intro a b h
    have h' := congrArg (fun p : I.reesGrading 0 => ((p : reesAlgebra I) : A[X]).coeff 0) h
    simpa only [SetLike.GradeZero.coe_algebraMap, Subalgebra.coe_algebraMap,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C_zero]
      using h'
  · intro p
    obtain ⟨c, hc⟩ := Ideal.mem_reesGrading_iff.mp p.2
    refine ⟨c, Subtype.ext (Subtype.ext ?_)⟩
    rw [SetLike.GradeZero.coe_algebraMap, Subalgebra.coe_algebraMap, ← hc,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, monomial_zero_left]

/-- For the zero ideal every element of the Rees algebra has degree zero (`⊥ⁿ = 0` for
`n ≥ 1`).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem mem_reesGrading_zero_bot {A : Type u} [CommRing A] (a : reesAlgebra (⊥ : Ideal A)) :
    a ∈ (⊥ : Ideal A).reesGrading 0 := by
  refine ⟨(a : A[X]).coeff 0, ?_⟩
  ext n
  rw [coeff_monomial]
  split_ifs with h
  · rw [h]
    rfl
  · have h' := a.2 n
    change (a : A[X]).coeff n ∈ (⊥ : Ideal A) ^ n at h'
    rw [Ideal.bot_pow (Ne.symm h), Ideal.mem_bot] at h'
    exact h'.symm

/-- Blowing up `Spec A` along the zero ideal (`V = Z`) gives the empty scheme: the Rees algebra is
`A` in degree zero and its irrelevant ideal is zero.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isEmpty_proj_reesGrading_bot (A : Type u) [CommRing A] :
    IsEmpty (Proj (⊥ : Ideal A).reesGrading) := by
  refine ⟨fun x => ?_⟩
  apply ProjectiveSpectrum.not_irrelevant_le (x : ProjectiveSpectrum (⊥ : Ideal A).reesGrading)
  intro a ha
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_same _ (mem_reesGrading_zero_bot a)] at ha
  rw [ha]
  exact zero_mem _

/-- The blow-up of `Spec ℤ` along the zero ideal is not an isomorphism: its source is empty
(`Spec` of the Rees algebra, here `Spec ℤ`, would give the identity).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem not_isIso_reesBlowup_bot : ¬ IsIso (reesBlowup (⊥ : Ideal ℤ)) := by
  intro h
  obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of ℤ)) := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  exact (isEmpty_proj_reesGrading_bot ℤ).false (inv (reesBlowup (⊥ : Ideal ℤ)) y)

/-- `6 ∈ (2)`, so `E = V(6)` contains the centre `V = V(2)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem six_mem_span_two : (6 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
  Ideal.mem_span_singleton.mpr ⟨3, by norm_num⟩

/-- `2X` has degree `1 • 1`, the form the constructor of the chart ring asks.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem twoX_mem_reesGrading_one_smul : twoX ∈ (Ideal.span {(2 : ℤ)}).reesGrading (1 • 1) :=
  ⟨2, rfl⟩

/-- The fraction `2X / 6X` of the chart ring `((⨁ₙ (2)ⁿ)_{6X})₀`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def twoXOverSixX :
    HomogeneousLocalization.Away (Ideal.span {(2 : ℤ)}).reesGrading
      (Ideal.reesElem six_mem_span_two) :=
  HomogeneousLocalization.Away.mk _ (Ideal.reesElem_mem_reesGrading six_mem_span_two) 1 twoX
    twoX_mem_reesGrading_one_smul

/-- Evaluation at `X = 1` sends `1 + 2X` to `3`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesEval_one_add_twoX : (Ideal.span {(2 : ℤ)}).reesEval (1 + twoX) = 3 := by
  rw [map_add, map_one, Ideal.reesEval_apply]
  simp only [twoX, eval_monomial, one_pow, mul_one]
  norm_num

/-- The degree-zero part of `6X` is `0`, and `6X` evaluates to `6`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesElem_six :
    GradedRing.proj (Ideal.span {(2 : ℤ)}).reesGrading 0 (Ideal.reesElem six_mem_span_two) = 0 ∧
      (Ideal.span {(2 : ℤ)}).reesEval (Ideal.reesElem six_mem_span_two) = 6 := by
  refine ⟨?_, Ideal.reesEval_reesElem six_mem_span_two⟩
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _
    (Ideal.reesElem_mem_reesGrading six_mem_span_two) one_ne_zero]

/-- The localised evaluation sends `1 + 2X` to `3 ∈ ℤ[1/6]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesChartLift_one_add_twoX :
    Ideal.reesChartLift six_mem_span_two (algebraMap _ _ (1 + twoX)) =
      algebraMap ℤ (Localization.Away (6 : ℤ)) 3 := by
  rw [Ideal.reesChartLift, IsLocalization.Away.lift_eq, RingHom.comp_apply,
    reesEval_one_add_twoX]

/-- `2/6 · 3 = 1` in `ℤ[1/6]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem two_mul_invSelf_six_mul_three :
    algebraMap ℤ (Localization.Away (6 : ℤ)) 2 * IsLocalization.Away.invSelf (6 : ℤ) ^ 1 *
      algebraMap ℤ (Localization.Away (6 : ℤ)) 3 = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := Localization.Away (6 : ℤ)) (6 : ℤ)
  rw [map_ofNat] at h
  rw [map_ofNat, map_ofNat, pow_one]
  linear_combination h

/-- The chart map sends `2X / 6X` to `2/6 = 1/3 ∈ ℤ[1/6]`: its product with `3` is `1`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationChartHom_twoXOverSixX_mul_three :
    Ideal.dilatationChartHom six_mem_span_two twoXOverSixX *
      algebraMap ℤ (Localization.Away (6 : ℤ)) 3 = 1 := by
  rw [twoXOverSixX, Ideal.dilatationChartHom_mk]
  have h2 : (Ideal.span {(2 : ℤ)}).reesEval twoX = 2 := by
    rw [Ideal.reesEval_apply]
    simp only [twoX, eval_monomial, one_pow, mul_one]
  rw [h2]
  exact two_mul_invSelf_six_mul_three

/-- The chart ring `((⨁ₙ (2)ⁿ)_{6X})₀` is `ℤ[(2)/6]`: the equivalence sends `2X / 6X` to `1/3`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationChartEquiv_twoXOverSixX_mul_three :
    ((Ideal.dilatationChartEquiv six_mem_span_two twoXOverSixX : Localization.Away (6 : ℤ))) *
      algebraMap ℤ (Localization.Away (6 : ℤ)) 3 = 1 :=
  dilatationChartHom_twoXOverSixX_mul_three

/-- The chart `Spec ℤ[(2)/6] ≅ D₊(6X) ⊆ Bl_{V(2)}(Spec ℤ) → Spec ℤ` is not an isomorphism
(`1/3 = 2/6` has no preimage in `ℤ`); it is `affineBlowup (2) 6`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem not_isIso_dilatationChartIso_hom_ι_reesBlowup :
    ¬ IsIso ((dilatationChartIso six_mem_span_two).hom ≫
      (Proj.basicOpen _ (Ideal.reesElem six_mem_span_two)).ι ≫
        reesBlowup (Ideal.span {(2 : ℤ)})) := by
  rw [dilatationChartIso_hom_ι_reesBlowup]
  intro h
  have h1 : IsIso (Scheme.Spec.map
      (CommRingCat.ofHom (algebraMap ℤ ((Ideal.span {(2 : ℤ)}).dilatation 6))).op) := h
  have h2 : IsIso (CommRingCat.ofHom (algebraMap ℤ ((Ideal.span {(2 : ℤ)}).dilatation 6))).op :=
    isIso_of_fully_faithful Scheme.Spec _
  have h3 : IsIso (CommRingCat.ofHom (algebraMap ℤ ((Ideal.span {(2 : ℤ)}).dilatation 6))) :=
    isIso_of_op _
  have hmem : algebraMap ℤ (Localization.Away (6 : ℤ)) 2 * IsLocalization.Away.invSelf (6 : ℤ) ∈
      (Ideal.span {(2 : ℤ)}).dilatation 6 :=
    Algebra.subset_adjoin ⟨2, Ideal.mem_span_singleton_self 2, rfl⟩
  obtain ⟨n, hn⟩ := (ConcreteCategory.bijective_of_isIso
    (CommRingCat.ofHom (algebraMap ℤ ((Ideal.span {(2 : ℤ)}).dilatation 6)))).2 ⟨_, hmem⟩
  have hv := congrArg Subtype.val hn
  change algebraMap ℤ (Localization.Away (6 : ℤ)) n =
    algebraMap ℤ (Localization.Away (6 : ℤ)) 2 * IsLocalization.Away.invSelf (6 : ℤ) at hv
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (6 : ℤ))) :=
    IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (show (6 : ℤ) ≠ 0 by norm_num))
  have hZ : n * 6 = 2 := by
    apply hinj
    rw [map_mul, hv, mul_assoc, mul_comm (IsLocalization.Away.invSelf (6 : ℤ)),
      IsLocalization.Away.mul_invSelf, mul_one]
  have h4 : ∀ m : ℤ, m * 6 ≠ 2 := fun m => by omega
  exact h4 n hZ

end AlgebraicGeometry.ReesBlowupSanity

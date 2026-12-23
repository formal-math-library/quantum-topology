import Canon.AlgebraicGeometry.Prestack.Conventions.DilatationAway

namespace AlgebraicGeometry.DilatationAwaySanity

open Polynomial

local notation "P5" => Localization.Away (5 : ℤ[X])
local notation "LP" => Localization.Away (algebraMap ℤ[X] (Localization.Away (5 : ℤ[X])) 6)

/-- the element `2/6` of `ℤ[X][(2)/6]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def twoOverSix : (Ideal.span {(2 : ℤ[X])}).dilatation 6 :=
  ⟨algebraMap ℤ[X] (Localization.Away (6 : ℤ[X])) 2 * IsLocalization.Away.invSelf (6 : ℤ[X]),
    Algebra.subset_adjoin ⟨2, Ideal.mem_span_singleton_self 2, rfl⟩⟩

/-- The localisation map `ℤ[X][(2)/6] → ℤ[X][1/5][(2)/6]` sends `2/6` to `1/3`: its product
with `3` is `1`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationAwayMap_twoOverSix_mul_three :
    (Ideal.dilatationAwayMap (Ideal.span {(2 : ℤ[X])}) 6 5 twoOverSix : LP) * 3 = 1 := by
  rw [Ideal.coe_dilatationAwayMap]
  change Localization.awayMap (algebraMap ℤ[X] P5) 6
      (algebraMap ℤ[X] (Localization.Away (6 : ℤ[X])) 2 * IsLocalization.Away.invSelf (6 : ℤ[X]))
      * 3 = 1
  rw [map_mul, Ideal.awayMap_algebraMap, Ideal.awayMap_invSelf]
  have h6 := IsLocalization.Away.mul_invSelf (S := LP) (algebraMap ℤ[X] P5 (6 : ℤ[X]))
  have e6 : (algebraMap P5 LP (algebraMap ℤ[X] P5 (6 : ℤ[X])) : LP) = (6 : LP) :=
    (congrArg (algebraMap P5 LP) (map_ofNat (algebraMap ℤ[X] P5) 6)).trans (map_ofNat _ 6)
  have e2 : (algebraMap P5 LP (algebraMap ℤ[X] P5 (2 : ℤ[X])) : LP) = (2 : LP) :=
    (congrArg (algebraMap P5 LP) (map_ofNat (algebraMap ℤ[X] P5) 2)).trans (map_ofNat _ 2)
  rw [e6] at h6
  rw [e2]
  linear_combination h6

/-- The tensor form `ℤ[X][1/5] ⊗ ℤ[X][(2)/6] ≃ ℤ[X][1/5][(2)/6]` sends `(1/5) ⊗ (2/6)` to
`1/15`: its product with `15` is `1`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationAwayTensorEquiv_invSelf_tmul_twoOverSix :
    (Ideal.dilatationAwayTensorEquiv (Ideal.span {(2 : ℤ[X])}) 6 5
        (IsLocalization.Away.invSelf (5 : ℤ[X]) ⊗ₜ twoOverSix) : LP) * 15 = 1 := by
  rw [Ideal.dilatationAwayTensorEquiv_tmul, Subalgebra.coe_smul, Algebra.smul_def]
  have h3 := dilatationAwayMap_twoOverSix_mul_three
  have h5 : (algebraMap P5 LP (algebraMap ℤ[X] P5 (5 : ℤ[X])) *
      algebraMap P5 LP (IsLocalization.Away.invSelf (5 : ℤ[X])) : LP) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have e5 : (algebraMap P5 LP (algebraMap ℤ[X] P5 (5 : ℤ[X])) : LP) = (5 : LP) :=
    (congrArg (algebraMap P5 LP) (map_ofNat (algebraMap ℤ[X] P5) 5)).trans (map_ofNat _ 5)
  rw [e5] at h5
  linear_combination
    (5 * algebraMap P5 LP (IsLocalization.Away.invSelf (5 : ℤ[X]))) * h3 + h5

/-- The localisation, applied at `A = ℤ[X]`, `I = (2)`, `f = 6`, `g = 5`: every element of
`A[1/5][(2)/6]`, multiplied by a power of `5`, is the image of an element of `A[(2)/6]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem exists_mul_pow_five_eq_dilatationAwayMap
    (y : ((Ideal.span {(2 : ℤ[X])}).map (algebraMap ℤ[X] P5)).dilatation
      (algebraMap ℤ[X] P5 6)) :
    ∃ (x : (Ideal.span {(2 : ℤ[X])}).dilatation 6) (n : ℕ),
      (y : LP) * 5 ^ n = (Ideal.dilatationAwayMap (Ideal.span {(2 : ℤ[X])}) 6 5 x : LP) := by
  have := Ideal.isLocalizedModule_dilatation_away (Ideal.span {(2 : ℤ[X])}) 6 5
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers (5 : ℤ[X]))
    (Ideal.dilatationAwayMap (Ideal.span {(2 : ℤ[X])}) 6 5).toLinearMap y
  refine ⟨x, n, ?_⟩
  have h' : ((((5 : ℤ[X]) ^ n) • y : _) : LP) =
      (Ideal.dilatationAwayMap (Ideal.span {(2 : ℤ[X])}) 6 5 x : LP) :=
    congrArg Subtype.val h
  rw [← h', Subalgebra.coe_smul, Algebra.smul_def, mul_comm, map_pow]
  exact congrArg (fun t : LP => t ^ n * (y : LP)) (map_ofNat (algebraMap ℤ[X] LP) 5).symm

/-- The localisation map `ℤ[X][(2)/6] → ℤ[X][1/5][(2)/6]` is not onto: `1/5` is not hit (a power
of `5` is needed), so the localisation map is not an isomorphism here.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem not_surjective_dilatationAwayMap :
    ¬ Function.Surjective (Ideal.dilatationAwayMap (Ideal.span {(2 : ℤ[X])}) 6 5) := by
  intro hs
  obtain ⟨x, hx⟩ := hs (algebraMap P5 _ (IsLocalization.Away.invSelf (5 : ℤ[X])))
  have hx' := congrArg Subtype.val hx
  rw [Ideal.coe_dilatationAwayMap] at hx'
  change _ = (algebraMap P5 LP (IsLocalization.Away.invSelf (5 : ℤ[X])) : LP) at hx'
  obtain ⟨m, a, hxa⟩ := IsLocalization.Away.surj (6 : ℤ[X]) (x : Localization.Away (6 : ℤ[X]))
  have h1 := congrArg (Localization.awayMap (algebraMap ℤ[X] P5) 6) hxa
  rw [map_mul, map_pow, Ideal.awayMap_algebraMap, Ideal.awayMap_algebraMap, hx'] at h1
  have h5 : (algebraMap P5 LP (algebraMap ℤ[X] P5 (5 : ℤ[X])) *
      algebraMap P5 LP (IsLocalization.Away.invSelf (5 : ℤ[X])) : LP) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h2 : (algebraMap P5 LP (algebraMap ℤ[X] P5 ((6 : ℤ[X]) ^ m)) : LP) =
      algebraMap P5 LP (algebraMap ℤ[X] P5 (5 * a)) := by
    rw [map_pow, map_pow, map_mul, map_mul]
    linear_combination (algebraMap P5 LP (algebraMap ℤ[X] P5 (5 : ℤ[X])) : LP) * h1 -
      (algebraMap P5 LP (algebraMap ℤ[X] P5 (6 : ℤ[X])) : LP) ^ m * h5
  have hne (k : ℕ) (hk : (k : ℤ) ≠ 0) : (k : ℤ[X]) ≠ 0 := fun h => by
    have h0 := congrArg (Polynomial.eval 0) h
    simp only [eval_natCast, eval_zero] at h0
    exact hk (by exact_mod_cast h0)
  have hZ5 : Submonoid.powers (5 : ℤ[X]) ≤ nonZeroDivisors ℤ[X] :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (by exact_mod_cast hne 5 (by norm_num))
  have hinj5 : Function.Injective (algebraMap ℤ[X] P5) := IsLocalization.injective _ hZ5
  have : IsDomain P5 := IsLocalization.isDomain_localization hZ5
  have h6 : algebraMap ℤ[X] P5 (6 : ℤ[X]) ≠ 0 := fun h => by
    have h0 := hinj5 (h.trans (map_zero _).symm)
    exact hne 6 (by norm_num) (by exact_mod_cast h0)
  have hinjL : Function.Injective (algebraMap P5 LP) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors h6)
  have h3 : (6 : ℤ[X]) ^ m = 5 * a := hinj5 (hinjL h2)
  have h4 := congrArg (Polynomial.eval 0) h3
  simp only [eval_pow, eval_mul, eval_ofNat] at h4
  have h4' := congrArg (Int.cast : ℤ → ZMod 5) h4
  push_cast at h4'
  have e6 : (6 : ZMod 5) = 1 := by decide
  have e5 : (5 : ZMod 5) = 0 := by decide
  rw [e6, e5, one_pow, zero_mul] at h4'
  exact absurd h4' (by decide)

open CategoryTheory

/-- `2 ∈ (2)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem two_mem_span_two : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.mem_span_singleton_self 2

/-- `4 ∈ (2)`, so `V = V(2) ⊆ E = V(4)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem four_mem_span_two : (4 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
  Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩

/-- `Z_E − V` is empty: every prime of `ℤ` containing `4` contains `2`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem two_mem_of_four_mem (p : Ideal ℤ) [p.IsPrime] (h : (4 : ℤ) ∈ p) : (2 : ℤ) ∈ p := by
  have h22 : (2 : ℤ) * 2 ∈ p := by norm_num [h]
  rcases Ideal.IsPrime.mem_or_mem ‹_› h22 with h2 | h2 <;> exact h2

/-- The blow-up of `Spec ℤ` along `V(2)` is its chart `D₊(2X)`: the basic open of `2X` is the
whole of `Proj (⨁ₙ (2)ⁿ)` (the irrelevant ideal is generated by `2X`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem basicOpen_reesElem_two_eq_top :
    Proj.basicOpen (Ideal.span {(2 : ℤ)}).reesGrading (Ideal.reesElem two_mem_span_two) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  rw [Proj.mem_basicOpen]
  intro h
  apply ProjectiveSpectrum.not_irrelevant_le
    (x : ProjectiveSpectrum (Ideal.span {(2 : ℤ)}).reesGrading)
  intro a ha
  rw [HomogeneousIdeal.mem_irrelevant_iff] at ha
  rw [← DirectSum.sum_support_decompose (Ideal.span {(2 : ℤ)}).reesGrading a]
  refine Ideal.sum_mem _ fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    rw [GradedRing.proj_apply] at ha
    rw [ha]
    exact zero_mem _
  · set p := (DirectSum.decompose (Ideal.span {(2 : ℤ)}).reesGrading a i :
      reesAlgebra (Ideal.span {(2 : ℤ)})) with hp
    obtain ⟨c, hc⟩ := Ideal.mem_reesGrading_iff.mp
      (DirectSum.decompose (Ideal.span {(2 : ℤ)}).reesGrading a i).2
    have hci : c ∈ Ideal.span {(2 : ℤ)} ^ i := by
      have h' := p.2 i
      change (p : ℤ[X]).coeff i ∈ _ at h'
      rwa [← hc, coeff_monomial, if_pos rfl] at h'
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hci
    obtain ⟨d, rfl⟩ := hci
    have hpe : p = algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)})) d *
        Ideal.reesElem two_mem_span_two ^ i := by
      apply Subtype.ext
      rw [← hc, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      change _ = C d * (monomial 1 (2 : ℤ)) ^ i
      rw [monomial_pow, C_mul_monomial, one_mul]
    change p ∈ _
    rw [hpe]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ h i hi)

/-- With centre the whole divisor (`I = (2)`, `f = 2`) the affine blow-up algebra is the image
of `ℤ`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatation_span_two_two : (Ideal.span {(2 : ℤ)}).dilatation 2 = ⊥ := by
  refine le_bot_iff.mp (Algebra.adjoin_le ?_)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  dsimp only
  rw [map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  exact Subalgebra.algebraMap_mem _ r

/-- `2` is a unit of `ℤ[(2)/4]`: `2 · (2/4) = 1`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isUnit_two_dilatation_four : IsUnit (2 : (Ideal.span {(2 : ℤ)}).dilatation 4) := by
  have h1 : (2 : (Ideal.span {(2 : ℤ)}).dilatation 4) *
      ⟨algebraMap ℤ (Localization.Away (4 : ℤ)) 2 * IsLocalization.Away.invSelf (4 : ℤ),
        Algebra.subset_adjoin ⟨2, two_mem_span_two, rfl⟩⟩ = 1 := by
    apply Subtype.ext
    change (2 : Localization.Away (4 : ℤ)) * (algebraMap ℤ _ 2 * IsLocalization.Away.invSelf 4) = 1
    have h := IsLocalization.Away.mul_invSelf (S := Localization.Away (4 : ℤ)) (4 : ℤ)
    rw [map_ofNat] at h ⊢
    linear_combination h
  exact ⟨⟨2, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

/-- `2` is not a unit of `ℤ[(2)/2] = ℤ`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem not_isUnit_two_dilatation_two : ¬ IsUnit (2 : (Ideal.span {(2 : ℤ)}).dilatation 2) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hmem : (v : Localization.Away (2 : ℤ)) ∈
      (⊥ : Subalgebra ℤ (Localization.Away (2 : ℤ))) := by
    rw [← dilatation_span_two_two]
    exact v.2
  obtain ⟨n, hn⟩ := Algebra.mem_bot.mp hmem
  have h1 := congrArg Subtype.val hv
  change (2 : Localization.Away (2 : ℤ)) * (v : Localization.Away (2 : ℤ)) = 1 at h1
  rw [← hn] at h1
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (2 : ℤ))) :=
    IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (show (2 : ℤ) ≠ 0 by norm_num))
  have h2 : (2 * n : ℤ) = 1 := hinj (by rw [map_mul, map_ofNat, map_one, h1])
  omega

/-- The chart `D₊(4X) ≅ Spec ℤ[(2)/4]` is not the whole blow-up of `Spec ℤ` along `V(2)`,
though `V(4)` has no point off `V(2)`: so, were the strict transform read as a closure, `Bl_V(Z) −
Z̃_E` (E.12.4) would not be `Spec ℤ[(2)/4]` (E.12.5) here. The statement is only `D₊(4X) ≠ ⊤`; the
closure is stated in `reesResidual_four_ne_closure` and in `row6_closure_reading_empty`, `row7_residual_ne_closure`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem basicOpen_reesElem_four_ne_top :
    Proj.basicOpen (Ideal.span {(2 : ℤ)}).reesGrading (Ideal.reesElem four_mem_span_two) ≠ ⊤ := by
  intro h4
  have heq := h4.trans basicOpen_reesElem_two_eq_top.symm
  let e : Spec (CommRingCat.of ((Ideal.span {(2 : ℤ)}).dilatation 4)) ≅
      Spec (CommRingCat.of ((Ideal.span {(2 : ℤ)}).dilatation 2)) :=
    dilatationChartIso four_mem_span_two ≪≫ eqToIso (congrArg (fun U => U.toScheme) heq) ≪≫
      (dilatationChartIso two_mem_span_two).symm
  let r : (Ideal.span {(2 : ℤ)}).dilatation 2 ≃+* (Ideal.span {(2 : ℤ)}).dilatation 4 :=
    (Scheme.Spec.preimageIso e).unop.commRingCatIsoToRingEquiv
  apply not_isUnit_two_dilatation_two
  have h := isUnit_two_dilatation_four.map r.symm.toRingHom
  rwa [map_ofNat] at h

end AlgebraicGeometry.DilatationAwaySanity

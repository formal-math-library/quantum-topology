import Canon.AlgebraicGeometry.FarguesFontaine.PhiModule.Sanity

universe u v
open CategoryTheory Limits
namespace FarguesFontaine
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] (ϖ : O)

variable (p) in
/-- Outside the source's regime `r > 0`, `YIci.ratio` is a fallback. For `r ≤ 0` the numerator
`pᵃ` drops out (`Int.toNat` of a numerator `≤ 0` is `0`), and the value is `1/[ϖ]ᵇ`, where `b` is
the denominator. The source never forms `pᵃ/[ϖ]ᵇ` there. Every
use of `YIci.ratio` in this module takes `r > 0`.
See more: scholze-weinstein-berkeley.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.ratio_of_nonpos (r : ℚ) (hr : r ≤ 0) :
    YIci.ratio p ϖ r = IsLocalization.Away.invSelf (WittVector.teichmuller p ϖ) ^ r.den := by
  rw [YIci.ratio, Int.toNat_of_nonpos (Rat.num_nonpos.2 hr), pow_zero, map_one, one_mul]

variable (p) in
/-- For `b > 0`, `YIci.ratio` is `pᵃ/[ϖ]ᵇ` for `r = a/b` in lowest terms (the source's function):
`ratio · [ϖ]ᵇ = pᵃ` in `W(O)[1/[ϖ]]`. Here `a = 0` is allowed;
the source's regime is `a > 0`.
See more: scholze-weinstein-berkeley.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.ratio_div_mul (a b : ℕ) (hb : 0 < b) (hab : a.Coprime b) :
    YIci.ratio p ϖ ((a : ℚ) / b) * algebraMap _ _ (WittVector.teichmuller p ϖ) ^ b =
      algebraMap _ _ ((p : WittVector p O) ^ a) := by
  have hnum : ((a : ℚ) / b).num = a := by
    have := Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hb)
      (by simpa using hab)
    rwa [Int.cast_natCast, Int.cast_natCast] at this
  have hden : ((a : ℚ) / b).den = b := by
    have := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hb)
      (by simpa using hab)
    rw [Int.cast_natCast, Int.cast_natCast] at this
    exact Int.natCast_inj.1 this
  rw [YIci.ratio, hnum, hden, Int.toNat_natCast, mul_assoc, ← mul_pow,
    mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, one_pow, mul_one]

variable (p) in
/-- At `r = 1/2`, `YIci.ratio` is `p/[ϖ]²`: `ratio · [ϖ]² = p`.
See more: scholze-weinstein-berkeley, §22.3, unnumbered.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.ratio_half :
    YIci.ratio p ϖ (1 / 2) * algebraMap _ _ (WittVector.teichmuller p ϖ) ^ 2 =
      algebraMap _ _ (p : WittVector p O) := by
  have h := YIci.ratio_div_mul p ϖ 1 2 two_pos (Nat.coprime_one_left 2)
  rw [show ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 1 / 2 by norm_num, pow_one] at h
  exact h

/-- The radii `r_m = 1/(m+1)` of `YIci.radiusSeq` eventually lie below every rational `r > 0`.
So the sequence is cofinal, as `r → 0`, among the rationals `r > 0`. These radii index the
source's direct limit. The comparison of the two colimits is
not stated here.
See more: scholze-weinstein-berkeley.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.radiusSeq_cofinal (r : Set.Ioi (0 : ℚ)) : ∃ m, (YIci.radiusSeq m).1 < r.1 := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Set.mem_Ioi.1 r.2)
  exact ⟨n, by simpa [YIci.radiusSeq] using hn⟩

/-- The radii of `YIci.radiusSeq` strictly decrease: `r_{m+1} < r_m`.
See more: scholze-weinstein-berkeley, §22.3, unnumbered.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.radiusSeq_strictAnti : StrictAnti fun m => (YIci.radiusSeq m).1 := fun a b h => by
  simp only [YIci.radiusSeq]
  exact (inv_lt_inv₀ (by positivity) (by positivity)).2 (by exact_mod_cast Nat.succ_lt_succ h)

/-- On classes from the uncompleted ring, `YIci.restrictSucc` is the inclusion (the restriction
of functions; nothing is stated for elements outside these classes). The class of
`x ∈ W(O)[p/[ϖ]^{m+1}]` goes to the class of the same element of `W(O)[1/[ϖ]]`, now in
`W(O)[p/[ϖ]^{m+2}]`.
See more: scholze-weinstein-berkeley, §22.3, unnumbered.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.restrictSucc_algebraMap (m : ℕ) (x : YIci.sectionsInt p ϖ (YIci.radiusSeq m)) :
    ∃ y : YIci.sectionsInt p ϖ (YIci.radiusSeq (m + 1)),
      (y : Localization.Away (WittVector.teichmuller p ϖ)) = x ∧
      YIci.restrictSucc p ϖ m (algebraMap _ (YIci.sections p ϖ (YIci.radiusSeq m))
        (algebraMap _ (AdicCompletion (Ideal.span {algebraMap (WittVector p O)
          (YIci.sectionsInt p ϖ (YIci.radiusSeq m)) (WittVector.teichmuller p ϖ)})
            (YIci.sectionsInt p ϖ (YIci.radiusSeq m))) x)) =
      algebraMap _ (YIci.sections p ϖ (YIci.radiusSeq (m + 1)))
        (algebraMap _ (AdicCompletion (Ideal.span {algebraMap (WittVector p O)
          (YIci.sectionsInt p ϖ (YIci.radiusSeq (m + 1))) (WittVector.teichmuller p ϖ)})
            (YIci.sectionsInt p ϖ (YIci.radiusSeq (m + 1)))) y) := by
  unfold YIci.restrictSucc
  extract_lets hle hf
  refine ⟨Subalgebra.inclusion hle x, ?_, ?_⟩
  · exact Subalgebra.coe_inclusion hle x
  · exact completedAwayMap_algebraMap (Subalgebra.inclusion hle).toRingHom id monotone_id _ _ x

/-- The step `m → m+1` of `YIci.sectionsSeq` is `YIci.restrictSucc`.
See more: scholze-weinstein-berkeley, §22.3, unnumbered.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.sectionsSeq_map_succ (m : ℕ) :
    (YIci.sectionsSeq p ϖ).map (homOfLE (Nat.le_succ m)) =
      CommRingCat.ofHom (YIci.restrictSucc p ϖ m) :=
  Functor.ofSequence_map_homOfLE_succ _ m

/-- On classes from the uncompleted ring, every transition map `m → n` of `YIci.sectionsSeq` is
the inclusion (the restriction of functions; nothing is stated for elements outside these
classes). The class of `x ∈ W(O)[p/[ϖ]^{m+1}]` goes to the class of the same element of
`W(O)[1/[ϖ]]`, now in `W(O)[p/[ϖ]^{n+1}]`.
See more: scholze-weinstein-berkeley, §22.3, unnumbered.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.sectionsSeq_map_algebraMap (m n : ℕ) (h : m ≤ n)
    (x : YIci.sectionsInt p ϖ (YIci.radiusSeq m)) :
    ∃ y : YIci.sectionsInt p ϖ (YIci.radiusSeq n),
      (y : Localization.Away (WittVector.teichmuller p ϖ)) = x ∧
      ((YIci.sectionsSeq p ϖ).map (homOfLE h)).hom
        (algebraMap _ (YIci.sections p ϖ (YIci.radiusSeq m))
          (algebraMap _ (AdicCompletion (Ideal.span {algebraMap (WittVector p O)
            (YIci.sectionsInt p ϖ (YIci.radiusSeq m)) (WittVector.teichmuller p ϖ)})
              (YIci.sectionsInt p ϖ (YIci.radiusSeq m))) x)) =
      algebraMap _ (YIci.sections p ϖ (YIci.radiusSeq n))
        (algebraMap _ (AdicCompletion (Ideal.span {algebraMap (WittVector p O)
          (YIci.sectionsInt p ϖ (YIci.radiusSeq n)) (WittVector.teichmuller p ϖ)})
            (YIci.sectionsInt p ϖ (YIci.radiusSeq n))) y) := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨x, rfl, ?_⟩
    have e : ∀ g : m ⟶ m, (YIci.sectionsSeq p ϖ).map g = 𝟙 _ := fun g => by
      rw [Subsingleton.elim g (𝟙 m)]
      exact (YIci.sectionsSeq p ϖ).map_id m
    rw [e]
    rfl
  | succ n hmn ih =>
    obtain ⟨y, hy, hmap⟩ := ih
    have H := YIci.restrictSucc_algebraMap (p := p) ϖ n y
    obtain ⟨z, hz, hrz⟩ := H
    refine ⟨z, hz.trans hy, ?_⟩
    have hstep : ∀ (h' : m ≤ n + 1) (z0 : (YIci.sectionsSeq p ϖ).obj m),
        ((YIci.sectionsSeq p ϖ).map (homOfLE h')).hom z0 =
          ((YIci.sectionsSeq p ϖ).map (homOfLE (Nat.le_succ n))).hom
            (((YIci.sectionsSeq p ϖ).map (homOfLE hmn)).hom z0) := fun h' z0 => by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
      rfl
    refine (hstep _ _).trans ((congrArg
      ((YIci.sectionsSeq p ϖ).map (homOfLE (Nat.le_succ n))).hom hmap).trans ?_)
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (YIci.sectionsSeq_map_succ ϖ n)) _).trans hrz

end FarguesFontaine

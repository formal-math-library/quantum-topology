import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent.Local
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

open MvPolynomial

namespace WeierstrassCurve

namespace LocalSanity

/-- The object ring `A` of a Hopf algebroid `(A, Γ)`. -/
abbrev ObjRing {A : CommRingCat.{0}} (_ : HopfAlgebroid A) : Type := A

/-- The ring `Γ''`. -/
abbrev Γ₂ : Type := StrictArrowRing {0, 2} (normalFormBaseCurve {0, 2} 2)

/-- The ring `Γ'`. -/
abbrev Γ₃ : Type := StrictArrowRing {1, 3} (normalFormBaseCurve {1, 3} 3)

/-- The generator `a_j` (`j ∈ free`) of `A = ℤ₍ₚ₎[a_free][Δ⁻¹]`. -/
def coeffGen (free : Finset (Fin 5)) (p : ℕ) [Fact p.Prime] (j : free) : NormalFormBase free p :=
  algebraMap (MvPolynomial free (Localization.AtPrime (Ideal.span {(p : ℤ)}))) _ (X j)

/-- `a₁ ∈ A''`. -/
abbrev a₁'' : NormalFormBase {0, 2} 2 := coeffGen {0, 2} 2 ⟨0, by decide⟩

/-- `a₂ ∈ A'`. -/
abbrev a₂' : NormalFormBase {1, 3} 3 := coeffGen {1, 3} 3 ⟨1, by decide⟩

/-- `a₄ ∈ A'`. -/
abbrev a₄' : NormalFormBase {1, 3} 3 := coeffGen {1, 3} 3 ⟨3, by decide⟩

/-- The generator `X i` (`i = 0, 1, 2` for `r, s, t`) of `Γ''`. -/
def gen₂ (i : Fin 3) : Γ₂ := Ideal.Quotient.mk _ (X i)

/-- The generator `X i` (`i = 0, 1, 2` for `r, s, t`) of `Γ'`. -/
def gen₃ (i : Fin 3) : Γ₃ := Ideal.Quotient.mk _ (X i)

/-- The left unit `ηL : A'' → Γ''` of `hopfAlgebroidTwoLocal`. -/
def ηL₂ : NormalFormBase {0, 2} 2 →+* Γ₂ := hopfAlgebroidTwoLocal.ηL.hom

/-- The right unit `ηR : A'' → Γ''` of `hopfAlgebroidTwoLocal`. -/
def ηR₂ : NormalFormBase {0, 2} 2 →+* Γ₂ := hopfAlgebroidTwoLocal.ηR.hom

/-- The left unit `ηL : A' → Γ'` of `hopfAlgebroidThreeLocal`. -/
def ηL₃ : NormalFormBase {1, 3} 3 →+* Γ₃ := hopfAlgebroidThreeLocal.ηL.hom

/-- The coefficients of `(1, r, s, t) • W` over `A[r, s, t]`, `W` the normal-form curve. -/
abbrev targetCoeffs (free : Finset (Fin 5)) (p : ℕ) [Fact p.Prime] (j : Fin 5) :
    MvPolynomial (Fin 3) (NormalFormBase free p) :=
  (strictChange (X 0 : MvPolynomial (Fin 3) (NormalFormBase free p)) (X 1) (X 2) •
    (normalFormBaseCurve free p).map (C : NormalFormBase free p →+* _)).coeffs j

/-- The polynomial ring `ℤ₍ₚ₎[a₁, a₂, a₃, a₄, a₆, r, s, t]`, graded by `localWeight`. -/
abbrev RelRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial (Fin 5 ⊕ Fin 3) (Localization.AtPrime (Ideal.span {(p : ℤ)}))

/-- The coefficients of `(1, r, s, t) • W` over `RelRing p`, `W` the normal-form curve
with the variables `a_j` (`j ∈ free`) as coefficients. -/
abbrev gradedRelation (free : Finset (Fin 5)) (p : ℕ) [Fact p.Prime] (j : Fin 5) : RelRing p :=
  (strictChange (X (Sum.inr 0) : RelRing p) (X (Sum.inr 1)) (X (Sum.inr 2)) •
    (normalFormCurve free p).map
      (rename (R := Localization.AtPrime (Ideal.span {(p : ℤ)}))
        fun i : free => (Sum.inl i.1 : Fin 5 ⊕ Fin 3)).toRingHom).coeffs j

/-- The specialisation `RelRing p → A[r, s, t]`, `a_j ↦ a_j` and `r, s, t ↦ r, s, t`. -/
def specialise (free : Finset (Fin 5)) (p : ℕ) [Fact p.Prime] :
    RelRing p →+* MvPolynomial (Fin 3) (NormalFormBase free p) :=
  eval₂Hom (C.comp ((algebraMap (MvPolynomial free _) (NormalFormBase free p)).comp C))
    (Sum.elim (fun j => C ((normalFormBaseCurve free p).coeffs j)) X)

/-- The relations of `Γ` are the specialisations of `gradedRelation`. -/
theorem specialise_gradedRelation (free : Finset (Fin 5)) (p : ℕ) [Fact p.Prime] (j : Fin 5) :
    specialise free p (gradedRelation free p j) = targetCoeffs free p j := by
  have cm : ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (V : WeierstrassCurve B) j,
      (V.map f).coeffs j = f (V.coeffs j) := fun f V j => by fin_cases j <;> rfl
  have hc : (strictChange (X (Sum.inr 0) : RelRing p) (X (Sum.inr 1)) (X (Sum.inr 2))).map
      (specialise free p) = strictChange (X 0) (X 1) (X 2) :=
    VariableChange.ext (map_one (Units.map _)) (eval₂Hom_X' ..) (eval₂Hom_X' ..) (eval₂Hom_X' ..)
  have nfc : ∀ j, (normalFormCurve free p).coeffs j = if h : j ∈ free then X ⟨j, h⟩ else 0 :=
    fun j => by fin_cases j <;> rfl
  have hr : (specialise free p).comp (rename (R := Localization.AtPrime (Ideal.span {(p : ℤ)}))
      fun i : free => (Sum.inl i.1 : Fin 5 ⊕ Fin 3)).toRingHom =
      C.comp (algebraMap (MvPolynomial free _) (NormalFormBase free p)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [specialise, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, rename_C, eval₂Hom_C]
    · simp only [specialise, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, rename_X, eval₂Hom_X', Sum.elim_inl, normalFormBaseCurve, cm]
      rw [nfc, dif_pos i.2]
  rw [gradedRelation, ← cm, ← map_variableChange, hc, WeierstrassCurve.map_map, hr,
    targetCoeffs, normalFormBaseCurve, WeierstrassCurve.map_map]

/-- Reduction `ℤ₍ₚ₎ → 𝔽ₚ`. -/
def residue (p : ℕ) [Fact p.Prime] : Localization.AtPrime (Ideal.span {(p : ℤ)}) →+* ZMod p :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom (ZMod p))
    fun ⟨y, hy⟩ => isUnit_iff_ne_zero.mpr fun h0 =>
      hy (Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0))

/-- The supersingular curve `y² + y = x³` over `𝔽₂` (`Δ = 1`). -/
def W₂ : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩

/-- The curve `y² = x³ + x² + 2x` over `𝔽₃` (`Δ = 2`). -/
def W₃ : WeierstrassCurve (ZMod 3) := ⟨0, 1, 0, 2, 0⟩

/-- The map `Γ → 𝔽ₚ` of an `𝔽ₚ`-point `V` of `A` with the identity change. -/
def pointWithIdentity (free : Finset (Fin 5)) (p : ℕ) [Fact p.Prime]
    (V : WeierstrassCurve (ZMod p)) (hV : V.IsNormalForm free) (hΔ : IsUnit V.Δ) :
    StrictArrowRing free (normalFormBaseCurve free p) →+* ZMod p :=
  strictArrowLift free (normalFormBaseLift free p (residue p) V hV hΔ) 1 rfl fun j hj => by
    have cm : ∀ {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (V : WeierstrassCurve B) j,
        (V.map f).coeffs j = f (V.coeffs j) := fun f V j => by fin_cases j <;> rfl
    have nfc : ∀ j, (normalFormCurve free p).coeffs j = if h : j ∈ free then X ⟨j, h⟩ else 0 :=
      fun j => by fin_cases j <;> rfl
    rw [one_smul, cm, normalFormBaseCurve, cm, nfc, dif_neg hj, map_zero, map_zero]

end LocalSanity

open LocalSanity

/-- `3` is a unit in `Γ''`. Catches a 2-local algebroid built over the wrong prime (over `ℤ₍₃₎`
`3` is not a unit), and so `r = (s² + a₁s)/3` could not be solved for.
Catalogue: ht-con-weierstrass-hopf-algebroid. -/
theorem hopfAlgebroidTwoLocal_isUnit_three : IsUnit (3 : hopfAlgebroidTwoLocal.Λ) := by
  have h : IsUnit (algebraMap ℤ (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)})) 3) :=
    IsLocalization.map_units (M := (Ideal.span {((2 : ℕ) : ℤ)}).primeCompl) _
      ⟨3, fun h => by
        simp only [SetLike.mem_coe, Ideal.mem_span_singleton, Nat.cast_ofNat] at h; omega⟩
  have := h.map ((strictArrowBase {0, 2} (normalFormBaseCurve {0, 2} 2)).comp
    ((algebraMap (MvPolynomial ({0, 2} : Finset (Fin 5))
      (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))) (NormalFormBase {0, 2} 2)).comp C))
  rw [map_ofNat, map_ofNat] at this
  exact this

/-- The universal curve over `A''` is `y² + a₁xy + a₃y = x³`: `a₂ = a₄ = a₆ = 0`. Catches a
2-local algebroid built on the wrong normal form (the 3-local `{a₂, a₄}`, or one that keeps `a₂`).
Catalogue: ht-con-weierstrass-hopf-algebroid. -/
theorem hopfAlgebroidTwoLocal_normalForm :
    ((normalFormBaseCurve _ _).a₂ : ObjRing hopfAlgebroidTwoLocal) = 0 ∧
      ((normalFormBaseCurve _ _).a₄ : ObjRing hopfAlgebroidTwoLocal) = 0 ∧
      ((normalFormBaseCurve _ _).a₆ : ObjRing hopfAlgebroidTwoLocal) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [normalFormBaseCurve, map_a₂, map_a₄, map_a₆, normalFormCurve, ofCoeffs] <;>
    rw [dif_neg (by decide), map_zero]

/-- The right unit on `a₁` is Behrens's (1.4.8) at `λ = 1`: `ηR(a₁) = a₁ + 2s`. Catches `ηR` and
`ηL` swapped (`ηL(a₁) = ηR(a₁) + 2s` instead), the inverse change (`a₁ - 2s`), or `ηR = ηL`.
Catalogue: ht-con-weierstrass-hopf-algebroid. -/
theorem hopfAlgebroidTwoLocal_rightUnit_a₁ :
    ηR₂ a₁'' = ηL₂ a₁'' + 2 * gen₂ 1 := by
  show normalFormRightUnit {0, 2} 2 a₁'' =
    strictArrowBase {0, 2} (normalFormBaseCurve {0, 2} 2) a₁'' + 2 * gen₂ 1
  have ha : (normalFormBaseCurve {0, 2} 2).a₁ = a₁'' := by
    simp [normalFormBaseCurve, normalFormCurve, ofCoeffs, a₁'', coeffGen]
  have hη : normalFormRightUnit {0, 2} 2 a₁'' =
      (strictArrowChange {0, 2} (normalFormBaseCurve {0, 2} 2) •
        (normalFormBaseCurve {0, 2} 2).map (strictArrowBase {0, 2} _)).a₁ := by
    unfold normalFormRightUnit normalFormBaseLift a₁'' coeffGen
    rw [IsLocalization.Away.lift_eq, eval₂Hom_X']
    rfl
  rw [hη, variableChange_a₁, map_a₁, ha]
  simp [strictArrowChange, strictChange, gen₂]

/-- In `Γ''` the vanishing of `a₂` of the target forces `3r = s² + a₁s` (Behrens's `f_{1,s,t}`).
Catches a `Γ''` missing the `a₂`-relation (`r` a free generator), or a wrong sign in it.
Catalogue: ht-con-weierstrass-hopf-algebroid. -/
theorem hopfAlgebroidTwoLocal_three_mul_r :
    3 * gen₂ 0 = gen₂ 1 ^ 2 + ηL₂ a₁'' * gen₂ 1 := by
  have e : targetCoeffs {0, 2} 2 1 = 3 * X 0 - X 1 * C a₁'' - X 1 ^ 2 := by
    simp [targetCoeffs, coeffs, variableChange_a₂, strictChange, normalFormBaseCurve,
      normalFormCurve, ofCoeffs, coeffGen]
    ring
  have h : (Ideal.Quotient.mk _ (3 * X 0 - X 1 * C a₁'' - X 1 ^ 2) : Γ₂) = 0 := by
    rw [← e]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨⟨1, by decide⟩, rfl⟩)
  show (3 : Γ₂) * gen₂ 0 =
    gen₂ 1 ^ 2 + strictArrowBase {0, 2} (normalFormBaseCurve {0, 2} 2) a₁'' * gen₂ 1
  simp only [map_sub, map_mul, map_pow, map_ofNat] at h
  simp only [gen₂, strictArrowBase, RingHom.comp_apply]
  linear_combination h

/-- The relations of `Γ''` (the `a₂, a₄, a₆` of `(1, r, s, t) • W`) are weighted-homogeneous for
`localWeight` (`|aᵢ| = i`, `|r| = 2`, `|s| = 1`, `|t| = 3`), each of the weight of its
coefficient, so `Γ''` is graded: each is the specialisation of such a polynomial over
`ℤ₍₂₎[a, r, s, t]`. Catches a wrong weight of `s`, `t` or `r` (`3r - a₁s - s²` and
`r³ - a₃t - t² - a₁rt` then mix weights) or misindexed weights of the `aᵢ`.
Catalogue: ht-con-weierstrass-hopf-algebroid. -/
theorem hopfAlgebroidTwoLocal_relations_isWeightedHomogeneous :
    ∀ j ∉ ({0, 2} : Finset (Fin 5)),
      (gradedRelation {0, 2} 2 j).IsWeightedHomogeneous localWeight (localWeight (.inl j)) ∧
        specialise {0, 2} 2 (gradedRelation {0, 2} 2 j) = targetCoeffs {0, 2} 2 j := by
  intro j hj
  refine ⟨?_, specialise_gradedRelation _ _ j⟩
  have hX (i : Fin 5 ⊕ Fin 3) := isWeightedHomogeneous_X
    (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)})) localWeight i
  have hn (n : ℕ) : (n : RelRing 2).IsWeightedHomogeneous localWeight 0 := by
    simpa using isWeightedHomogeneous_C (σ := Fin 5 ⊕ Fin 3) localWeight
      (n : Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))
  have hw {φ : RelRing 2} {m n : ℕ} (h : m = n) :
      φ.IsWeightedHomogeneous localWeight m → φ.IsWeightedHomogeneous localWeight n := h ▸ id
  obtain rfl | rfl | rfl : j = 1 ∨ j = 3 ∨ j = 4 := by revert j; decide
  · have e : gradedRelation {0, 2} 2 1 = ((3 : ℕ) : RelRing 2) * X (.inr 0) -
        X (.inr 1) * X (.inl 0) - X (.inr 1) ^ 2 := by
      simp [gradedRelation, coeffs, variableChange_a₂, strictChange, normalFormCurve, ofCoeffs]
      ring
    rw [e]
    refine .sub (.sub (hw rfl ((hn 3).mul (hX _))) (hw rfl ((hX _).mul (hX _))))
      (hw rfl ((hX _).pow 2))
  · have e : gradedRelation {0, 2} 2 3 = ((3 : ℕ) : RelRing 2) * X (.inr 0) ^ 2 -
        X (.inr 1) * X (.inl 2) - (X (.inr 2) + X (.inr 0) * X (.inr 1)) * X (.inl 0) -
        ((2 : ℕ) : RelRing 2) * X (.inr 1) * X (.inr 2) := by
      simp [gradedRelation, coeffs, variableChange_a₄, strictChange, normalFormCurve, ofCoeffs]
      ring
    rw [e]
    refine .sub (.sub (.sub (hw rfl ((hn 3).mul ((hX _).pow 2))) (hw rfl ((hX _).mul (hX _))))
      (hw rfl (((hX _).add (hw rfl ((hX _).mul (hX _)))).mul (hX _))))
      (hw rfl (((hn 2).mul (hX _)).mul (hX _)))
  · have e : gradedRelation {0, 2} 2 4 = X (.inr 0) ^ 3 - X (.inr 2) * X (.inl 2) -
        X (.inr 2) ^ 2 - X (.inr 0) * X (.inr 2) * X (.inl 0) := by
      simp [gradedRelation, coeffs, variableChange_a₆, strictChange, normalFormCurve, ofCoeffs]
    rw [e]
    refine .sub (.sub (.sub (hw rfl ((hX _).pow 3)) (hw rfl ((hX _).mul (hX _))))
      (hw rfl ((hX _).pow 2))) (hw rfl (((hX _).mul (hX _)).mul (hX _)))

/-- `(A'', Γ'')` is not degenerate: `Γ''` is a nontrivial ring (it has the `𝔽₂`-point
`y² + y = x³` with the identity change), and `2` is not a unit in `A''`. Catches a zero object
ring (`Δ = 0` in the normal form, e.g. `free = ∅` or `{a₁}`) and an `A''` over the wrong prime.
Catalogue: ht-con-weierstrass-hopf-algebroid. -/
theorem hopfAlgebroidTwoLocal_nontrivial :
    Nontrivial (hopfAlgebroidTwoLocal.Λ : Type) ∧ ¬ IsUnit (2 : ObjRing hopfAlgebroidTwoLocal) := by
  have hV : W₂.IsNormalForm {0, 2} := fun j hj => by
    fin_cases j <;> first | rfl | exact absurd (by decide) hj
  have hΔ : IsUnit W₂.Δ := isUnit_iff_ne_zero.mpr (by decide)
  refine ⟨(pointWithIdentity {0, 2} 2 W₂ hV hΔ).domain_nontrivial, fun h => ?_⟩
  have h2 := h.map (normalFormBaseLift {0, 2} 2 (residue 2) W₂ hV hΔ)
  rw [map_ofNat, isUnit_iff_ne_zero] at h2
  exact h2 (by decide)

/-- `2` is a unit in `Γ'`. Catches a 3-local algebroid built over the wrong prime (over `ℤ₍₂₎`
`2` is not a unit, and `s = t = 0` no longer follows from `a₁ = 2s`, `a₃ = 2t`).
Catalogue: ht-con-weierstrass-hopf-algebroid-2. -/
theorem hopfAlgebroidThreeLocal_isUnit_two : IsUnit (2 : hopfAlgebroidThreeLocal.Λ) := by
  have h : IsUnit (algebraMap ℤ (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) 2) :=
    IsLocalization.map_units (M := (Ideal.span {((3 : ℕ) : ℤ)}).primeCompl) _
      ⟨2, fun h => by
        simp only [SetLike.mem_coe, Ideal.mem_span_singleton, Nat.cast_ofNat] at h; omega⟩
  have := h.map ((strictArrowBase {1, 3} (normalFormBaseCurve {1, 3} 3)).comp
    ((algebraMap (MvPolynomial ({1, 3} : Finset (Fin 5))
      (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)}))) (NormalFormBase {1, 3} 3)).comp C))
  rw [map_ofNat, map_ofNat] at this
  exact this

/-- The universal curve over `A'` is `y² = x³ + a₂x² + a₄x`: `a₁ = a₃ = a₆ = 0`. Catches a
3-local algebroid built on the wrong normal form (keeping `a₆`, or the 2-local `{a₁, a₃}`).
Catalogue: ht-con-weierstrass-hopf-algebroid-2. -/
theorem hopfAlgebroidThreeLocal_normalForm :
    ((normalFormBaseCurve _ _).a₁ : ObjRing hopfAlgebroidThreeLocal) = 0 ∧
      ((normalFormBaseCurve _ _).a₃ : ObjRing hopfAlgebroidThreeLocal) = 0 ∧
      ((normalFormBaseCurve _ _).a₆ : ObjRing hopfAlgebroidThreeLocal) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [normalFormBaseCurve, map_a₁, map_a₃, map_a₆, normalFormCurve, ofCoeffs] <;>
    rw [dif_neg (by decide), map_zero]

/-- In `Γ'` the translation parameters vanish, `s = t = 0` (`a₁ = 2s`, `a₃ = 2t`, `2` a unit):
every isomorphism is Behrens's `f_{1,r}`. Catches a `Γ'` that forgets the `a₁`/`a₃` relations.
Catalogue: ht-con-weierstrass-hopf-algebroid-2. -/
theorem hopfAlgebroidThreeLocal_s_t_eq_zero :
    (gen₃ 1 : hopfAlgebroidThreeLocal.Λ) = 0 ∧ (gen₃ 2 : hopfAlgebroidThreeLocal.Λ) = 0 := by
  have h2 : IsUnit (2 : Γ₃) := hopfAlgebroidThreeLocal_isUnit_two
  have e1 : targetCoeffs {1, 3} 3 0 = 2 * X 1 := by
    simp [targetCoeffs, coeffs, variableChange_a₁, strictChange, normalFormBaseCurve,
      normalFormCurve, ofCoeffs]
  have e3 : targetCoeffs {1, 3} 3 2 = 2 * X 2 := by
    simp [targetCoeffs, coeffs, variableChange_a₃, strictChange, normalFormBaseCurve,
      normalFormCurve, ofCoeffs]
  have h1 : (Ideal.Quotient.mk _ (2 * X 1) : Γ₃) = 0 := by
    rw [← e1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨⟨0, by decide⟩, rfl⟩)
  have h3 : (Ideal.Quotient.mk _ (2 * X 2) : Γ₃) = 0 := by
    rw [← e3]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨⟨2, by decide⟩, rfl⟩)
  rw [map_mul, map_ofNat] at h1 h3
  exact ⟨h2.mul_right_eq_zero.mp h1, h2.mul_right_eq_zero.mp h3⟩

/-- In `Γ'` the vanishing of `a₆` of the target is Behrens's relation `r³ + a₂r² + a₄r = 0`. Catches a `Γ'` without the cubic relation.
Catalogue: ht-con-weierstrass-hopf-algebroid-2. -/
theorem hopfAlgebroidThreeLocal_cubic :
    gen₃ 0 ^ 3 + ηL₃ a₂' * gen₃ 0 ^ 2 + ηL₃ a₄' * gen₃ 0 = 0 := by
  have ht : (Ideal.Quotient.mk _ (X 2) : Γ₃) = 0 := hopfAlgebroidThreeLocal_s_t_eq_zero.2
  have e : targetCoeffs {1, 3} 3 4 = X 0 * C a₄' + X 0 ^ 2 * C a₂' + X 0 ^ 3 - X 2 ^ 2 := by
    simp [targetCoeffs, coeffs, variableChange_a₆, strictChange, normalFormBaseCurve,
      normalFormCurve, ofCoeffs, coeffGen]
  have h6 : (Ideal.Quotient.mk _ (X 0 * C a₄' + X 0 ^ 2 * C a₂' + X 0 ^ 3 - X 2 ^ 2) : Γ₃) =
      0 := by
    rw [← e]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨⟨4, by decide⟩, rfl⟩)
  show gen₃ 0 ^ 3 + strictArrowBase {1, 3} (normalFormBaseCurve {1, 3} 3) a₂' * gen₃ 0 ^ 2 +
      strictArrowBase {1, 3} (normalFormBaseCurve {1, 3} 3) a₄' * gen₃ 0 = 0
  simp only [map_sub, map_add, map_mul, map_pow] at h6
  simp only [gen₃, strictArrowBase, RingHom.comp_apply]
  linear_combination h6 + (Ideal.Quotient.mk _ (X 2) : Γ₃) * ht

/-- The relations of `Γ'` (the `a₁, a₃, a₆` of `(1, r, s, t) • W`) are weighted-homogeneous for
`localWeight` (`|aᵢ| = i`, `|r| = 2`), each of the weight of its coefficient, so `Γ'` is graded:
each is the specialisation of such a polynomial over `ℤ₍₃₎[a, r, s, t]`. Catches a wrong weight
of `r` (`r³ + a₂r² + a₄r - t²` then mixes weights) or misindexed weights of `a₂`, `a₄`.
Catalogue: ht-con-weierstrass-hopf-algebroid-2. -/
theorem hopfAlgebroidThreeLocal_relations_isWeightedHomogeneous :
    ∀ j ∉ ({1, 3} : Finset (Fin 5)),
      (gradedRelation {1, 3} 3 j).IsWeightedHomogeneous localWeight (localWeight (.inl j)) ∧
        specialise {1, 3} 3 (gradedRelation {1, 3} 3 j) = targetCoeffs {1, 3} 3 j := by
  intro j hj
  refine ⟨?_, specialise_gradedRelation _ _ j⟩
  have hX (i : Fin 5 ⊕ Fin 3) := isWeightedHomogeneous_X
    (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) localWeight i
  have hn (n : ℕ) : (n : RelRing 3).IsWeightedHomogeneous localWeight 0 := by
    simpa using isWeightedHomogeneous_C (σ := Fin 5 ⊕ Fin 3) localWeight
      (n : Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)}))
  have hw {φ : RelRing 3} {m n : ℕ} (h : m = n) :
      φ.IsWeightedHomogeneous localWeight m → φ.IsWeightedHomogeneous localWeight n := h ▸ id
  obtain rfl | rfl | rfl : j = 0 ∨ j = 2 ∨ j = 4 := by revert j; decide
  · have e : gradedRelation {1, 3} 3 0 = ((2 : ℕ) : RelRing 3) * X (.inr 1) := by
      simp [gradedRelation, coeffs, variableChange_a₁, strictChange, normalFormCurve, ofCoeffs]
    rw [e]
    exact hw rfl ((hn 2).mul (hX _))
  · have e : gradedRelation {1, 3} 3 2 = ((2 : ℕ) : RelRing 3) * X (.inr 2) := by
      simp [gradedRelation, coeffs, variableChange_a₃, strictChange, normalFormCurve, ofCoeffs]
    rw [e]
    exact hw rfl ((hn 2).mul (hX _))
  · have e : gradedRelation {1, 3} 3 4 = X (.inr 0) * X (.inl 3) +
        X (.inr 0) ^ 2 * X (.inl 1) + X (.inr 0) ^ 3 - X (.inr 2) ^ 2 := by
      simp [gradedRelation, coeffs, variableChange_a₆, strictChange, normalFormCurve, ofCoeffs]
    rw [e]
    refine .sub (.add (.add (hw rfl ((hX _).mul (hX _))) (hw rfl (((hX _).pow 2).mul (hX _))))
      (hw rfl ((hX _).pow 3))) (hw rfl ((hX _).pow 2))

/-- `(A', Γ')` is not degenerate: `Γ'` is a nontrivial ring (it has the `𝔽₃`-point
`y² = x³ + x² + 2x` with the identity change), and `3` is not a unit in `A'`. Catches a zero
object ring (`Δ = 0` in the normal form, e.g. `free = ∅` or `{a₂}`) and an `A'` over the wrong
prime.
Catalogue: ht-con-weierstrass-hopf-algebroid-2. -/
theorem hopfAlgebroidThreeLocal_nontrivial :
    Nontrivial (hopfAlgebroidThreeLocal.Λ : Type) ∧
      ¬ IsUnit (3 : ObjRing hopfAlgebroidThreeLocal) := by
  have hV : W₃.IsNormalForm {1, 3} := fun j hj => by
    fin_cases j <;> first | rfl | exact absurd (by decide) hj
  have hΔ : IsUnit W₃.Δ := isUnit_iff_ne_zero.mpr (by decide)
  refine ⟨(pointWithIdentity {1, 3} 3 W₃ hV hΔ).domain_nontrivial, fun h => ?_⟩
  have h3 := h.map (normalFormBaseLift {1, 3} 3 (residue 3) W₃ hV hΔ)
  rw [map_ofNat, isUnit_iff_ne_zero] at h3
  exact h3 (by decide)

end WeierstrassCurve

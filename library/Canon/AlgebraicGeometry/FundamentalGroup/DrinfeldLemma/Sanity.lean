import Canon.AlgebraicGeometry.FundamentalGroup.DrinfeldLemma
import Canon.NumberTheory.FunctionField.WeilGroup
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Etale

open CategoryTheory Limits FiniteField

universe u

namespace AlgebraicGeometry.Sanity

/-- `ℂ` is an étale `ℝ`-algebra: finite separable (characteristic `0`), hence formally étale and
of finite presentation. -/
theorem algebra_etale_real_complex : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- The étale covering `Spec ℂ ⟶ Spec ℝ` induced by `ℝ ⊆ ℂ`: finite (`ℂ` is a 2-dimensional
`ℝ`-vector space) and étale (`ℂ/ℝ` is separable); a non-empty étale covering of degree 2.
Catalogue: nt-def-tale-covering. -/
theorem isEtaleCovering_spec_complex :
    IsEtaleCovering (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
      RingHom.etale_algebraMap]
    exact algebra_etale_real_complex
  infer_instance

/-- The empty scheme is an étale covering of any scheme `X`: no surjectivity is required.
Catalogue: nt-def-tale-covering. -/
theorem isEtaleCovering_emptyTo (X : Scheme.{u}) : IsEtaleCovering (Scheme.emptyTo X) :=
  inferInstance

/-- Étale coverings are stable under base change.
Catalogue: nt-def-tale-covering. -/
theorem isEtaleCovering_pullback_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsEtaleCovering f] : IsEtaleCovering (pullback.snd f g) :=
  inferInstance

/-- Étale coverings are stable under composition.
Catalogue: nt-def-tale-covering. -/
theorem isEtaleCovering_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsEtaleCovering f]
    [IsEtaleCovering g] : IsEtaleCovering (f ≫ g) :=
  inferInstance

/-- `Spec ℤ[1/2] ⟶ Spec ℤ` is étale (an open immersion); see
`not_isEtaleCovering_spec_away_two`. -/
theorem etale_spec_away_two :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))) :=
  inferInstance

/-- Exclusion, étale but not finite: the open immersion `Spec ℤ[1/2] ⟶ Spec ℤ` is not an étale
covering (`1/2` is not integral over `ℤ`).
Catalogue: nt-def-tale-covering. -/
theorem not_isEtaleCovering_spec_away_two :
    ¬ IsEtaleCovering
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))) := by
  intro h
  have h' := h.toIsFinite
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap] at h'
  let g : Localization.Away (2 : ℤ) →ₐ[ℤ] ℚ :=
    IsLocalization.Away.liftAlgHom (2 : ℤ) (f := Algebra.ofId ℤ ℚ)
      (isUnit_iff_ne_zero.2 (by norm_num))
  have hx := (Algebra.IsIntegral.isIntegral (R := ℤ)
    (IsLocalization.Away.invSelf (2 : ℤ) : Localization.Away (2 : ℤ))).map g
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  have h2 := congrArg g
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ))
  rw [map_mul, AlgHom.commutes, map_one, ← hy, algebraMap_int_eq, eq_intCast, eq_intCast] at h2
  have h3 : (2 * y : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Exclusion, finite but not étale: the closed immersion `Spec 𝔽_2 ⟶ Spec ℤ` is not an étale
covering (`ℤ/2` is not flat over `ℤ`).
Catalogue: nt-def-tale-covering. -/
theorem not_isEtaleCovering_spec_zmod_two :
    ¬ IsEtaleCovering (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) := by
  intro h
  have h' := h.toEtale
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
    show Int.castRingHom (ZMod 2) = algebraMap ℤ (ZMod 2) from Subsingleton.elim _ _,
    RingHom.etale_algebraMap] at h'
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  exact one_ne_zero (hreg (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • 0 by decide))

end AlgebraicGeometry.Sanity

namespace FiniteField.Sanity

variable (Fq : Type*) [Field Fq] [Fintype Fq] (p : ℕ) {F L : Type*} [Field F] [Algebra Fq F]
  [Field L] [Algebra Fq L] [ExpChar L p] [PerfectRing L p]

/-- `Φ^m y = y^{q^m}` for the `q`-Frobenius `Φ` of `L`. -/
theorem frobeniusAlgEquiv_pow_apply (m : ℕ) (y : L) :
    (frobeniusAlgEquiv Fq L p ^ m) y = y ^ Fintype.card Fq ^ m := by
  have h : ⇑(frobeniusAlgEquiv Fq L p) = (· ^ Fintype.card Fq) :=
    funext fun _ => frobeniusAlgEquiv_apply ..
  rw [AlgEquiv.coe_pow, h, pow_iterate]

/-- A ring map `j : E → L` from an algebraic extension `E` of `Fq` intertwines the
`q`-Frobenius of `E` with that of `L`, in every integer power. -/
theorem map_frobeniusAlgEquivOfAlgebraic_zpow {E : Type*} [Field E] [Algebra Fq E]
    [Algebra.IsAlgebraic Fq E] (j : E →+* L) (k : ℤ) (y : E) :
    j ((frobeniusAlgEquivOfAlgebraic Fq E ^ k) y) = (frobeniusAlgEquiv Fq L p ^ k) (j y) := by
  have hn (m : ℕ) (y : E) :
      j ((frobeniusAlgEquivOfAlgebraic Fq E ^ m) y) = (frobeniusAlgEquiv Fq L p ^ m) (j y) := by
    rw [frobeniusAlgEquiv_pow_apply, AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate,
      map_pow]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, zpow_natCast, hn]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      AlgEquiv.aut_inv (frobeniusAlgEquiv Fq L p ^ m), AlgEquiv.eq_symm_apply, ← hn,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- For `F` transcendental over `Fq`, the exponent of a power of `Φ` is determined by its values
on `f (F)`: a transcendental `y` has `y^{q^m} ≠ y` for `m ≠ 0`. So the exponents `(n_i)` of
`ε ∈ FWeil(η^I, η̄^I)` are unique, and `partialFrobeniusWeilGroup.exponent` is well defined.
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
theorem eq_of_zpow_frobeniusAlgEquiv_apply [Algebra.Transcendental Fq F] (f : F →ₐ[Fq] L)
    {a b : ℤ}
    (h : ∀ x, (frobeniusAlgEquiv Fq L p ^ a) (f x) = (frobeniusAlgEquiv Fq L p ^ b) (f x)) :
    a = b := by
  obtain ⟨x, hx⟩ := Algebra.Transcendental.transcendental (R := Fq) (A := F)
  have hy : Transcendental Fq (f x) := fun h' => hx ((isAlgebraic_algHom_iff f f.injective).1 h')
  have key (m : ℕ) (hm : (frobeniusAlgEquiv Fq L p ^ m) (f x) = f x) : m = 0 := by
    by_contra hm0
    refine hy ⟨Polynomial.X ^ Fintype.card Fq ^ m - Polynomial.X,
      X_pow_card_pow_sub_X_ne_zero Fq hm0 Fintype.one_lt_card, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, ← frobeniusAlgEquiv_pow_apply Fq p, hm, sub_self]
  have hk : (frobeniusAlgEquiv Fq L p ^ (a - b)) (f x) = f x := by
    rw [show a - b = -b + a by ring, zpow_add, AlgEquiv.mul_apply, h x, ← AlgEquiv.mul_apply,
      ← zpow_add, neg_add_cancel, zpow_zero, AlgEquiv.one_apply]
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (a - b)
  · rw [hm, zpow_natCast] at hk
    have := key m hk
    omega
  · have h' : (frobeniusAlgEquiv Fq L p ^ m) (f x) = f x := by
      conv_lhs => rw [← hk]
      rw [hm, ← AlgEquiv.mul_apply, zpow_neg, zpow_natCast, mul_inv_cancel, AlgEquiv.one_apply]
    have := key m h'
    omega

end FiniteField.Sanity

namespace FunctionField.Sanity

variable (Fq : Type*) [Field Fq] [Fintype Fq] (p : ℕ) (F L : Type*) [Field F] [Field L]
  [Algebra Fq F] [Algebra F L] [Algebra Fq L] [IsScalarTower Fq F L] [ExpChar L p]
  [PerfectRing L p]

/-- On the constants `F̄_q ⊆ L`, the `q`-Frobenius of `F̄_q` is that of `L`. -/
theorem coe_frobeniusAlgEquivOfAlgebraic_zpow (k : ℤ) (y : algebraicClosure Fq L) :
    (((frobeniusAlgEquivOfAlgebraic Fq (algebraicClosure Fq L)) ^ k) y : L) =
      (frobeniusAlgEquiv Fq L p ^ k) (y : L) := by
  revert y
  refine Int.induction_on k (fun y => by simp only [zpow_zero, AlgEquiv.one_apply])
    (fun k ih y => ?_) (fun k ih y => ?_)
  · rw [zpow_add_one, zpow_add_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    congr 1
  · rw [zpow_sub_one, zpow_sub_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    congr 1
    rw [AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.eq_symm_apply]
    conv_rhs => rw [← AlgEquiv.apply_symm_apply
      (frobeniusAlgEquivOfAlgebraic Fq (algebraicClosure Fq L)) y]
    exact (IntermediateField.coe_pow _ _ _).symm

/-- Degenerate case `I = ∅`: `F̄^∅ = F̄_q` (any `L` algebraic over `Fq`), and
`FWeil(η^∅, η̄^∅) = Aut_{F̄_q}(F̄_q)` is trivial.
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
theorem partialFrobeniusWeilGroup_empty_eq_bot [Algebra.IsAlgebraic Fq L]
    (ι : Empty → Fq →ₐ[Fq] L) : partialFrobeniusWeilGroup Fq p ι = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ hε => AlgEquiv.ext fun c =>
    hε.1 c (mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic c))

/-- Test, `I` a singleton: for `σ` in the Weil group `Weil(η, η̄) ⊆ Gal(L/F)`, some
`Φ^n σ` lies in `FWeil(η, η̄)` (namely `n = deg σ`, `Φ = (· ^ q)`).
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
theorem exists_zpow_mul_mem_of_mem_weilGroup (σ : L ≃ₐ[F] L)
    (hσ : σ ∈ Field.weilGroup Fq F L) : ∃ n : ℤ, frobeniusAlgEquiv Fq L p ^ n *
      σ.restrictScalars Fq ∈
        partialFrobeniusWeilGroup Fq p (fun _ : Unit => IsScalarTower.toAlgHom Fq F L) := by
  simp only [Field.weilGroup, MonoidHom.weilGroup, Subgroup.mem_comap, MonoidHom.mem_range] at hσ
  obtain ⟨m, hm⟩ := hσ
  refine ⟨Multiplicative.toAdd m, fun c hc => ?_, fun _ => Multiplicative.toAdd m, fun _ x => ?_⟩
  · have h := congrArg (fun τ => ((τ ⟨c, hc⟩ : algebraicClosure Fq L) : L)) hm
    simp only [zpowersHom_apply, geomFrobenius, inv_zpow',
      coe_frobeniusAlgEquivOfAlgebraic_zpow Fq p L] at h
    have h' : σ c = (frobeniusAlgEquiv Fq L p ^ (-Multiplicative.toAdd m)) c := h.symm
    rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, h', ← AlgEquiv.mul_apply, ← zpow_add,
      add_neg_cancel, zpow_zero, AlgEquiv.one_apply]
  · rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, IsScalarTower.toAlgHom_apply,
      AlgEquiv.commutes]

/-- Test, `I` a singleton: every `ε ∈ FWeil(η, η̄)` is `Φ^n σ` for some `n` and some `σ` in the
Weil group `Weil(η, η̄) ⊆ Gal(L/F)` (so `FWeil(η, η̄)` fixes `F̄_q`, unlike `Aut_{F_q}`).
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
theorem exists_weilGroup_of_mem_partialFrobeniusWeilGroup (ε : L ≃ₐ[Fq] L)
    (hε : ε ∈ partialFrobeniusWeilGroup Fq p (fun _ : Unit => IsScalarTower.toAlgHom Fq F L)) :
    ∃ σ ∈ Field.weilGroup Fq F L, ∃ n : ℤ,
      ε = frobeniusAlgEquiv Fq L p ^ n * σ.restrictScalars Fq := by
  obtain ⟨hc, n, hn⟩ := hε
  have hτ (x : F) : (frobeniusAlgEquiv Fq L p ^ (-n ()) * ε) (algebraMap F L x) =
      algebraMap F L x := by
    have h := hn () x
    rw [IsScalarTower.toAlgHom_apply] at h
    rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      AlgEquiv.one_apply]
  refine ⟨AlgEquiv.ofRingEquiv (f := (frobeniusAlgEquiv Fq L p ^ (-n ()) * ε).toRingEquiv) hτ,
    ?_, n (), AlgEquiv.ext fun x => ?_⟩
  · simp only [Field.weilGroup, MonoidHom.weilGroup, Subgroup.mem_comap, MonoidHom.mem_range]
    refine ⟨Multiplicative.ofAdd (n ()), AlgEquiv.ext fun y => Subtype.ext ?_⟩
    rw [zpowersHom_apply, toAdd_ofAdd, geomFrobenius, inv_zpow',
      coe_frobeniusAlgEquivOfAlgebraic_zpow Fq p L]
    change (frobeniusAlgEquiv Fq L p ^ (-n ())) (y : L) =
      (frobeniusAlgEquiv Fq L p ^ (-n ())) (ε y)
    rw [hc y y.2]
  · change ε x = (frobeniusAlgEquiv Fq L p ^ n ()) ((frobeniusAlgEquiv Fq L p ^ (-n ())) (ε x))
    rw [← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, AlgEquiv.one_apply]

section restrictToWeilGroup

open partialFrobeniusWeilGroup

variable {Fq p} {F L I : Type*} [Field F] [Field L] [Algebra Fq F] [Algebra Fq L] [ExpChar L p]
  [PerfectRing L p] {ι : I → F →ₐ[Fq] L}

/-- Membership in `FWeil(η^I, η̄^I)`, unfolded. -/
theorem mem_partialFrobeniusWeilGroup {ε : L ≃ₐ[Fq] L} :
    ε ∈ partialFrobeniusWeilGroup Fq p ι ↔ (∀ c ∈ algebraicClosure Fq L, ε c = c) ∧
      ∃ n : I → ℤ, ∀ i x, ε (ι i x) = (frobeniusAlgEquiv Fq L p ^ n i) (ι i x) :=
  Iff.rfl

/-- `ε (ι i x) = Φ^{n_i} (ι i x)` for the chosen exponents. -/
theorem apply_eq_zpow_exponent (ε : partialFrobeniusWeilGroup Fq p ι) (i : I) (x : F) :
    (ε : L ≃ₐ[Fq] L) (ι i x) = (frobeniusAlgEquiv Fq L p ^ exponent ε i) (ι i x) :=
  (mem_partialFrobeniusWeilGroup.1 ε.2).2.choose_spec i x

/-- Every `Fq`-automorphism of `L` commutes with the powers of `Φ = (· ^ q)`. -/
theorem commute_zpow_frobeniusAlgEquiv (ε : L ≃ₐ[Fq] L) (k : ℤ) :
    Commute ε (frobeniusAlgEquiv Fq L p ^ k) :=
  Commute.zpow_right (AlgEquiv.ext fun y => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, frobeniusAlgEquiv_apply,
      frobeniusAlgEquiv_apply, map_pow]) k

variable [Algebra.Transcendental Fq F]

/-- The exponents of `1` vanish (`F` transcendental over `Fq`). -/
theorem exponent_one : exponent (1 : partialFrobeniusWeilGroup Fq p ι) = 0 :=
  funext fun i => FiniteField.Sanity.eq_of_zpow_frobeniusAlgEquiv_apply Fq p (ι i) fun x => by
    rw [← apply_eq_zpow_exponent, Pi.zero_apply, zpow_zero]
    rfl

/-- The exponents are additive: `ε ↦ (n_i)` is a homomorphism `FWeil(η^I, η̄^I) → ℤ^I`
(`F` transcendental over `Fq`), the quotient map of the extension of `ℤ^I`.
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
theorem exponent_mul (ε δ : partialFrobeniusWeilGroup Fq p ι) :
    exponent (ε * δ) = exponent ε + exponent δ :=
  funext fun i => FiniteField.Sanity.eq_of_zpow_frobeniusAlgEquiv_apply Fq p (ι i) fun x => by
    rw [← apply_eq_zpow_exponent, Pi.add_apply, add_comm, zpow_add, AlgEquiv.mul_apply,
      ← apply_eq_zpow_exponent, Subgroup.coe_mul, AlgEquiv.mul_apply, apply_eq_zpow_exponent,
      ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
    congr 1
    exact (commute_zpow_frobeniusAlgEquiv _ _).eq

/-- The `i`-th component of `(8.3)` is the twist `Φ^{-n_i} ε`, restricted to `L_i` (by `rfl`). -/
theorem coe_restrictToWeilGroup_apply (ε : partialFrobeniusWeilGroup Fq p ι) (i : I)
    (y : algebraicClosure (ι i).fieldRange L) :
    (((restrictToWeilGroup Fq p ι ε i :
      Gal(algebraicClosure (ι i).fieldRange L/(ι i).fieldRange)) y :
        algebraicClosure (ι i).fieldRange L) : L) =
      (frobeniusAlgEquiv Fq L p ^ (-exponent ε i)) ((ε : L ≃ₐ[Fq] L) y) :=
  rfl

/-- On the constants `F̄_q ⊆ L_i`, the `i`-th component of `(8.3)` is the `n_i`-th power of the
geometric Frobenius: `(8.3)` followed by the Weil degree is `ε ↦ (n_i)`.
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
theorem constantFieldRestriction_restrictToWeilGroup (ε : partialFrobeniusWeilGroup Fq p ι)
    (i : I) : Field.constantFieldRestriction Fq (ι i).fieldRange
      (algebraicClosure (ι i).fieldRange L) (restrictToWeilGroup Fq p ι ε i) =
        geomFrobenius Fq _ ^ exponent ε i := by
  refine AlgEquiv.ext fun y => Subtype.ext (Subtype.ext ?_)
  have hy : ((y : algebraicClosure (ι i).fieldRange L) : L) ∈ algebraicClosure Fq L :=
    (map_mem_algebraicClosure_iff
      ((algebraicClosure (ι i).fieldRange L).val.restrictScalars Fq)).2 y.2
  rw [geomFrobenius, inv_zpow']
  refine Eq.trans ?_ (FiniteField.Sanity.map_frobeniusAlgEquivOfAlgebraic_zpow Fq p
    ((algebraicClosure (ι i).fieldRange L).val.toRingHom.comp
      (algebraicClosure Fq (algebraicClosure (ι i).fieldRange L)).val.toRingHom) _ y).symm
  change (frobeniusAlgEquiv Fq L p ^ (-exponent ε i)) ((ε : L ≃ₐ[Fq] L) (y : L)) = _
  rw [(mem_partialFrobeniusWeilGroup.1 ε.2).1 _ hy]
  rfl

/-- Singleton case, `I = Unit`: if `Φ^n σ ∈ FWeil(η, η̄)` for an
`F`-automorphism `σ` of `L` (for `σ` in the Weil group `Weil(η, η̄)`, `n = deg σ` works:
`exists_zpow_mul_mem_of_mem_weilGroup`), then `(8.3)` sends `Φ^n σ` back to `σ` on `L_1`, the
algebraic closure of `F` in `L`. So `(8.3)` inverts `σ ↦ Φ^{deg σ} σ`.
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
theorem coe_restrictToWeilGroup_zpow_mul [Algebra F L] [IsScalarTower Fq F L]
    (σ : L ≃ₐ[F] L) (n : ℤ) (hε : frobeniusAlgEquiv Fq L p ^ n * σ.restrictScalars Fq ∈
      partialFrobeniusWeilGroup Fq p (fun _ : Unit => IsScalarTower.toAlgHom Fq F L))
    (y : algebraicClosure (IsScalarTower.toAlgHom Fq F L).fieldRange L) :
    (((restrictToWeilGroup Fq p (fun _ : Unit => IsScalarTower.toAlgHom Fq F L) ⟨_, hε⟩ () :
      Gal(algebraicClosure (IsScalarTower.toAlgHom Fq F L).fieldRange L /
        (IsScalarTower.toAlgHom Fq F L).fieldRange)) y :
          algebraicClosure (IsScalarTower.toAlgHom Fq F L).fieldRange L) : L) = σ y := by
  have he : exponent (⟨_, hε⟩ : partialFrobeniusWeilGroup Fq p
      (fun _ : Unit => IsScalarTower.toAlgHom Fq F L)) () = n :=
    FiniteField.Sanity.eq_of_zpow_frobeniusAlgEquiv_apply Fq p _ fun x => by
      rw [← apply_eq_zpow_exponent]
      change (frobeniusAlgEquiv Fq L p ^ n * σ.restrictScalars Fq) (algebraMap F L x) = _
      rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes]
      rfl
  change (frobeniusAlgEquiv Fq L p ^ (-exponent (⟨_, hε⟩ : partialFrobeniusWeilGroup Fq p
    (fun _ : Unit => IsScalarTower.toAlgHom Fq F L)) ())) ((frobeniusAlgEquiv Fq L p ^ n *
      σ.restrictScalars Fq) (y : L)) = σ y
  rw [he, ← AlgEquiv.mul_apply, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul,
    AlgEquiv.restrictScalars_apply]

end restrictToWeilGroup

end FunctionField.Sanity

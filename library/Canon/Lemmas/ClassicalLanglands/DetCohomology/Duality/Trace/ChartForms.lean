import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Frame
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.LaurentTrace
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.TraceForm

/-!
# Differentials on a chart as forms into Laurent polynomials

On a chart with coordinate `t` the differentials of the overlap `A = A₀[t⁻¹]` are the maps
`A → k[T;T⁻¹]` linear over the Laurent polynomials, `dt` going to the trace; the differentials of
the chart are those whose residues against the functions of the chart vanish.

## Main statements

* `ClassicalLanglands.DetCohomology.Trace.IsCoordinateChart.exists_forms`.
* `ClassicalLanglands.DetCohomology.Trace.IsCoordinateChart.forms_ext`.
* `ClassicalLanglands.DetCohomology.Trace.IsCoordinateChart.exists_frame`.
-/

open Polynomial KaehlerDifferential
open scoped LaurentPolynomial

universe u

namespace ClassicalLanglands.DetCohomology.Trace

open ClassicalLanglands.DetCohomology.Lattice

variable {k A₀ A : Type u} [Field k] [CommRing A₀] [Algebra k A₀] [IsDedekindDomain A₀]
  [CommRing A] [Algebra k A] {i : A₀ →ₐ[k] A} {t : A₀} {u : Aˣ}

/-- The map of differentials along a map of algebras. -/
noncomputable def kaehlerMap (i : A₀ →ₐ[k] A) : Ω[A₀⁄k] →ₗ[k] Ω[A⁄k] :=
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k A₀ A := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  (KaehlerDifferential.map k k A₀ A).restrictScalars k

omit [IsDedekindDomain A₀] in
/-- The map of differentials takes `df` to `d(i f)`. -/
theorem kaehlerMap_D (i : A₀ →ₐ[k] A) (a : A₀) : kaehlerMap i (D k A₀ a) = D k A (i a) := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k A₀ A := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  exact KaehlerDifferential.map_D k k A₀ A a

omit [IsDedekindDomain A₀] in
/-- The map of differentials is linear over the functions. -/
theorem kaehlerMap_smul (i : A₀ →ₐ[k] A) (a : A₀) (η : Ω[A₀⁄k]) :
    kaehlerMap i (a • η) = i a • kaehlerMap i η := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k A₀ A := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  show KaehlerDifferential.map k k A₀ A (a • η) = _
  rw [map_smul, ← algebraMap_smul A a]
  rfl

/-- An affine chart of a curve with a coordinate that becomes a unit on the overlap, the overlap
being the chart with the coordinate inverted. -/
structure IsCoordinateChart (i : A₀ →ₐ[k] A) (t : A₀) (u : Aˣ) : Prop where
  injective : Function.Injective i
  exists_pow : ∀ a, ∃ n : ℕ, (u : A) ^ n * a ∈ i.range
  map_eq : i t = u
  finite : (aeval t : k[X] →ₐ[k] A₀).toRingHom.Finite
  transcendental : Transcendental k t

namespace IsCoordinateChart

variable (h : IsCoordinateChart i t u)
include h

omit [IsDedekindDomain A₀] in
/-- The image of a polynomial in the coordinate. -/
theorem map_aeval (p : k[X]) :
    i (aeval t p) = LaurentPolynomial.eval₂ (algebraMap k A) u p.toLaurent := by
  rw [← aeval_algHom_apply, h.map_eq, LaurentPolynomial.eval₂_toLaurent, aeval_def]

/-- The chart is finite, free and torsion-free over the polynomials in the coordinate. -/
theorem finite_free :
    let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
    IsScalarTower k k[X] A₀ ∧ Module.Finite k[X] A₀ ∧ Module.IsTorsionFree k[X] A₀ ∧
      Module.Free k[X] A₀ := by
  intro alg
  have h₁ : IsScalarTower k k[X] A₀ := IsScalarTower.of_algebraMap_eq fun c => by
    simp [RingHom.algebraMap_toAlgebra]
  have h₂ : Module.Finite k[X] A₀ := h.finite
  have h₃ : Module.IsTorsionFree k[X] A₀ := Module.isTorsionFree_iff_algebraMap_injective.2
    (transcendental_iff_injective.1 h.transcendental)
  exact ⟨h₁, h₂, h₃, inferInstance⟩

omit [IsDedekindDomain A₀] in
/-- The chart is a chart of multiplication by `u`. -/
theorem isChart :
    let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
    IsChart (mulUnit k u) i.toLinearMap := by
  intro alg
  refine ⟨fun p => ?_, h.injective, fun a => ?_⟩
  · show i (X • p) = u * i p
    rw [Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra]
    simp [h.map_eq]
  · obtain ⟨n, b, hb⟩ := h.exists_pow a
    refine ⟨n, b, ?_⟩
    show i b = _
    rw [mulUnit_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hb

/-- The chart has an adapted frame. -/
theorem exists_frame :
    ∃ (n : ℕ) (F : LaurentFrame (mulUnit k u) n), F.IsAdapted i.toLinearMap := by
  let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
  obtain ⟨_, _, _, _⟩ := h.finite_free
  exact h.isChart.exists_frame

omit [IsDedekindDomain A₀] in
/-- The overlap is the chart with the coordinate inverted. -/
theorem isLocalization :
    let := i.toRingHom.toAlgebra
    IsLocalization.Away t A := by
  intro alg
  refine IsLocalization.Away.mk t (h.map_eq ▸ u.isUnit) (fun a => ?_) fun a b e =>
    ⟨0, by rw [h.injective e]⟩
  obtain ⟨n, b, hb⟩ := h.exists_pow a
  exact ⟨n, b, by
    show a * i t ^ n = i b
    rw [h.map_eq, mul_comm]
    exact hb.symm⟩

omit [IsDedekindDomain A₀] in
/-- The differentials of the chart generate those of the overlap after inverting the
coordinate. -/
theorem exists_kaehlerMap (w : Ω[A⁄k]) :
    ∃ (n : ℕ) (η : Ω[A₀⁄k]), kaehlerMap i η = (u : A) ^ n • w := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k A₀ A := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have : IsLocalization.Away t A := h.isLocalization
  obtain ⟨⟨η, _, n, rfl⟩, hη⟩ := IsLocalizedModule.surj (Submonoid.powers t)
    (KaehlerDifferential.map k k A₀ A) w
  refine ⟨n, η, hη.symm.trans ?_⟩
  show t ^ n • w = _
  rw [← algebraMap_smul A (t ^ n) w, map_pow]
  show i t ^ n • w = _
  rw [h.map_eq]

/-- The trace over Laurent polynomials restricts to the trace over polynomials. -/
theorem laurentTrace_map :
    let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
    ∀ p : A₀, (laurentTrace (k := k) u).1 (i p) = (Algebra.trace k[X] A₀ p).toLaurent := by
  intro alg p
  let := i.toRingHom.toAlgebra
  let := (i.comp (aeval t : k[X] →ₐ[k] A₀)).toRingHom.toAlgebra
  let := (LaurentPolynomial.eval₂ (algebraMap k A) u).toAlgebra
  obtain ⟨_, _, _, _⟩ := h.finite_free
  have : IsScalarTower k[X] A₀ A := IsScalarTower.of_algebraMap_eq fun q => rfl
  have : IsScalarTower k[X] k[T;T⁻¹] A := IsScalarTower.of_algebraMap_eq h.map_aeval
  have hX : algebraMap k[X] A₀ X = t := by simp [RingHom.algebraMap_toAlgebra]
  have : IsLocalization.Away t A := h.isLocalization
  have : IsLocalization (Algebra.algebraMapSubmonoid A₀ (Submonoid.powers (X : k[X]))) A := by
    rwa [Algebra.algebraMapSubmonoid_powers, hX]
  exact Algebra.trace_localization k[X] (Submonoid.powers (X : k[X])) (Rₘ := k[T;T⁻¹]) (Sₘ := A) p

/-- Two maps linear over the functions, into forms on the overlap, are equal when they agree at
the differential of the coordinate. -/
theorem forms_ext [IsAlgClosed k] [CharZero k] {F G : Ω[A⁄k] →ₗ[k] laurentDual (mulUnit k u)}
    (hF : ∀ (a : A) w b, (F (a • w)).1 b = (F w).1 (a * b))
    (hG : ∀ (a : A) w b, (G (a • w)).1 b = (G w).1 (a * b))
    (hu : F (D k A u) = G (D k A u)) : F = G := by
  let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
  obtain ⟨_, _, _, _⟩ := h.finite_free
  have hrange : ∀ η, F (kaehlerMap i η) = G (kaehlerMap i η) := by
    intro η
    obtain ⟨p, hp, a, ha⟩ := exists_smul_eq_smul_dt (k := k) η
    refine Subtype.ext (LinearMap.ext fun b => mul_left_cancel₀
      ((map_ne_zero_iff _ Polynomial.toLaurent_injective).2 hp) ?_)
    have e : ∀ H : Ω[A⁄k] →ₗ[k] laurentDual (mulUnit k u),
        (∀ (a : A) w b, (H (a • w)).1 b = (H w).1 (a * b)) →
        p.toLaurent * (H (kaehlerMap i η)).1 b = (H (D k A u)).1 (i a * b) := fun H hH => by
      rw [← laurentDual_eval₂_mul, ← h.map_aeval, ← hH, ← kaehlerMap_smul,
        show aeval t p • η = p • η from (algebraMap_smul A₀ p η), ha, kaehlerMap_smul, kaehlerMap_D,
        show i (algebraMap k[X] A₀ X) = u by simp [RingHom.algebraMap_toAlgebra, h.map_eq], hH]
    rw [e F hF, e G hG, hu]
  refine LinearMap.ext fun w => Subtype.ext (LinearMap.ext fun b => ?_)
  obtain ⟨n, η, hη⟩ := h.exists_kaehlerMap w
  rw [← one_smul A w, ← Units.inv_mul (u ^ n), mul_smul, Units.val_pow_eq_pow_val, ← hη, hF, hG,
    hrange]

/-- **The differentials of the overlap are the forms into Laurent polynomials**, `du` going to
the trace, and those of the chart are the orthogonal of its functions for the residue. -/
theorem exists_forms [IsAlgClosed k] [CharZero k] :
    ∃ Ψ : Ω[A⁄k] →ₗ[k] laurentDual (mulUnit k u), Function.Bijective Ψ ∧
      (∀ (a : A) w b, (Ψ (a • w)).1 b = (Ψ w).1 (a * b)) ∧ Ψ (D k A u) = laurentTrace u ∧
      (∀ w, (∀ p, residueForm (mulUnit k u) (i p) (Ψ w) = 0) ↔
        w ∈ LinearMap.range (kaehlerMap i)) ∧
      Function.Injective (kaehlerMap i) := by
  let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
  let := i.toRingHom.toAlgebra
  let := (i.comp (aeval t : k[X] →ₐ[k] A₀)).toRingHom.toAlgebra
  obtain ⟨_, _, _, _⟩ := h.finite_free
  have : IsScalarTower k A₀ A := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have : IsScalarTower k[X] A₀ A := IsScalarTower.of_algebraMap_eq fun q => rfl
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun c => by
    simp [RingHom.algebraMap_toAlgebra]
  have hX : algebraMap k[X] A₀ X = t := by simp [RingHom.algebraMap_toAlgebra]
  have : IsLocalization.Away (algebraMap k[X] A₀ X) A := hX ▸ h.isLocalization
  have : IsLocalizedModule (Submonoid.powers (X : k[X]))
      ((KaehlerDifferential.map k k A₀ A).restrictScalars k[X]) :=
    IsLocalizedModule.restrictScalars_powers X _
  have hunit : ∀ x : Submonoid.powers (X : k[X]),
      IsUnit (algebraMap k[X] (Module.End k[X] k[T;T⁻¹]) x) := by
    rintro ⟨_, n, rfl⟩
    rw [Module.End.isUnit_iff]
    show Function.Bijective fun q : k[T;T⁻¹] => (X : k[X]) ^ n • q
    simp only [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X_pow]
    exact IsUnit.isUnit_iff_mulLeft_bijective.1 (LaurentPolynomial.isUnit_T _)
  have : IsScalarTower k k[X] k[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun c => by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
  obtain ⟨Φ, hΦb, hΦs, hΦt⟩ := exists_traceForm (k := k) (A := A₀)
  -- the functional “residue form against `1`” before inverting the coordinate
  let g : Ω[A₀⁄k] →ₗ[k[X]] k[T;T⁻¹] :=
    (Algebra.linearMap k[X] k[T;T⁻¹]).comp
      { toFun := fun η => Φ η 1
        map_add' := fun η η' => by rw [map_add, LinearMap.add_apply]
        map_smul' := fun q η => by
          rw [← algebraMap_smul A₀ q η, hΦs, ← Algebra.smul_def, map_smul, RingHom.id_apply] }
  let Λ := IsLocalizedModule.lift (Submonoid.powers (X : k[X]))
    ((KaehlerDifferential.map k k A₀ A).restrictScalars k[X]) g hunit
  have hΛ : ∀ η, Λ (kaehlerMap i η) = (Φ η 1).toLaurent := fun η =>
    IsLocalizedModule.lift_apply _ _ g hunit η
  let Ψ : Ω[A⁄k] →ₗ[k] laurentDual (mulUnit k u) :=
    { toFun := fun w => ⟨(Λ.restrictScalars k).comp
        ((LinearMap.toSpanSingleton A Ω[A⁄k] w).restrictScalars k), fun b => by
          show Λ (((u : A) * b) • w) = LaurentPolynomial.T 1 * Λ (b • w)
          rw [mul_smul, show (u : A) • b • w = (X : k[X]) • b • w by
            rw [← algebraMap_smul A (X : k[X]) (b • w)]
            simp [RingHom.algebraMap_toAlgebra, h.map_eq],
            map_smul, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent,
            Polynomial.toLaurent_X]⟩
      map_add' := fun w w' => Subtype.ext (LinearMap.ext fun b => by simp)
      map_smul' := fun c w => Subtype.ext (LinearMap.ext fun b => by
        show Λ (b • c • w) = c • Λ (b • w)
        rw [smul_comm, LinearMap.map_smul_of_tower]) }
  have hΨ : ∀ w b, (Ψ w).1 b = Λ (b • w) := fun _ _ => rfl
  have hΨs : ∀ (a : A) w b, (Ψ (a • w)).1 b = (Ψ w).1 (a * b) := fun a w b => by
    rw [hΨ, hΨ, smul_smul, mul_comm]
  have hc := h.isChart
  have hΨ₀ : ∀ η, Ψ (kaehlerMap i η) = dualExtend hc (Φ η) := fun η => hc.laurentDual_ext fun p => by
    rw [dualExtend_apply, hΨ, show i.toLinearMap p = i p from rfl, ← kaehlerMap_smul, hΛ, hΦs,
      mul_one]
  have hinj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun w hw => by
    obtain ⟨n, η, hη⟩ := h.exists_kaehlerMap w
    have hη0 : η = 0 := by
      refine hΦb.1 (injective_dualExtend hc ?_)
      rw [map_zero, map_zero, ← hΨ₀, hη]
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      rw [hΨs, hw]
      rfl
    rw [hη0, map_zero] at hη
    exact (u ^ n).isUnit.smul_left_cancel.1 (by rw [Units.val_pow_eq_pow_val, ← hη, smul_zero])
  have hsurj : Function.Surjective Ψ := fun ψ => by
    obtain ⟨n, φ, hφ⟩ := (isChart_dualExtend hc).exists_pow_mem ψ
    obtain ⟨η, rfl⟩ := hΦb.2 φ
    refine ⟨(↑(u ^ n)⁻¹ : A) • kaehlerMap i η, laurentDual_ext fun m => ?_⟩
    rw [show residueForm (mulUnit k u) m (Ψ ((↑(u ^ n)⁻¹ : A) • kaehlerMap i η)) =
      residueForm (mulUnit k u) ((↑(u ^ n)⁻¹ : A) * m) (Ψ (kaehlerMap i η)) by
        rw [residueForm_apply, residueForm_apply, hΨs], hΨ₀, hφ, residueForm_dualShift_zpow,
      mulUnit_zpow, zpow_natCast, Units.mul_inv_cancel_left]
  refine ⟨Ψ, ⟨hinj, hsurj⟩, hΨs, ?_, fun w => ?_, fun η η' e => ?_⟩
  · refine hc.laurentDual_ext fun p => ?_
    rw [show D k A (u : A) = kaehlerMap i (D k A₀ t) by rw [kaehlerMap_D, h.map_eq], hΨ₀,
      dualExtend_apply, show i.toLinearMap p = i p from rfl, h.laurentTrace_map p, ← hΦt p, hX]
  · refine (residueForm_perp_iff hc (Ψ w)).trans ⟨?_, ?_⟩
    · rintro ⟨φ, hφ⟩
      obtain ⟨η, rfl⟩ := hΦb.2 φ
      exact ⟨η, hinj ((hΨ₀ η).trans hφ)⟩
    · rintro ⟨η, rfl⟩
      exact ⟨Φ η, (hΨ₀ η).symm⟩
  · exact hΦb.1 (injective_dualExtend hc (by rw [← hΨ₀, ← hΨ₀, e]))

end IsCoordinateChart

end ClassicalLanglands.DetCohomology.Trace

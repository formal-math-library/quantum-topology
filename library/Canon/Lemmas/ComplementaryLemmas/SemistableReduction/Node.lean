import Canon.Lemmas.ComplementaryLemmas.SemistableReduction.Etale
import Canon.Lemmas.ComplementaryLemmas.SemistableReduction.NodalCurve
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The curve `y² + x y = x³ + a` near its node

## Main results

* `ComplementaryLemmas.SemistableReduction.exists_etale_neighbourhood`: every point of the curve has an
  étale neighbourhood that is smooth over the base or étale over the standard node `t₀ t₁ = a`.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MvPolynomial
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective
open FurtherNotions.WeierstrassScheme

universe u

noncomputable section

namespace ComplementaryLemmas.SemistableReduction

variable (R : Type u) [CommRing R] (a : R)

/-- The ring of the standard node `t₀ t₁ = a`. -/
abbrev NodeRing {R : Type u} [CommRing R] (a : R) : Type u :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 * X 1 - C a}

/-- The affine equation `y² + x y = x³ + a`. -/
def nodalEquation {R : Type u} [CommRing R] (a : R) : MvPolynomial (Fin 2) R :=
  X 1 ^ 2 + X 0 * X 1 - X 0 ^ 3 - C a

/-- The plane as a double cover of the plane, ramified away from the origin: the first coordinate
is `t² + t`. -/
def coverMap : Fin 2 → MvPolynomial (Fin 2) R := ![X 0 ^ 2 + X 0, X 1]

/-- The two branches of the curve `y² + x y = x³` on the double cover. -/
def branchMap : Fin 2 → MvPolynomial (Fin 2) R :=
  ![X 1 - X 0 ^ 2 * (X 0 + 1), X 1 + X 0 * (X 0 + 1) ^ 2]

theorem aeval_coverMap_nodalEquation {R : Type u} [CommRing R] (a : R) :
    aeval (coverMap R) (nodalEquation a) = aeval (R := R) (branchMap R) (X 0 * X 1 - C a) := by
  simp only [nodalEquation, coverMap, branchMap, map_sub, map_add, map_pow, map_mul,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, aeval_C]
  ring

/-- The product of the Jacobian determinants of the two maps of the plane. -/
def jacobian : MvPolynomial (Fin 2) R :=
  (Matrix.of fun j i => pderiv j (coverMap R i)).det *
    (Matrix.of fun j i => pderiv j (branchMap R i)).det

theorem isUnit_eval_jacobian : IsUnit (eval 0 (jacobian R)) := by
  simp [jacobian, coverMap, branchMap, Matrix.det_fin_two, pderiv_X]

variable {R a} in
/-- The two curves agree on the double cover of the plane. -/
theorem map_span_eq {T : Type*} [CommRing T] [Algebra (MvPolynomial (Fin 2) R) T]
    {f g : MvPolynomial (Fin 2) R →+* T}
    (hf : f = (algebraMap _ T).comp (aeval (R := R) (coverMap R)).toRingHom)
    (hg : g = (algebraMap _ T).comp (aeval (R := R) (branchMap R)).toRingHom) :
    (Ideal.span {X 0 * X 1 - C a}).map g = (Ideal.span {nodalEquation a}).map f := by
  have h : g (X 0 * X 1 - C a) = f (nodalEquation a) := by
    rw [hf, hg]
    exact congrArg (algebraMap _ T) (aeval_coverMap_nodalEquation a).symm
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, h]

/-- Near the origin the curve `y² + x y = x³ + a` looks like the standard node `t₀ t₁ = a`: the two
have a common étale neighbourhood, whose image contains the origin of every fibre where `a`
vanishes. -/
theorem exists_etale_node_of_away (T : Type u) [CommRing T] [Algebra (MvPolynomial (Fin 2) R) T]
    [IsLocalization.Away (jacobian R) T] : ∃ (B : Type u) (_ : CommRing B)
    (φ : MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation a} →+* B) (ψ : NodeRing a →+* B),
    φ.Etale ∧ ψ.Etale ∧ φ.comp (algebraMap R _) = ψ.comp (algebraMap R _) ∧
      ∀ {K : Type u} [CommRing K] (σ : R →+* K), σ a = 0 → ∃ ε : B →+* K,
        (ε.comp φ).comp (algebraMap R _) = σ ∧ ∀ i, ε (φ (Ideal.Quotient.mk _ (X i))) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f, f = (algebraMap _ T).comp (aeval (R := R) (coverMap R)).toRingHom :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (algebraMap _ T).comp (aeval (R := R) (branchMap R)).toRingHom :=
    ⟨_, rfl⟩
  have hf' : f.Etale := hf ▸ etale_comp_aeval (Equiv.refl _) _ (jacobian R) (dvd_mul_right _ _)
  have hg' : g.Etale := hg ▸ etale_comp_aeval (Equiv.refl _) _ (jacobian R) (dvd_mul_left _ _)
  have hfg := map_span_eq (a := a) hf hg
  refine ⟨T ⧸ (Ideal.span {nodalEquation a}).map f, inferInstance,
    Ideal.quotientMap _ f Ideal.le_comap_map,
    (Ideal.quotEquivOfEq hfg).toRingHom.comp (Ideal.quotientMap _ g Ideal.le_comap_map),
    etale_quotientMap hf' _,
    RingHom.Etale.respectsIso.1 _ (Ideal.quotEquivOfEq hfg) (etale_quotientMap hg' _), ?_, ?_⟩
  · refine RingHom.ext fun c => congrArg (Ideal.Quotient.mk _) ?_
    have h (Φ : Fin 2 → MvPolynomial (Fin 2) R) :
        (algebraMap _ T) ((aeval (R := R) Φ).toRingHom (C c)) = algebraMap _ T (C c) :=
      congrArg (algebraMap _ T) ((aeval (R := R) Φ).commutes c)
    rw [hf, hg]
    exact (h _).trans (h _).symm
  · intro K _ σ hσ
    obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : T →+* K, ∀ p, ε₀ (algebraMap _ T p) = σ (eval 0 p) :=
      ⟨IsLocalization.Away.lift _ (g := σ.comp (eval 0)) ((isUnit_eval_jacobian R).map σ),
        IsLocalization.Away.lift_eq _ _⟩
    have hε (p : MvPolynomial (Fin 2) R) : ε₀ (f p) = σ (eval 0 p) := by
      rw [hf]
      refine (hε₀ _).trans (congrArg σ ?_)
      have : (aeval (R := R) (0 : Fin 2 → R)).comp (aeval (coverMap R)) = aeval 0 :=
        MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [coverMap]
      simpa [coe_aeval_eq_eval] using DFunLike.congr_fun this p
    have hε' (x : T) (hx : x ∈ (Ideal.span {nodalEquation a}).map f) : ε₀ x = 0 := by
      have : (Ideal.span {nodalEquation a}).map f ≤ RingHom.ker ε₀ := by
        rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
        simp [nodalEquation, hε, hσ]
      exact this hx
    refine ⟨Ideal.Quotient.lift _ ε₀ hε', RingHom.ext fun c => ?_, fun i => ?_⟩
    · exact (hε (C c)).trans (by rw [eval_C])
    · exact (hε (X i)).trans (by rw [eval_X, Pi.zero_apply, map_zero])

variable {R}

theorem map_nodalEquation {B : Type*} [CommRing B] (q : MvPolynomial (Fin 2) R →+* B) :
    q (nodalEquation a) = q (X 1) ^ 2 + q (X 0) * q (X 1) - q (X 0) ^ 3 - q (C a) := by
  rw [nodalEquation, map_sub, map_sub, map_add, map_pow, map_mul, map_pow]

theorem equation_nodalEquation :
    ((nodalCurve a)⁄(MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation a})).Equation
      ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1), 1] := by
  have h : Ideal.Quotient.mk (Ideal.span {nodalEquation a}) (nodalEquation a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_nodalEquation] at h
  rw [nodalCurve_baseChange, Projective.equation_iff]
  simp only [nodalCurve, Matrix.cons_val]
  have h' : algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation a}) a =
    Ideal.Quotient.mk _ (C a) := rfl
  rw [h']
  linear_combination h

theorem span_nodalEquation_le : Ideal.span {nodalEquation a} ≤ RingHom.ker (aeval (R := R)
    ![chartCoord (nodalCurve a) 2 0, chartCoord (nodalCurve a) 2 1]) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  refine (map_nodalEquation a (aeval (R := R) _).toRingHom).trans ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, aeval_C]
  linear_combination chartCoord_nodalCurve a

/-- The coordinates on the affine part of the curve `y² + x y = x³ + a`. -/
def ofAffine : MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation a} →ₐ[R]
    ChartRing (nodalCurve a) 2 :=
  Ideal.Quotient.liftₐ _ (aeval _) fun _ h => RingHom.mem_ker.1 (span_nodalEquation_le a h)

theorem ofAffine_X (i : Fin 2) : ofAffine a (Ideal.Quotient.mk _ (X i)) =
    ![chartCoord (nodalCurve a) 2 0, chartCoord (nodalCurve a) 2 1] i :=
  aeval_X (R := R) _ i

/-- The affine part of the curve `y² + x y = x³ + a` in its two coordinates. -/
def toAffine : ChartRing (nodalCurve a) 2 →ₐ[R]
    MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation a} :=
  chartLift _ (equation_nodalEquation a) rfl

theorem toAffine_chartCoord (i : Fin 3) : toAffine a (chartCoord _ 2 i) =
    ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1), 1] i :=
  chartLift_chartCoord _ _ _ i

/-- The affine part of the curve is the plane curve `y² + x y = x³ + a`. -/
def affineEquiv : ChartRing (nodalCurve a) 2 ≃ₐ[R]
    MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation a} :=
  AlgEquiv.ofAlgHom (toAffine a) (ofAffine a)
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => by
      change toAffine a (ofAffine a (Ideal.Quotient.mk _ (X i))) = Ideal.Quotient.mk _ (X i)
      rw [ofAffine_X]
      fin_cases i
      exacts [toAffine_chartCoord a 0, toAffine_chartCoord a 1]))
    (chart_algHom_ext fun i => by
      rw [AlgHom.comp_apply, toAffine_chartCoord, AlgHom.id_apply]
      match i with
      | 0 => exact ofAffine_X a 0
      | 1 => exact ofAffine_X a 1
      | 2 => exact (map_one (ofAffine a)).trans (chartCoord_self _ _).symm)

/-- The origin of a fibre where `a` vanishes has an étale neighbourhood that is étale over the
standard node. -/
theorem exists_node_neighbourhood (q : PrimeSpectrum (ChartRing (nodalCurve a) 2))
    (h0 : chartCoord (nodalCurve a) 2 0 ∈ q.asIdeal)
    (h1 : chartCoord (nodalCurve a) 2 1 ∈ q.asIdeal) (ha : algebraMap R _ a ∈ q.asIdeal) :
    ∃ (B : Type u) (_ : CommRing B) (φ : ChartRing (nodalCurve a) 2 →+* B) (ψ : NodeRing a →+* B),
      φ.Etale ∧ ψ.Etale ∧ φ.comp (algebraMap R _) = ψ.comp (algebraMap R _) ∧
      q ∈ Set.range (PrimeSpectrum.comap φ) := by
  obtain ⟨B, _, φ, ψ, hφ, hψ, e, hε⟩ :=
    exists_etale_node_of_away R a (Localization.Away (jacobian R))
  let φ' := φ.comp (affineEquiv a).toRingEquiv.toRingHom
  have e' : φ'.comp (algebraMap R _) = φ.comp (algebraMap R _) :=
    RingHom.ext fun c => congrArg φ ((affineEquiv a).commutes c)
  let K := q.asIdeal.ResidueField
  have hK (b : ChartRing (nodalCurve a) 2) : algebraMap _ K b = 0 ↔ b ∈ q.asIdeal :=
    Ideal.algebraMap_residueField_eq_zero
  obtain ⟨ε, hσ, hε⟩ := hε (algebraMap R K) ((hK _).2 ha)
  have hc : (⟨ε.comp φ', fun c => (congrArg ε (DFunLike.congr_fun e' c)).trans
      (DFunLike.congr_fun hσ c)⟩ : ChartRing (nodalCurve a) 2 →ₐ[R] K) =
      IsScalarTower.toAlgHom R _ K := by
    refine chart_algHom_ext fun i => ?_
    refine (congrArg (fun x => ε (φ x)) (toAffine_chartCoord a i)).trans ?_
    match i with
    | 0 => exact (hε 0).trans ((hK _).2 h0).symm
    | 1 => exact (hε 1).trans ((hK _).2 h1).symm
    | 2 =>
      rw [chartCoord_self, map_one]
      exact (congrArg ε (map_one φ)).trans (map_one ε)
  refine ⟨B, inferInstance, φ', ψ, RingHom.Etale.respectsIso.2 _ (affineEquiv a).toRingEquiv hφ,
    hψ, e'.trans e, ⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩,
    PrimeSpectrum.ext (Ideal.ext fun b => ?_)⟩
  rw [← hK]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hc b))

/-- **Multiplicative reduction is semistable.** If `1 + 432 a` is a unit, every point of the curve
`y² + x y = x³ + a` has an étale neighbourhood that is smooth over the base or étale over the
standard node `t₀ t₁ = a`. -/
theorem exists_etale_neighbourhood (ha : IsUnit (1 + 432 * a)) (x : scheme (nodalCurve a)) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ scheme (nodalCurve a)), Etale φ ∧ x ∈ Set.range φ ∧
      (Smooth (φ ≫ structureMap (nodalCurve a)) ∨ ∃ ψ : U ⟶ Spec (.of (NodeRing a)), Etale ψ ∧
        ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = φ ≫ structureMap (nodalCurve a)) := by
  obtain ⟨i, z, rfl⟩ := exists_chart_eq _ x
  by_cases h : ∀ l ≠ i.succ, aeval (chartCoord (nodalCurve a) i.succ)
      (pderiv l (nodalCurve a).polynomial) ∈ z.asIdeal
  · have := z.2
    obtain ⟨h0, h1, haz⟩ := mem_of_pderiv_mem ha z.asIdeal h
    match i with
    | 0 =>
      have h1' : chartCoord (nodalCurve a) 1 1 ∈ z.asIdeal := h1
      rw [chartCoord_self] at h1'
      exact absurd h1' ((Ideal.ne_top_iff_one _).1 z.2.ne_top)
    | 1 =>
      obtain ⟨B, _, φ, ψ, hφ, hψ, e, w, hw⟩ := exists_node_neighbourhood a z h0 h1 haz
      have : Etale (Spec.map (CommRingCat.ofHom φ)) :=
        (HasRingHomProperty.Spec_iff (P := @Etale)).2 hφ
      refine ⟨Spec (.of B), Spec.map (CommRingCat.ofHom φ) ≫ chart _ 1, inferInstance,
        ⟨w, congrArg (chart _ 1) hw⟩, .inr ⟨Spec.map (CommRingCat.ofHom ψ),
          (HasRingHomProperty.Spec_iff (P := @Etale)).2 hψ, ?_⟩⟩
      rw [Category.assoc, chart_structureMap, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← e]
  · push Not at h
    obtain ⟨l, hl, hlz⟩ := h
    let D := Localization.Away (aeval (chartCoord (nodalCurve a) i.succ)
      (pderiv l (nodalCurve a).polynomial))
    obtain ⟨x, hx⟩ := (PrimeSpectrum.localization_away_comap_range D _).ge hlz
    refine ⟨Spec (.of D), Spec.map (CommRingCat.ofHom (algebraMap _ D)) ≫ chart _ i, inferInstance,
      ⟨x, congrArg (chart _ i) hx⟩, .inl ?_⟩
    have := (isStandardSmooth_away (nodalCurve a) hl).isStandardSmooth
    rw [Category.assoc, chart_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact (RingHom.isStandardSmooth_algebraMap.2 this).smooth

end ComplementaryLemmas.SemistableReduction

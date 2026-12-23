/-
The smooth projective model of a curve.
-/
import Canon.Lemmas.Checks.Cases.GluedCurve
import Canon.Lemmas.Checks.IdealPointModel
import Canon.Lemmas.Checks.SmoothModel.DedekindSmooth
import Canon.Lemmas.Checks.SmoothModel.FiniteRing
import Canon.Lemmas.Checks.SmoothModel.FunctionField
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Mathlib.FieldTheory.SeparablyGenerated

/-!
# The smooth projective model of a curve

Every function field of one variable over an algebraically closed field is the field of rational
functions of a smooth projective curve: take a separating element `t` and glue the integral closures
of `k[t]` and `k[t⁻¹]`. If it is the function field of an irreducible affine curve `C`, this smooth
projective curve contains the normalisation of `C` as an open subscheme, its closed points are the
places of the function field, and the ideal points of `C` are those outside the normalisation.

## Main results

* `Checks.SmoothModel.exists_isSmoothProjectiveCurve`: every function field comes from a curve.
* `Checks.SmoothModel.exists_isOpenImmersion_of_isIntegralClosure`: the normalisation is open in
  a smooth projective curve.
* `Checks.SmoothModel.exists_smoothProjectiveModel`: the smooth projective model of a curve.
-/

open Polynomial IntermediateField AlgebraicSet CategoryTheory AlgebraicGeometry ClassicalLanglands
  ClassicalLanglands.CurveBridge CurveField Checks.IdealPointModel

universe u

namespace Checks.SmoothModel

/-- **Noether normalisation in dimension one.** -/
theorem exists_isIntegral_aeval (k : Type*) {R : Type*} [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (h : Algebra.trdeg k R = 1) :
    ∃ t : R, Transcendental k t ∧ (aeval t : k[X] →ₐ[k] R).toRingHom.IsIntegral := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k R
  obtain rfl : s = 1 := by
    have := Algebra.FiniteType.trdeg_eq_of_integral_inj k g hg hgi
    rw [h] at this
    exact_mod_cast this.symm
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  have hcomp : (aeval (g (.X 0)) : k[X] →ₐ[k] R) = g.comp e.toAlgHom :=
    Polynomial.algHom_ext (by simp [e])
  refine ⟨g (.X 0), transcendental_iff_injective.2 ?_, ?_⟩
  · rw [hcomp]
    exact hg.comp e.injective
  · rw [hcomp]
    exact (RingHom.isIntegral_of_surjective _ e.surjective).trans _ _ hgi

section Places

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

section Existence

variable [IsCurveField k K]

/-- A function field has a separating element. -/
theorem exists_transcendental_isSeparable :
    ∃ t : K, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  obtain ⟨t, rfl⟩ : ∃ t, s = {t} := by
    have h := hs.cardinalMk_eq_trdeg
    rw [IsCurveField.trdeg_eq_one] at h
    exact Finset.card_eq_one.1 (by simpa using h)
  rw [Finset.coe_singleton] at hsep
  exact ⟨t, hs.1.transcendental ⟨t, Finset.mem_singleton_self t⟩, hsep⟩

/-- The functions regular wherever a separating element is are smooth of dimension one. -/
theorem locally_isStandardSmooth_finiteRing {t : K} (ht : Transcendental k t)
    [Algebra.IsSeparable k⟮t⟯ K] :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap k (finiteRing k t)) := by
  obtain ⟨h1, -, h2⟩ := isDedekindDomain_finiteRing ht
  let _ : Algebra k[X] (finiteRing k t) :=
    (aeval (finiteRing.coord k t) : k[X] →ₐ[k] finiteRing k t).toRingHom.toAlgebra
  have : IsScalarTower k k[X] (finiteRing k t) :=
    .of_algebraMap_eq fun c => ((aeval (finiteRing.coord k t)).commutes c).symm
  have : Module.Finite k[X] (finiteRing k t) := h2
  have : Algebra.FiniteType k (finiteRing k t) :=
    .trans inferInstance (inferInstance : Algebra.FiniteType k[X] _)
  refine locally_isStandardSmooth fun h =>
    Polynomial.not_isField k (isField_of_isIntegral_of_isField (S := finiteRing k t)
      (transcendental_iff_injective.1 fun h => ht (h.algebraMap (A := K))) h)

/-- The functions regular wherever both `t` and its inverse are form the localisation at `t` of
those regular wherever `t` is. -/
theorem isLocalization_finiteRing {t : K} (ht : t ≠ 0) (B : Subalgebra k K)
    (hB : ∀ z, z ∈ B ↔ ∀ x : Place k K, t ∈ x.ring → t⁻¹ ∈ x.ring → z ∈ x.ring)
    (h : finiteRing k t ≤ B) :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    IsLocalization.Away (finiteRing.coord k t) B := by
  let _ := (Subalgebra.inclusion h).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact .pow n (.of_mul_eq_one ⟨t⁻¹, (hB _).2 fun x _ hx => hx⟩
      (Subtype.ext (mul_inv_cancel₀ ht)))
  · rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_finiteRing ht ((hB z).1 hz)
    exact ⟨(⟨_, hn⟩, ⟨_, n, rfl⟩), Subtype.ext (mul_comm _ _)⟩
  · exact fun {a b} hab => ⟨1, by rw [Subalgebra.inclusion_injective h hab]⟩

variable (k K) in
/-- **Every function field of one variable over an algebraically closed field is the function field
of a smooth projective curve.** -/
theorem exists_isSmoothProjectiveCurve :
    ∃ (X : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral X) (f : X ⟶ Spec (.of k))
      (_ : IsSmoothProjectiveCurve f), letI := functionFieldAlgebra f
        Nonempty (X.functionField ≃ₐ[k] K) := by
  obtain ⟨t, ht, hsep⟩ := exists_transcendental_isSeparable (k := k) (K := K)
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hinv : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))
  let s : Fin 2 → K := ![t, t⁻¹]
  have hs (i) : s i ≠ 0 ∧ Transcendental k (s i) ∧ Algebra.IsSeparable k⟮s i⟯ K := by
    fin_cases i
    · exact ⟨ht0, ht, hsep⟩
    · exact ⟨inv_ne_zero ht0, fun h => ht (by simpa [s] using h.inv), hinv ▸ hsep⟩
  let B : Subalgebra k K := regularOn {x : Place k K | t ∈ x.ring ∧ t⁻¹ ∈ x.ring}
  have hB (i) (z : K) :
      z ∈ B ↔ ∀ x : Place k K, s i ∈ x.ring → (s i)⁻¹ ∈ x.ring → z ∈ x.ring := by
    fin_cases i
    · exact ⟨fun h x h1 h2 => h x ⟨h1, h2⟩, fun h x hx => h x hx.1 hx.2⟩
    · exact ⟨fun h x h1 h2 => h x ⟨inv_inv t ▸ h2, h1⟩,
        fun h x hx => h x hx.2 ((inv_inv t).symm ▸ hx.1)⟩
  have hle (i) : finiteRing k (s i) ≤ B := fun z hz => (hB i z).2 fun x hx _ => hz x hx
  let _ : ∀ i, Algebra (finiteRing k (s i)) B := fun i =>
    (Subalgebra.inclusion (hle i)).toRingHom.toAlgebra
  have : ∀ i, IsScalarTower k (finiteRing k (s i)) B := fun i => .of_algebraMap_eq fun _ => rfl
  have : ∀ i, IsLocalization.Away (finiteRing.coord k (s i)) B := fun i =>
    isLocalization_finiteRing (hs i).1 B (hB i) (hle i)
  have : ∀ i, IsOpenImmersion (GluedCurve.overlapMap (fun i => finiteRing k (s i)) B i) := fun i =>
    .of_isLocalization (finiteRing.coord k (s i))
  have : ∀ i, Algebra.IsSeparable k⟮s i⟯ K := fun i => (hs i).2.2
  have hX : IsSmoothProjectiveCurve (GluedCurve.structureMap k (fun i => finiteRing k (s i)) B) :=
    GluedCurve.isSmoothProjectiveCurve (t := fun i => finiteRing.coord k (s i))
      (Subtype.ext (mul_inv_cancel₀ ht0))
      (fun i => (isDedekindDomain_finiteRing (hs i).2.1).2.2)
      fun i => locally_isStandardSmooth_finiteRing (hs i).2.1
  have := hX.connectedSpace
  have := isIntegral_of_connected (GluedCurve.structureMap k (fun i => finiteRing k (s i)) B)
  have := (isDedekindDomain_finiteRing (hs 0).2.1).2.1
  obtain ⟨e, -⟩ := exists_algEquiv (GluedCurve.structureMap k (fun i => finiteRing k (s i)) B)
    (GluedCurve.piece (fun i => finiteRing k (s i)) B 0) (K := K)
    (GluedCurve.piece_structureMap k (fun i => finiteRing k (s i)) B 0)
  exact ⟨_, ‹_›, _, hX, ⟨e⟩⟩

end Existence

variable {O : Type u} [CommRing O] [Algebra k O] [Algebra O K] [IsScalarTower k O K]

/-- The ring of the functions regular wherever a given function is has an open spectrum in the
smooth projective curve. -/
theorem exists_isOpenImmersion {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]
    (e : letI := functionFieldAlgebra f; X.functionField ≃ₐ[k] K) {t : K} (ht : Transcendental k t)
    (hinj : Function.Injective (algebraMap O K))
    (hO : ∀ z, z ∈ (algebraMap O K).range ↔ ∀ P : Place k K, t ∈ P.ring → z ∈ P.ring) :
    ∃ j : Spec (.of O) ⟶ X, IsOpenImmersion j ∧
      j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
  let _ := functionFieldAlgebra f
  have ht' : Transcendental k (e.symm t) := fun h => ht (by simpa using h.algHom e.toAlgHom)
  obtain ⟨U, hne, hU⟩ := exists_opens_regular_iff f (e.symm t)
  have hUaff := isAffineOpen_of_regular_iff f ht' hU
  let g : Γ(X, U) →+* K := (e : X.functionField →+* K).comp (X.germToFunctionField U).hom
  have hg : Function.Injective g := e.injective.comp (X.germToFunctionField_injective U)
  have hrange : g.range = (algebraMap O K).range := by
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    have h1 : e w ∈ g.range ↔ w ∈ Set.range (X.germToFunctionField U) :=
      exists_congr fun a => e.injective.eq_iff
    rw [h1, range_germToFunctionField_eq_regularOn f hUaff, hO, mem_regularOn]
    constructor
    · intro h P hP
      obtain ⟨Q, rfl⟩ := (placeMap_bijective e).2 P
      obtain ⟨x, rfl⟩ := toPlace_surjective f Q
      rw [apply_mem_placeMap_ring_iff]
      refine h _ ⟨x, (hU x).2 ?_, rfl⟩
      rwa [← apply_mem_placeMap_ring_iff e, e.apply_symm_apply]
    · rintro h _ ⟨x, hx, rfl⟩
      rw [← apply_mem_placeMap_ring_iff e]
      refine h _ ?_
      rw [← e.apply_symm_apply t, apply_mem_placeMap_ring_iff]
      exact (hU x).1 hx
  let γ : Γ(X, U) ≃+* g.range := .ofBijective g.rangeRestrict
    ⟨fun a b h => hg (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  let ρ : O ≃+* (algebraMap O K).range := .ofBijective (algebraMap O K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap O K).rangeRestrict_surjective⟩
  let ψ : Γ(X, U) ≃+* O := γ.trans ((RingEquiv.subringCongr hrange).trans ρ.symm)
  have hψ (a) : algebraMap O K (ψ a) = g a :=
    congrArg Subtype.val (ρ.apply_symm_apply (RingEquiv.subringCongr hrange (γ a)))
  refine ⟨Spec.map ψ.toCommRingCatIso.hom ≫ hUaff.fromSpec, inferInstance, ?_⟩
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hUaff le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  rw [Category.assoc, ← h, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => hinj ?_))
  exact (hψ (constants f U c)).trans (((congrArg e (germToFunctionField_constants f U c)).trans
    (e.commutes c)).trans (IsScalarTower.algebraMap_apply k O K c))

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra R K] [IsScalarTower k R K]
  [IsIntegralClosure O R K]

omit [Algebra k O] [IsScalarTower k O K] in
/-- The integral closure of a ring that is integral over the polynomials in `t`: the functions
regular wherever `t` is. -/
theorem mem_range_algebraMap_iff [IsCurveField k K] {t : R}
    (ht : (aeval t : k[X] →ₐ[k] R).toRingHom.IsIntegral) (z : K) :
    z ∈ (algebraMap O K).range ↔ ∀ P : Place k K, algebraMap R K t ∈ P.ring → z ∈ P.ring := by
  let _ : Algebra k[X] R := (aeval t : k[X] →ₐ[k] R).toRingHom.toAlgebra
  let _ : Algebra k[X] K := (aeval (algebraMap R K t) : k[X] →ₐ[k] K).toRingHom.toAlgebra
  have : IsScalarTower k[X] R K := .of_algebraMap_eq fun p => aeval_algebraMap_apply K t p
  have : Algebra.IsIntegral k[X] R := ⟨ht⟩
  have h : IsIntegral R z ↔ IsIntegral k[X] z :=
    ⟨fun h => isIntegral_trans (R := k[X]) z h, fun h => h.tower_top⟩
  exact (IsIntegralClosure.isIntegral_iff (A := O)).symm.trans
    (h.trans (isIntegral_iff_mem_finiteRing z))

/-- The integral closure of an affine domain of dimension one in its field of fractions has an open
spectrum in a smooth projective curve. -/
theorem exists_isOpenImmersion_of_isIntegralClosure [IsDomain R] [Algebra.FiniteType k R]
    [IsFractionRing R K] (h : Algebra.trdeg k R = 1) :
    ∃ (X : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral X) (f : X ⟶ Spec (.of k))
      (_ : IsSmoothProjectiveCurve f) (j : Spec (.of O) ⟶ X), IsOpenImmersion j ∧
        j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
  have := isCurveField_of_isFractionRing (K := K) h
  obtain ⟨X, hX, f, hf, ⟨e⟩⟩ := exists_isSmoothProjectiveCurve k K
  obtain ⟨t, ht, hint⟩ := exists_isIntegral_aeval k h
  obtain ⟨j, hj, hjf⟩ := exists_isOpenImmersion (O := O) f e
    ((transcendental_algebraMap_iff (IsFractionRing.injective R K)).2 ht)
    (IsIntegralClosure.algebraMap_injective O R K) (mem_range_algebraMap_iff hint)
  exact ⟨X, hX, f, hf, j, hj, hjf⟩

end Places

variable {k V O : Type u} [Field k] [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)
  [CommRing O] [IsDomain O] [Algebra k O] [Algebra (A ⧸ vanishingIdeal A C.carrier) O]
  [Algebra O C.functionField] [IsScalarTower k O C.functionField]
  [IsScalarTower (A ⧸ vanishingIdeal A C.carrier) O C.functionField]
  [IsIntegralClosure O (A ⧸ vanishingIdeal A C.carrier) C.functionField]

/-- **The smooth projective model of a curve.** Let `O` be the integral closure of the coordinate
ring of an irreducible affine curve `C` in its function field. There is a smooth projective curve
`X` over `k` with the normalisation `Spec O` of `C` as an open subscheme. The closed points of `X`
are the places of the function field of `C`, each with its local ring, and the ideal points of `C`
are the closed points of `X` outside the normalisation. -/
theorem exists_smoothProjectiveModel :
    ∃ (X : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral X) (f : X ⟶ Spec (.of k))
      (_ : IsSmoothProjectiveCurve f) (j : Spec (.of O) ⟶ X) (_ : IsOpenImmersion j)
      (e : X.functionField ≃+* C.functionField) (p : closedPoints X ≃ Place k C.functionField),
      j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k O)) ∧
      (∀ s : Γ(X, j ''ᵁ ⊤), e (X.germToFunctionField (j ''ᵁ ⊤) s) =
        algebraMap O C.functionField (sectionsEquiv j s)) ∧
      (∀ x z, e z ∈ (p x).ring ↔
        z ∈ (algebraMap (X.presheaf.stalk x.1) X.functionField).range) ∧
      ∀ x, C.IsIdealPoint (p x) ↔ (x : X) ∉ Set.range j := by
  have := C.finiteType
  obtain ⟨X, hX, f, hf, j, hj, hjf⟩ := exists_isOpenImmersion_of_isIntegralClosure
    (R := A ⧸ vanishingIdeal A C.carrier) (K := C.functionField) (O := O) (trdeg_quotient C)
  obtain ⟨e, p, h⟩ := exists_equiv_isIdealPoint_iff f j C hjf
  exact ⟨X, hX, f, hf, j, hj, e, p, hjf, h⟩

end Checks.SmoothModel

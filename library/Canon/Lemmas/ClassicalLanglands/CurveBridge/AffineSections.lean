import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Functions on affine open subsets of a curve

For a smooth projective connected curve over an algebraically closed field the functions on a
non-empty affine open subset form a Dedekind domain. The functions on the regular locus of a
rational function `t` are finite over the polynomials in `t`: every valuation ring of the function
field containing the constants is a local ring of the curve, so they are integral over `k[t]`.

## Main results

* `ClassicalLanglands.CurveBridge.isDedekindDomain_of_isAffineOpen`.
* `ClassicalLanglands.CurveBridge.exists_range_algebraMap_stalk_eq`.
* `ClassicalLanglands.CurveBridge.finite_aeval_of_regular_imp_mem`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Polynomial AlgebraicSet IsLocalRing

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The functions on an affine open subset are of finite type over the constants. -/
theorem finiteType_constants [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    (constants f U).FiniteType := by
  have hc : constants f U =
      (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := by
    rw [← CommRingCat.hom_comp]
    congr 1
  rw [hc]
  exact (LocallyOfFiniteType.finiteType_appLE f (isAffineOpen_top _) hU le_top).comp
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)

variable [AlgebraicGeometry.IsIntegral X]

omit f in
/-- The local ring at the generic point is the whole function field. -/
theorem mem_range_algebraMap_stalk_genericPoint {x : X} (hx : x = genericPoint X)
    (z : X.functionField) : z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  subst hx
  exact ⟨z, congrArg (fun e => (e : X.presheaf.stalk _ ⟶ _) z)
    (X.presheaf.stalkSpecializes_refl (genericPoint X))⟩

variable [IsAlgClosed k]

include f

/-- The functions on a non-empty affine open subset of a smooth connected curve form a Dedekind
domain. -/
theorem isDedekindDomain_of_isAffineOpen [SmoothOfRelativeDimension 1 f] [QuasiCompact f]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) : IsDedekindDomain Γ(X, U) := by
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsDedekindDomainDvr Γ(X, U) := by
    refine { toIsNoetherian := inferInstance, is_dvr_at_nonzero_prime := fun P hP hprime => ?_ }
    let y : PrimeSpectrum Γ(X, U) := ⟨P, hprime⟩
    have hyU : hU.fromSpec y ∈ U := hU.range_fromSpec.le ⟨y, rfl⟩
    have hne : hU.fromSpec y ≠ genericPoint X := fun h => hP <| by
      have hg := hU.primeIdealOf_genericPoint
      rw [genericPoint_eq_bot_of_affine] at hg
      have h2 : hU.fromSpec y = hU.fromSpec (⊥ : PrimeSpectrum Γ(X, U)) := by
        rw [h, ← hg, hU.fromSpec_primeIdealOf]
      exact congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective h2)
    have hcl := (eq_genericPoint_or_isClosed f _).resolve_left hne
    have := isDomain_stalk f (hU.fromSpec y)
    have := isDiscreteValuationRing_stalk f hcl
    let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨_, hyU⟩ : U)
    have : IsLocalization P.primeCompl (X.presheaf.stalk (hU.fromSpec y)) :=
      hU.isLocalization_stalk' y hyU
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk (hU.fromSpec y))
        (Localization.AtPrime P)).toRingEquiv
  infer_instance

variable [IsSmoothProjectiveCurve f]

/-- A valuation ring of the function field containing the constants is the local ring at a point
of the curve. -/
theorem exists_range_algebraMap_stalk_eq (V : ValuationSubring X.functionField)
    (hV : letI := functionFieldAlgebra f; ∀ c : k, algebraMap k X.functionField c ∈ V) :
    ∃ x : X, (algebraMap (X.presheaf.stalk x) X.functionField).range = V.toSubring := by
  let _ := functionFieldAlgebra f
  let ι : CommRingCat.of V ⟶ X.functionField := CommRingCat.ofHom V.subtype
  let κ : CommRingCat.of k ⟶ CommRingCat.of V :=
    CommRingCat.ofHom ((algebraMap k X.functionField).codRestrict V.toSubring hV)
  have hfac : f = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have hsq : X.fromSpecStalk (genericPoint X) ≫ f = Spec.map ι ≫ Spec.map κ := by
    rw [← Spec.map_comp]
    conv_lhs => rw [hfac, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp]
    congr 1
  let S : ValuativeCommSq f :=
    { R := V
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := Spec.map κ
      commSq := ⟨hsq⟩ }
  have hex : ValuativeCriterion.Existence f :=
    (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper f)).1.1.1.existence
  obtain ⟨⟨l, hl, -⟩⟩ := (hex S).exists_lift
  let x : X := l (closedPoint V)
  let φ : X.presheaf.stalk x ⟶ CommRingCat.of V := Scheme.stalkClosedPointTo l
  have hφ : φ ≫ ι = X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hl
  have hval : V.subtype.comp φ.hom = algebraMap _ X.functionField :=
    RingHom.ext fun a => congr($hφ a)
  have : IsDomain (X.presheaf.stalk x) := isDomain_stalk f x
  have : ValuationRing (X.presheaf.stalk x) := by
    rcases eq_genericPoint_or_isClosed f x with h | h
    · rw [ValuationRing.iff_isInteger_or_isInteger _ X.functionField]
      exact fun z => .inl (RingHom.mem_range.1 (mem_range_algebraMap_stalk_genericPoint h z))
    · have := isDiscreteValuationRing_stalk f h
      infer_instance
  have hbij := bijective_rangeRestrict_comp_of_valuationRing φ.hom V.subtype hval
  refine ⟨x, le_antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [← hval]
    exact (φ a).2
  · obtain ⟨a, ha⟩ := hbij.2 ⟨z, ⟨z, hz⟩, rfl⟩
    exact ⟨a, hval ▸ congrArg Subtype.val ha⟩

/-- The functions on an affine open subset containing every closed point where its function `t`
is regular are finite over the polynomials in `t`. -/
theorem finite_aeval_of_regular_imp_mem {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (t : Γ(X, U))
    (ht : letI := functionFieldAlgebra f
      ∀ x : closedPoints X, X.germToFunctionField U t ∈ (toPlace f x).ring → x.1 ∈ U) :
    letI := (constants f U).toAlgebra
    (aeval t : k[X] →ₐ[k] Γ(X, U)).toRingHom.Finite := by
  let _ := (constants f U).toAlgebra
  let _ := functionFieldAlgebra f
  set g : Γ(X, U) →+* X.functionField := (X.germToFunctionField U).hom
  set h : k[X] →+* Γ(X, U) := (aeval t : k[X] →ₐ[k] Γ(X, U)).toRingHom
  have hh : g.comp h = (aeval (g t) : k[X] →ₐ[k] X.functionField).toRingHom :=
    Polynomial.ringHom_ext
      (fun c => by
        refine Eq.trans ?_ ((germToFunctionField_constants f U c).trans (aeval_C (g t) c).symm)
        exact congrArg g (aeval_C t c))
      (by simp [h])
  refine RingHom.finite_iff_isIntegral_and_finiteType.2 ⟨fun a => ?_, ?_⟩
  swap
  · refine RingHom.FiniteType.of_comp_finiteType (f := (C : k →+* k[X])) ?_
    convert finiteType_constants f hU using 1
    exact RingHom.ext fun c => by simp [h, RingHom.algebraMap_toAlgebra]
  set s : Set X.functionField := insert (g t) (Set.range (algebraMap k X.functionField))
  have hs : ∀ V : ValuationSubring X.functionField, s ⊆ V.toSubring → g a ∈ V.toSubring := by
    intro V hV
    obtain ⟨x, hx⟩ :=
      exists_range_algebraMap_stalk_eq f V fun c => hV (Set.mem_insert_of_mem _ ⟨c, rfl⟩)
    have hxU : x ∈ U := by
      rcases eq_genericPoint_or_isClosed f x with rfl | hcl
      · exact ((genericPoint_spec X).mem_open_set_iff U.2).2
          (by simpa using ‹Nonempty U›.elim fun w => ⟨w.1, w.2⟩)
      · exact ht ⟨x, hcl⟩ ((mem_toPlace_ring_iff f ⟨x, hcl⟩ _).2
          (hx.symm ▸ hV (Set.mem_insert _ _)))
    exact hx ▸ ⟨X.presheaf.germ U x hxU a,
      TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hxU (genericPoint_specializes x) a⟩
  have hint : g a ∈ (integralClosure (Subring.closure s) X.functionField).toSubring := by
    rw [← iInf_valuationSubring_superset]
    exact Subring.mem_iInf.2 fun V => hs V.1 V.2
  have hle : Subring.closure s ≤ (g.comp h).range := by
    rw [Subring.closure_le]
    rintro _ (rfl | ⟨c, rfl⟩)
    · exact ⟨Polynomial.X, by simp [hh]⟩
    · exact ⟨C c, by simp [hh]⟩
  obtain ⟨p, hp, hpz⟩ := hint
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).2 (map_surjective _ (g.comp h).rangeRestrict_surjective
      (p.map (Subring.inclusion hle)))) (hp.map _)
  refine ⟨q, hqm, X.germToFunctionField_injective U ?_⟩
  change g _ = g 0
  rw [hom_eval₂, map_zero, show g.comp h = (g.comp h).range.subtype.comp
    (g.comp h).rangeRestrict from rfl, ← eval₂_map, hq, eval₂_map]
  exact hpz

end ClassicalLanglands.CurveBridge

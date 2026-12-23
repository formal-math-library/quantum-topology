import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.ThickGroup
import Canon.Lemmas.FurtherNotions.StableMap.GluedCohomology
import Canon.Lemmas.RingTheory.SmoothReduced
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# The projective line with two thickened points as a curve

## Main results

* `ComplementaryLemmas.ThickLine.toBase_eq`: the curve is finite over the projective line, so it is proper.
* `ComplementaryLemmas.ThickLine.denseRange_incl_chart`: the multiplicative group is dense in it, so it is
  geometrically connected.
* `ComplementaryLemmas.ThickLine.opensRange_le`: its smooth locus is the multiplicative group.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open LaurentPolynomial (T)
open FurtherNotions.StableMap WebsterWilliamson
open scoped LaurentPolynomial

noncomputable section

namespace ComplementaryLemmas

namespace ThickOrigin

variable {R : Type u} [CommRing R]

/-- The ring is a finite module over the polynomials in `t`. -/
theorem finite_aeval : (MvPolynomial.aeval (R := R) fun _ : Fin 1 => coord R).toRingHom.Finite := by
  let f : MvPolynomial (Fin 1) R →ₐ[R] ThickOrigin R := MvPolynomial.aeval fun _ => coord R
  let := f.toRingHom.toAlgebra
  have hf (p : Polynomial R) : f (Polynomial.aeval (MvPolynomial.X 0) p) =
      Polynomial.aeval (coord R) p := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  refine ⟨Submodule.fg_def.2 ⟨{1, eps R}, Set.toFinite _, top_unique fun x _ => ?_⟩⟩
  obtain ⟨y, hy⟩ := exists_aeval_add x
  obtain ⟨z, hz⟩ := exists_aeval_add y
  have hx : x = f (Polynomial.aeval (MvPolynomial.X 0) (toPolynomial x)) * 1 +
      f (Polynomial.aeval (MvPolynomial.X 0) (toPolynomial y)) * eps R := by
    rw [hf, hf]
    linear_combination hy + eps R * hz + z * eps_sq R
  rw [hx]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end ThickOrigin

namespace ThickLine

variable (K : Type u) [CommRing K]

/-- The charts are open. -/
instance (R : Type u) [CommRing R] [Algebra K R] (i : Fin 2) : IsOpenImmersion (incl K R i) :=
  inferInstanceAs (IsOpenImmersion ((thickLine K R).chart i))

/-- The multiplicative group is open. -/
instance : IsOpenImmersion (group K).left :=
  inferInstanceAs (IsOpenImmersion ((thickLine K K).incl 0 ≫ (thickLine K K).chart 0))

/-- The thick line lies over the projective line. -/
theorem toBase_eq : toBase K K = (thickLine K K).toLine ≫ (projectiveLine K).hom :=
  hom_ext fun i => by
    rw [incl_toBase]
    exact ((thickLine K K).chart_toLine_hom i).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- The thick line is finite over the projective line. -/
instance : IsFinite (thickLine K K).toLine :=
  (thickLine K K).toLine_of_linePoint _ fun _ =>
    (IsFinite.SpecMap_iff _).2 ThickOrigin.finite_aeval

/-- The thick line is proper. -/
instance : IsProper (toBase K K) := by
  rw [toBase_eq]
  exact inferInstanceAs (IsProper ((thickLine K K).toLine ≫ (projectiveLine K).hom))

variable {K} {R : Type u} [CommRing R] [Algebra K R]

/-- A function that vanishes where the coordinate is invertible is nilpotent. -/
theorem isNilpotent_of_res_eq_zero (i : Fin 2) {x : ThickOrigin R}
    (hx : (thickLine K R).res i x = 0) : IsNilpotent x := by
  let : Algebra (ThickOrigin R) R[T;T⁻¹] := ((thickLine K R).res i).toRingHom.toAlgebra
  have : IsLocalization.Away (ThickOrigin.coord R) R[T;T⁻¹] := (thickLine K R).isLocalization i
  obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (ThickOrigin.coord R)) R[T;T⁻¹] x).1 hx
  have h' : Polynomial.X ^ n * ThickOrigin.toPolynomial x = 0 := by
    have := congrArg ThickOrigin.toPolynomial h
    rw [map_mul, map_pow, map_zero] at this
    rwa [ThickOrigin.toPolynomial, ThickOrigin.lift_coord] at this
  obtain ⟨y, hy⟩ := ThickOrigin.exists_aeval_add x
  refine ⟨2, ?_⟩
  rw [hy, (Polynomial.isRegular_X_pow n).left.mul_left_eq_zero_iff.1 h', map_zero, zero_add,
    mul_pow, ThickOrigin.eps_sq, mul_zero]

/-- The multiplicative group is dense in the thick line. -/
theorem denseRange_incl_chart :
    DenseRange ((thickLine K R).incl 0 ≫ (thickLine K R).chart 0) := fun x => by
  obtain ⟨j, y, rfl⟩ := (thickLine K R).exists_chart_eq x
  have hy : y ∈ closure (Set.range ((thickLine K R).incl j)) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (fun _ h => isNilpotent_of_res_eq_zero j h) y
  refine closure_mono ?_
    (mem_closure_image ((thickLine K R).chart j).continuous.continuousAt hy)
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨z, congrArg (fun m : Spec (.of (thickLine K R).L) ⟶ (thickLine K R).glued => m z)
    ((thickLine K R).incl_chart 0 j)⟩

/-- The thick line over a domain is connected. -/
instance [IsDomain R] : ConnectedSpace (scheme K R) := by
  have h : ConnectedSpace (Spec (.of (thickLine K R).L)) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum R[T;T⁻¹]))
  have : PreconnectedSpace (thickLine K R).glued :=
    denseRange_incl_chart.preconnectedSpace (Scheme.Hom.continuous _)
  exact { toPreconnectedSpace := this
          toNonempty := h.toNonempty.map ((thickLine K R).incl 0 ≫ (thickLine K R).chart 0) }

/-- The thick line is geometrically connected. -/
instance : GeometricallyConnected (toBase K K) :=
  ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ =>
    (isPullback_scale (Algebra.ofId K L)).isoPullback.hom.homeomorph.surjective.connectedSpace
      (Scheme.Hom.continuous _)⟩

end ThickLine

namespace ThickOrigin

variable {K : Type u} [Field K]

/-- A function that kills `ε` vanishes at the origin. -/
theorem mem_of_mul_eps_eq_zero {I : Ideal (ThickOrigin K)} (h0 : coord K ∈ I) (h1 : eps K ∈ I)
    {f : ThickOrigin K} (h : f * eps K = 0) : f ∈ I := by
  have hb : DualNumber.eps ^ 2 = (0 : DualNumber K) := (pow_two _).trans DualNumber.eps_mul_eps
  let d : ThickOrigin K →ₐ[K] DualNumber K :=
    lift (Algebra.ofId K _) 0 DualNumber.eps (zero_mul _) hb
  have hd : (Ideal.Quotient.mk I).comp
      ((const K K).toRingHom.comp ((TrivSqZeroExt.fstHom K K K).toRingHom.comp d.toRingHom)) =
      Ideal.Quotient.mk I := by
    refine ringHom_ext (B := ThickOrigin K ⧸ I) (fun r => ?_) ?_ ?_
    · refine congrArg (fun x => Ideal.Quotient.mk I (const K K (TrivSqZeroExt.fstHom K K K x)))
        (lift_const (K := K) (Algebra.ofId K _) _ _ (zero_mul _) hb r)
    · refine (congrArg (fun x => Ideal.Quotient.mk I (const K K (TrivSqZeroExt.fstHom K K K x)))
        (lift_coord (K := K) (Algebra.ofId K _) _ _ (zero_mul _) hb)).trans ?_
      rw [map_zero, map_zero, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.2 h0).symm
    · refine (congrArg (fun x => Ideal.Quotient.mk I (const K K (TrivSqZeroExt.fstHom K K K x)))
        (lift_eps (K := K) (Algebra.ofId K _) _ _ (zero_mul _) hb)).trans ?_
      refine (congrArg (fun x => Ideal.Quotient.mk I (const K K x)) DualNumber.fst_eps).trans ?_
      rw [map_zero, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.2 h1).symm
  have h2 : (d f).fst = 0 := by
    have := congrArg (fun z => (d z).snd) h
    simpa [d] using this
  have h3 := DFunLike.congr_fun hd f
  refine Ideal.Quotient.eq_zero_iff_mem.1 (h3.symm.trans ?_)
  refine (congrArg (fun x => Ideal.Quotient.mk I (const K K x)) h2).trans ?_
  rw [map_zero, map_zero]

end ThickOrigin

namespace ThickLine

/-- An open part of the thick line that is smooth lies in the multiplicative group. -/
theorem opensRange_le {K : Type u} [Field K] {U : Scheme.{u}} (j : U ⟶ (curve K).left)
    [IsOpenImmersion j] (hj : Smooth (j ≫ (curve K).hom)) :
    j.opensRange ≤ (group K).left.opensRange := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, y, hy⟩ := (thickLine K K).exists_chart_eq (j x)
  by_contra hx
  have hc : ThickOrigin.coord K ∈ y.asIdeal := by
    by_contra hc
    obtain ⟨z, rfl⟩ := ((thickLine K K).mem_range_incl i y).2 hc
    exact hx ⟨z, (congrArg (fun m : Spec (.of (thickLine K K).L) ⟶ (thickLine K K).glued => m z)
      ((thickLine K K).incl_chart 0 i)).trans hy⟩
  have he : ThickOrigin.eps K ∈ y.asIdeal :=
    y.isPrime.mem_of_pow_mem 2 (ThickOrigin.eps_sq K ▸ zero_mem _)
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hfV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show y ∈ incl K K i ⁻¹ᵁ j.opensRange from ⟨x, hy.symm⟩) (incl K K i ⁻¹ᵁ j.opensRange).2
  let g : Spec (.of (Localization.Away f)) ⟶ scheme K K :=
    Spec.map (CommRingCat.ofHom (algebraMap (ThickOrigin K) (Localization.Away f))) ≫ incl K K i
  have hg : Set.range g ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact hfV ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨z, rfl⟩)
  let l := IsOpenImmersion.lift j g hg
  have hl : l ≫ j = g := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (ThickOrigin K) (Localization.Away f)))) :=
    IsOpenImmersion.of_isLocalization f
  have : IsOpenImmersion (l ≫ j) := hl ▸ inferInstanceAs (IsOpenImmersion (Spec.map
    (CommRingCat.ofHom (algebraMap (ThickOrigin K) (Localization.Away f))) ≫ incl K K i))
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l j
  have hs : l ≫ j ≫ (curve K).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away f))) := by
    rw [← Category.assoc, hl]
    refine (Category.assoc _ _ _).trans ((congrArg _ (incl_toBase K K i)).trans ?_)
    exact (Spec.map_comp _ _).symm
  have hs' : Smooth (l ≫ j ≫ (curve K).hom) := inferInstance
  rw [hs, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs'
  have : Algebra.Smooth K (Localization.Away f) := RingHom.smooth_algebraMap.1 hs'
  have := Algebra.Smooth.isReduced_of_field K (S := Localization.Away f)
  have h0 : algebraMap _ (Localization.Away f) (ThickOrigin.eps K) = 0 :=
    (IsNilpotent.map ⟨2, ThickOrigin.eps_sq K⟩ (algebraMap _ (Localization.Away f))).eq_zero
  obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 h0
  exact hf (y.isPrime.mem_of_pow_mem n (ThickOrigin.mem_of_mul_eps_eq_zero hc he h))

end ThickLine

end ComplementaryLemmas

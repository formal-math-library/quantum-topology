/-
Skeins of the surface of genus two acting by zero on the empty vector after all twists.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.Detection
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.HandlebodyVanishing
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CoefficientDescent
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FreeAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.GenericPairing
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Kernel
import Canon.Other.Proofs.TQFT.BHMV.Representation
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Skeins that act by zero after the twists of the three circles

A skein over `ℚ(A)` of the standard surface of genus two is zero if, after every product of the
twists about the three circles of the upper sheet, it sends the vector of the empty link of the
handlebody to zero. After clearing denominators and passing to `ℂ[T, T⁻¹]` the pairings with
outside links vanish, so by the detection at `A = -1` the skein is a multiple of every power of
`T + 1`.

## Main results

* `Canon.StandardSurface.eq_zero_of_forall_apply_empty_twists`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial MatrixGroups

namespace Canon.StandardSurface

open HandlebodyProfile Skein.SpaceBracket SkeinAlgebra

variable (P : (Surface 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface 2) → Prop)
  (hP₁ : P (Diffeomorph.refl (𝓡 2) (Surface 2) ∞))
  (hP₂ : ∀ {i j : ℕ} (h : i < j) (hj : j ≤ 2) {n : ℤ}, (n = 1 ∨ n = -1) →
    ∀ φ, P φ → P ((twist 2 h hj n).trans φ))

include hP₁ hP₂ in
/-- A generic skein whose pairings through the twisted collars all vanish is zero. -/
private theorem eq_zero_of_forall_spaceBracket
    {z : SkeinAlgebra (StandardCollar.orientation 2) ℂ[T;T⁻¹] genericParameter}
    (hz : ∀ φ, P φ → ∀ (hφ : IsOrientationPreserving (StandardCollar.orientation 2)
        (StandardCollar.orientation 2) φ) (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image
        (Set.range (Subtype.val : standardHandlebodyUnion [2] → EuclideanSpace ℝ (Fin 3)))),
      spaceBracket _ (SkeinModule.unionMap _ _
        (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [2]))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [2]) K hK
        (SkeinModule.map _ _
          ((StandardCollar.isBoundaryCollar 2).contMDiff_upperEmbedding φ.contMDiff)
          ((StandardCollar.isBoundaryCollar 2).injective_upperEmbedding φ.injective)
          ((StandardCollar.isBoundaryCollar 2).isOrientationPreserving_upperEmbedding φ.contMDiff
            hφ) z)) = 0) :
    z = 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (Surface 2)
  have := SkeinAlgebra.free (StandardCollar.orientation 2) ℂ[T;T⁻¹] genericParameter
    finrank_euclideanSpace_fin
  by_contra hne
  obtain ⟨j, u, rfl, hu⟩ := exists_eq_pow_smul_specialize_ne_zero (-1 : ℂˣ) hne
  refine hu (eq_zero_of_forall_traceForm_twists P hP₁ hP₂ fun φ hφP hφ y rep => ?_)
  have h0 := LoopOperator.traceForm_eq_zero_of_spaceBracket_eq_zero (SkeinModule.map _ _
    ((StandardCollar.isBoundaryCollar 2).contMDiff_upperEmbedding φ.contMDiff)
    ((StandardCollar.isBoundaryCollar 2).injective_upperEmbedding φ.injective)
    ((StandardCollar.isBoundaryCollar 2).isOrientationPreserving_upperEmbedding φ.contMDiff hφ) u)
    (fun K hK => ?_) y rep
  · exact Eq.trans (congrArg (Skein.traceForm rep (standardHandlebodyOrientation [2]))
      (SkeinModule.coeffMap_map
        (o := Skein.thickeningOrientation (StandardCollar.orientation 2)) _ _ _ _ _ u).symm) h0
  · have hK' := hz φ hφP hφ K hK
    have hlin := ((spaceBracket genericParameter).comp ((SkeinModule.unionMap _ _
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [2]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [2]) K hK).comp
      (SkeinModule.map _ _
        ((StandardCollar.isBoundaryCollar 2).contMDiff_upperEmbedding φ.contMDiff)
        ((StandardCollar.isBoundaryCollar 2).injective_upperEmbedding φ.injective)
        ((StandardCollar.isBoundaryCollar 2).isOrientationPreserving_upperEmbedding φ.contMDiff
          hφ)))).map_smul ((LaurentPolynomial.T 1 - LaurentPolynomial.C ((-1 : ℂˣ) : ℂ)) ^ j) u
    refine (mul_eq_zero.1 (hlin.symm.trans hK')).resolve_left (pow_ne_zero j fun hd => ?_)
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)) hd
    norm_num at this

/-- The union with the empty link is the map of the embedding. -/
private theorem unionMap_empty {R : Type*} [CommRing R] {A : Rˣ}
    {f : Surface 2 × openUnitInterval → standardHandlebodyUnion [2]}
    (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hi : Function.Injective f)
    (ho : IsOrientationPreserving (Skein.thickeningOrientation (StandardCollar.orientation 2))
      (standardHandlebodyOrientation [2]) f)
    (h : Disjoint (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [2])).image (Set.range f))
    (x : SkeinAlgebra (StandardCollar.orientation 2) R A) :
    SkeinModule.unionMap R A hf hi ho (FramedLink.emptyLink _ _) h x =
      SkeinModule.map R A hf hi ho x := by
  refine LinearMap.congr_fun (SkeinModule.hom_ext fun L => ?_) x
  rw [SkeinModule.unionMap_mk, SkeinModule.map_mk]
  exact SkeinModule.mk_eq_mk_of_isIsotopic (Relation.EqvGen.trans _ _ _
    (.rel _ _ (FramedLink.union_comm_isotopyStep _ _ _)) (FramedLink.empty_union _ _ rfl _))

/-- The Laurent polynomials over `ℚ` in the variable of `ℚ(A)`. -/
private def toRatFunc : ℚ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (algebraMap ℚ (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

private theorem toRatFunc_toLaurent (q : Polynomial ℚ) :
    toRatFunc (Polynomial.toLaurent q) = algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
  rw [toRatFunc, LaurentPolynomial.eval₂_toLaurent, Units.val_mk0]
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb]
  | monomial m a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

private theorem toRatFunc_injective : Function.Injective toRatFunc := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hq0 : q = 0 := by
    refine (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ))
      (Eq.trans ?_ (map_zero _).symm)
    rw [← toRatFunc_toLaurent, hq, map_mul, hp, zero_mul]
  rw [hq0, map_zero] at hq
  exact (mul_eq_zero.1 hq.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero

/-- The Laurent polynomials over `ℚ` among those over `ℂ`. -/
private def toComplex : ℚ[T;T⁻¹] →+* ℂ[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (algebraMap ℚ ℂ)) genericParameter

private theorem toComplex_injective : Function.Injective toComplex := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hq' : toComplex (Polynomial.toLaurent q) =
      Polynomial.toLaurent (q.map (algebraMap ℚ ℂ)) := by
    rw [toComplex, LaurentPolynomial.eval₂_toLaurent]
    clear hq
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, ha, hb]
    | monomial m a =>
      simp [genericParameter, LaurentPolynomial.T_pow,
        ← Polynomial.C_mul_X_pow_eq_monomial]
  have hq0 : q = 0 := by
    refine Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (Polynomial.toLaurent_injective ?_)
    rw [← hq', hq, map_mul, hp, zero_mul, Polynomial.map_zero, map_zero]
  rw [hq0, map_zero] at hq
  exact (mul_eq_zero.1 hq.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero

include hP₁ hP₂ in
/-- **Faithfulness after the twists.** A skein over `ℚ(A)` that, after every diffeomorphism of a
class closed under the twists of the three circles, kills the vector of the empty link, is
zero. -/
theorem eq_zero_of_forall_apply_empty_twists
    {x : SkeinAlgebra (StandardCollar.orientation 2) (RatFunc ℚ)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero)}
    (hx : ∀ φ, P φ → ∀ hφ : IsOrientationPreserving (StandardCollar.orientation 2)
        (StandardCollar.orientation 2) φ,
      bhmvRepresentation (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (StandardCollar.isBoundaryCollar 2)
        (SkeinAlgebra.inducedMap (RatFunc ℚ) _ φ.contMDiff φ.injective hφ x)
        (bhmvStateSpace.vector _ _ (FramedLink.emptyLink _ _)) = 0) :
    x = 0 := by
  let X : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let T₀ : ℚ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit
  have hι : Units.map (toRatFunc : ℚ[T;T⁻¹] →* RatFunc ℚ) T₀ = X := Units.ext (by
    show toRatFunc (LaurentPolynomial.T 1) = _
    rw [toRatFunc, LaurentPolynomial.eval₂_T]
    simp [X])
  have hj : Units.map (toComplex : ℚ[T;T⁻¹] →* ℂ[T;T⁻¹]) T₀ = genericParameter := Units.ext (by
    show toComplex (LaurentPolynomial.T 1) = _
    rw [toComplex, LaurentPolynomial.eval₂_T]
    simp)
  obtain ⟨d, hd, z, hz⟩ : ∃ (d : RatFunc ℚ) (_ : d ≠ 0) (z : SkeinAlgebra (StandardCollar.orientation 2) ℚ[T;T⁻¹] T₀),
      coeffMap toRatFunc hι z = d • x := by
    clear hx
    induction x using SkeinAlgebra.induction_on with
    | h0 => exact ⟨1, one_ne_zero, 0, by simp⟩
    | hadd a b ha hb =>
      obtain ⟨d, hd, u, hu⟩ := ha
      obtain ⟨e, he, v, hv⟩ := hb
      induction d using RatFunc.induction_on with | _ p q hq => ?_
      induction e using RatFunc.induction_on with | _ p' q' hq' => ?_
      refine ⟨algebraMap (Polynomial ℚ) (RatFunc ℚ) p * algebraMap _ _ p', mul_ne_zero
        (fun h => hd (by rw [h, zero_div])) (fun h => he (by rw [h, zero_div])),
        Polynomial.toLaurent (q * p') • u + Polynomial.toLaurent (q' * p) • v, ?_⟩
      rw [map_add, map_smulₛₗ, map_smulₛₗ, hu, hv, toRatFunc_toLaurent, toRatFunc_toLaurent,
        smul_add, smul_smul, smul_smul, map_mul, map_mul]
      have hq0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ)
        (RatFunc ℚ))).2 hq
      have hq0' := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ)
        (RatFunc ℚ))).2 hq'
      congr 2 <;> field_simp
    | hmk c L =>
      induction c using RatFunc.induction_on with | _ p q hq => ?_
      refine ⟨algebraMap (Polynomial ℚ) (RatFunc ℚ) q,
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ))).2 hq,
        Polynomial.toLaurent p • mk (StandardCollar.orientation 2) _ T₀ L, ?_⟩
      rw [map_smulₛₗ, coeffMap_mk, toRatFunc_toLaurent, smul_smul, mul_div_cancel₀ _
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ))).2 hq)]
  suffices hz0 : coeffMap toComplex hj z = 0 by
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (Surface 2)
    have hps := isIntervalBundleWithZeroSection_prod (𝓡 2) (Surface 2)
    have hc : ∀ q : Multicurve (𝓡 2) (Surface 2), ∃ D : SimpleDiagram (𝓡 2) (Surface 2),
        (Quot.mk _ D : Multicurve (𝓡 2) (Surface 2)) = q ∧
          D.IsFramedLift (fun p => (p, middleHeight)) (Quot.out q).flatLift := fun q =>
      ⟨Quot.out q, Quot.out_eq q, ⟨_, hps⟩, Equiv.refl _, fun _ _ => rfl⟩
    obtain ⟨b, hb⟩ := IsIntervalBundleWithZeroSection.exists_basis
      (o := Skein.thickeningOrientation (StandardCollar.orientation 2)) (R := ℚ[T;T⁻¹]) (A := T₀)
      finrank_euclideanSpace_fin hps (c := fun q => (Quot.out q).flatLift) hc
    obtain ⟨b', hb'⟩ := IsIntervalBundleWithZeroSection.exists_basis
      (o := Skein.thickeningOrientation (StandardCollar.orientation 2)) (R := ℂ[T;T⁻¹]) (A := genericParameter)
      finrank_euclideanSpace_fin hps (c := fun q => (Quot.out q).flatLift) hc
    rw [coeffMap_injective_of_basis toComplex_injective hj b b' hb hb' (hz0.trans (map_zero _).symm),
      map_zero] at hz
    exact (smul_eq_zero.1 hz.symm).resolve_left hd
  refine eq_zero_of_forall_spaceBracket P hP₁ hP₂ fun φ hφP hφ K hK => ?_
  let hc := StandardCollar.isBoundaryCollar 2
  have hempty : Disjoint (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [2])).image
      (StandardCollar.collar 2 '' (Set.univ ×ˢ Set.Ici IsBoundaryCollar.halfHeight)) := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  have h := hc.operator_map_vector (Φ := (bhmvRepresentation (RatFunc ℚ) X hc).toLinearMap)
    φ.contMDiff φ.injective hφ
    (isTQFTOperator_bhmvRepresentation (RatFunc ℚ) X hc) hempty (d • x)
  rw [map_smul, AlgHom.toLinearMap_apply, map_smul, LinearMap.smul_apply, hx φ hφP hφ, smul_zero,
    unionMap_empty] at h
  have h0 := mem_pairingRadical.1 ((Submodule.Quotient.mk_eq_zero _).1 h.symm) K hK
  rw [← hz] at h0
  have h1 : spaceBracket T₀ (SkeinModule.unionMap _ T₀
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [2]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [2]) K hK
      (SkeinModule.map _ T₀ (hc.contMDiff_upperEmbedding φ.contMDiff)
        (hc.injective_upperEmbedding φ.injective)
        (hc.isOrientationPreserving_upperEmbedding φ.contMDiff hφ) z)) = 0 := by
    refine (map_eq_zero_iff toRatFunc toRatFunc_injective).1 ?_
    rw [← spaceBracket_coeffMap toRatFunc hι, SkeinModule.coeffMap_unionMap]
    refine (congrArg (spaceBracket X) (Eq.trans (congrArg _ ?_) h0)).trans (map_zero _)
    exact SkeinModule.coeffMap_map
      (o := Skein.thickeningOrientation (StandardCollar.orientation 2)) toRatFunc hι _ _ _ z
  have h2 := congrArg toComplex h1
  rw [map_zero, ← spaceBracket_coeffMap toComplex hj, SkeinModule.coeffMap_unionMap] at h2
  exact (congrArg (spaceBracket genericParameter) (congrArg _ (SkeinModule.coeffMap_map
    (o := Skein.thickeningOrientation (StandardCollar.orientation 2)) toComplex hj _ _ _ z).symm)
    ).trans h2

end Canon.StandardSurface

end

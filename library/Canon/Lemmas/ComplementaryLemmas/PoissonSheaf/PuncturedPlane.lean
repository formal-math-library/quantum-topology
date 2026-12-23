import Canon.Lemmas.AlgebraicGeometry.PlaneMinusOrigin
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# A finite morphism whose functions over the punctured plane are not finitely generated

Side by side, the plane and its line `y = 0` map to the plane by a finite morphism. Over the
complement of the origin, which is not affine, the functions upstairs are not a finitely generated
module over those downstairs: the latter are polynomials, the former contain the function `1/x` on
the punctured line.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace

namespace ComplementaryLemmas.PoissonSheaf

section Spectrum

variable {R S : CommRingCat.{u}}

theorem map_algebraMap {U V : (Spec R).Opens} (i : V ⟶ U) (p : R) :
    (Spec R).presheaf.map i.op (algebraMap R Γ(Spec R, U) p) = algebraMap R Γ(Spec R, V) p := by
  rw [IsAffineOpen.algebraMap_Spec_obj, IsAffineOpen.algebraMap_Spec_obj, ← CommRingCat.comp_apply,
    Category.assoc, ← Functor.map_comp]
  rfl

theorem isLocalization_away {x : R} {U : (Spec R).Opens} (hU : U = PrimeSpectrum.basicOpen x) :
    IsLocalization.Away x Γ(Spec R, U) := by
  subst hU
  infer_instance

theorem basicOpen_algebraMap (U : (Spec R).Opens) (p : R) :
    (Spec R).basicOpen (algebraMap R Γ(Spec R, U) p) = U ⊓ PrimeSpectrum.basicOpen p := by
  rw [IsAffineOpen.algebraMap_Spec_obj, CommRingCat.comp_apply, Scheme.basicOpen_res,
    basicOpen_eq_of_affine]

theorem app_algebraMap (φ : R ⟶ S) (U : (Spec R).Opens) (p : R) :
    (Spec.map φ).app U (algebraMap R Γ(Spec R, U) p) =
      algebraMap S Γ(Spec S, Spec.map φ ⁻¹ᵁ U) (φ p) := by
  have h := Scheme.ΓSpecIso_inv_naturality φ
  rw [IsAffineOpen.algebraMap_Spec_obj, IsAffineOpen.algebraMap_Spec_obj]
  suffices h' : ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op) ≫
      (Spec.map φ).app U = φ ≫ (Scheme.ΓSpecIso S).inv ≫
        (Spec S).presheaf.map (homOfLE le_top).op from congr($h' p)
  rw [Category.assoc, Scheme.Hom.naturality, ← Category.assoc, ← Category.assoc, h]
  rfl

/-- If a ring map has a retraction, functions on every open set pull back injectively. -/
theorem app_injective (φ : R ⟶ S) (ψ : S ⟶ R) (h : φ ≫ ψ = 𝟙 R) (U : (Spec R).Opens) :
    Function.Injective ((Spec.map φ).app U).hom := by
  have h' : Spec.map ψ ≫ Spec.map φ = 𝟙 _ := by rw [← Spec.map_comp, h, Spec.map_id]
  have key : ∀ (f : Spec R ⟶ Spec R) (e : U ≤ f ⁻¹ᵁ U), f = 𝟙 _ → f.appLE U U e = 𝟙 _ := by
    rintro f e rfl
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact (Spec R).presheaf.map_id _
  have h2 := Scheme.Hom.comp_appLE (Spec.map ψ) (Spec.map φ) U U (by rw [h']; exact le_rfl)
  rw [key _ _ h'] at h2
  intro a b hab
  exact congr($h2 a).trans
    ((congrArg ((Spec.map ψ).appLE (Spec.map φ ⁻¹ᵁ U) U _).hom hab).trans congr($h2 b).symm)

/-- Let `W` be the open set where `x` or `y` does not vanish, and let all functions on it be
elements of `R`. Let `φ : R → S` send `y` to an element killed by `e`, and let `g` be a point of
`S` with values in a field at which `e` is `1` and the inverse of `x` is not integral over `R`. Then
the functions of `S` over `W` are not finitely generated over those of `R`. -/
theorem not_finite_app (φ : R ⟶ S) [IsNoetherianRing S] {x y : R} {W : (Spec R).Opens}
    (hW : W = PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y)
    (hR : Function.Surjective (algebraMap R Γ(Spec R, W))) {e : S} (hey : e * φ y = 0)
    {L : Type*} [Field L] (g : S →+* L) (hge : g e = 1) (hgx : g (φ x) ≠ 0)
    (hint : ¬ (g.comp φ.hom).IsIntegralElem (g (φ x))⁻¹) :
    ¬ ((Spec.map φ).app W).hom.Finite := by
  intro hfin
  let e' : Γ(Spec S, Spec.map φ ⁻¹ᵁ W) := algebraMap S _ e
  have hD : (Spec S).basicOpen e' = PrimeSpectrum.basicOpen (e * φ x) := by
    rw [basicOpen_algebraMap, hW]
    ext p
    change ((φ x ∉ p.asIdeal ∨ φ y ∉ p.asIdeal) ∧ e ∉ p.asIdeal) ↔ e * φ x ∉ p.asIdeal
    rw [p.isPrime.mul_mem_iff_mem_or_mem, not_or]
    refine ⟨fun h => ⟨h.2, h.1.resolve_right fun hy => hy ?_⟩, fun h => ⟨.inl h.2, h.1⟩⟩
    exact (p.isPrime.mem_or_mem (hey ▸ p.asIdeal.zero_mem)).resolve_left h.2
  have := isLocalization_away hD
  have hN : NoetherianSpace (Spec S) := inferInstanceAs (NoetherianSpace (PrimeSpectrum S))
  have hloc : IsLocalization.Away e' Γ(Spec S, (Spec S).basicOpen e') :=
    isLocalization_basicOpen_of_qcqs (NoetherianSpace.isCompact _)
      (fun _ _ _ _ _ _ _ _ => NoetherianSpace.isCompact _) e'
  have hunit : IsUnit (g (e * φ x)) := by
    rw [map_mul, hge, one_mul]
    exact hgx.isUnit
  let G : Γ(Spec S, (Spec S).basicOpen e') →+* L := IsLocalization.Away.lift (e * φ x) hunit
  let i : (Spec S).basicOpen e' ⟶ Spec.map φ ⁻¹ᵁ W := homOfLE ((Spec S).basicOpen_le e')
  let H : Γ(Spec S, Spec.map φ ⁻¹ᵁ W) →+* L := G.comp ((Spec S).presheaf.map i.op).hom
  have hH (p : S) : H (algebraMap S _ p) = g p := by
    change G ((Spec S).presheaf.map i.op (algebraMap S _ p)) = _
    rw [map_algebraMap]
    exact IsLocalization.Away.lift_eq _ _ _
  obtain ⟨c, hc⟩ : ∃ c, H c = (g (φ x))⁻¹ := by
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (e * φ x)
      (S := Γ(Spec S, (Spec S).basicOpen e'))).exists_right_inv
    obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj e' u
    refine ⟨c, ?_⟩
    have h1 := congrArg G hu
    have h2 := congrArg G hc
    rw [map_mul, map_one, IsLocalization.Away.lift_eq, map_mul, hge, one_mul] at h1
    rw [map_mul, map_pow] at h2
    have h3 : G (algebraMap _ _ e') = 1 := (hH e).trans hge
    rw [h3, one_pow, mul_one] at h2
    exact h2.symm.trans (eq_inv_of_mul_eq_one_right h1)
  have halg : (((Spec.map φ).app W).hom.comp (algebraMap R _)).IsIntegral :=
    (RingHom.isIntegral_of_surjective _ hR).trans _ _ hfin.to_isIntegral
  obtain ⟨p, hp, hp'⟩ := halg c
  refine hint ⟨p, hp, ?_⟩
  have := congrArg H hp'
  rw [Polynomial.hom_eval₂, map_zero, hc] at this
  convert this using 1
  congr 1
  ext q
  exact ((congrArg H (app_algebraMap φ W q)).trans (hH _)).symm

end Spectrum

section Plane

variable (K : Type u) [Field K]

/-- The coordinate ring `K[x, y] × K[x, y]/(y)` of the plane and its line `y = 0`, side by side. -/
abbrev planeLineRing : CommRingCat.{u} :=
  .of (MvPolynomial (Fin 2) K ×
    MvPolynomial (Fin 2) K ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) K)})

/-- The plane and its line `y = 0`, side by side, map to the plane. -/
def fold : Spec (planeLineRing K) ⟶ Spec (PlaneMinusOrigin.R K) :=
  Spec.map (CommRingCat.ofHom ((RingHom.id _).prod (Ideal.Quotient.mk _)))

instance isFinite_fold : IsFinite (fold K) := by
  rw [fold, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 (inferInstance : Module.Finite (MvPolynomial (Fin 2) K)
    (MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) K)}))

theorem fold_app_injective (U : (Spec (PlaneMinusOrigin.R K)).Opens) :
    Function.Injective ((fold K).app U).hom :=
  app_injective _ (CommRingCat.ofHom (RingHom.fst _ _)) rfl U

/-- Over the plane without its origin the functions are not finitely generated. -/
theorem not_finite_fold_app : ¬ ((fold K).app (PlaneMinusOrigin.punctured K)).hom.Finite := by
  let ev : MvPolynomial (Fin 2) K →+* Polynomial K := (aeval ![Polynomial.X, 0]).toRingHom
  have hev : ∀ p ∈ Ideal.span {(X 1 : MvPolynomial (Fin 2) K)}, ev p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    simp [ev]
  let g : planeLineRing K →+* FractionRing (Polynomial K) :=
    (algebraMap _ _).comp ((Ideal.Quotient.lift _ ev hev).comp (RingHom.snd _ _))
  have : IsNoetherianRing (planeLineRing K) := inferInstanceAs (IsNoetherianRing
    (MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) K)}))
  have hX : ev (X 0) = Polynomial.X := by simp [ev]
  have hX0 : algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact Polynomial.X_ne_zero
  refine not_finite_app _ (x := X 0) (y := X 1) (e := (0, 1)) rfl ?_ ?_ g ?_ ?_ ?_
  · intro s
    obtain ⟨t, ht⟩ := (PlaneMinusOrigin.res_punctured_bijective K _ rfl).2 s
    obtain ⟨p, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (PlaneMinusOrigin.R K)).inv).2 t
    exact ⟨p, ht⟩
  · exact Prod.ext (zero_mul _) ((one_mul _).trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)))
  · simp [g]
  · exact fun h => hX0 (by rw [← hX]; exact h)
  · rintro ⟨p, hp, hp'⟩
    have : IsIntegral (Polynomial K)
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)⁻¹ := by
      refine ⟨p.map ev, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map, ← hX]
      exact hp'
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    refine Polynomial.not_isUnit_X (R := K) (.of_mul_eq_one q ?_)
    apply FaithfulSMul.algebraMap_injective (Polynomial K) (FractionRing (Polynomial K))
    rw [map_mul, hq, mul_inv_cancel₀ hX0, map_one]

end Plane

end ComplementaryLemmas.PoissonSheaf

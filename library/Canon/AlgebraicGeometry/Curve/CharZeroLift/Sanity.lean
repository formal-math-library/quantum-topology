import Canon.AlgebraicGeometry.Curve.CharZeroLift
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.WittVector.Teichmuller

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

/-- On global sections the special point `Spec k → Spec W(k)` sends the Teichmüller lift `[a]` to
`a`: it is reduction modulo `p`, with no Frobenius twist.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem wittVectorSpecialPoint_teichmuller (a : k) :
    ((Scheme.ΓSpecIso (.of (WittVector p k))).inv ≫ (wittVectorSpecialPoint p k).appTop ≫
      (Scheme.ΓSpecIso (.of k)).hom).hom (WittVector.teichmuller p a) = a := by
  simp only [wittVectorSpecialPoint, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
    ConcreteCategory.hom_ofHom, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

/-- The special point `Spec k → Spec W(k)` is a closed immersion (reduction `W(k) → k` is onto).
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem isClosedImmersion_wittVectorSpecialPoint :
    IsClosedImmersion (wittVectorSpecialPoint p k) :=
  IsClosedImmersion.spec_of_surjective _ fun a =>
    ⟨WittVector.teichmuller p a, by
      simp only [ConcreteCategory.hom_ofHom, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero]⟩

variable [CharP k p]

/-- On global sections the geometric generic point `Spec k′ → Spec W(k)` is injective: it lies over
the generic point of `Spec W(k)`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem injective_wittVectorGeometricGenericPoint :
    Function.Injective ((Scheme.ΓSpecIso (.of (WittVector p k))).inv ≫
      (wittVectorGeometricGenericPoint p k).appTop ≫ (Scheme.ΓSpecIso _).hom).hom := by
  simp only [wittVectorGeometricGenericPoint, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
    CommRingCat.hom_ofHom]
  rw [IsScalarTower.algebraMap_eq (WittVector p k) (FractionRing (WittVector p k))
    (AlgebraicClosure (FractionRing (WittVector p k))), RingHom.coe_comp]
  exact (algebraMap (FractionRing (WittVector p k))
    (AlgebraicClosure (FractionRing (WittVector p k)))).injective.comp
      (IsFractionRing.injective _ _)

/-- The geometric generic point `Spec k′ → Spec W(k)` lies in characteristic zero: `p` does not
vanish on global sections of `Spec k′`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem wittVectorGeometricGenericPoint_p_ne_zero :
    ((Scheme.ΓSpecIso (.of (WittVector p k))).inv ≫
      (wittVectorGeometricGenericPoint p k).appTop ≫ (Scheme.ΓSpecIso _).hom).hom
        (p : WittVector p k) ≠ 0 := by
  rw [← map_zero ((Scheme.ΓSpecIso (.of (WittVector p k))).inv ≫
      (wittVectorGeometricGenericPoint p k).appTop ≫ (Scheme.ΓSpecIso _).hom).hom]
  exact (injective_wittVectorGeometricGenericPoint p k).ne (WittVector.p_nonzero p k)

variable {p k} {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

omit [CharP k p] in
/-- The structure morphism of `X` is that of the special fibre of any lift, transported along the
identification `X_R ×_{W(k)} Spec k ≅ X`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.eq_specialFibreIso_inv_comp (L : f.CharZeroLift p) :
    f = L.specialFibreIso.inv ≫ pullback.snd L.hom (wittVectorSpecialPoint p k) := by
  rw [← L.specialFibreIso_hom_comp, Iso.inv_hom_id_assoc]

omit [CharP k p] in
/-- A scheme over `k` that has a lift to `W(k)` is proper over `k`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.isProper (L : f.CharZeroLift p) : IsProper f := by
  have := L.isProper_hom
  rw [L.eq_specialFibreIso_inv_comp]
  infer_instance

omit [CharP k p] in
/-- A scheme over `k` that has a lift to `W(k)` is smooth of relative dimension `1` over `k`: it
is a smooth curve.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.smoothOfRelativeDimension (L : f.CharZeroLift p) :
    SmoothOfRelativeDimension 1 f := by
  have : SmoothOfRelativeDimension 1 (pullback.snd L.hom (wittVectorSpecialPoint p k)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback _ _) L.smoothOfRelativeDimension_hom
  rw [L.eq_specialFibreIso_inv_comp]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)

/-- The curve `X′` is proper over `k′`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.isProper_geometricGenericFibre (L : f.CharZeroLift p) :
    IsProper L.geometricGenericFibre.hom := by
  have := L.isProper_hom
  dsimp [Scheme.Hom.CharZeroLift.geometricGenericFibre]
  infer_instance

/-- The curve `X′` is smooth of relative dimension `1` over `k′`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.smoothOfRelativeDimension_geometricGenericFibre
    (L : f.CharZeroLift p) : SmoothOfRelativeDimension 1 L.geometricGenericFibre.hom := by
  dsimp [Scheme.Hom.CharZeroLift.geometricGenericFibre]
  exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
    (IsPullback.of_hasPullback _ _) L.smoothOfRelativeDimension_hom

/-- The curve `X′` lies in characteristic zero: `p` is invertible in its ring of global functions.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.isUnit_p_geometricGenericFibre (L : f.CharZeroLift p) :
    IsUnit (p : Γ(L.geometricGenericFibre.left, ⊤)) := by
  have h := wittVectorGeometricGenericPoint_p_ne_zero p k
  rw [map_natCast] at h
  have h1 := ((isUnit_iff_ne_zero.mpr h).map (Scheme.ΓSpecIso _).inv.hom).map
    L.geometricGenericFibre.hom.appTop.hom
  simpa only [map_natCast] using h1

omit [CharP k p] in
/-- The empty lift of an empty scheme `X` over `k`: `X_R = ∅` over `W(k)`, whose special fibre is
empty, hence isomorphic to `X` over `k`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
noncomputable def Scheme.Hom.CharZeroLift.ofIsEmpty (p : ℕ) [Fact p.Prime] [IsEmpty X]
    (f : X ⟶ Spec (.of k)) : f.CharZeroLift p := by
  have : IsEmpty (pullback (C := Scheme.{u})
      (Scheme.emptyTo (Spec (.of (WittVector p k)))) (wittVectorSpecialPoint p k)) :=
    ⟨fun x => isEmptyElim
      ((pullback.fst (C := Scheme.{u}) (Scheme.emptyTo _) (wittVectorSpecialPoint p k)).base x)⟩
  exact
  { total := ∅
    hom := Scheme.emptyTo _
    isProper_hom := inferInstance
    smoothOfRelativeDimension_hom := ⟨fun x => isEmptyElim x⟩
    specialFibreIso := isInitialOfIsEmpty.uniqueUpToIso isInitialOfIsEmpty
    specialFibreIso_hom_comp := isInitialOfIsEmpty.hom_ext _ _ }

omit [CharP k p] in
/-- Degenerate case: an empty scheme over `k` has a lift to `W(k)` (the empty one).
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.nonempty_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    Nonempty (f.CharZeroLift p) :=
  ⟨ofIsEmpty p f⟩

/-- Degenerate case: for the empty lift of an empty `X`, the curve `X′` is empty.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.isEmpty_geometricGenericFibre_ofIsEmpty [IsEmpty X]
    (f : X ⟶ Spec (.of k)) : IsEmpty (ofIsEmpty p f).geometricGenericFibre.left := by
  have : IsEmpty (ofIsEmpty p f).total := (inferInstance : IsEmpty (∅ : Scheme.{u}))
  exact ⟨fun x => isEmptyElim ((pullback.fst (C := Scheme.{u}) (ofIsEmpty p f).hom
    (wittVectorGeometricGenericPoint p k)).base x)⟩

omit [CharP k p] in
/-- Dimension-0 exclusion: the point `𝟙 (Spec k)` has no lift to `W(k)`, since a lift would make
`Spec k` smooth of relative dimension `1` over `k`, while `Ω_{k/k} = 0`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
theorem Scheme.Hom.CharZeroLift.isEmpty_id :
    IsEmpty (Scheme.Hom.CharZeroLift p (𝟙 (Spec (.of k)))) := by
  refine ⟨fun L => ?_⟩
  have h := L.smoothOfRelativeDimension
  rw [← Spec.map_id, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)] at h
  obtain ⟨s, hs, hP⟩ := h
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ s, t ≠ 0 := by
    by_contra! H
    have h1 : Ideal.span s ≤ ⊥ := Ideal.span_le.mpr fun x hx => by simp [H x hx]
    rw [hs] at h1
    exact top_ne_bot (le_bot_iff.mp h1)
  have h2 := hP t ht
  simp only [CommRingCat.hom_id, RingHom.comp_id,
    RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at h2
  let e := IsLocalization.atUnit k (Localization.Away t) t (isUnit_iff_ne_zero.mpr ht0)
  have : Nontrivial (Localization.Away t) := e.symm.toEquiv.nontrivial
  have hsurj : Function.Surjective (algebraMap k (Localization.Away t)) := fun y =>
    ⟨e.symm y, by simpa using (e.commutes (e.symm y)).symm⟩
  have := KaehlerDifferential.subsingleton_of_surjective _ _ hsurj
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := k) (S := Localization.Away t) 1
  simp at hr

end AlgebraicGeometry

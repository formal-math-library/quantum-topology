/-
Ideal points of a curve as the points of its smooth projective model outside the normalisation.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineOpen

/-!
# Ideal points in the smooth projective model

Let `C` be an irreducible affine curve over an algebraically closed field, `O` the integral
closure of its coordinate ring in its function field, and `X` a smooth projective curve that
contains the normalisation `Spec O` as an open subscheme. The closed points of `X` are the places
of the function field of `C`, and the ideal points are those outside the normalisation.

## Main results

* `Checks.IdealPointModel.exists_equiv_isIdealPoint_iff`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet ClassicalLanglands.CurveBridge

namespace Checks.IdealPointModel

variable {k : Type u} [Field k]

section Places

variable {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- An isomorphism of fields over `k` carries places to places. -/
def placeMap (e : K ≃ₐ[k] L) (P : Place k K) : Place k L where
  ring := P.ring.comap (e.symm : L →+* K)
  algebraMap_mem c := by
    rw [ValuationSubring.mem_comap]
    simpa using P.algebraMap_mem c
  isDiscreteValuationRing :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (show P.ring ≃+* P.ring.comap (e.symm : L →+* K) from
        { toFun a := ⟨e a, by rw [ValuationSubring.mem_comap]; simp⟩
          invFun b := ⟨e.symm b, b.2⟩
          left_inv a := by simp
          right_inv b := by simp
          map_mul' a b := Subtype.ext (map_mul e _ _)
          map_add' a b := Subtype.ext (map_add e _ _) })

/-- The ring of the image of a place. -/
theorem apply_mem_placeMap_ring_iff (e : K ≃ₐ[k] L) (P : Place k K) (z : K) :
    e z ∈ (placeMap e P).ring ↔ z ∈ P.ring := by
  change (e.symm : L →+* K) (e z) ∈ P.ring ↔ _
  simp

/-- The places of isomorphic fields over `k` correspond. -/
theorem placeMap_bijective (e : K ≃ₐ[k] L) : Function.Bijective (placeMap e) := by
  refine ⟨fun P Q h => place_ext ?_, fun P => ⟨placeMap e.symm P, place_ext ?_⟩⟩
  · ext z
    rw [← apply_mem_placeMap_ring_iff e, h, apply_mem_placeMap_ring_iff]
  · ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [apply_mem_placeMap_ring_iff, ← apply_mem_placeMap_ring_iff e.symm, e.symm_apply_apply]

end Places

variable {O : Type u} [CommRing O] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (j : Spec (.of O) ⟶ X) [IsOpenImmersion j]

/-- The functions regular on an open subscheme `Spec O` are the elements of `O`. -/
noncomputable def sectionsEquiv : Γ(X, j ''ᵁ ⊤) ≃+* O :=
  (j.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv

/-- The constants in `O`. -/
theorem sectionsEquiv_constants [Algebra k O]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k O))) (c : k) :
    sectionsEquiv j (constants f (j ''ᵁ ⊤) c) = algebraMap k O c := by
  have h : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE le_top : (j ''ᵁ ⊤) ⟶ ⊤).op ≫ (j.appIso ⊤).hom ≫
        (Scheme.ΓSpecIso (.of O)).hom = CommRingCat.ofHom (algebraMap k O) := by
    rw [Iso.inv_comp_eq]
    have h1 : X.presheaf.map (homOfLE le_top : (j ''ᵁ ⊤) ⟶ ⊤).op ≫ (j.appIso ⊤).hom =
        j.appTop := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
      exact (congrArg (j.app ⊤ ≫ ·) ((Spec (.of O)).presheaf.map_id _)).trans (Category.comp_id _)
    rw [reassoc_of% h1, ← Scheme.Hom.comp_appTop_assoc, hj, Scheme.ΓSpecIso_naturality]
  exact congr($h c)

/-- An open subscheme `Spec O` has a point. -/
instance nonempty_image_top [Nontrivial O] : Nonempty (j ''ᵁ ⊤ : X.Opens) :=
  have ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum O))
  ⟨⟨j x, x, trivial, rfl⟩⟩

variable [IsDomain O] [AlgebraicGeometry.IsIntegral X]

/-- The field of rational functions of `X` is the field of fractions of `O`. -/
theorem exists_algEquiv {K : Type u} [Field K] [Algebra k K] [Algebra O K] [IsFractionRing O K]
    [Algebra k O] [IsScalarTower k O K]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k O))) :
    letI := functionFieldAlgebra f
    ∃ e : X.functionField ≃ₐ[k] K, ∀ s : Γ(X, j ''ᵁ ⊤),
      e (X.germToFunctionField (j ''ᵁ ⊤) s) = algebraMap O K (sectionsEquiv j s) := by
  let _ := functionFieldAlgebra f
  have := functionField_isFractionRing_of_isAffineOpen X (j ''ᵁ ⊤)
    ((isAffineOpen_top _).image_of_isOpenImmersion j)
  have h (s : Γ(X, j ''ᵁ ⊤)) := IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := X.functionField) (L := K) (sectionsEquiv j) s
  refine ⟨AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv (sectionsEquiv j))
    fun c => ?_, h⟩
  rw [← germToFunctionField_constants f (j ''ᵁ ⊤) c]
  refine (h _).trans ?_
  rw [sectionsEquiv_constants f j hj, ← IsScalarTower.algebraMap_apply]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f]

/-- A closed point of `X` lies in the open subscheme `Spec O` exactly when every element of `O`
is regular at it. -/
theorem mem_range_iff (x : closedPoints X) :
    letI := functionFieldAlgebra f
    (x : X) ∈ Set.range j ↔ ∀ s : Γ(X, j ''ᵁ ⊤),
      X.germToFunctionField (j ''ᵁ ⊤) s ∈ (toPlace f x).ring := by
  let _ := functionFieldAlgebra f
  have hU : IsAffineOpen (j ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion j
  have hr : (x : X) ∈ Set.range j ↔ (x : X) ∈ j ''ᵁ ⊤ := by
    rw [← SetLike.mem_coe]
    simp
  rw [hr]
  constructor
  · exact fun hx s => (range_germToFunctionField_eq_regularOn f hU _).1 ⟨s, rfl⟩ _ ⟨x, hx, rfl⟩
  · intro h
    by_contra hx
    obtain ⟨g, hg, hgx⟩ := (isAffineSet_placesOn f hU).exists_pole (toPlace f x) fun ⟨y, hy, he⟩ =>
      hx (toPlace_injective f he ▸ hy)
    obtain ⟨s, rfl⟩ := (range_germToFunctionField_eq_regularOn f hU _).2 hg
    exact hgx (h s)

variable {V : Type u} {A : Subalgebra k (V → k)} (C : Curve A) [Algebra k O]
  [Algebra (A ⧸ vanishingIdeal A C.carrier) O] [Algebra O C.functionField]
  [IsScalarTower k O C.functionField]
  [IsScalarTower (A ⧸ vanishingIdeal A C.carrier) O C.functionField]
  [IsIntegralClosure O (A ⧸ vanishingIdeal A C.carrier) C.functionField]

/-- **The ideal points of a curve are the points of its smooth projective model outside the
normalisation.** Let `O` be the integral closure of the coordinate ring of a curve `C` in its
function field, and `j` an open immersion over `k` of the normalisation `Spec O` into a smooth
projective curve `X`. Through the identification `e` of the function fields that `j` gives, the
closed points of `X` are the places of the function field of `C`, each with its local ring, and
the ideal points of `C` are the closed points outside the image of `j`. -/
theorem exists_equiv_isIdealPoint_iff
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k O))) :
    ∃ (e : X.functionField ≃+* C.functionField) (p : closedPoints X ≃ Place k C.functionField),
      (∀ s : Γ(X, j ''ᵁ ⊤), e (X.germToFunctionField (j ''ᵁ ⊤) s) =
        algebraMap O C.functionField (sectionsEquiv j s)) ∧
      (∀ x z, e z ∈ (p x).ring ↔
        z ∈ (algebraMap (X.presheaf.stalk x.1) X.functionField).range) ∧
      ∀ x, C.IsIdealPoint (p x) ↔ (x : X) ∉ Set.range j := by
  let _ := functionFieldAlgebra f
  have hfr : IsFractionRing O C.functionField :=
    have : Algebra.IsAlgebraic (A ⧸ vanishingIdeal A C.carrier) C.functionField :=
      IsFractionRing.comap_isAlgebraic_iff.2
        (inferInstance : Algebra.IsAlgebraic C.functionField C.functionField)
    IsIntegralClosure.isFractionRing_of_algebraic (A ⧸ vanishingIdeal A C.carrier) O fun x hx =>
      (map_eq_zero_iff _ (IsFractionRing.injective _ C.functionField)).1 hx
  obtain ⟨e, he⟩ := exists_algEquiv f j (K := C.functionField) hj
  refine ⟨e.toRingEquiv, (placeEquiv f).trans (Equiv.ofBijective _ (placeMap_bijective e)), he,
    fun x z => apply_mem_placeMap_ring_iff e _ z, fun x => ?_⟩
  rw [mem_range_iff f j x, ← not_iff_not, not_not]
  have hmem (o : O) : algebraMap O C.functionField o ∈ (placeMap e (toPlace f x)).ring ↔
      X.germToFunctionField (j ''ᵁ ⊤) ((sectionsEquiv j).symm o) ∈ (toPlace f x).ring := by
    rw [← apply_mem_placeMap_ring_iff e, he, RingEquiv.apply_symm_apply]
  have hres (a : A) : C.restrict a = algebraMap O C.functionField
      (algebraMap (A ⧸ vanishingIdeal A C.carrier) O (Ideal.Quotient.mk _ a)) :=
    (show C.restrict a = algebraMap (A ⧸ vanishingIdeal A C.carrier) C.functionField
      (Ideal.Quotient.mk _ a) from rfl).trans (IsScalarTower.algebraMap_apply _ O _ _)
  constructor
  · intro h s
    have h' : ∀ a : A, C.restrict a ∈ (placeMap e (toPlace f x)).ring := fun a =>
      by_contra fun ha => h ⟨a, ha⟩
    obtain ⟨o, rfl⟩ := (sectionsEquiv j).symm.surjective s
    rw [← hmem]
    obtain ⟨q, hq, hqo⟩ : IsIntegral (A ⧸ vanishingIdeal A C.carrier)
        (algebraMap O C.functionField o) := IsIntegralClosure.isIntegral_iff.2 ⟨o, rfl⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨q.map
      ((algebraMap (A ⧸ vanishingIdeal A C.carrier) C.functionField).codRestrict
        (placeMap e (toPlace f x)).ring.toSubring fun r => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
          exact h' a), hq.map _, by rw [Polynomial.eval₂_map]; exact hqo⟩ :
      IsIntegral (placeMap e (toPlace f x)).ring (algebraMap O C.functionField o))
    exact hy ▸ y.2
  · rintro h ⟨a, ha⟩
    rw [hres] at ha
    exact ha ((hmem _).2 (h _))

end Checks.IdealPointModel

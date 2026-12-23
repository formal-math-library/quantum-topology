/-
Tests for `AlgebraicGeometry.IsPrevariety`.
-/
import Canon.AlgebraicGeometry.Variety.Nonsingular
import Canon.Lemmas.AlgebraicGeometry.GeometricallyReducedExamples
import Canon.Lemmas.AlgebraicGeometry.PlaneMinusOrigin
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-!
# Tests for prevarieties over a field

* Affine prevarieties: `Spec A` is a prevariety over `k` exactly when `A` is a finitely
  generated `k`-algebra such that `A ⊗ kᵃˡ` is reduced, and exactly when `A` is a finitely
  generated `k`-algebra that stays reduced after every extension of the base field.
* Examples: affine space, `Spec k[x₁, …, xₙ]`, two points (a prevariety that is not
  irreducible), and the plane without the origin (a prevariety that is not affine).
* What is not a prevariety: in characteristic `p`, the spectra of `k[T]/(Tᵖ - a)` and of
  `k[X, Y]/(Xᵖ + Yᵖ + a)`, among them the spectrum of the field `𝔽₂(t)[T]/(T² - t)`; the
  spectrum of the polynomial ring in countably many variables; the disjoint union of countably
  many points.
* Properties: a prevariety is quasi-compact and reduced; base change to an extension field and
  quasi-compact open subschemes of prevarieties are prevarieties; a scheme over `k` is a
  prevariety exactly when finitely many affine open prevarieties cover it.
-/

namespace AlgebraicGeometry.IsPrevariety.Sanity

universe u

open CategoryTheory Limits TensorProduct FieldExamples

variable {k : Type u} [Field k]

/-! ### The affine prevarieties -/

/-- `Spec A` is a prevariety over `k` exactly when `A` is a finitely generated `k`-algebra that
stays reduced after every extension of the base field. -/
theorem spec_iff_forall_isReduced (A : Type u) [CommRing A] [Algebra k A] :
    IsPrevariety (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      Algebra.FiniteType k A ∧
        ∀ (K : Type u) [Field K] [Algebra k K], _root_.IsReduced (K ⊗[k] A) := by
  have hft := locallyOfFiniteType_Spec_map_iff (k := k) A
  constructor
  · intro h
    exact ⟨hft.mp h.toLocallyOfFiniteType,
      (geometricallyReduced_Spec_map_iff A).mp h.toGeometricallyReduced⟩
  · rintro ⟨h1, h2⟩
    exact { toLocallyOfFiniteType := hft.mpr h1
            toQuasiCompact := inferInstance
            toGeometricallyReduced := (geometricallyReduced_Spec_map_iff A).mpr h2 }

/-- `Spec A` is a prevariety over `k` exactly when `A` is a finitely generated `k`-algebra such
that `A ⊗ kᵃˡ` is reduced, for an algebraic closure `kᵃˡ` of `k`. -/
theorem spec_iff (A : Type u) [CommRing A] [Algebra k A] :
    IsPrevariety (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      Algebra.FiniteType k A ∧ Algebra.IsGeometricallyReduced k A := by
  rw [spec_iff_forall_isReduced]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (Algebra.isGeometricallyReduced_field_iff k A).mpr (h2 (AlgebraicClosure k))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun K _ _ => isReduced_tensorProduct_of_isGeometricallyReduced A K⟩

/-! ### Examples -/

/-- Affine `n`-space over `k` is a prevariety. -/
theorem affineSpace (n : Type u) [Finite n] :
    IsPrevariety (𝔸(n; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) :=
  { }

/-- `Spec k[x₁, …, xₙ]` is a prevariety over `k`. -/
theorem spec_mvPolynomial (n : ℕ) :
    IsPrevariety (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))) :=
  (spec_iff_forall_isReduced _).mpr
    ⟨inferInstance, fun K _ _ => isReduced_tensorProduct_mvPolynomial _ K⟩

/-- Two points form a prevariety: a prevariety need not be irreducible. -/
theorem twoPoints : IsPrevariety (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) :=
  (spec_iff_forall_isReduced _).mpr ⟨inferInstance, fun K _ _ => isReduced_tensorProduct_prod K⟩

/-- The plane without the origin is a prevariety over `k`, and it is not affine. -/
theorem planeMinusOrigin :
    IsPrevariety ((PlaneMinusOrigin.punctured k).ι ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))) ∧
      ¬ IsAffine (PlaneMinusOrigin.punctured k : Scheme) := by
  refine ⟨?_, PlaneMinusOrigin.not_isAffine_punctured k⟩
  have h := spec_mvPolynomial (k := k) 2
  have : CompactSpace (PlaneMinusOrigin.punctured k : Scheme) :=
    isCompact_iff_compactSpace.mp
      ((PrimeSpectrum.isCompact_basicOpen _).union (PrimeSpectrum.isCompact_basicOpen _))
  exact { toLocallyOfFiniteType := inferInstance
          toQuasiCompact := (quasiCompact_iff_compactSpace _).mpr this
          toGeometricallyReduced := geometricallyReduced_comp_of_isOpenImmersion _ _ }

/-! ### What is not a prevariety -/

open Polynomial in
/-- In characteristic `p`, `Spec k[T]/(Tᵖ - a)` is not a prevariety over `k`. -/
theorem not_adjoinRoot (p : ℕ) [Fact p.Prime] [CharP k p] (a : k) :
    ¬ IsPrevariety (Spec.map (CommRingCat.ofHom
      (algebraMap k (AdjoinRoot (X ^ p - C a : k[X]))))) := fun h =>
  not_isReduced_tensorProduct_adjoinRoot p a (AlgebraicClosure k)
    (((spec_iff_forall_isReduced _).mp h).2 (AlgebraicClosure k))

open MvPolynomial in
/-- In characteristic `p`, `Spec k[X, Y]/(Xᵖ + Yᵖ + a)` is not a prevariety over `k`. -/
theorem not_quotient (p : ℕ) [Fact p.Prime] [CharP k p] (a : k) :
    ¬ IsPrevariety (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k ⧸
      Ideal.span {(X 0 ^ p + X 1 ^ p + C a : MvPolynomial (Fin 2) k)})))) := fun h =>
  not_isReduced_tensorProduct_quotient p a (AlgebraicClosure k)
    (((spec_iff_forall_isReduced _).mp h).2 (AlgebraicClosure k))

open Polynomial in
/-- Over the field `𝔽₂(t)`, the ring `𝔽₂(t)[T]/(T² - t)` is a field. -/
theorem isField_sqrt :
    IsField (AdjoinRoot (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X])) :=
  have : Fact (Irreducible (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X])) :=
    ⟨irreducible_X_sq_sub_C_X (ZMod 2)⟩
  Field.toIsField _

open Polynomial in
/-- The point `Spec 𝔽₂(t)[T]/(T² - t)` is not a prevariety over `𝔽₂(t)`, although it is the
spectrum of a field that is finite over `𝔽₂(t)`. -/
theorem not_sqrt :
    ¬ IsPrevariety (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc (ZMod 2))
      (AdjoinRoot (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 2))[X]))))) :=
  not_adjoinRoot 2 RatFunc.X

/-- The spectrum of the polynomial ring in countably many variables is not a prevariety. -/
theorem not_mvPolynomial_nat :
    ¬ IsPrevariety (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial ℕ k)))) := fun h =>
  not_finiteType_mvPolynomial_nat k ((spec_iff _).mp h).1

/-- The disjoint union of countably many points is not a prevariety. -/
theorem not_countablePoints :
    ¬ IsPrevariety (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec (CommRingCat.of k))) := fun h =>
  not_compactSpace_sigma_Spec k ((quasiCompact_iff_compactSpace _).mp h.toQuasiCompact)

/-! ### Properties -/

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- A prevariety is quasi-compact. -/
theorem compactSpace [IsPrevariety f] : CompactSpace X :=
  (quasiCompact_iff_compactSpace f).mp inferInstance

/-- A prevariety is reduced. -/
theorem isReduced [IsPrevariety f] : IsReduced X :=
  self_of_isIntegral_of_geometrically
    (GeometricallyReduced.geometrically_isReduced (f := f))

/-- The base change of a prevariety to an extension field is a prevariety. -/
theorem baseChange [IsPrevariety f] (K : Type u) [Field K] [Algebra k K] :
    IsPrevariety (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  { }

/-- A quasi-compact open subscheme of a prevariety is a prevariety. -/
theorem opens [IsPrevariety f] (U : X.Opens) (hU : IsCompact (U : Set X)) :
    IsPrevariety (U.ι ≫ f) :=
  have : CompactSpace (U : Scheme) := isCompact_iff_compactSpace.mp hU
  { toLocallyOfFiniteType := inferInstance
    toQuasiCompact := (quasiCompact_iff_compactSpace _).mpr this
    toGeometricallyReduced := geometricallyReduced_comp_of_isOpenImmersion _ _ }

/-- A scheme over `k` is a prevariety exactly when finitely many affine open subschemes that are
prevarieties cover it. -/
theorem iff_exists_finite_affine_cover :
    IsPrevariety f ↔ ∃ s : Set X.affineOpens, s.Finite ∧ (⨆ U ∈ s, (U : X.Opens)) = ⊤ ∧
      ∀ U ∈ s, IsPrevariety ((U : X.Opens).ι ≫ f) := by
  constructor
  · intro h
    have := compactSpace f
    have hc : IsCompact ((⊤ : X.Opens) : Set X) := by
      rw [TopologicalSpace.Opens.coe_top]; exact isCompact_univ
    obtain ⟨s, hs, hs'⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hc
    exact ⟨s, hs, hs'.symm, fun U _ => opens f U U.2.isCompact⟩
  · rintro ⟨s, hs, hs', h⟩
    have hcov : (⨆ U : s, ((U : X.affineOpens) : X.Opens)) = ⊤ := by rw [← hs', iSup_subtype]
    exact { toLocallyOfFiniteType := by
              refine (@IsZariskiLocalAtSource.iff_of_iSup_eq_top @LocallyOfFiniteType.{u}
                HasRingHomProperty.instIsZariskiLocalAtSource _ _ _ _ _ hcov).mpr fun U => ?_
              exact (h U U.2).toLocallyOfFiniteType
            toQuasiCompact := by
              refine (quasiCompact_iff_compactSpace f).mpr (isCompact_univ_iff.mp ?_)
              have hc : IsCompact ((⊤ : X.Opens) : Set X) :=
                isCompact_iff_finite_and_eq_biUnion_affineOpens.mpr ⟨s, hs, hs'.symm⟩
              rwa [TopologicalSpace.Opens.coe_top] at hc
            toGeometricallyReduced := by
              refine geometricallyReduced_of_openCover f
                (X.openCoverOfIsOpenCover _ (TopologicalSpace.IsOpenCover.mk hcov))
                fun U : s => (h U U.2).toGeometricallyReduced }

end AlgebraicGeometry.IsPrevariety.Sanity

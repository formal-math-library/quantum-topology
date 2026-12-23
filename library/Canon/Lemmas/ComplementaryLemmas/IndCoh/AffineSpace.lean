import Canon.AlgebraicGeometry.IndCoh.Singularities
import Canon.Lemmas.ComplementaryLemmas.IndCoh.Skyscraper
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.FiniteMaps
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Cohomological operators of affine space

Affine space has no equations, so its stack of singularities is affine space itself. Its functions
act on the derived category of modules over the polynomial ring by multiplication. The graded
endomorphisms of a compact complex are finite over them, and on the line the skyscraper at the
origin is compact, with the origin as its singular support.

## Main definitions

* `ComplementaryLemmas.AffineSpace.coordinates`: functions on the stack of singularities are polynomials.
* `ComplementaryLemmas.AffineSpace.multiplication`: the action of functions on the derived category.
* `ComplementaryLemmas.AffineSpace.endModule`: their action on graded endomorphisms.
* `ComplementaryLemmas.AffineSpace.skyscraper`, `ComplementaryLemmas.AffineSpace.origin`.

## Main results

* `ComplementaryLemmas.AffineSpace.finite_endModule`
* `ComplementaryLemmas.AffineSpace.isCompact_skyscraper`, `ComplementaryLemmas.AffineSpace.not_isZero_skyscraper`
* `ComplementaryLemmas.AffineSpace.support_gradedEnd_skyscraper`
-/

universe w u

open CategoryTheory Limits MvPolynomial DirectSum AlgebraicGeometry.QuasiSmooth

noncomputable section

namespace ComplementaryLemmas.AffineSpace

variable {k : Type u} [CommRing k] {σ τ : Type u} [Fintype τ] [IsEmpty τ]
  (f : τ → MvPolynomial σ k)

/-- The functions on the stack of singularities of affine space are the polynomials. -/
def coordinates : SingRing f →+* MvPolynomial σ k :=
  Ideal.Quotient.lift _ (aeval (R := k) (Sum.elim X isEmptyElim)).toRingHom fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ ha
    rintro _ (⟨j, -⟩ | ⟨i, rfl⟩)
    · exact isEmptyElim j
    · simp

theorem coordinates_rename (a : MvPolynomial σ k) :
    coordinates f (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl a)) = a := by
  change aeval (Sum.elim X isEmptyElim) (rename Sum.inl a) = a
  rw [aeval_rename]
  exact aeval_X_left_apply a

theorem coordinates_surjective : Function.Surjective (coordinates f) := fun a =>
  ⟨_, coordinates_rename f a⟩

variable [HasDerivedCategory.{w} (ModuleCat.{u} (MvPolynomial σ k))]

/-- A polynomial acts on complexes of modules by multiplication. -/
def multiplication (a : MvPolynomial σ k) :
    𝟭 (DerivedCategory (ModuleCat.{u} (MvPolynomial σ k))) ⟶ 𝟭 _ where
  app X := a • 𝟙 X

/-- Multiplication commutes with the shift. -/
theorem multiplication_app_shift (a : MvPolynomial σ k)
    (X : DerivedCategory (ModuleCat.{u} (MvPolynomial σ k))) (n : ℤ) :
    (multiplication a).app (X⟦n⟧) = ((multiplication a).app X)⟦n⟧' := by
  simp [multiplication]

/-- The functions on the stack of singularities act on graded endomorphisms by multiplication. -/
abbrev endModule (M : DerivedCategory (ModuleCat.{u} (MvPolynomial σ k))) :
    Module (SingRing f) (GradedEnd M) :=
  Module.compHom _ (coordinates f)

/-- The action on graded endomorphisms is composition with multiplication. -/
theorem endModule_smul (M : DerivedCategory (ModuleCat.{u} (MvPolynomial σ k)))
    (a : MvPolynomial σ k) (n : ℤ) (φ : ShiftedHom M M n) :
    letI := endModule f M
    algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (rename Sum.inl a) •
        DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ =
      DirectSum.of (fun n : ℤ => ShiftedHom M M n) n (φ ≫ (multiplication a).app (M⟦n⟧)) := by
  change coordinates f (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl a)) •
      DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ = _
  rw [coordinates_rename]
  simp [← lof_eq_of (MvPolynomial σ k), multiplication]

/-- **The graded endomorphisms of a compact complex** are finite over the functions on the stack of
singularities. -/
theorem finite_endModule [IsNoetherianRing k] [Finite σ]
    {M : DerivedCategory (ModuleCat.{u} (MvPolynomial σ k))} (hM : PDG.IsCompact.{u} M) :
    letI := endModule f M
    Module.Finite (SingRing f) (GradedEnd M) := by
  let := endModule f M
  let : Algebra (SingRing f) (MvPolynomial σ k) := (coordinates f).toAlgebra
  have : IsScalarTower (SingRing f) (MvPolynomial σ k) (GradedEnd M) :=
    ⟨fun r a m => mul_smul (coordinates f r) a m⟩
  have : Module.Finite (SingRing f) (MvPolynomial σ k) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) (coordinates_surjective f)
  have hM' := factorsFiniteSums_of_isCompact hM
  have := finite_directSum_shiftedHom hM' hM'
  exact Module.Finite.trans (MvPolynomial σ k) (GradedEnd M)

section Line

variable {k : Type u} [Field k] {τ : Type u} [Fintype τ] [IsEmpty τ]
  (f : τ → MvPolynomial PUnit.{u + 1} k)
  [HasDerivedCategory.{w} (ModuleCat.{u} (MvPolynomial PUnit.{u + 1} k))]

variable (k) in
/-- The skyscraper sheaf at the origin of the line. -/
def skyscraper : DerivedCategory (ModuleCat.{u} (MvPolynomial PUnit.{u + 1} k)) :=
  (DerivedCategory.singleFunctor _ 0).obj
    (ModuleCat.of _ (MvPolynomial PUnit.{u + 1} k ⧸ Ideal.span {X (R := k) PUnit.unit}))

/-- The skyscraper sheaf is coherent. -/
theorem isCompact_skyscraper : PDG.IsCompact.{u} (skyscraper k) :=
  isCompact_single_quotient_span_singleton (mem_nonZeroDivisors_of_ne_zero (X_ne_zero _))

omit [HasDerivedCategory.{w} (ModuleCat.{u} (MvPolynomial PUnit.{u + 1} k))] in
variable (k) in
/-- The functions that vanish at the origin of the line form a maximal ideal. -/
theorem isMaximal_span_X : (Ideal.span {X (R := k) PUnit.unit} :
    Ideal (MvPolynomial PUnit.{u + 1} k)).IsMaximal := by
  have h : Ideal.span {X PUnit.unit} =
      RingHom.ker (constantCoeff (R := k) (σ := PUnit.{u + 1})) := by
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (constantCoeff_X _ _)) fun p hp => ?_
    rw [← Set.image_singleton, mem_ideal_span_X_image]
    intro m hm
    refine ⟨PUnit.unit, rfl, fun h0 => mem_support_iff.1 hm ?_⟩
    rwa [show m = 0 from Finsupp.ext fun _ => h0]
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a, constantCoeff_C _ a⟩

/-- The skyscraper sheaf is not zero. -/
theorem not_isZero_skyscraper : ¬ IsZero (skyscraper k) := fun h =>
  (isMaximal_span_X k).ne_top (Ideal.Quotient.subsingleton_iff.1
    (ModuleCat.subsingleton_of_isZero (isZero_of_isZero_single h)))

/-- The origin of the line, as a point of its stack of singularities. -/
def origin : PrimeSpectrum (SingRing f) :=
  (⟨Ideal.span {X PUnit.unit}, (isMaximal_span_X k).isPrime⟩ :
    PrimeSpectrum (MvPolynomial PUnit.{u + 1} k)).comap (coordinates f)

/-- **The singular support of the skyscraper** at the origin is the origin. -/
theorem support_gradedEnd_skyscraper :
    letI := endModule f (skyscraper k)
    Module.support (SingRing f) (GradedEnd (skyscraper k)) = {origin f} := by
  let := endModule f (skyscraper k)
  have hmax := isMaximal_span_X k
  have : ((Ideal.span {X PUnit.unit}).comap (coordinates f)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (coordinates_surjective f)
  have h0 : 𝟙 (skyscraper k) ≠ 0 := fun h => not_isZero_skyscraper ((IsZero.iff_id_eq_zero _).2 h)
  have : Nontrivial (GradedEnd (skyscraper k)) := by
    refine nontrivial_of_ne (DirectSum.of (fun n : ℤ => ShiftedHom (skyscraper k) (skyscraper k) n)
      0 (ShiftedHom.mk₀ 0 rfl (𝟙 _))) 0 fun h => h0 ?_
    exact (ShiftedHom.homEquiv (0 : ℤ) rfl).injective
      ((DirectSum.of_injective 0 (h.trans (map_zero _).symm)).trans (ShiftedHom.mk₀_zero ..).symm)
  refine support_eq_singleton ((Ideal.span {X PUnit.unit}).comap (coordinates f)) fun a ha x => ?_
  change coordinates f a • x = 0
  induction x using DirectSum.induction_on with
  | zero => exact smul_zero _
  | of n φ =>
    have hφ : coordinates f a • φ = 0 := smul_single_hom_eq_zero (fun m => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right m _ ha)) φ
    rw [← lof_eq_of (MvPolynomial PUnit.{u + 1} k), ← map_smul, hφ, map_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

end Line

end ComplementaryLemmas.AffineSpace

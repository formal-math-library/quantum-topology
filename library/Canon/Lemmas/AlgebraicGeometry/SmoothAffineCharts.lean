/-
A reduced closed subscheme is smooth over `ℂ` exactly when its points are a submanifold in charts.
-/
import Canon.Lemmas.AlgebraicGeometry.SmoothReducedSubscheme
import Canon.Lemmas.Checks.SmoothPoints.SmoothAlgebra

/-!
# Smooth closed subschemes and submanifolds

Let `X` be a scheme over `ℂ` with charts that are affine spaces.  A reduced closed subscheme of `X`
is smooth over `ℂ` exactly when its complex points are, in each chart, a complex submanifold.

## Main results

* `AlgebraicGeometry.vanishingIdeal_eq_of_forall_mem_iff`: the ideal of a closed set of an affine
  space is the ideal of its complex points.
* `AlgebraicGeometry.smooth_comp_iff_forall_isSubmanifoldAt`.
-/

open CategoryTheory MvPolynomial FurtherNotions.WeightFiltration

namespace AlgebraicGeometry

/-- A complex point of an affine space, as a point of the spectrum, lies in a closed set exactly when
the equations of the set vanish at it. -/
theorem pointToPoint_mem_zeroLocus_iff {σ : Type*} (I : Ideal (MvPolynomial σ ℂ)) (x : σ → ℂ) :
    pointToPoint (k := ℂ) x ∈ PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ ℂ)) ↔
      x ∈ zeroLocus ℂ I :=
  forall₂_congr fun p _ => mem_vanishingIdeal_singleton_iff x p

variable {σ : Type} [Fintype σ]

/-- The functions that vanish on a closed set of an affine space are those that vanish at its
complex points. -/
theorem vanishingIdeal_eq_of_forall_mem_iff {T : Set (PrimeSpectrum (MvPolynomial σ ℂ))}
    (hT : IsClosed T) {V : Set (σ → ℂ)} (hV : ∀ x, x ∈ V ↔ pointToPoint (k := ℂ) x ∈ T) :
    PrimeSpectrum.vanishingIdeal T = vanishingIdeal ℂ V := by
  obtain ⟨I, -, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal T).1 hT
  have h : V = zeroLocus ℂ I := Set.ext fun x => (hV x).trans (pointToPoint_mem_zeroLocus_iff I x)
  rw [h, vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]

/-- The complex points of a closed set of an affine space are the common zeros of the polynomials
that vanish at all of them. -/
theorem mem_of_forall_eval_eq_zero {T : Set (PrimeSpectrum (MvPolynomial σ ℂ))}
    (hT : IsClosed T) {V : Set (σ → ℂ)} (hV : ∀ x, x ∈ V ↔ pointToPoint (k := ℂ) x ∈ T) (x : σ → ℂ)
    (hx : ∀ p ∈ vanishingIdeal ℂ V, eval x p = 0) : x ∈ V := by
  rw [hV, ← hT.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_eq_of_forall_mem_iff hT hV, pointToPoint_mem_zeroLocus_iff]
  exact hx

/-- **A reduced closed subscheme is smooth over `ℂ` exactly when its complex points form a complex
submanifold** in the charts, when these are affine spaces. -/
theorem smooth_comp_iff_forall_isSubmanifoldAt {X Z : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    [IsReduced Z] (i : Z ⟶ X) [IsClosedImmersion i] {J : Type*} (σ : J → Type) [∀ j, Fintype (σ j)]
    (c : ∀ j, Spec (.of (MvPolynomial (σ j) ℂ)) ⟶ X) [∀ j, IsOpenImmersion (c j)]
    (hf : ∀ j, c j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (σ j) ℂ))))
    (hc : ∀ x, ∃ j, x ∈ Set.range (c j)) (V : ∀ j, Set (σ j → ℂ))
    (hV : ∀ j x, x ∈ V j ↔ c j (pointToPoint (k := ℂ) x) ∈ Set.range i) :
    Smooth (i ≫ f) ↔ ∀ j, ∀ x ∈ V j, IsSubmanifoldAt (V j) x := by
  rw [smooth_comp_iff_forall_smooth_quotient f i _ c hf hc]
  refine forall_congr' fun j => ?_
  have hT : IsClosed (c j ⁻¹' Set.range i) :=
    i.isClosedEmbedding.isClosed_range.preimage (c j).continuous
  refine Iff.trans (Iff.of_eq ?_)
    (Checks.SmoothPoints.smooth_iff_isSubmanifoldAt (mem_of_forall_eval_eq_zero hT (hV j)))
  exact congrArg (fun I : Ideal (MvPolynomial (σ j) ℂ) => Algebra.Smooth ℂ (_ ⧸ I))
    (vanishingIdeal_eq_of_forall_mem_iff hT (hV j))

end AlgebraicGeometry

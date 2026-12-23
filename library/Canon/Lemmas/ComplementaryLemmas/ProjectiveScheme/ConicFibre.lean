/-
The conic `x y = c z²` as a model of its generic fibre.
-/
import Canon.Lemmas.ComplementaryLemmas.ProjectiveScheme.Conic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The charts and the smooth fibres of a degenerating conic

Each point of the conic `x y = c z²` over `R` lies in an open subscheme `∏ tᵢ = c` of an affine
plane, and the conic is smooth over every `R`-algebra in which `c` is invertible.  So over a
discrete valuation ring with uniformiser `c` it is a semistable model of its generic fibre.

## Main statements

* `ComplementaryLemmas.ProjectiveScheme.exists_conic_chart`.
* `ComplementaryLemmas.ProjectiveScheme.smooth_conic`.
-/

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TensorProduct

noncomputable section

universe u

namespace ComplementaryLemmas.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (c : R)

/-- **The conic is covered by open subschemes of the form `∏ tᵢ = c`.** -/
theorem exists_conic_chart (x : scheme (conicIdeal c)) :
    ∃ (s : Finset (Fin 2)) (f : Spec (.of (ProductRing c s)) ⟶ scheme (conicIdeal c)),
      s.Nonempty ∧ IsOpenImmersion f ∧ (∃ y, f y = x) ∧
        f ≫ hom (conicIdeal c) = Spec.map (CommRingCat.ofHom (algebraMap R (ProductRing c s))) := by
  obtain ⟨j, y, hy⟩ := exists_chart _ x
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_chartEquiv c j
  refine ⟨s, Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ chart _ j, hs, inferInstance, ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := (Spec.map e.toRingEquiv.toCommRingCatIso.hom).surjective y
    exact ⟨z, hy⟩
  · rw [Category.assoc, chart_hom, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => e.commutes r))

variable {c} {S : Type u} [CommRing S] [Algebra R S]

/-- The zero locus of `∏ tᵢ - c` is smooth over a ring in which `c` is invertible. -/
theorem smooth_productRing {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    (hc : IsUnit (algebraMap R S c)) : Algebra.Smooth S (S ⊗[R] ProductRing c s) := by
  have : Algebra.FinitePresentation R (ProductRing c s) :=
    Algebra.FinitePresentation.quotient ⟨{_}, by simp; rfl⟩
  refine ⟨Algebra.FormallySmooth.of_comp_surjective fun B _ _ J hJ f => ?_, inferInstance⟩
  let _ : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcB : IsUnit (algebraMap R B c) := hc.map (algebraMap S B)
  let f' : ProductRing c s →ₐ[R] B ⧸ J :=
    (f.restrictScalars R).comp Algebra.TensorProduct.includeRight
  -- lift the coordinates, all but one of them freely
  choose b hb using fun i => Ideal.Quotient.mk_surjective (f' (productCoord c s i))
  obtain ⟨i₀, hi₀⟩ := hs
  have h1 : Ideal.Quotient.mk J (∏ i ∈ s.erase i₀, b i) * f' (productCoord c s i₀) =
      algebraMap R (B ⧸ J) c := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hb i, ← map_prod, ← map_mul,
      Finset.prod_erase_mul _ _ hi₀, prod_productCoord, AlgHom.commutes]
  have h2 : IsUnit (∏ i ∈ s.erase i₀, b i) := by
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I := J) ⟨2, hJ⟩]
    exact isUnit_of_mul_isUnit_left (h1.symm ▸ hcB.map (Ideal.Quotient.mk J))
  obtain ⟨p, hp⟩ := h2
  let t : Fin n → B := Function.update b i₀ (algebraMap R B c * ↑p⁻¹)
  have ht : ∏ i ∈ s, t i = algebraMap R B c := by
    rw [← Finset.prod_erase_mul _ _ hi₀, Finset.prod_congr rfl fun i hi =>
      Function.update_of_ne (Finset.ne_of_mem_erase hi) _ b, ← hp]
    simp [t, mul_comm]
  have ht' : ∀ i, Ideal.Quotient.mk J (t i) = f' (productCoord c s i) := fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [← hp, mul_comm] at h1
      simp only [t, Function.update_self, map_mul]
      rw [show Ideal.Quotient.mk J (algebraMap R B c) = algebraMap R (B ⧸ J) c from rfl, ← h1,
        mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    · simp only [t, Function.update_of_ne hi, hb]
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId S B) (productLift t ht) fun _ _ => .all _ _, ?_⟩
  refine Algebra.TensorProduct.ext (by ext) ?_
  refine product_algHom_ext fun i => ?_
  refine (congrArg (Ideal.Quotient.mk J) ?_).trans (ht' i)
  simp [productLift_productCoord]

/-- **The conic is smooth over a ring in which `c` is invertible.** -/
theorem smooth_conic (hc : IsUnit (algebraMap R S c)) :
    Smooth (pullback.snd (hom (conicIdeal c))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) := by
  choose s f hs hf hx hR using exists_conic_chart c
  let 𝒰 : (scheme (conicIdeal c)).OpenCover := .mkOfCovers _ _ f (fun x => ⟨x, hx x⟩) hf
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u}) (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{u})
    (Scheme.Pullback.openCoverOfLeft 𝒰 _ _) fun x => ?_
  have h1 : Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R (ProductRing c (s x)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) := by
    have h2 : Smooth (Spec.map (CommRingCat.ofHom
        (algebraMap S (S ⊗[R] ProductRing c (s x))))) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2
        (RingHom.smooth_algebraMap.2 (smooth_productRing (hs x) hc))
    rw [← pullbackSymmetry_hom_comp_fst, ← pullbackSpecIso_hom_fst']
    infer_instance
  rw [← hR x] at h1
  have h3 : (Scheme.Pullback.openCoverOfLeft 𝒰 (hom (conicIdeal c))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))).f x ≫ pullback.snd _ _ =
        pullback.snd (f x ≫ hom (conicIdeal c)) _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  exact h3 ▸ h1

end ComplementaryLemmas.ProjectiveScheme

import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.StableAdmissible

/-!
# Admissible twist coordinates over a graph chart

The divisor of a graph chart stays a band divisor in every pushout, so admissible lattices in a
band along it are a closed condition on twist coordinates.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsGraphChart.isBandDivisor_algebraMap`
* `BeilinsonDrinfeldGrassmannian.IsGraphChart.exists_ideal_isAdmissibleTwist`
-/

noncomputable section

universe u

namespace BeilinsonDrinfeldGrassmannian

open HopfAlgebra Polynomial RightComodule
open scoped TensorProduct

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {x : S} {l : List (S →ₐ[R] R)}

/-- The graph polynomial of sections compatible with a change of the base is the image. -/
theorem graphPoly_map_of_forall {R' T : Type u} [CommRing R'] [Algebra R R'] [CommRing T]
    [Algebra R' T] (y : T) (τ : (S →ₐ[R] R) → (T →ₐ[R'] R'))
    (hτ : ∀ s, τ s y = algebraMap R R' (s x)) (l : List (S →ₐ[R] R)) :
    graphPoly y (l.map τ) = (graphPoly x l).map (algebraMap R R') := by
  induction l with
  | nil => simp [graphPoly]
  | cons s l ih =>
    simp only [graphPoly, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hτ]

/-- **The divisor of a graph chart stays a band divisor** in every pushout. -/
theorem IsGraphChart.isBandDivisor_algebraMap (h : IsGraphChart x l) (R' S' : Type u)
    [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R' S'] [Algebra R S'] [Algebra S S']
    [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R R' S S'] :
    IsBandDivisor R' (algebraMap S S' (aeval x (graphPoly x l))) := by
  let e := Algebra.IsPushout.equiv R R' S S'
  have hy : e ((1 : R') ⊗ₜ[R] x) = algebraMap S S' x := by
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  have h' := (h.baseChange R').map_algEquiv e
  rw [List.map_map] at h'
  have key := graphPoly_map_of_forall (x := x) (e ((1 : R') ⊗ₜ[R] x))
    ((fun s => s.comp e.symm.toAlgHom) ∘ baseChangeSection R') (fun s => by simp) l
  have hdiv := h'.isBandDivisor
  rw [key, Polynomial.aeval_map_algebraMap, hy, Polynomial.aeval_algebraMap_apply] at hdiv
  exact hdiv

/-- **On a graph chart, admissible lattices in a band are a closed condition on twist
coordinates.** -/
theorem IsGraphChart.exists_ideal_isAdmissibleTwist {k H : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H} {μ : H →ₗ[k] k} [Algebra k R] [Algebra k S]
    [IsScalarTower k R S] (hμ : IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)
    (h : IsGraphChart x l) (m : ℕ) {κ : Type u} [Fintype κ] {e : κ → S}
    (he : ∀ y, ∃ (b : κ → R) (t : S),
      y = ∑ j, b j • e j + aeval x (graphPoly x l) ^ (2 * m) * t)
    (N : Submodule R (κ × Fin n → R)) [Module.Projective R ((κ × Fin n → R) ⧸ N)] :
    ∃ 𝔞 : Ideal R, ∀ (R' S' K' : Type u) [CommRing R'] [CommRing S'] [CommRing K'] [Algebra R R']
      [Algebra R' S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
      [Algebra.IsPushout R R' S S'] [Algebra k S'] [IsScalarTower k S S'] [Algebra k K']
      [Algebra S' K'] [IsScalarTower k S' K']
      [IsLocalization.Away (algebraMap S S' (aeval x (graphPoly x l))) K'],
      IsAdmissibleTwist k c K' (algebraMap S S' (aeval x (graphPoly x l))) m
          (fun j => algebraMap S S' (e j)) (Grassmannian.extendSubmodule R' N) ↔
        𝔞 ≤ RingHom.ker (algebraMap R R') :=
  BeilinsonDrinfeldGrassmannian.exists_ideal_isAdmissibleTwist hμ hc
    (fun R' S' _ _ _ _ _ _ _ _ _ => h.isBandDivisor_algebraMap R' S') m he N

end BeilinsonDrinfeldGrassmannian

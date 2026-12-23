/-
Tests for the closure map of the Hecke algebra.
-/
import Canon.Homfly.AnnulusClosureMap
import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.PlaneValue.Functional

/-!
# Tests for the closure map

The map takes the class of a braid to its closure, respects the skein relation of a crossing, is
symmetric in two factors, has the span of the closed braids as image and does not vanish on braids.
In the plane it takes `1`, `σ`, `σ⁻¹`, `σ²` and the quasi-idempotent `1 + s x⁻¹ σ` to the circles
with their curls, the Hopf link and `δ (δ + s v⁻¹)`.
-/

namespace Homfly.AnnulusClosureMapSanity

noncomputable section

open Annulus Braid

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- On the class of a braid the map is the closure of the braid. -/
theorem value : ∀ {n : ℕ} (β : BraidGroup n),
    closure x v z n (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z β) = braidClosure x v z β :=
  fun β => closure_ofBraid x v z _ β

/-- Without strands the unit goes to the empty diagram. -/
theorem no_strands : closure x v z 0 1 = ClosedSkein.mk x v z (ClosedLink.empty region) := by
  rw [← braidClosure_zero, ← value x v z (1 : BraidGroup 0)]
  exact congrArg (closure x v z 0) (map_one (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z)).symm

/-- The closures of a positive and a negative crossing differ by the closure of no crossing. -/
theorem skein_relation {n : ℕ} (i : Fin (n - 1)) :
    (↑x⁻¹ : R) • closure x v z n (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z (BraidGroup.σ i)) -
        (x : R) • closure x v z n (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z (BraidGroup.σ i)⁻¹) =
      z • closure x v z n 1 := by
  rw [show (1 : SkeinAlgebra R (↑x⁻¹ : R) z n) = SkeinAlgebra.ofBraid (↑x⁻¹ : R) z 1 from
    (map_one _).symm, value, value, value]
  simpa using closure_crossing x v z n i 1 1

/-- The map does not see the order of two factors. -/
theorem product_comm {n : ℕ} (a b : SkeinAlgebra R (↑x⁻¹ : R) z n) :
    closure x v z n (a * b) = closure x v z n (b * a) :=
  closure_mul_comm x v z a b

/-- Its image is the span of the closed braids on the strands. -/
theorem image (n : ℕ) : LinearMap.range (closure x v z n) = closureSpan x v z n :=
  range_closure x v z

/-- For `v = x` and `z = x⁻¹ - x` it does not vanish on a braid. -/
theorem nonzero [Nontrivial R] (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) {n : ℕ} (β : BraidGroup n) :
    closure x v z n (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z β) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_augmentationForm x v z region hv hz
  intro h
  rw [value] at h
  have h1 : φ (braidClosure x v z β) = 1 := by
    obtain ⟨D, hD⟩ := Quot.exists_rep (closureClass β)
    rw [show braidClosure x v z β = ClosedSkein.mk x v z D by rw [braidClosure, ← hD]; rfl]
    exact hφ D
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- In the plane the map is `δ ^ n x ^ e` times the Ocneanu trace. -/
theorem plane_trace {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹))
    (hv : (v : K) ^ 2 ≠ 1) {n : ℕ} (β : BraidGroup n) :
    planeValue x v hz (closure x v ((s : K) - (s : K)⁻¹) n
        (SkeinAlgebra.ofBraid (↑x⁻¹ : K) ((s : K) - (s : K)⁻¹) β)) =
      skeinTrace x v s n (SkeinAlgebra.ofBraid (x : K)⁻¹ ((s : K) - (s : K)⁻¹) β) := by
  obtain ⟨D, hD⟩ := Quot.exists_rep (AnnulusLoop.braidClass (F := region)
    AnnulusLoop.mem_interior_region_of β)
  rw [value, ← mk_eq_braidClosure x v _ hD, planeValue_mk]
  exact planeInvariant_of_mk_eq_braidClass x v s hz hv AnnulusLoop.mem_interior_region_of β hD

/-- One strand closes to a circle without curls: `δ`. -/
theorem value_strand : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 →
      planeValue x v hz (closure x v ((s : K) - (s : K)⁻¹) 1
          (SkeinAlgebra.ofBraid (↑x⁻¹ : K) ((s : K) - (s : K)⁻¹) (1 : BraidGroup 1))) =
        ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) := by
  intro K _ x v s hz hv
  rw [plane_trace x v s hz hv, map_one, skeinTrace_apply, map_one,
    HeckeAlgebraB.Induced.family_one, mul_one, pow_one, circleValue]

/-- A positive crossing closes to a circle with a positive curl: `x v⁻¹ δ`. -/
theorem value_crossing : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 →
      planeValue x v hz (closure x v ((s : K) - (s : K)⁻¹) 2
          (SkeinAlgebra.ofBraid (↑x⁻¹ : K) ((s : K) - (s : K)⁻¹)
            (BraidGroup.σ (0 : Fin (2 - 1))))) =
        (x : K) * (v : K)⁻¹ * (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)) := by
  intro K _ x v s hz hv
  rw [plane_trace x v s hz hv, skeinTrace_apply, skeinToHecke_ofBraid, skeinBraidHom_σ, map_smul,
    show (0 : Fin (2 - 1)) = Fin.last 0 from rfl, smul_eq_mul]
  have h := HeckeAlgebraB.Induced.family_mid (a := ((s ^ 2 : Kˣ) : K) - 1)
    (b := ((s ^ 2 : Kˣ) : K)) (heckeParam v s) 0 1 1
  rw [map_one, one_mul, mul_one, mul_one, HeckeAlgebraB.Induced.family_one, mul_one] at h
  erw [h]
  have h1 : (1 : K) - (v : K) ^ 2 ≠ 0 := sub_ne_zero.2 hv.symm
  have h3 : (s : K) ^ 2 - 1 ≠ 0 := fun h => hz.ne_zero (by
    field_simp
    linear_combination h)
  simp only [circleValue, heckeParam, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

/-- A negative crossing closes to a circle with a negative curl: `x⁻¹ v δ`. -/
theorem value_crossing_inv {K : Type} [Field K] (x v s : Kˣ)
    (hz : IsUnit ((s : K) - (s : K)⁻¹)) (hv : (v : K) ^ 2 ≠ 1) :
    planeValue x v hz (closure x v ((s : K) - (s : K)⁻¹) 2
        (SkeinAlgebra.ofBraid (↑x⁻¹ : K) ((s : K) - (s : K)⁻¹)
          (BraidGroup.σ (0 : Fin (2 - 1)))⁻¹)) =
      (x : K)⁻¹ * (v : K) * (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)) := by
  have h := congrArg (planeValue x v hz)
    (skein_relation x v ((s : K) - (s : K)⁻¹) (n := 2) (0 : Fin (2 - 1)))
  rw [map_sub, map_smul, map_smul, map_smul, value_crossing x v s hz hv,
    show (1 : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - (s : K)⁻¹) 2) =
      SkeinAlgebra.ofBraid (↑x⁻¹ : K) _ (1 : BraidGroup 2) from (map_one _).symm,
    plane_trace x v s hz hv (1 : BraidGroup 2), map_one, skeinTrace_apply, map_one,
    HeckeAlgebraB.Induced.family_one, mul_one, circleValue] at h
  simp only [smul_eq_mul, Units.val_inv_eq_inv_val] at h
  generalize planeValue x v hz _ = T at h ⊢
  have hδ := div_mul_cancel₀ ((v : K)⁻¹ - v) hz.ne_zero
  generalize ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) = δ at h hδ ⊢
  have hx : (x : K) * (x : K)⁻¹ = 1 := mul_inv_cancel₀ x.ne_zero
  linear_combination (-(x : K)⁻¹) * h - (x : K)⁻¹ * δ * hδ +
    ((v : K)⁻¹ * δ * (x : K)⁻¹ - T) * hx

/-- The quasi-idempotent `1 + s x⁻¹ σ` of the one-row diagram with two cells closes to
`δ (δ + s v⁻¹)` in the plane. -/
theorem value_symmetriser {K : Type} [Field K] (x v s : Kˣ)
    (hz : IsUnit ((s : K) - (s : K)⁻¹)) (hv : (v : K) ^ 2 ≠ 1) :
    planeValue x v hz (closure x v ((s : K) - (s : K)⁻¹) 2
        (1 + ((s : K) * (x : K)⁻¹) •
          SkeinAlgebra.ofBraid (↑x⁻¹ : K) _ (BraidGroup.σ (0 : Fin (2 - 1))))) =
      ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) *
        (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) + (s : K) * (v : K)⁻¹) := by
  rw [map_add, map_add, map_smul, map_smul, value_crossing x v s hz hv,
    show (1 : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - (s : K)⁻¹) 2) =
      SkeinAlgebra.ofBraid (↑x⁻¹ : K) _ (1 : BraidGroup 2) from (map_one _).symm,
    plane_trace x v s hz hv (1 : BraidGroup 2), map_one, skeinTrace_apply, map_one,
    HeckeAlgebraB.Induced.family_one, mul_one, circleValue]
  simp only [smul_eq_mul]
  have h3 : (s : K) ^ 2 - 1 ≠ 0 := fun h => hz.ne_zero (by
    field_simp
    linear_combination h)
  field_simp

end

end Homfly.AnnulusClosureMapSanity

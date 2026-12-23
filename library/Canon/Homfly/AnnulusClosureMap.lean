/-
The closure map from the Hecke algebra to the skein of the annulus.
-/
import Canon.Homfly.AnnulusClosure
import Canon.Homfly.SkeinAlgebra
import Canon.Lemmas.Homfly.Annulus.CrossingTriple
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The closure map of the Hecke algebra

The linear extension of the closure of braids in the annulus respects the skein relation, so it
descends to the Hecke algebra, the skein of the rectangle.

## Main definitions

* `Homfly.Annulus.closure x v z n`: the closure map.
-/

noncomputable section

namespace Homfly.Annulus

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) (n : ℕ)

/-- The linear extension of the closure of braids to combinations of braids. -/
def closureLin : MonoidAlgebra R (Braid.BraidGroup n) →ₗ[R] ClosedSkein region x v z :=
  (MonoidAlgebra.basis (Braid.BraidGroup n) R).constr R fun β => braidClosure x v z β

/-- The extension on a multiple of a braid. -/
theorem closureLin_single (β : Braid.BraidGroup n) (a : R) :
    closureLin x v z n (MonoidAlgebra.single β a) = a • braidClosure x v z β := by
  have h : closureLin x v z n (MonoidAlgebra.single β 1) = braidClosure x v z β := by
    rw [← MonoidAlgebra.basis_apply]
    exact Module.Basis.constr_basis _ _ _ _
  rw [← mul_one a, ← MonoidAlgebra.smul_single', map_smul, h, mul_one]

/-- The skein relation at a crossing of two neighbouring strands of a closed braid. -/
theorem closure_crossing (i : Fin (n - 1)) (g h : Braid.BraidGroup n) :
    (↑x⁻¹ : R) • braidClosure x v z (g * Braid.BraidGroup.σ i * h) -
        (x : R) • braidClosure x v z (g * (Braid.BraidGroup.σ i)⁻¹ * h) =
      z • braidClosure x v z (g * h) := by
  obtain ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, ep, em, ez⟩ :=
    AnnulusLoop.exists_crossing_triple (F := region)
      (hF := fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩) i (h * g)
  have hc : ∀ a : Braid.BraidGroup n,
      braidClosure x v z (g * a * h) = braidClosure x v z (a * (h * g)) := fun a => by
    rw [braidClosure, braidClosure, closureClass_eq_braidClass, closureClass_eq_braidClass, mul_assoc,
      AnnulusLoop.braidClass_mul_comm, mul_assoc]
  have h1 := hc 1
  rw [mul_one, one_mul] at h1
  rw [hc, hc, h1, ← sub_eq_zero]
  simp only [braidClosure, closureClass_eq_braidClass, ← ep, ← em, ← ez, ← map_smul, ← map_sub,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← map_zero (ClosedSkein.proj region x v z), ClosedSkein.proj_eq_proj_iff, sub_zero]
  exact Submodule.subset_span (Or.inl (Or.inl ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, rfl⟩))

/-- The extension vanishes on the kernel of the projection onto the Hecke algebra. -/
theorem ker_le_ker_closureLin :
    LinearMap.ker (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n)).toLinearMap ≤
      LinearMap.ker (closureLin x v z n) := by
  suffices h : ∀ a b : MonoidAlgebra R (Braid.BraidGroup n),
      RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n) a =
        RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n) b →
      ∀ p q, closureLin x v z n (p * (a - b) * q) = 0 by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    simpa using h a 0 (by simpa using ha) 1 1
  intro a b hab
  have hg : Relation.EqvGen (RingQuot.Rel (skeinRel R (↑x⁻¹ : R) z n)) a b := by
    simpa [RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def, Quot.eq] using hab
  clear hab
  induction hg with
  | refl a => simp
  | symm a b _ ih => exact fun p q => by rw [← neg_sub, mul_neg, neg_mul, map_neg, ih, neg_zero]
  | trans a b c _ _ ih ih' =>
    intro p q
    rw [← sub_add_sub_cancel a b c, mul_add, add_mul, map_add, ih, ih', add_zero]
  | rel a b hr =>
    clear * - hr
    induction hr with
    | @of a b h =>
      obtain ⟨i, rfl, rfl⟩ := h
      intro p q
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p p' hp hp' => simp only [add_mul, map_add, hp, hp', add_zero]
      | single g c =>
        induction q using MonoidAlgebra.induction_linear with
        | zero => simp
        | add q q' hq hq' => simp only [mul_add, map_add, hq, hq', add_zero]
        | single k d =>
          simp only [MonoidAlgebra.of_apply, Ring.inverse_unit, inv_inv,
            MonoidAlgebra.smul_single', mul_one, mul_sub, sub_mul,
            MonoidAlgebra.single_mul_single, map_sub, closureLin_single]
          have e := congrArg (fun m => (c * d) • m) (closure_crossing x v z n i g k)
          simp only [smul_sub, smul_smul] at e
          rw [sub_eq_zero]
          simpa only [mul_right_comm c d] using e
    | @add_left a b c _ ih => intro p q; rw [add_sub_add_right_eq_sub]; exact ih p q
    | @mul_left a b c _ ih =>
      intro p q
      rw [← sub_mul, ← mul_assoc, mul_assoc (p * (a - b)) c q]
      exact ih p (c * q)
    | @mul_right a b c _ ih =>
      intro p q
      rw [← mul_sub, ← mul_assoc]
      exact ih (p * a) q

/-- The closure map `H_n → C`: it joins the top ends of a tangle to the bottom ends around the
core of the annulus. On the Hecke algebra, the skein of the rectangle with `n` points on the top
and on the bottom, given by braids, it is the linear map that takes the class of a braid to its
closure.

See more: aiston-morton-idempotents-hecke p.5
See more: lukac-idempotents-hecke-algebra p.4
Convention: H_n is Homfly.SkeinAlgebra R x⁻¹ z n, the braids modulo x⁻¹σ - xσ⁻¹ = z, to which the sources identify the skein of the rectangle; the strands run counterclockwise as in Homfly.Annulus.braidClosure. -/
def closure : SkeinAlgebra R (↑x⁻¹ : R) z n →ₗ[R] ClosedSkein region x v z :=
  (Submodule.liftQ _ (closureLin x v z n) (ker_le_ker_closureLin x v z n)).comp
    (LinearMap.quotKerEquivOfSurjective
      (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n)).toLinearMap
      (RingQuot.mkAlgHom_surjective R _)).symm.toLinearMap

/-- The closure map takes the class of a braid to its closure. -/
theorem closure_ofBraid (β : Braid.BraidGroup n) :
    closure x v z n (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z β) = braidClosure x v z β := by
  have h : SkeinAlgebra.ofBraid (↑x⁻¹ : R) z β =
      LinearMap.quotKerEquivOfSurjective
        (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n)).toLinearMap
        (RingQuot.mkAlgHom_surjective R _)
        (Submodule.Quotient.mk (MonoidAlgebra.of R (Braid.BraidGroup n) β)) := rfl
  show Submodule.liftQ _ (closureLin x v z n) (ker_le_ker_closureLin x v z n)
    ((LinearMap.quotKerEquivOfSurjective
      (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n)).toLinearMap
      (RingQuot.mkAlgHom_surjective R _)).symm _) = _
  rw [h]
  erw [LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  rw [MonoidAlgebra.of_apply, closureLin_single, one_smul]

end Homfly.Annulus

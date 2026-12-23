/-
The boundary torus of a quotient of the exterior of a tube by a rotation of the discs.
-/
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Manifold3.MoebiusInessential
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The boundary torus of the quotient exterior

Let a finite group of order `p` act on the exterior of a tube by the powers of a map that turns
the discs by `exp (2πi/p)`.  The boundary of the orbit space is the torus, in the coordinates
`(z, wᵖ)` of the boundary torus of the tube.

## Main results

* `Knot.Tube.exists_boundaryTorus_quotient`
-/

open Metric Set Function Topology
open scoped Manifold ContDiff

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Knot.Tube

variable {K : Link (𝓡 3) S3 1} (T : Tube K) {g : S3 → S3} {p : ℕ}

/-- The boundary of the orbit space of the exterior under a rotation of the discs of order `p` is
the torus, parametrised by `(z, wᵖ) ↦ π (z, w)`. -/
theorem exists_boundaryTorus_quotient [NeZero p] {M : Type} [TopologicalSpace M] [T2Space M]
    (π : C(↥T.exterior, M)) (hπ : IsCoveringMap π) (hsurj : Surjective π)
    (hfib : ∀ a b : ↥T.exterior, π a = π b ↔ ∃ i, g^[i] (a : S3) = b)
    (hrot : ∀ i t w, g^[i] (T 0 (t, w)) =
      T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) ^ i * w)) :
    ∃ Φ : Circle × Circle ≃ₜ ↥(TopManifold.boundary 3 M),
      ∀ z w, (Φ (z, w ^ p) : M) = π (T.boundaryTorusHomeomorph (z, w)) := by
  set G : C(Circle × Circle, ↥(TopManifold.boundary 3 M)) :=
    ⟨fun x => ⟨π (T.boundaryTorusHomeomorph x),
      (TopManifold.mem_boundary_iff_of_isLocalHomeomorph hπ.isLocalHomeomorph _).2
        (T.boundaryTorusHomeomorph x).2⟩,
      (π.continuous.comp (continuous_subtype_val.comp
        T.boundaryTorusHomeomorph.continuous)).subtype_mk _⟩ with hG
  let P : Circle × Circle → Circle × Circle := fun x => (x.1, x.2 ^ p)
  have hP : Continuous P := by fun_prop
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hPs : Surjective P := fun ⟨z, w⟩ => by
    refine ⟨(z, Circle.exp (Complex.arg (w : ℂ) / p)), Prod.ext rfl ?_⟩
    change Circle.exp (Complex.arg (w : ℂ) / p) ^ p = w
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hp0, Circle.exp_arg]
  have hω := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have key : ∀ a b, P a = P b ↔ G a = G b := by
    rintro ⟨z, w⟩ ⟨z', w'⟩
    rw [Subtype.ext_iff, hG, ContinuousMap.coe_mk, hfib]
    constructor
    · intro h
      obtain ⟨rfl, hw⟩ : z = z' ∧ w ^ p = w' ^ p := Prod.ext_iff.1 h
      obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one (ξ := (w' : ℂ) / w) (by
        rw [div_pow, ← Circle.coe_pow, ← Circle.coe_pow, hw, div_self (Circle.coe_ne_zero _)])
      refine ⟨i, ?_⟩
      rw [T.coe_boundaryTorusHomeomorph, T.coe_boundaryTorusHomeomorph, hrot, hi,
        div_mul_cancel₀ _ (Circle.coe_ne_zero w)]
    · rintro ⟨i, hi⟩
      rw [T.coe_boundaryTorusHomeomorph, T.coe_boundaryTorusHomeomorph, hrot] at hi
      obtain ⟨-, hw, k, hk⟩ := T.injective hi
      refine Prod.ext ?_ (Circle.ext ?_)
      · change z = z'
        rw [← Circle.exp_arg z, ← Circle.exp_arg z']
        exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
      · change ((w ^ p : Circle) : ℂ) = ((w' ^ p : Circle) : ℂ)
        rw [Circle.coe_pow, Circle.coe_pow, ← hw, mul_pow, ← pow_mul, mul_comm i, pow_mul,
          hω.pow_eq_one, one_pow, one_mul]
  have hGs : Surjective G := fun y => by
    obtain ⟨a, ha⟩ := hsurj y.1
    obtain ⟨x, hx⟩ := T.boundaryTorusHomeomorph.surjective ⟨a,
      (TopManifold.mem_boundary_iff_of_isLocalHomeomorph hπ.isLocalHomeomorph a).1 (ha ▸ y.2)⟩
    exact ⟨x, Subtype.ext ((congrArg π (congrArg Subtype.val hx)).trans ha)⟩
  let F : Circle × Circle → ↥(TopManifold.boundary 3 M) := fun y => G (surjInv hPs y)
  have hF : ∀ x, F (P x) = G x := fun x => (key _ _).1 (surjInv_eq hPs (P x))
  have hFc : Continuous F := by
    rw [(hP.isClosedMap.isQuotientMap hP hPs).continuous_iff]
    exact G.continuous.congr fun x => (hF x).symm
  have hFb : Bijective F := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · obtain ⟨a, rfl⟩ := hPs a
      obtain ⟨b, rfl⟩ := hPs b
      rw [hF, hF] at hab
      exact (key a b).2 hab
    · obtain ⟨x, rfl⟩ := hGs y
      exact ⟨P x, hF x⟩
  exact ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb),
    fun z w => congrArg Subtype.val (hF (z, w))⟩

end Knot.Tube

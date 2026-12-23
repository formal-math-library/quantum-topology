/-
Circle-valued maps on the orbit space of an involution that negates first homology.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Lemmas.Topology.BruschlinskyTorsion

/-!
# Involutions that negate first homology

A map of a space to itself that is minus the identity on first homology inverts the winding numbers
of all maps to the circle. If it is an involution, every map from its orbit space to the circle has
a logarithm: the fourth power of the map has one, the sum of a logarithm upstairs and its image.

## Main results

* `Checks.SurfaceInvolution.isNull_mul_comp`
* `Checks.SurfaceInvolution.isNull_of_orbit_map`
-/

open Topology Function FundamentalGroup Bruschlinsky

noncomputable section

universe u

namespace Checks.SurfaceInvolution

/-- **Negated homology, inverted winding numbers.** If a map `f` acts on first homology as minus the
identity, the product of a map to the circle with its composite with `f` has a logarithm. -/
theorem isNull_mul_comp {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : C(X, X)}
    (h : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom = -LinearMap.id)
    (w : C(X, Circle)) : IsNull (w * w.comp f) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine isNull_of_loopDegree_eq_one x (MonoidHom.ext fun a => ?_)
  let p : Path (f x) x := PathConnectedSpace.somePath _ _
  set b := fundamentalGroupMulEquivOfPath p (FundamentalGroup.map f x a)
  have hb : Abelianization.of b = Abelianization.of a⁻¹ := by
    refine (Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x b
      a⁻¹).1 ?_
    have h1 := LinearMap.congr_fun h (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
      ULift.moduleEquiv x (Additive.ofMul a))
    rw [Hurewicz.loopClass_map] at h1
    rw [ofMul_inv, map_neg]
    exact (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath
      (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv p _).trans h1
  have hw : loopDegree x (w.comp f) a = loopDegree x w b := by
    rw [loopDegree_apply, loopDegree_apply, map_fundamentalGroupMulEquivOfPath,
      Circle.fundamentalGroupEquiv_mulEquivOfPath, map_comp_apply]
    rfl
  rw [loopDegree_mul, MonoidHom.mul_apply, hw, ← Abelianization.lift_apply_of (loopDegree x w) b,
    hb, Abelianization.lift_apply_of, map_inv, mul_inv_cancel, MonoidHom.one_apply]

/-- **Maps from the orbit space to the circle.** If an involution inverts the winding numbers of
all maps to the circle, every map from its orbit space to the circle has a logarithm. -/
theorem isNull_of_orbit_map {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q] {f : C(X, X)}
    (hinv : Involutive f) (hf : ∀ w : C(X, Circle), IsNull (w * w.comp f)) {π : C(X, Q)}
    (hπ : IsQuotientMap π) (hfib : ∀ a b, π a = π b ↔ b = a ∨ b = f a) (w : C(Q, Circle)) :
    IsNull w := by
  obtain ⟨L, hL⟩ := hf (w.comp π)
  have hπf : ∀ a, π (f a) = π a := fun a => ((hfib a _).2 (.inr rfl)).symm
  have hL' : FactorsThrough (L + L.comp f) π := fun a b hab => by
    rcases (hfib a b).1 hab with rfl | rfl
    · rfl
    · simp [hinv a, add_comm]
  refine isNull_of_pow (n := 4) four_ne_zero ⟨hπ.lift _ hL', fun q => ?_⟩
  obtain ⟨a, rfl⟩ := hπ.surjective q
  have hM : hπ.lift _ hL' (π a) = L a + L (f a) := DFunLike.congr_fun (hπ.lift_comp _ hL') a
  have h1 : w (π a) * w (π (f a)) = Circle.exp (L a) := hL a
  have h2 : w (π (f a)) * w (π (f (f a))) = Circle.exp (L (f a)) := hL (f a)
  rw [hinv a, hπf] at h2
  rw [hπf] at h1
  rw [hM, Circle.exp_add, ← h1, ← h2, ← sq, ← sq, ← pow_mul]
  rfl

end Checks.SurfaceInvolution

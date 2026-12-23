/-
The action of the twist of a ring on the curves that cross it once.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossingPair
import Canon.Bridge.Proofs.Skein.GenusTwo.TwistRing

/-!
# Twists of rings on curves that cross them once

Of the two twists of a ring, one carries `(A² - A⁻²) y` to `A r y - A⁻¹ y r` and the other to
`A y r - A⁻¹ r y`, for the class `r` of the core and every curve `y` that crosses it once; both
fix `r`.

## Main results

* `Canon.StandardSurface.exists_twist_action`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.Skein.Torus (planeManifoldOrientation)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j : ℕ}

/-- A band is positive for an orientation or for the opposite one. -/
private theorem isOrientationPreserving_or_neg (o : ManifoldOrientation (𝓡 2) (Surface g))
    {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) :
    IsOrientationPreserving planeManifoldOrientation o e ∨
      IsOrientationPreserving planeManifoldOrientation (-o) e := by
  have h : ∀ o' : ManifoldOrientation (𝓡 2) (Surface g),
      PreservesOrientationAt planeManifoldOrientation o' e 0 →
      IsOrientationPreserving planeManifoldOrientation o' e := fun o' h0 q =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (he.contMDiff.of_le (by simp)) y) (fun y _ => he.bijective_mfderiv y)
      (mem_univ 0) h0 (mem_univ q)
  exact (preservesOrientationAt_or_neg (o := planeManifoldOrientation) (o' := o)
    (f := e) (x := ((0, 0) : ℝ × ℝ)) (he.bijective_mfderiv _)).imp (h o) (h (-o))

/-- Equal maps induce equal maps of skeins. -/
private theorem inducedMap_congr {R : Type*} [CommRing R] (A : Rˣ)
    {o : ManifoldOrientation (𝓡 2) (Surface g)} {f f' : Surface g → Surface g}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hi : Injective f) (ho : IsOrientationPreserving o o f)
    (hf' : ContMDiff (𝓡 2) (𝓡 2) ∞ f') (hi' : Injective f')
    (ho' : IsOrientationPreserving o o f') (e : f = f') (x : SkeinAlgebra o R A) :
    SkeinAlgebra.inducedMap R A hf hi ho x = SkeinAlgebra.inducedMap R A hf' hi' ho' x := by
  subst e
  rfl

/-- **The action of the twists of a ring.** Both fix the core. One of them, by `n₀`, carries
`(A² - A⁻²) y` to `A r y - A⁻¹ y r` for every `y` crossing the core `r` once, and the other to
`A y r - A⁻¹ r y`. -/
theorem exists_twist_action (h : i < j) (hj : j ≤ g)
    (o : ManifoldOrientation (𝓡 2) (Surface g)) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ n₀ : ℤ, (n₀ = 1 ∨ n₀ = -1) ∧ ∀ n : ℤ, (n = 1 ∨ n = -1) →
      let T := SkeinAlgebra.inducedMap R A (twist g h hj n).contMDiff (twist g h hj n).injective
        (isOrientationPreserving_of_eventuallyEq_id o _ (twist_eventuallyEq_id h hj n))
      let r := SkeinAlgebra.mk o R A ((isAnnularBand_twistRing h hj).parallel 0).flatLift
      T r = r ∧ ∀ y : SimpleClosedCurve (𝓡 2) (Surface g),
        ((isAnnularBand_twistRing h hj).parallel 0).IsTransverse y →
        (((isAnnularBand_twistRing h hj).parallel 0).range ∩ y.range).ncard = 1 →
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • T (SkeinAlgebra.mk o R A y.flatLift) =
          if n = n₀ then (A : R) • (r * SkeinAlgebra.mk o R A y.flatLift) -
              (↑A⁻¹ : R) • (SkeinAlgebra.mk o R A y.flatLift * r)
          else (A : R) • (SkeinAlgebra.mk o R A y.flatLift * r) -
              (↑A⁻¹ : R) • (r * SkeinAlgebra.mk o R A y.flatLift) := by
  have he := isAnnularBand_twistRing h hj
  set e := twistRing g i j with hedef
  have hring := fun n => inducedMap_twist_eq_twistRing h hj n o A
  -- a positive band with the core and a sign
  obtain ⟨e', he', hp, hcore, s, hs, htw⟩ : ∃ (e' : ℝ × ℝ → Surface g)
      (_ : IsAnnularBand (𝓡 2) e'), IsOrientationPreserving planeManifoldOrientation o e' ∧
      range (fun x => e' (x, 0)) = (he.parallel 0).range ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ n, Band.twist e n = Band.twist e' (s * n) := by
    rcases isOrientationPreserving_or_neg o he with hp | hp
    · exact ⟨e, he, hp, rfl, 1, .inl rfl, fun n => by rw [one_mul]⟩
    · refine ⟨fun q => e (q.1, -q.2), Band.isAnnularBand_exchange_sides he,
        he.isOrientationPreserving_exchange_sides hp, ?_, -1, .inr rfl, fun n => ?_⟩
      · simp only [neg_zero]
        rfl
      · rw [Band.twist_exchange_sides he, neg_one_mul, neg_neg]
  refine ⟨s, hs, fun n hn => ?_⟩
  have hsn : s * n = 1 ∨ s * n = -1 := by rcases hs with rfl | rfl <;> rcases hn with rfl | rfl <;> simp
  intro T r
  have hT : ∀ x, T x = SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he' (s * n))
      (Band.twistHomeomorph he' (s * n)).injective
      (Band.isOrientationPreserving_twist o he' (s * n)) x := fun x =>
    (hring n x).trans (inducedMap_congr A _ _ _ _ _ _ (htw n) x)
  have hfix : (Band.twist e' (s * n)) '' (he.parallel 0).range = (he.parallel 0).range := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [← htw n]
      show Band.twist e n (e (t, 0)) ∈ _
      rw [Band.twist_apply he]
      exact ⟨(Band.shear n (t, 0)).1, by show e (_, 0) = _; simp [Band.shear]⟩
    · rintro _ ⟨t, rfl⟩
      rw [← htw n]
      refine ⟨e (t - n * Band.step 0, 0), ⟨_, rfl⟩, ?_⟩
      show Band.twist e n (e (t - n * Band.step 0, 0)) = e (t, 0)
      rw [Band.twist_apply he]
      simp [Band.shear]
  refine ⟨by rw [hT]; exact SkeinAlgebra.map_mk_flatLift_of_range_eq A _ _ _ _ _ hfix,
    fun y ht h1 => ?_⟩
  have hmove := (SimpleClosedCurve.inducedMap_twist_of_crossing o R A ht h1 he' hp hcore hsn).2
  rw [hT, hmove]
  refine if_congr ?_ rfl rfl
  rcases hs with rfl | rfl <;> rcases hn with rfl | rfl <;> norm_num

end Canon.StandardSurface

end

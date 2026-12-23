import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The model surfaces of the generators are connected

* `OpenClosedGenerator.shape_isPreconnected`: the disc, the annulus and the pair of pants in the
  plane are preconnected.
* `OpenClosedGenerator.IsRealisedBy.exists_connectedSpace`: a realiser of a generator has a
  connected representative.
-/

open Set Metric Complex

universe u

namespace OpenClosedGenerator

/-- A point of the plane is joined to a circle about the origin by a vertical segment that leads
away from the real line. -/
theorem exists_vertical (R : ℝ) (hR : 0 ≤ R) {p : ℂ} (hp : ‖p‖ ≤ R) :
    ∃ q : ℂ, ‖q‖ = R ∧ ∀ z ∈ segment ℝ p q,
      z.re = p.re ∧ |p.im| ≤ |z.im| ∧ ‖z‖ ≤ R := by
  have hx : p.re ^ 2 ≤ R ^ 2 := by
    have := abs_re_le_norm p
    rw [← sq_abs p.re]
    nlinarith [abs_nonneg p.re]
  have hp2 : p.re ^ 2 + p.im ^ 2 ≤ R ^ 2 := by
    have h := Complex.sq_norm p
    rw [normSq_apply] at h
    nlinarith [norm_nonneg p]
  have hs := Real.sq_sqrt (sub_nonneg.2 hx)
  have hyS : |p.im| ≤ Real.sqrt (R ^ 2 - p.re ^ 2) := Real.abs_le_sqrt (by linarith)
  set S := Real.sqrt (R ^ 2 - p.re ^ 2)
  set h := if 0 ≤ p.im then S else -S with hh
  have hhS : h ^ 2 = S ^ 2 := by rw [hh]; split_ifs <;> ring
  refine ⟨⟨p.re, h⟩, ?_, ?_⟩
  · rw [norm_def, normSq_mk, show p.re * p.re + h * h = R ^ 2 by nlinarith, Real.sqrt_sq hR]
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • p + b • (⟨p.re, h⟩ : ℂ)).re = p.re := by
      simp only [add_re, smul_re, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
    have him : (a • p + b • (⟨p.re, h⟩ : ℂ)).im = a * p.im + b * h := by simp
    have hbound : |p.im| ≤ |a * p.im + b * h| ∧ |a * p.im + b * h| ≤ S := by
      obtain ⟨l, r⟩ := abs_le.1 hyS
      by_cases hy : 0 ≤ p.im
      · have e : h = S := if_pos hy
        rw [e, abs_of_nonneg hy, abs_of_nonneg (by nlinarith)]
        constructor <;> nlinarith
      · have e : h = -S := if_neg hy
        rw [e, abs_of_neg (not_le.1 hy), abs_of_nonpos (by nlinarith)]
        constructor <;> nlinarith
    refine ⟨hre, by rw [him]; exact hbound.1, ?_⟩
    rw [norm_def]
    refine Real.sqrt_le_iff.2 ⟨hR, ?_⟩
    rw [normSq_apply, hre, him]
    nlinarith [hbound.2, abs_nonneg (a * p.im + b * h), sq_abs (a * p.im + b * h)]

/-- A disc of radius `R` about the origin less open unit discs about real centres that do not
reach its boundary circle is preconnected. -/
theorem isPreconnected_closedBall_diff (R : ℝ) (c : Set ℝ)
    (hc : ∀ a ∈ c, |a| + 1 ≤ R) (hR : 0 ≤ R) :
    IsPreconnected (closedBall (0 : ℂ) R \ ⋃ a ∈ c, ball (a : ℂ) 1) := by
  set K := closedBall (0 : ℂ) R \ ⋃ a ∈ c, ball (a : ℂ) 1
  have hmem : ∀ z : ℂ, z ∈ K ↔ ‖z‖ ≤ R ∧ ∀ a ∈ c, 1 ≤ (z.re - a) ^ 2 + z.im ^ 2 := fun z => by
    simp only [K, mem_sdiff, mem_closedBall, dist_zero_right, mem_iUnion, mem_ball, not_exists,
      not_lt, dist_eq]
    refine and_congr_right fun _ => forall₂_congr fun a _ => ?_
    rw [norm_def, ← Real.sqrt_one, Real.sqrt_le_sqrt_iff (normSq_nonneg _)]
    simp [normSq_apply, sq]
  have hS : sphere (0 : ℂ) R ⊆ K := fun z hz => by
    rw [mem_sphere, dist_zero_right] at hz
    refine (hmem z).2 ⟨hz.le, fun a ha => ?_⟩
    have h := Complex.sq_norm z
    rw [normSq_apply, hz] at h
    have hax : a * z.re ≤ |a| * R :=
      (le_abs_self _).trans ((abs_mul a z.re).trans_le
        (mul_le_mul_of_nonneg_left (hz ▸ abs_re_le_norm z) (abs_nonneg a)))
    nlinarith [hc a ha, sq_abs a, sq_nonneg (R - |a| - 1)]
  have hSc : IsPreconnected (sphere (0 : ℂ) R) :=
    (isPathConnected_sphere (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 0 hR).isConnected.isPreconnected
  refine isPreconnected_of_forall (R : ℂ) fun p hp => ?_
  obtain ⟨hpR, hpc⟩ := (hmem p).1 hp
  obtain ⟨q, hq, hseg⟩ := exists_vertical R hR hpR
  refine ⟨sphere 0 R ∪ segment ℝ p q, ?_, Or.inl (by simp [abs_of_nonneg hR]),
    Or.inr (left_mem_segment ℝ p q), ?_⟩
  · refine union_subset hS fun z hz => ?_
    obtain ⟨e, hy, hn⟩ := hseg z hz
    refine (hmem z).2 ⟨hn, fun a ha => ?_⟩
    have := hpc a ha
    rw [e]
    nlinarith [sq_abs p.im, sq_abs z.im, abs_nonneg p.im]
  · exact hSc.union q (by simp [hq]) (right_mem_segment ℝ p q)
      (convex_segment p q).isPreconnected

/-- The model surfaces are preconnected. -/
theorem shape_isPreconnected (g : OpenClosedGenerator) : IsPreconnected g.shape := by
  have hP : IsPreconnected (closedBall (0 : ℂ) 4 \ (ball (-2) 1 ∪ ball 2 1)) := by
    have h := isPreconnected_closedBall_diff 4 {-2, 2} (by norm_num) (by norm_num)
    simpa [biUnion_pair] using h
  have hA : IsPreconnected (closedBall (0 : ℂ) 2 \ ball 0 1) := by
    have h := isPreconnected_closedBall_diff 2 {0} (by norm_num) (by norm_num)
    simpa using h
  have hD : IsPreconnected (closedBall (0 : ℂ) 1) := (convex_closedBall 0 1).isPreconnected
  cases g <;> first | exact hD | exact hA | exact hP

/-- A realiser of a generator has a connected representative. -/
theorem IsRealisedBy.exists_connectedSpace {g : OpenClosedGenerator}
    {f : OpenClosedObject.Hom.{u} (OpenClosedObject.ofSeq g.sourceSeq.get)
      (OpenClosedObject.ofSeq g.targetSeq.get)} (h : g.IsRealisedBy f) :
    ∃ P : OpenClosedObject.HomRep.{u} _ _, Quot.mk _ P = f ∧ ConnectedSpace P.cob.carrier := by
  obtain ⟨P, hP, ⟨e⟩, -⟩ := h
  have hne : g.shape.Nonempty := by
    cases g
    case zipper => exact ⟨2, by norm_num [shape]⟩
    case cozipper => exact ⟨2, by norm_num [shape]⟩
    all_goals exact ⟨0, by norm_num [shape]⟩
  have : ConnectedSpace g.shape :=
    isConnected_iff_connectedSpace.1 ⟨hne, g.shape_isPreconnected⟩
  exact ⟨P, hP, e.symm.surjective.connectedSpace e.symm.continuous⟩

end OpenClosedGenerator

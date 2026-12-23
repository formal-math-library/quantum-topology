/-
Closures in the annulus and the wiring of the square.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Wrap
import Canon.Lemmas.Checks.Homfly.WiringClosure
import Canon.Lemmas.Homfly.EmbeddingPath

/-!
# Closures in the annulus and the wiring of the square

The library also closes a tangle by the relation `Homfly.NTangle.IsClosure`, in the wider annulus
`1 ≤ |w| ≤ 3` and clockwise. Turning the annulus over takes the closures of this folder to closures
in that sense.

## Main results

* `ComparisonTheorems.AnnulusClosure.isClosure_turnOver`: the comparison.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly Checks.WiringClosure
open Homfly.Annulus (region)
open Homfly.CrossingClosure (differentiableAt_place fderiv_place_vertical)

variable {n : ℕ}

/-- Turned over, the strip around the annulus is the square bent into the wider annulus. -/
theorem turnOver_wrap {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 < n + 1) :
    turnOver (wrap n p) = placeInAnnulus n p := by
  have h1 : p 0 / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 hp
  rw [wrap, turnOver_cyl (by linarith)]
  have e : Real.pi - Real.pi * (1 - p 1) = Real.pi * p 1 := by ring
  have e' : 5 - 2 * (2 - p 0 / ((n : ℝ) + 1)) = closureRadius n (p 0) := by
    rw [closureRadius]
    ring
  rw [e, e']
  rfl

/-- The same for framed points. -/
theorem pushPoints_turnOver_wrap
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q.1 0 ∈ Ioo 0 ((n : ℝ) + 1)) :
    pushPoints turnOver (pushPoints (wrap n) q) = pushPoints (placeInAnnulus n) q := by
  have h0 : 0 < q.1 0 / ((n : ℝ) + 1) := div_pos hq.1 (by positivity)
  have h1 : q.1 0 / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 hq.2
  have hm : wrap n q.1 ∈ thickening region := by
    rw [Annulus.mem_thickening_region, norm_shadow_wrap n hq.2]
    constructor <;> linarith
  have ho : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 0 < n + 1} :=
    isOpen_lt (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
      continuous_const
  rw [← pushPoints_comp]
  · exact pushPoints_congr ho (fun p hp => turnOver_wrap hp) hq.2
  · exact ((isEmbeddingFamily_turnOver.contDiffOn 0).differentiableOn (by simp)).differentiableAt
      ((isOpen_thickening region).mem_nhds hm)
  · exact (contDiff_wrap n).differentiable (by simp) _

/-- A tangle of the square lies between the sides of the strip. -/
theorem mem_Ioo_of_mem_points {T : NTangle n}
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ T.1.points) : q.1 0 ∈ Ioo 0 ((n : ℝ) + 1) := by
  obtain ⟨-, -, -, -, -, hA, hC, h0, h1, -⟩ := T.2
  have hm : ∀ j : Fin n, ((j : ℝ) + 1) ∈ Ioo 0 ((n : ℝ) + 1) := fun j =>
    ⟨by positivity, by
      have : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.2
      linarith⟩
  rcases hq with hq | hq
  · obtain ⟨i, t, ht, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    rcases ht.1.eq_or_lt with rfl | ht0
    · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h0.subset (mem_range_self i)
      rw [← hj]
      exact hm j
    rcases ht.2.eq_or_lt with rfl | ht1
    · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h1.subset (mem_range_self i)
      rw [← hj]
      exact hm j
    · exact ((mem_thickening_standardBox n).1 (hA i t ⟨ht0, ht1⟩)).1
  · obtain ⟨j, t, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    exact ((mem_thickening_standardBox n).1 (hC j t)).1

/-- The straight strands are bent to the closing arcs of the wiring. -/
theorem image_straightStrands : pushPoints (placeInAnnulus n) ''
    {q ∈ straightStrands n | q.1 1 ∈ Icc (-1) 0} =
      ⋃ j, framedPointsOn (closingArc n j) (fun _ => vertical) (Icc 0 1) := by
  have hg : ∀ (j : Fin n) (s : ℝ), DifferentiableAt ℝ
      (fun s : ℝ => (!₂[(j : ℝ) + 1, -s, 0] : EuclideanSpace ℝ (Fin 3))) s := fun j s => by
    refine differentiableAt_euclidean.2 fun k => ?_
    fin_cases k <;> simp [differentiable_neg.differentiableAt]
  have hp : ∀ j : Fin n, closingArc n j = fun s => placeInAnnulus n !₂[(j : ℝ) + 1, -s, 0] :=
    fun j => funext fun s => by simp [closingArc, placeInAnnulus]
  have hd : ∀ (j : Fin n) (s : ℝ), fderiv ℝ (placeInAnnulus n) !₂[(j : ℝ) + 1, -s, 0]
      (deriv (fun s : ℝ => (!₂[(j : ℝ) + 1, -s, 0] : EuclideanSpace ℝ (Fin 3))) s) =
        deriv (closingArc n j) s := fun j s => by
    have h := (differentiableAt_place n _).hasFDerivAt.comp_hasDerivAt s (hg j s).hasDerivAt
    rw [hp]
    exact h.deriv.symm
  ext q
  constructor
  · rintro ⟨_, ⟨hq, h1⟩, rfl⟩
    obtain ⟨j, s, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
    have h2 : -s ∈ Icc (-1 : ℝ) 0 := h1
    refine mem_iUnion.2 ⟨j, s, ⟨by linarith [h2.2], by linarith [h2.1]⟩, a, e, b, ha, he, ?_⟩
    simp only [pushPoints, map_add, map_smul, hd, fderiv_place_vertical, hp]
  · intro hq
    obtain ⟨j, s, hs, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
    refine ⟨_, ⟨mem_iUnion.2 ⟨j, s, mem_univ s, a, e, b, ha, he, rfl⟩,
      show -s ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩, ?_⟩
    simp only [pushPoints, map_add, map_smul, hd, fderiv_place_vertical, hp]

/-- **Turned over, a closure is a closure by the wiring of the square.** -/
theorem isClosure_turnOver {T : NTangle n} {L : ClosedLink region} (h : IsClosure T L) :
    T.IsClosure (isEmbeddingFamily_turnOver.push fun _ => L) := by
  obtain ⟨T', hT, -, hL⟩ := h
  refine ⟨T', hT, ?_⟩
  have h1 : (isEmbeddingFamily_turnOver.push fun _ => L).1.points =
      pushPoints turnOver '' L.1.points :=
    (isEmbeddingFamily_turnOver.points_pushUnion fun _ => L.2).trans (iUnion_const _)
  rw [h1, hL, image_image, image_congr (g := pushPoints (placeInAnnulus n)), image_union,
    image_straightStrands]
  · rfl
  rintro q (hq | ⟨hq, -⟩)
  · exact pushPoints_turnOver_wrap (mem_Ioo_of_mem_points hq)
  · obtain ⟨j, s, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    refine pushPoints_turnOver_wrap ⟨show (0 : ℝ) < (j : ℝ) + 1 by positivity, ?_⟩
    have : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.2
    show (j : ℝ) + 1 < n + 1
    linarith

end ComparisonTheorems.AnnulusClosure

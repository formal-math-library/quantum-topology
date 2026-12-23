/-
Surgery on the 3-sphere along the Borromean rings: the rings are pairwise unlinked, and the
first homology of a surgery along them.
-/
import Canon.Lemmas.Manifold3.SurgerySplitHomology
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.BorromeanDiscs

/-!
# Surgery along the Borromean rings

Each of the three curves `Knot.borromeanCurve` bounds, for each of the other two, a disc in the
3-sphere that misses it; so every component of `Knot.borromeanRings` is null-homologous in the
complement of every other component.

## Main statements

* `Manifold3.linkingHomology_borromeanRings`: the class of a component in the first homology of
  the complement of another component is trivial.
* `Manifold3.exists_surgery_borromeanRings_not_isIntegralHomologySphere`: for framings `f a` and
  coprime coefficients `p a / q a` with `p b + f b * q b ≠ ± 1` at some component `b`, there are
  a tube of the Borromean rings with the framings `f a` and a surgery along it with these
  coefficients which is not an integral homology sphere.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup

namespace Manifold3

/-- **The Borromean rings are pairwise unlinked.**  The class of a component of the Borromean
rings in the first homology of the complement of another component is trivial: the component
bounds a disc in that complement, so it is null-homotopic there as a free loop. -/
theorem linkingHomology_borromeanRings {i j : Fin 3} (h : i ≠ j) :
    linkingHomology Knot.borromeanRings h = 1 := by
  -- a disc bounded by the component `j` that misses the component `i`
  obtain ⟨D, hD, hDj, hDi⟩ : ∃ D : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous D ∧
      (∀ (t : ℝ) (ht : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1),
        D ⟨Complex.exp (t * Complex.I), ht⟩ = Knot.borromeanRings j t) ∧
      ∀ z, D z ∉ Set.range (Knot.borromeanRings i) := by
    have hij : ∀ i j : Fin 3, i ≠ j → i = j + 1 ∨ i = j + 2 := by decide
    rcases hij i j h with rfl | rfl
    · exact ⟨Knot.borromeanCap j one_ne_zero, Knot.continuous_borromeanCap j one_ne_zero,
        Knot.borromeanCap_exp j one_ne_zero, Knot.borromeanCap_notMem_range_add_one j one_pos⟩
    · exact ⟨Knot.borromeanCap j (neg_ne_zero.2 one_ne_zero), Knot.continuous_borromeanCap j _,
        Knot.borromeanCap_exp j _, Knot.borromeanCap_notMem_range_add_two j (by norm_num)⟩
  obtain ⟨κ, hκ⟩ := exists_circleMap (componentLoop Knot.borromeanRings h)
  have hrep : RepresentsLoop
      (fromPath (Path.Homotopic.Quotient.mk (componentLoop Knot.borromeanRings h))) κ :=
    representsLoop_fromPath _ κ hκ
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let circ : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨(z : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  let Dc : C(closedBall (0 : ℂ) 1, ↥(Set.range (Knot.borromeanRings i))ᶜ) :=
    ⟨fun z => ⟨D z, hDi z⟩, hD.subtype_mk _⟩
  have h1 : κ = Dc.comp ((ContinuousMap.id _).comp circ) := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hκ]
    have hmem : Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
    refine (hDj (2 * Real.pi * t) hmem).symm.trans (congrArg D (Subtype.ext ?_))
    exact (Circle.coe_exp _).symm
  have h2 : κ.Nullhomotopic := by
    rw [h1]
    exact ((id_nullhomotopic _).comp_left circ).comp_right Dc
  show Abelianization.of _ = 1
  rw [hrep.eq_one_iff_nullhomotopic.2 h2, map_one]

/-- **Surgeries along the Borromean rings that are not homology spheres.**  Let `f a` be
framings and `p a / q a` coprime surgery coefficients for the three components of the Borromean
rings, with `p b + f b * q b ≠ ± 1` at some component `b`.  There are a tube of the Borromean
rings that preserves the orientation of the 3-sphere, with the framing `f a` at each component,
and an oriented manifold obtained from the 3-sphere by the surgery along this tube with these
coefficients, which is not an integral homology sphere. -/
theorem exists_surgery_borromeanRings_not_isIntegralHomologySphere (f p q : Fin 3 → ℤ)
    (hpq : ∀ a, IsCoprime (p a) (q a)) (b : Fin 3) (h1 : p b + f b * q b ≠ 1)
    (h2 : p b + f b * q b ≠ -1) :
    ∃ (T : Knot.Tube Knot.borromeanRings) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      (∀ a, T.HasFraming a (f a)) ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oN ∧
        ¬ IsIntegralHomologySphere (𝓡 3) N := by
  obtain ⟨T, hT, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq Knot.borromeanRings f
  have hfr : ∀ a, T.HasFraming a (f a) := fun a =>
    (T.hasFraming_iff_corePair hT a (f a)).2 (hf a)
  obtain ⟨N, _, _, _, oN, hs⟩ := exists_isOrientedDehnSurgery_sphere T hT hpq
  refine ⟨T, N, inferInstance, inferInstance, inferInstance, oN, hfr, hs, fun hZ => ?_⟩
  rcases hs.eq_one_or_eq_neg_one_of_isIntegralHomologySphere b (hfr b)
    (fun a h => linkingHomology_borromeanRings h) hZ with h | h
  · exact h1 h
  · exact h2 h

end Manifold3

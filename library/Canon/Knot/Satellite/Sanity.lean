/-
Tests for non-trivial knots, patterns and satellite knots.
-/
import Canon.Knot.Satellite
import Canon.Knot.Tame.Sanity
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.FigureEightLongitude
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.ClaspPattern
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.ClosedBraidPresentation
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.KnottedCorePattern
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SatelliteForm
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.SolidTorusPattern
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereTrefoil
import Canon.Lemmas.Knot.WildKnot
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for `Knot.IsKnotted`, `Knot.IsPattern` and `Knot.IsSatellite`

The sets that occur are written out.  A point `x` of the `3`-sphere has the complex coordinates
`z₁ = ⟨x 0, x 1⟩` and `z₂ = ⟨x 2, x 3⟩`, and a point of the solid torus is a pair `p = (p.1, p.2)`
of a point of the unit circle and a point of the closed unit disc.

* Non-trivial knots: the trefoil `z ↦ (z², z³) / √2` on the Clifford torus is knotted, and so are
  the figure-eight knot and every tame knot whose complement has a non-commutative fundamental
  group; the unknot, the great
  circle `z₁ = 0` and the empty set are not, nor is the image in the sphere of a smooth knot of
  `ℝ³` that is isotopic to the plane circle; a knotted set is not ambient isotopic to the unknot,
  and a smooth knot with knotted image bounds no disc; the class is closed under the
  homeomorphisms of the sphere, hence under mirror images and ambient isotopy, and its members
  are simple closed curves.
* Patterns: the curve `z ↦ (zⁿ, z / 2)` is a pattern exactly when `n` is not `0`, `1` or `-1`,
  and so is every tame closed curve that winds `n` times; the clasp knot, a thin loop whose two
  ends hook into each other, is a pattern although it is homotopic to a constant curve, so that a
  pattern need not wind around the solid torus; the knotted core, the core with a trefoil tied in
  it, is a pattern although it is homotopic to the core and crosses a meridian disc once; more
  generally a tame knot in no ball is a pattern when a tube carries it to a knot inequivalent to
  the core of the tube, for instance when it is knotted in the sphere; the core circle, the
  graphs over the circle, which are isotopic to the core, a meridian circle (the curve with
  `n = 0`), a longitude on the boundary torus and the empty set are not patterns; patterns are
  simple closed curves in the interior of the solid torus that meet every meridian disc, the
  class is closed under ambient
  isotopy and under the homeomorphisms of the solid torus that preserve the core, and in the
  clause on balls the open ball may be replaced by the concentric closed balls of radius less
  than `1`.
* Satellite knots: the cables of the trefoil that wind `n` times around it, `n ≠ 0, 1, -1`, are
  satellite knots, and so are the image of the clasp knot in a tube around the trefoil, a knot of
  the kind of the Whitehead doubles, and the image of the knotted core, a knot of the kind of the
  connected sums; every non-trivial knot is a companion for every pattern, for instance the
  figure-eight knot for the clasp knot; satellite knots are tame simple closed curves, they lie in
  the interior of a tube around a knotted companion and meet each of its meridian discs, the tube
  may be taken with a collar, and the class is closed under the homeomorphisms of the sphere,
  hence under mirror images and ambient isotopy; the
  empty set, a point, the Hopf link, the whole sphere and a wild embedded circle are not
  satellite knots, and no pattern in the tube around the trefoil gives the trefoil itself or a
  meridian circle of the tube.
-/

namespace Knot

open Topology Set Pattern
open scoped Manifold

/-! ### Non-trivial knots -/

/-- Property. A tame knot whose complement has a non-commutative fundamental group is knotted:
the fundamental group of the complement of the unknot is commutative. -/
theorem isKnotted_of_exists_mul_ne_mul {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTame C) (h : ∃ (x : ↥Cᶜ) (a b : FundamentalGroup ↥Cᶜ x), a * b ≠ b * a) :
    IsKnotted C :=
  ⟨hC, SphereTrefoil.not_coarseEquivalent_greatCircle_of_mul_ne_mul h⟩

/-- Example. The trefoil, the curve `z ↦ (z², z³) / √2` on the Clifford torus of the unit sphere
of `ℂ² = ℝ⁴`, is knotted. -/
theorem isKnotted_trefoil :
    IsKnotted {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
      (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)} := by
  rw [← SphereTrefoil.range_curve_eq_setOf]
  exact ⟨IsTame.of_isEmbedding SphereTrefoil.isEmbedding_tube SphereTrefoil.tube_image_core,
    SphereTrefoil.not_exists_homeomorph_image_range_curve⟩

/-- Example. The figure-eight knot, placed in the sphere, is knotted: its group is that of the
closure of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, and sending the three Artin generators to the reflections
`s r³`, `s r` and `s` of the dihedral group of order `10` respects the relators, while the first
two reflections do not commute. -/
theorem isKnotted_figureEight : IsKnotted figureEight.toSphere.carrier := by
  obtain ⟨w, L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  obtain ⟨L, hL, hisoL⟩ := hL'.exists_isotopic_of_mk_eq (w' := Braid.figureEightWord)
    (hw.trans Braid.ClosedBraid.mk_figureEightWord.symm)
  have hne : Braid.figureEightWord ≠ [] := List.cons_ne_nil _ _
  let c : Fin 3 → DihedralGroup 5 := ![.sr 3, .sr 1, .sr 0]
  have hc : ∀ r ∈ Set.range (Braid.artinRelator Braid.figureEightWord),
      FreeGroup.lift c r = 1 := by
    rintro r ⟨k, rfl⟩
    revert k
    decide +kernel
  refine isKnotted_of_exists_mul_ne_mul (isTame_carrier_toSphere figureEight) ?_
  obtain ⟨x⟩ : Nonempty ↥(figureEight.toSphere.carrierᶜ) := by
    obtain ⟨e, he, hcore, -⟩ := isTame_carrier_toSphere figureEight
    refine ⟨⟨e ((1 : Circle), (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1)), fun hmem => ?_⟩⟩
    rw [← hcore] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    rw [he.injective hqe] at hq
    exact one_ne_zero hq
  obtain ⟨φ⟩ := hL.nonempty_mulEquiv_presentedGroup_complement hne
    (hisoL.symm.trans hiso).symm.toSphere x
  refine ⟨x, φ (PresentedGroup.of 0), φ (PresentedGroup.of 1), fun h => ?_⟩
  have h1 := congrArg (PresentedGroup.toGroup hc)
    (φ.injective ((map_mul φ _ _).trans (h.trans (map_mul φ _ _).symm)))
  rw [map_mul, map_mul, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at h1
  exact absurd h1 (by decide)

/-- Non-example. The unknot is not knotted. -/
theorem not_isKnotted_sphereUnknot : ¬ IsKnotted sphereUnknot := fun h =>
  h.2 (AmbientIsotopic.refl _).coarseEquivalent

/-- Non-example. The great circle `z₁ = 0` is not knotted: a rotation of the sphere moves it onto
the unknot, the great circle `z₂ = 0`. -/
theorem not_isKnotted_greatCircle :
    ¬ IsKnotted {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} :=
  fun h => h.2 ambientIsotopic_sphereUnknot_dualCircle.symm.coarseEquivalent

/-- Non-example. The empty set is not knotted: it is not a knot. -/
theorem not_isKnotted_empty :
    ¬ IsKnotted (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rintro ⟨⟨ν, -, hν, -⟩, -⟩
  have hmem : ν ((1 : Circle), (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) ∈
      ν '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := mem_image_of_mem ν rfl
  rw [hν] at hmem
  exact hmem

/-- Non-example. A trivial knot of `ℝ³`, a smooth knot that is isotopic to the plane circle, is
not knotted when it is placed in the sphere by the inverse stereographic projection. -/
theorem not_isKnotted_carrier_toSphere_of_isUnknot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsUnknot) :
    ¬ IsKnotted K.toSphere.carrier := by
  intro h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 := (Link.IsotopicB.toSphere hK).coarseEquivalent_carrier_sphere
  rw [OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h1
  exact h.2 h1

/-- Property. A non-trivial knot bounds no disc: a smooth knot of the sphere whose image is
knotted has no Seifert surface of genus zero.  The trivial knot is the only knot of genus
zero. -/
theorem IsKnotted.not_isSeifertSurface_disc
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsKnotted K.carrier) : ¬ ∃ F, IsSeifertSurface K F ∧ Surface.IsOfType F 0 1 0 := by
  rintro ⟨F, hF, h0⟩
  have h := hF.coarseEquivalent_unknot_toSphere h0
  rw [OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h
  exact hK.2 h

/-- Property. A knotted set is not ambient isotopic to the unknot: no continuous family of
homeomorphisms of the sphere, starting at the identity, moves it onto the round circle. -/
theorem IsKnotted.not_ambientIsotopic {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsKnotted C) : ¬ AmbientIsotopic C sphereUnknot := fun h =>
  hC.2 h.coarseEquivalent

/-- Property. Every homeomorphism of the sphere onto itself, for instance a reflection, carries
knotted sets to knotted sets: the mirror image of a non-trivial knot is a non-trivial knot. -/
theorem IsKnotted.image_homeomorph {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsKnotted C)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsKnotted (f '' C) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ν, hν, rfl, -⟩ := hC.1
    exact IsTame.of_isEmbedding (f.isEmbedding.comp hν) (by rw [image_comp])
  · rintro ⟨g, hg⟩
    refine hC.2 ⟨f.trans g, ?_⟩
    rw [← hg, ← image_comp]
    rfl

/-- Property. A set ambient isotopic to a knotted set is knotted. -/
theorem IsKnotted.of_ambientIsotopic
    {C C' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsKnotted C)
    (h : AmbientIsotopic C C') : IsKnotted C' := by
  obtain ⟨f, hf⟩ := h.exists_homeomorph
  rw [← hf]
  exact hC.image_homeomorph f

/-- Property. A knotted set is a simple closed curve: it is homeomorphic to the circle. -/
theorem IsKnotted.nonempty_homeomorph_circle
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsKnotted C) :
    Nonempty (C ≃ₜ Circle) := by
  obtain ⟨ν, hν, rfl, -⟩ := hC.1
  exact nonempty_homeomorph_circle_image_core hν

/-! ### Balls -/

/-- Property. A subset of a set that lies in a ball lies in a ball. -/
theorem LiesInBall.mono {X : Type*} [TopologicalSpace X] {S T : Set X} (hT : LiesInBall T)
    (h : S ⊆ T) : LiesInBall S := by
  obtain ⟨b, hb, hsub⟩ := hT
  exact ⟨b, hb, h.trans hsub⟩

/-- Example. In Euclidean `3`-space the open unit ball lies in a ball, the closed unit ball. -/
theorem liesInBall_unitBall : LiesInBall (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨Subtype.val, IsEmbedding.subtypeVal, fun x hx => ?_⟩
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  exact ⟨⟨x, mem_closedBall_zero_iff.2 hx'.le⟩, hx', rfl⟩

/-- Example. The meridian circle `{1} × {|w| = 1 / 2}` of the solid torus lies in a ball. -/
theorem liesInBall_meridianCircle :
    LiesInBall {p : Circle × Metric.closedBall (0 : ℂ) 1 | p.1 = 1 ∧ ‖(p.2 : ℂ)‖ = 1 / 2} :=
  ⟨meridianBall, isEmbedding_meridianBall, meridianCircle_subset_image_meridianBall⟩

/-- Non-example. The core circle of the solid torus lies in no ball: it winds once around the
solid torus. -/
theorem not_liesInBall_core :
    ¬ LiesInBall {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := by
  rintro ⟨b, hb, hsub⟩
  exact not_core_subset_range hb (hsub.trans (image_subset_range _ _))

/-- Property. A compact set that lies in a ball lies in a smaller concentric ball: some embedded
closed `3`-ball contains it in the image of a closed ball of radius less than `1`. -/
theorem LiesInBall.exists_lt_one {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
    (hS : IsCompact S) (h : LiesInBall S) :
    ∃ (b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X) (r : ℝ), IsEmbedding b ∧
      r < 1 ∧ S ⊆ b '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ r} := by
  obtain ⟨b, hb, hsub⟩ := h
  have hlt : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, b x ∈ S →
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hsub hx
    rw [← hb.injective hyx]
    exact hy
  rcases (b ⁻¹' S).eq_empty_or_nonempty with hempty | hne
  · refine ⟨b, 0, hb, zero_lt_one, fun p hp => ?_⟩
    obtain ⟨y, -, rfl⟩ := hsub hp
    have : y ∈ b ⁻¹' S := hp
    rw [hempty] at this
    exact absurd this (notMem_empty y)
  · have hcomp : IsCompact (b ⁻¹' S) := (hS.isClosed.preimage hb.continuous).isCompact
    obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne
      (continuous_subtype_val.norm.continuousOn
        (s := b ⁻¹' S) (f := fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          ‖(x : EuclideanSpace ℝ (Fin 3))‖))
    refine ⟨b, ‖(x₀ : EuclideanSpace ℝ (Fin 3))‖, hb, hlt x₀ hx₀, fun p hp => ?_⟩
    obtain ⟨y, -, rfl⟩ := hsub hp
    exact ⟨y, hmax (a := y) hp, rfl⟩

/-! ### Patterns -/

/-- Property. A tame closed curve in the solid torus that winds `n` times around it, with `n`
different from `0`, `1` and `-1`, is a pattern. -/
theorem isPattern_range_of_fst_eq_zpow {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ -1)
    {γ : Circle → Circle × Metric.closedBall (0 : ℂ) 1} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hfst : ∀ z, (γ z).1 = z ^ n) (htame : ∃ ν, IsTube (range γ) ν) :
    IsPattern (range γ) := by
  refine ⟨htame, ?_, not_ambientIsotopic_core_of_fst_eq_zpow h1 h2 hγ hinj hfst⟩
  rintro ⟨b, hb, hsub⟩
  exact not_range_subset_range_of_fst_eq_zpow h0 hγ hfst hb
    (hsub.trans (image_subset_range _ _))

/-- Example. The curve `z ↦ (zⁿ, z / 2)`, which lies on the torus of radius `1 / 2` and winds `n`
times around the solid torus, is a pattern for every integer `n` other than `0`, `1` and `-1`. -/
theorem isPattern_windingCurve {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ -1) :
    IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 |
      ∃ z : Circle, p.1 = z ^ n ∧ (p.2 : ℂ) = (z : ℂ) / 2} := by
  rw [← range_windingCurve_eq_setOf]
  exact isPattern_range_of_fst_eq_zpow h0 h1 h2 (continuous_windingCurve n)
    (injective_windingCurve n) (windingCurve_fst n) (exists_isTube_range_windingCurve n)

/-- Example. The clasp knot, the set of the points `(exp (3π/2 · c), (s / 2) · exp (3π/8 · c))`
of the solid torus with `c² + s² = 1`, is a pattern.  It is a thin loop that runs three quarters
of a turn forward and back from its middle and turns by a quarter turn for each full turn, so
that its two ends hook into each other: it bounds a disc with one clasp, as the patterns of the
Whitehead doubles do. -/
theorem isPattern_claspKnot :
    IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 | ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      p.1 = Circle.exp (3 * Real.pi / 2 * c) ∧
        (p.2 : ℂ) = ((s / 2 : ℝ) : ℂ) * Circle.exp (3 * Real.pi / 8 * c)} := by
  rw [← range_claspCurve_eq_setOf]
  exact ⟨exists_isTube_range_claspCurve, fun ⟨b, hb, hsub⟩ =>
    not_range_claspCurve_subset_range hb (hsub.trans (image_subset_range _ _)),
    not_ambientIsotopic_range_claspCurve_core⟩

/-- Property. A pattern need not wind around the solid torus: some pattern is the image of a
closed curve that is homotopic, inside the solid torus, to a constant curve.  The clasp knot is
such a pattern. -/
theorem exists_isPattern_nullhomotopic :
    ∃ γ : Circle → Circle × Metric.closedBall (0 : ℂ) 1, IsPattern (range γ) ∧
      ∃ H : unitInterval × Circle → Circle × Metric.closedBall (0 : ℂ) 1, Continuous H ∧
        (∀ z, H (0, z) = γ z) ∧ ∀ z z', H (1, z) = H (1, z') := by
  refine ⟨claspCurve, ?_, exists_nullhomotopy_claspCurve⟩
  rw [range_claspCurve_eq_setOf]
  exact isPattern_claspKnot

/-- Property. A tame knot of the solid torus that lies in no ball is a pattern as soon as some
embedding of the solid torus in the sphere carries it to a set that no homeomorphism of the
sphere maps onto the image of the core.  Indeed an isotopy of the solid torus onto the core
spreads over a collar of the tube, so that a knot isotopic to the core is carried by every tube
to a knot equivalent to the core of the tube. -/
theorem isPattern_of_not_coarseEquivalent_image
    {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)} (hP : ∃ ν, IsTube P ν) (hball : ¬ LiesInBall P)
    {e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (he : IsEmbedding e)
    (h : ¬ CoarseEquivalent (e '' P)
      (e '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0})) : IsPattern P :=
  ⟨hP, hball, fun hiso =>
    h (coarseEquivalent_image_of_ambientIsotopic_core he.continuous he.injective hiso)⟩

/-- Property. A tame knot of the solid torus that lies in no ball of it is a pattern if it is
knotted in the sphere, that is, if some tube around a trivial knot carries it to a non-trivial
knot. -/
theorem isPattern_of_isKnotted_image
    {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)} (hP : ∃ ν, IsTube P ν) (hball : ¬ LiesInBall P)
    {e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (he : IsEmbedding e)
    (hcore : ¬ IsKnotted (e '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0}))
    (hK : IsKnotted (e '' P)) : IsPattern P := by
  refine isPattern_of_not_coarseEquivalent_image hP hball he fun ⟨f, hf⟩ => ?_
  have hc : CoarseEquivalent (e '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0})
      sphereUnknot := by
    by_contra hne
    exact hcore ⟨IsTame.of_isEmbedding he rfl, hne⟩
  obtain ⟨g, hg⟩ := hc
  refine hK.2 ⟨f.trans g, ?_⟩
  rw [← hg, ← hf]
  exact image_comp g f (e '' P)

/-- Example. The knotted core, the core of the solid torus with a trefoil tied in it, is a
pattern.  It is the set of the points `(r u, r z³ / 2)` with `z` on the unit circle,
`u = 3 z² - 2 z̄² + 2 z³` and `r` positive, so that `r = 1 / ‖u‖`.  The tube
`(ζ, w) ↦ ((3 v + 2 v̄) / 5, 2 w)`, `v = ζ - 4 w`, pushed radially to the sphere, is a tube
around the unknot, and it carries this curve to the trefoil `z ↦ (z², z³) / √2`. -/
theorem isPattern_knottedCore :
    IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 | ∃ (z : Circle) (r : ℝ), 0 < r ∧
      (p.1 : ℂ) = r * (3 * (z : ℂ) ^ 2 - 2 * (starRingEnd ℂ (z : ℂ)) ^ 2 + 2 * (z : ℂ) ^ 3) ∧
        (p.2 : ℂ) = r * (z : ℂ) ^ 3 / 2} := by
  rw [← range_knottedCoreCurve_eq_setOf]
  refine isPattern_of_isKnotted_image exists_isTube_range_knottedCoreCurve (fun ⟨b, hb, hsub⟩ =>
    not_range_knottedCoreCurve_subset_range hb (hsub.trans (image_subset_range _ _)))
    isEmbedding_knottedCoreTube ?_ ?_
  · rw [knottedCoreTube_image_core]
    exact not_isKnotted_sphereUnknot
  · rw [knottedCoreTube_image_range_knottedCoreCurve, SphereTrefoil.range_curve_eq_setOf]
    exact isKnotted_trefoil

/-- Property. A pattern may wind once around the solid torus, and even cross a meridian disc
once: some pattern is the image of a closed curve that is homotopic, inside the solid torus, to
the core `z ↦ (z, 0)` and that meets the disc `{1} × D²` in a single point.  The knotted core is
such a pattern; so being a pattern is not decided by the homotopy class of the knot, nor by the
number of its points on a meridian disc. -/
theorem exists_isPattern_homotopic_core :
    ∃ γ : Circle → Circle × Metric.closedBall (0 : ℂ) 1, IsPattern (range γ) ∧
      (∃ H : unitInterval × Circle → Circle × Metric.closedBall (0 : ℂ) 1, Continuous H ∧
        (∀ z, (H (0, z)).1 = z ∧ ((H (0, z)).2 : ℂ) = 0) ∧ ∀ z, H (1, z) = γ z) ∧
        ∃ p₀, range γ ∩ {p | p.1 = 1} = {p₀} := by
  refine ⟨knottedCoreCurve, ?_, exists_homotopy_core_knottedCoreCurve,
    _, range_knottedCoreCurve_inter_eq⟩
  rw [range_knottedCoreCurve_eq_setOf]
  exact isPattern_knottedCore

/-- Non-example. The core circle of the solid torus is not a pattern: it is isotopic to
itself. -/
theorem not_isPattern_core :
    ¬ IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := fun h =>
  h.2.2 (AmbientIsotopic.refl _)

/-- Non-example. The meridian circle `{1} × {|w| = 1 / 2}` of the solid torus is not a pattern:
it lies in a ball. -/
theorem not_isPattern_meridianCircle :
    ¬ IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 | p.1 = 1 ∧ ‖(p.2 : ℂ)‖ = 1 / 2} :=
  fun h => h.2.1 liesInBall_meridianCircle

/-- Non-example. The curve `z ↦ (z⁰, z / 2)`, which does not wind around the solid torus, is not
a pattern: it is the meridian circle. -/
theorem not_isPattern_windingCurve_zero :
    ¬ IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 |
      ∃ z : Circle, p.1 = z ^ (0 : ℤ) ∧ (p.2 : ℂ) = (z : ℂ) / 2} := by
  rw [← range_windingCurve_eq_setOf, range_windingCurve_zero]
  exact not_isPattern_meridianCircle

/-- Non-example. The graph `{(ζ, g(ζ))}` of a continuous map `g` from the circle to the open unit
disc is not a pattern: Möbius transformations of the disc fibres move it onto the core.  So the
last clause excludes every curve isotopic to the core, not the core alone. -/
theorem not_isPattern_graph {g : Circle → ℂ} (hg : Continuous g) (hg1 : ∀ ζ, ‖g ζ‖ < 1) :
    ¬ IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = g p.1} := fun h =>
  h.2.2 (ambientIsotopic_graph_core hg hg1)

/-- Value. The curve `z ↦ (zⁿ, z / 2)` is a pattern exactly when `n` is not `0`, `1` or `-1`:
for `n = 0` it is a meridian circle, which lies in a ball, and for `n = ±1` it is the graph
`{(ζ, ζ^{±1} / 2)}`, which is isotopic to the core. -/
theorem isPattern_windingCurve_iff (n : ℤ) :
    IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 |
      ∃ z : Circle, p.1 = z ^ n ∧ (p.2 : ℂ) = (z : ℂ) / 2} ↔ n ≠ 0 ∧ n ≠ 1 ∧ n ≠ -1 := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => isPattern_windingCurve h.1 h.2.1 h.2.2⟩
  · rintro rfl
    exact not_isPattern_windingCurve_zero h
  · rintro rfl
    have hset : {p : Circle × Metric.closedBall (0 : ℂ) 1 |
        ∃ z : Circle, p.1 = z ^ (1 : ℤ) ∧ (p.2 : ℂ) = (z : ℂ) / 2} =
        {p | (p.2 : ℂ) = (p.1 : ℂ) / 2} := by
      ext p
      constructor
      · rintro ⟨z, hz, hp⟩
        rw [zpow_one] at hz
        change (p.2 : ℂ) = (p.1 : ℂ) / 2
        rw [hp, hz]
      · intro hp
        exact ⟨p.1, (zpow_one _).symm, hp⟩
    rw [hset] at h
    refine not_isPattern_graph (g := fun ζ : Circle => (ζ : ℂ) / 2)
      (continuous_circle_coe.div_const 2) (fun ζ => ?_) h
    rw [norm_div, Circle.norm_coe]
    norm_num
  · rintro rfl
    have hset : {p : Circle × Metric.closedBall (0 : ℂ) 1 |
        ∃ z : Circle, p.1 = z ^ (-1 : ℤ) ∧ (p.2 : ℂ) = (z : ℂ) / 2} =
        {p | (p.2 : ℂ) = ((p.1⁻¹ : Circle) : ℂ) / 2} := by
      ext p
      constructor
      · rintro ⟨z, hz, hp⟩
        rw [zpow_neg_one] at hz
        change (p.2 : ℂ) = ((p.1⁻¹ : Circle) : ℂ) / 2
        rw [hp, hz, inv_inv]
      · intro hp
        exact ⟨p.1⁻¹, by rw [zpow_neg_one, inv_inv], hp⟩
    rw [hset] at h
    refine not_isPattern_graph (g := fun ζ : Circle => ((ζ⁻¹ : Circle) : ℂ) / 2)
      ((continuous_circle_coe.comp continuous_inv).div_const 2) (fun ζ => ?_) h
    rw [norm_div, Circle.norm_coe]
    norm_num

/-- Property. A pattern lies in the interior of the solid torus: the disc coordinates of its
points have modulus less than `1`.  This is invariance of domain, applied to a tube of the
pattern. -/
theorem IsPattern.norm_lt_one {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)} (hP : IsPattern P)
    {p : Circle × Metric.closedBall (0 : ℂ) 1} (hp : p ∈ P) : ‖(p.2 : ℂ)‖ < 1 :=
  norm_lt_one_of_isTube hP.1 hp

/-- Property. A pattern meets every meridian disc `{z} × D²` of the solid torus: a compact set
in the interior that misses one of these discs lies in a ball, the thickened complementary arc.
So the boundary torus of the solid torus has no meridian compressing disc in the complement of
the pattern. -/
theorem IsPattern.exists_mem_fst_eq {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)}
    (hP : IsPattern P) (z : Circle) : ∃ p ∈ P, p.1 = z := by
  by_contra hz
  simp only [not_exists, not_and] at hz
  refine hP.2.1 ?_
  have hPc : IsCompact P := by
    obtain ⟨ν, hν, rfl, -⟩ := hP.1
    exact isCompact_core.image hν.continuous
  let c : Circle := z * Circle.exp Real.pi
  let a : Circle × Metric.closedBall (0 : ℂ) 1 → ℝ := fun p => Complex.arg ((p.1 / c : Circle) : ℂ)
  have hslit : ∀ p ∈ P, ((p.1 / c : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro p hp
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => hz p hp ?_, Circle.coe_ne_zero _⟩
    have h1 : p.1 / c = Circle.exp Real.pi := by rw [← harg, Circle.exp_arg]
    rw [div_eq_iff_eq_mul] at h1
    rw [h1]
    calc Circle.exp Real.pi * c
        = z * (Circle.exp Real.pi * Circle.exp Real.pi) := mul_left_comm _ _ _
      _ = z := by rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi, mul_one]
  have ha : ∀ p ∈ P, a p / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro p hp
    have h2 := (Complex.mem_slitPlane_iff_arg.1 (hslit p hp)).1
    have h3 := Complex.neg_pi_lt_arg ((p.1 / c : Circle) : ℂ)
    have h4 := lt_of_le_of_ne (Complex.arg_le_pi _) h2
    constructor <;> simp only [a] <;> linarith
  let u : Circle × Metric.closedBall (0 : ℂ) 1 → ℝ := fun p => Real.tan (a p / 2)
  let v : Circle × Metric.closedBall (0 : ℂ) 1 → ℂ := fun p =>
    (Real.sqrt (1 - ‖(p.2 : ℂ)‖ ^ 2))⁻¹ • (p.2 : ℂ)
  have hpos : ∀ p ∈ P, 0 < 1 - ‖(p.2 : ℂ)‖ ^ 2 := fun p hp => by
    nlinarith [hP.norm_lt_one hp, norm_nonneg (p.2 : ℂ)]
  have hu : ContinuousOn u P := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Continuous fun q : Circle × Metric.closedBall (0 : ℂ) 1 =>
        ((q.1 / c : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_fst.div' (continuous_const (y := c)))
    have h2 : ContinuousAt a p :=
      (Complex.continuousAt_arg (hslit p hp)).comp (f := fun q : Circle × _ =>
        ((q.1 / c : Circle) : ℂ)) h1.continuousAt
    exact (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo (ha p hp)).ne').comp
      (f := fun q => a q / 2) (h2.div_const 2)
  have hv : ContinuousOn v P := by
    have hw : Continuous fun q : Circle × Metric.closedBall (0 : ℂ) 1 => (q.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    refine ContinuousOn.smul (ContinuousOn.inv₀
      (Real.continuous_sqrt.comp (continuous_const.sub (hw.norm.pow 2))).continuousOn
      fun p hp => ?_) hw.continuousOn
    exact (Real.sqrt_pos.2 (hpos p hp)).ne'
  obtain ⟨N, hN⟩ := hPc.exists_bound_of_continuousOn
    ((hu.pow 2).add (hv.norm.pow 2))
  let R : ℝ := |N| + 1
  have hR : 0 < R := by positivity
  let toC : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => ⟨x 1, x 2⟩
  have hcoord : ∀ i : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have htoC : Continuous toC :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hcoord 1).prodMk (hcoord 2))
  let b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Circle × Metric.closedBall (0 : ℂ) 1 := fun x =>
    (c * Circle.exp (2 * Real.arctan (R * x.1 0)),
      Set.inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall (R • toC x.1)))
  have hb : Continuous b :=
    (continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul
      (Real.continuous_arctan.comp (continuous_const.mul
        ((hcoord 0).comp continuous_subtype_val)))))).prodMk
      ((continuous_inclusion Metric.ball_subset_closedBall).comp
        (Homeomorph.unitBall.continuous.comp
        ((htoC.comp continuous_subtype_val).const_smul R)))
  have hbi : Function.Injective b := by
    intro x y hxy
    have h1 := mul_left_cancel (congrArg Prod.fst hxy)
    have hx := Real.arctan_mem_Ioo (R * x.1 0)
    have hy := Real.arctan_mem_Ioo (R * y.1 0)
    have h2 : 2 * Real.arctan (R * x.1 0) = 2 * Real.arctan (R * y.1 0) :=
      Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by linarith)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ h1
    have e0 : x.1 0 = y.1 0 := mul_left_cancel₀ hR.ne' (Real.arctan_injective (by linarith))
    have h3 : toC x.1 = toC y.1 := smul_right_injective ℂ hR.ne'
      (Homeomorph.unitBall.injective
        (Set.inclusion_injective Metric.ball_subset_closedBall (congrArg Prod.snd hxy)))
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact e0
    · exact congrArg Complex.re h3
    · exact congrArg Complex.im h3
  refine ⟨b, (hb.isClosedEmbedding hbi).isEmbedding, fun p hp => ?_⟩
  let x : EuclideanSpace ℝ (Fin 3) := !₂[u p / R, (v p).re / R, (v p).im / R]
  have hx : ‖x‖ < 1 := by
    have h1 : ‖x‖ ^ 2 = (u p ^ 2 + ‖v p‖ ^ 2) / R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
      simp only [x, Real.norm_eq_abs, sq_abs]
      simp
      ring_nf
    have h2 : u p ^ 2 + ‖v p‖ ^ 2 ≤ |N| := by
      have := hN p hp
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self N))
    have h3 : u p ^ 2 + ‖v p‖ ^ 2 < R ^ 2 := by
      simp only [R]
      nlinarith [abs_nonneg N]
    nlinarith [(div_lt_one (pow_pos hR 2)).2 h3, norm_nonneg x]
  have h0 : R * x 0 = u p := by
    simp [x]
    field_simp
  have h12 : R • toC x = v p := by
    apply Complex.ext <;> simp [x, toC] <;> field_simp
  refine ⟨⟨x, mem_closedBall_zero_iff.2 hx.le⟩, hx, Prod.ext ?_ (Subtype.ext ?_)⟩
  · change c * Circle.exp (2 * Real.arctan (R * x 0)) = p.1
    rw [h0, Real.arctan_tan (ha p hp).1 (ha p hp).2, mul_div_cancel₀ _ two_ne_zero,
      Circle.exp_arg, mul_div_cancel]
  · change ((Homeomorph.unitBall (R • toC x) : Metric.ball (0 : ℂ) 1) : ℂ) = (p.2 : ℂ)
    rw [h12]
    exact congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply
      ⟨(p.2 : ℂ), mem_ball_zero_iff.2 (hP.norm_lt_one hp)⟩)

/-- Non-example. The longitude `S¹ × {1}` on the boundary torus is not a pattern: a pattern lies
in the interior of the solid torus. -/
theorem not_isPattern_boundaryLongitude :
    ¬ IsPattern {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 1} := by
  intro h
  have hmem : ((1 : Circle), (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) ∈
      {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 1} := rfl
  have hlt := h.norm_lt_one hmem
  simp at hlt

/-- Non-example. The empty set is not a pattern. -/
theorem not_isPattern_empty : ¬ IsPattern (∅ : Set (Circle × Metric.closedBall (0 : ℂ) 1)) := by
  rintro ⟨⟨ν, -, hν, -⟩, -⟩
  have hmem : ν ((1 : Circle), (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) ∈
      ν '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := mem_image_of_mem ν rfl
  rw [hν] at hmem
  exact hmem

/-- Property. A pattern is a simple closed curve: it is homeomorphic to the circle. -/
theorem IsPattern.nonempty_homeomorph_circle {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)}
    (hP : IsPattern P) : Nonempty (P ≃ₜ Circle) := by
  obtain ⟨ν, hν, rfl, -⟩ := hP.1
  exact nonempty_homeomorph_circle_image_core hν

/-- Property. A homeomorphism of the solid torus onto itself that maps the core circle onto
itself, such as the twist `(z, w) ↦ (z, z w)`, carries patterns to patterns. -/
theorem IsPattern.image_homeomorph {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)}
    (hP : IsPattern P)
    (f : Circle × Metric.closedBall (0 : ℂ) 1 ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1)
    (hf : f '' {p | (p.2 : ℂ) = 0} = {p | (p.2 : ℂ) = 0}) : IsPattern (f '' P) := by
  have hinv : ∀ S : Set (Circle × Metric.closedBall (0 : ℂ) 1), f.symm '' (f '' S) = S :=
    fun S => by
      rw [image_image]
      simp
  refine ⟨?_, ?_, fun h => hP.2.2 ?_⟩
  · obtain ⟨ν, hν, rfl, -⟩ := hP.1
    exact exists_isTube_of_isEmbedding_solidTorus (f.isEmbedding.comp hν) (by rw [image_comp])
  · rintro ⟨b, hb, hsub⟩
    refine hP.2.1 ⟨f.symm ∘ b, f.symm.isEmbedding.comp hb, fun p hp => ?_⟩
    obtain ⟨x, hx, hxp⟩ := hsub (mem_image_of_mem f hp)
    exact ⟨x, hx, by simp [hxp]⟩
  · have h' := h.image f.symm
    have hU : f.symm '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} =
        {p | (p.2 : ℂ) = 0} := by
      conv_lhs => rw [← hf]
      exact hinv _
    rw [hinv, hU] at h'
    exact h'

/-- Property. A subset of the solid torus that is ambient isotopic, in the solid torus, to a
pattern is a pattern. -/
theorem IsPattern.of_ambientIsotopic {P P' : Set (Circle × Metric.closedBall (0 : ℂ) 1)}
    (hP : IsPattern P) (h : AmbientIsotopic P P') : IsPattern P' := by
  refine ⟨?_, ?_, fun hc => hP.2.2 (h.trans hc)⟩
  · obtain ⟨ν, hν, rfl, -⟩ := hP.1
    obtain ⟨f, -, -, rfl⟩ := h
    exact exists_isTube_of_isEmbedding_solidTorus ((f 1).isEmbedding.comp hν) (by rw [image_comp])
  · rintro ⟨b, hb, hsub⟩
    obtain ⟨f, -, -, rfl⟩ := h
    refine hP.2.1 ⟨(f 1).symm ∘ b, (f 1).symm.isEmbedding.comp hb, fun p hp => ?_⟩
    obtain ⟨x, hx, hxp⟩ := hsub (mem_image_of_mem (f 1) hp)
    exact ⟨x, hx, by simp [hxp]⟩

/-- Property. In the clause on balls the open ball may be replaced by the concentric closed
balls of radius less than `1`: a pattern is a tame knot in the solid torus that is not isotopic
to the core circle and is contained in no set `b '' {|x| ≤ r}`, for `b` an embedding of the
closed unit ball and `r < 1`. -/
theorem isPattern_iff_not_subset_smaller_ball {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)} :
    IsPattern P ↔ (∃ ν, IsTube P ν) ∧
      (∀ (b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          Circle × Metric.closedBall (0 : ℂ) 1) (r : ℝ), IsEmbedding b → r < 1 →
        ¬ P ⊆ b '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ r}) ∧
      ¬ AmbientIsotopic P {p | (p.2 : ℂ) = 0} := by
  constructor
  · rintro ⟨h1, h3, h4⟩
    refine ⟨h1, fun b r hb hr hsub => h3 ⟨b, hb, hsub.trans (image_mono fun x hx => ?_)⟩, h4⟩
    exact lt_of_le_of_lt hx hr
  · rintro ⟨h1, h3, h4⟩
    refine ⟨h1, fun hball => ?_, h4⟩
    have hPc : IsCompact P := by
      obtain ⟨ν, hν, rfl, -⟩ := h1
      exact isCompact_core.image hν.continuous
    obtain ⟨b, r, hb, hr, hsub⟩ := hball.exists_lt_one hPc
    exact h3 b r hb hr hsub

/-! ### Satellite knots -/

/-- Example. Cables of the trefoil are satellite knots.  The tube `(s, w) ↦ (s² (1 + w / 2), s³)`,
pushed radially to the sphere, is a tube around the trefoil `s ↦ (s², s³) / √2`, and it carries
the pattern `z ↦ (zⁿ, z / 2)` to the curve of the points of the sphere that are positive
multiples of `(z²ⁿ (1 + z / 4), z³ⁿ)`: this curve runs `n` times along the trefoil and once
around it, and it is a satellite knot for every integer `n` other than `0`, `1` and `-1`. -/
theorem isSatellite_trefoilCable {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ -1) :
    IsSatellite {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ (z : Circle) (c : ℝ), 0 < c ∧
        (⟨x.1 0, x.1 1⟩ : ℂ) = c * ((z : ℂ) ^ (2 * n) * (1 + (z : ℂ) / 4)) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = c * (z : ℂ) ^ (3 * n)} := by
  rw [← SphereTrefoil.tube_image_setOf]
  refine isSatellite_iff_exists_isEmbedding.2
    ⟨SphereTrefoil.tube, _, SphereTrefoil.isEmbedding_tube, ?_,
    isPattern_windingCurve h0 h1 h2, rfl⟩
  rw [SphereTrefoil.tube_image_core, SphereTrefoil.range_curve_eq_setOf]
  exact isKnotted_trefoil

/-- Example. A satellite knot whose pattern does not wind around the solid torus: the image of
the clasp knot under the tube `(s, w) ↦ (s² (1 + w / 2), s³)` around the trefoil, pushed radially
to the sphere.  It is the set of the points of the sphere that are positive multiples of
`(ζ² (1 + (s / 4) η), ζ³)`, where `ζ = exp (3π/2 · c)`, `η = exp (3π/8 · c)` and `c² + s² = 1`:
a thin loop along the trefoil whose two ends hook into each other, as in a Whitehead double of
the trefoil. -/
theorem isSatellite_trefoilClasp :
    IsSatellite {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ c s r : ℝ,
      c ^ 2 + s ^ 2 = 1 ∧ 0 < r ∧
        (⟨x.1 0, x.1 1⟩ : ℂ) = r * ((Circle.exp (3 * Real.pi / 2 * c) : ℂ) ^ 2 *
          (1 + ((s / 4 : ℝ) : ℂ) * (Circle.exp (3 * Real.pi / 8 * c) : ℂ))) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = r * (Circle.exp (3 * Real.pi / 2 * c) : ℂ) ^ 3} := by
  have hset : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ c s r : ℝ,
      c ^ 2 + s ^ 2 = 1 ∧ 0 < r ∧
        (⟨x.1 0, x.1 1⟩ : ℂ) = r * ((Circle.exp (3 * Real.pi / 2 * c) : ℂ) ^ 2 *
          (1 + ((s / 4 : ℝ) : ℂ) * (Circle.exp (3 * Real.pi / 8 * c) : ℂ))) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = r * (Circle.exp (3 * Real.pi / 2 * c) : ℂ) ^ 3} =
      SphereTrefoil.tube '' range claspCurve := by
    ext x
    constructor
    · rintro ⟨c, s, r, hcs, hr, h1, h2⟩
      obtain ⟨z, rfl, rfl⟩ := exists_circle_re_im hcs
      refine ⟨claspCurve z, ⟨z, rfl⟩, (SphereTrefoil.tube_eq_iff _ _).2 ⟨r, hr, ?_, ?_⟩⟩
      · rw [h1, claspCurve_fst, claspCurve_snd]
        push_cast
        ring
      · rw [h2, claspCurve_fst]
    · rintro ⟨_, ⟨z, rfl⟩, hx⟩
      obtain ⟨r, hr, h1, h2⟩ := (SphereTrefoil.tube_eq_iff _ _).1 hx
      refine ⟨_, _, r, (circle_re_im z).2.2, hr, ?_, ?_⟩
      · rw [h1, claspCurve_fst, claspCurve_snd]
        push_cast
        ring
      · rw [h2, claspCurve_fst]
  rw [hset]
  refine isSatellite_iff_exists_isEmbedding.2
    ⟨SphereTrefoil.tube, _, SphereTrefoil.isEmbedding_tube, ?_, ?_, rfl⟩
  · rw [SphereTrefoil.tube_image_core, SphereTrefoil.range_curve_eq_setOf]
    exact isKnotted_trefoil
  · rw [range_claspCurve_eq_setOf]
    exact isPattern_claspKnot

/-- Example. A satellite knot whose pattern winds once around the solid torus: the image of the
knotted core under the tube `(s, w) ↦ (s² (1 + w / 2), s³)` around the trefoil, pushed radially
to the sphere.  It is the set of the points of the sphere that are positive multiples of
`(u² (‖u‖ + z³ / 4), u³)`, where `z` is on the unit circle and `u = 3 z² - 2 z̄² + 2 z³`: the
trefoil with a second knot tied in it, as in a connected sum of two trefoils. -/
theorem isSatellite_trefoilKnottedCore :
    IsSatellite {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ (z : Circle) (u : ℂ) (c : ℝ),
        u = 3 * (z : ℂ) ^ 2 - 2 * (starRingEnd ℂ (z : ℂ)) ^ 2 + 2 * (z : ℂ) ^ 3 ∧ 0 < c ∧
          (⟨x.1 0, x.1 1⟩ : ℂ) = c * (u ^ 2 * ((‖u‖ : ℂ) + (z : ℂ) ^ 3 / 4)) ∧
            (⟨x.1 2, x.1 3⟩ : ℂ) = c * u ^ 3} := by
  rw [← tube_image_range_knottedCoreCurve]
  refine isSatellite_iff_exists_isEmbedding.2
    ⟨SphereTrefoil.tube, _, SphereTrefoil.isEmbedding_tube, ?_, ?_, rfl⟩
  · rw [SphereTrefoil.tube_image_core, SphereTrefoil.range_curve_eq_setOf]
    exact isKnotted_trefoil
  · rw [range_knottedCoreCurve_eq_setOf]
    exact isPattern_knottedCore

/-- Property. A satellite knot is tame: the image of a tube of the pattern under the tube of the
companion is a tube around it. -/
theorem IsSatellite.isTame {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsSatellite K) : IsTame K := by
  obtain ⟨e, P, he, -, ⟨⟨ν, hν, rfl, -⟩, -⟩, rfl⟩ := isSatellite_iff_exists_isEmbedding.1 hK
  exact IsTame.of_isEmbedding (he.comp hν) (by rw [image_comp])

/-- Property. A satellite knot is a simple closed curve: it is homeomorphic to the circle. -/
theorem IsSatellite.nonempty_homeomorph_circle
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsSatellite K) :
    Nonempty (K ≃ₜ Circle) := by
  obtain ⟨e, P, he, -, ⟨⟨ν, hν, rfl, -⟩, -⟩, rfl⟩ := isSatellite_iff_exists_isEmbedding.1 hK
  rw [← image_comp]
  exact nonempty_homeomorph_circle_image_core (he.comp hν)

/-- Property. A satellite knot lies in the interior of a tube around a knotted companion: it is
contained in the image of the open solid torus under an embedding of the solid torus whose core
circle goes to a non-trivial knot. -/
theorem IsSatellite.exists_isKnotted_subset
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsSatellite K) :
    ∃ e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding e ∧ IsKnotted (e '' {p | (p.2 : ℂ) = 0}) ∧
        K ⊆ e '' {p | ‖(p.2 : ℂ)‖ < 1} := by
  obtain ⟨e, P, he, hc, hP, rfl⟩ := isSatellite_iff_exists_isEmbedding.1 hK
  exact ⟨e, he, hc, image_mono fun p hp => hP.norm_lt_one hp⟩

/-- Property. The construction works for every companion and every pattern: a non-trivial knot
has a tube, and the tube carries every pattern to a satellite knot. -/
theorem IsKnotted.exists_isSatellite {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsKnotted C) {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)} (hP : IsPattern P) :
    ∃ e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding e ∧ e '' {p | (p.2 : ℂ) = 0} = C ∧ IsSatellite (e '' P) := by
  obtain ⟨e, he, hcore, -⟩ := hC.1
  exact ⟨e, he, hcore,
    isSatellite_iff_exists_isEmbedding.2 ⟨e, P, he, hcore.symm ▸ hC, hP, rfl⟩⟩

/-- Example. A satellite of the figure-eight knot: some tube around the figure-eight knot carries
the clasp knot to a satellite knot, a knot of the kind of the Whitehead doubles of the
figure-eight knot. -/
theorem exists_isSatellite_figureEightClasp :
    ∃ e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding e ∧ e '' {p | (p.2 : ℂ) = 0} = figureEight.toSphere.carrier ∧
        IsSatellite (e '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | ∃ c s : ℝ,
          c ^ 2 + s ^ 2 = 1 ∧ p.1 = Circle.exp (3 * Real.pi / 2 * c) ∧
            (p.2 : ℂ) = ((s / 2 : ℝ) : ℂ) * Circle.exp (3 * Real.pi / 8 * c)}) :=
  isKnotted_figureEight.exists_isSatellite isPattern_claspKnot

/-- Property. A satellite knot meets every meridian disc of a tube around a knotted companion and
lies in the interior of this tube: the boundary torus of the tube has no meridian compressing
disc away from the knot. -/
theorem IsSatellite.exists_tube_meets_meridianDiscs
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsSatellite K) :
    ∃ e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding e ∧ IsKnotted (e '' {p | (p.2 : ℂ) = 0}) ∧
        K ⊆ e '' {p | ‖(p.2 : ℂ)‖ < 1} ∧ ∀ z : Circle, (K ∩ e '' {p | p.1 = z}).Nonempty := by
  obtain ⟨e, P, he, hc, hP, rfl⟩ := isSatellite_iff_exists_isEmbedding.1 hK
  refine ⟨e, he, hc, image_mono fun p hp => hP.norm_lt_one hp, fun z => ?_⟩
  obtain ⟨p, hp, hpz⟩ := hP.exists_mem_fst_eq z
  exact ⟨e p, ⟨p, hp, rfl⟩, p, hpz, rfl⟩

/-- Property. The tube of the companion may be taken with a collar, as a regular neighbourhood
has one: a set is a satellite knot exactly when it is the image of a pattern under an embedding of
the larger solid torus `S¹ × {|w| ≤ 2}` whose core circle is knotted, the pattern lying in the
part `S¹ × D²` of the larger solid torus. -/
theorem isSatellite_iff_exists_collar {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsSatellite K ↔
      ∃ (E : Circle × Metric.closedBall (0 : ℂ) 2 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (P : Set (Circle × Metric.closedBall (0 : ℂ) 1)),
        IsEmbedding E ∧ IsKnotted (E '' {p | (p.2 : ℂ) = 0}) ∧ IsPattern P ∧
          K = (fun p : Circle × Metric.closedBall (0 : ℂ) 1 =>
            E (p.1, Set.inclusion (Metric.closedBall_subset_closedBall one_le_two) p.2)) '' P := by
  have hcore : ∀ (E : Circle × Metric.closedBall (0 : ℂ) 2 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (fun p : Circle × Metric.closedBall (0 : ℂ) 1 =>
        E (p.1, Set.inclusion (Metric.closedBall_subset_closedBall one_le_two) p.2)) ''
          {p | (p.2 : ℂ) = 0} = E '' {p | (p.2 : ℂ) = 0} := by
    intro E
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, Set.inclusion (Metric.closedBall_subset_closedBall one_le_two) p.2), hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' : (q.2 : ℂ) = 0 := hq
      refine ⟨(q.1, ⟨0, by simp⟩), rfl, ?_⟩
      change E (q.1, _) = E q
      congr 1
      exact Prod.ext rfl (Subtype.ext hq'.symm)
  constructor
  · rintro h
    obtain ⟨e, P, he, hc, hP, rfl⟩ := isSatellite_iff_exists_isEmbedding.1 h
    have hPc : IsCompact P := by
      obtain ⟨ν, hν, rfl, -⟩ := hP.1
      exact isCompact_core.image hν.continuous
    obtain ⟨E, hE, hEe⟩ := exists_isEmbedding_collar he hPc fun p hp => hP.norm_lt_one hp
    refine ⟨E, P, hE, ?_, hP, ?_⟩
    · rw [← hcore E]
      have h1 : (fun p : Circle × Metric.closedBall (0 : ℂ) 1 =>
          E (p.1, Set.inclusion (Metric.closedBall_subset_closedBall one_le_two) p.2)) ''
            {p | (p.2 : ℂ) = 0} = e '' {p | (p.2 : ℂ) = 0} :=
        image_congr fun p hp => hEe p (Or.inr hp)
      rw [h1]
      exact hc
    · exact (image_congr fun p hp => hEe p (Or.inl hp)).symm
  · rintro ⟨E, P, hE, hU, hP, rfl⟩
    refine isSatellite_iff_exists_isEmbedding.2
      ⟨_, P, hE.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion _)), ?_, hP, rfl⟩
    have h2 := hcore E
    rw [← h2] at hU
    exact hU

/-- Property. Every homeomorphism of the sphere onto itself carries satellite knots to satellite
knots.  In particular the mirror image of a satellite knot, its image under a reflection of the
sphere, is a satellite knot. -/
theorem IsSatellite.image_homeomorph {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsSatellite K)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsSatellite (f '' K) := by
  obtain ⟨e, P, he, hc, hP, rfl⟩ := isSatellite_iff_exists_isEmbedding.1 hK
  refine isSatellite_iff_exists_isEmbedding.2
    ⟨f ∘ e, P, f.isEmbedding.comp he, ?_, hP, by rw [image_comp]⟩
  rw [image_comp]
  exact hc.image_homeomorph f

/-- Property. A set ambient isotopic to a satellite knot is a satellite knot. -/
theorem IsSatellite.of_ambientIsotopic {K K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsSatellite K) (h : AmbientIsotopic K K') : IsSatellite K' := by
  obtain ⟨f, hf⟩ := h.exists_homeomorph
  rw [← hf]
  exact hK.image_homeomorph f

/-- Non-example. The empty set is not a satellite knot. -/
theorem not_isSatellite_empty :
    ¬ IsSatellite (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rintro ⟨e, P, -, -, hP, -, hK⟩
  have hP' : P = ∅ := image_eq_empty.1 hK.symm
  rw [hP'] at hP
  exact not_isPattern_empty hP

/-- Non-example. A single point is not a satellite knot. -/
theorem not_isSatellite_singleton (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsSatellite ({x} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  have h1 : (e.symm 1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x := (e.symm 1).2
  have h2 : (e.symm (-1) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x := (e.symm (-1)).2
  have h3 : e.symm 1 = e.symm (-1) := Subtype.ext (h1.trans h2.symm)
  exact (Circle.neg_ne_self 1) (e.symm.injective h3).symm

/-- Non-example. The Hopf link, the union of the great circles `z₂ = 0` and `z₁ = 0`, is not a
satellite knot: it is not connected. -/
theorem not_isSatellite_hopfLink :
    ¬ IsSatellite (sphereUnknot ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  have hc : ConnectedSpace ↥(sphereUnknot ∪
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have hpre := isPreconnected_iff_preconnectedSpace.2 hc.toPreconnectedSpace
  have hf : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2 :=
    ((continuous_apply_sphere 0).pow 2).add ((continuous_apply_sphere 1).pow 2)
  have himg := hpre.image _ hf.continuousOn
  have h0 : (0 : ℝ) ∈ (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2) '' (sphereUnknot ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    ⟨sphereMk 0 0 1 0 (by norm_num), Or.inr ⟨rfl, rfl⟩, by simp⟩
  have h1 : (1 : ℝ) ∈ (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2) '' (sphereUnknot ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    ⟨sphereMk 1 0 0 0 (by norm_num), Or.inl ⟨rfl, rfl⟩, by simp⟩
  obtain ⟨x, hx, hfx⟩ :=
    himg.Icc_subset h0 h1 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  have hs := sum_sq_apply_sphere x
  have hfx' : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 := hfx
  rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have h2' : x.1 2 = 0 := h2
    have h3' : x.1 3 = 0 := h3
    rw [h2', h3'] at hs
    norm_num at hs
    linarith
  · have h2' : x.1 0 = 0 := h2
    have h3' : x.1 1 = 0 := h3
    rw [h2', h3'] at hfx'
    norm_num at hfx'

/-- Non-example. The whole sphere is not a satellite knot. -/
theorem not_isSatellite_univ :
    ¬ IsSatellite (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rintro ⟨e, P, he, -, hP, -, hK⟩
  have hmem : e ((1 : Circle), (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) ∈ e '' P := by
    rw [← hK]
    exact mem_univ _
  obtain ⟨p, hp, hpe⟩ := hmem
  rw [he.1.injective hpe] at hp
  have hlt := hP.norm_lt_one hp
  simp at hlt

/-- Non-example. In the tube around the trefoil no pattern gives the trefoil itself, nor the
meridian circle of the tube, an unknot: neither of these tame knots is a satellite knot of the
trefoil in this tube. -/
theorem tube_image_ne_trefoil_and_ne_meridian
    {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)} (hP : IsPattern P) :
    SphereTrefoil.tube '' P ≠ range SphereTrefoil.curve ∧
      SphereTrefoil.tube '' P ≠
        SphereTrefoil.tube '' {p | p.1 = 1 ∧ ‖(p.2 : ℂ)‖ = 1 / 2} := by
  have hinj := SphereTrefoil.isEmbedding_tube.injective.image_injective
  constructor
  · intro h
    rw [← SphereTrefoil.tube_image_core] at h
    exact not_isPattern_core (hinj h ▸ hP)
  · exact fun h => not_isPattern_meridianCircle (hinj h ▸ hP)

/-- Non-example. An embedded circle need not be a satellite knot: the wild knot, an embedded
circle of the sphere without a tube, is not one. -/
theorem exists_isEmbedding_circle_not_isSatellite :
    ∃ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding f ∧ ¬ IsSatellite (range f) :=
  exists_isEmbedding_circle_not_isTame.imp fun _ h => ⟨h.1, fun hK => h.2 hK.isTame⟩

end Knot

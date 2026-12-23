/-
Tests for Wehrli's category of embedded decorated cobordisms.
-/
import Canon.BarNatan.EmbeddedCob3.Sanity
import Canon.Khovanov.Mutation.Embedded
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Beside
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.BijectiveMap
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ClosedPart
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EndValue
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Functor
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.HalfTwist
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalInstance
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ModelBalls
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RadialStretch
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordedCurve
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Straighten
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceCircles
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceTypeChart
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.WallSlide
import Canon.Lemmas.FurtherNotions.AnnularCobordism.CircleRemoval
import Canon.Lemmas.TopManifold.CollarInterior
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tests for Wehrli's category of embedded decorated cobordisms

Examples of objects: the empty curve, a circle, the diameter of the disc.  Examples of decorated
cobordisms: a curtain with a dot, a cap, a cup, a saddle, round spheres with dots, two discs one
below the other, a curtain with a cup beside it, a saddle with a curtain beside it.

Things that fail: for an infinite set of boundary points, or one off the unit circle, there is no
object; a hemisphere that is not vertical near the top disc, a cap turned upside down, and two round
spheres that cross are not the surface of a decorated cobordism; no dot lies on the boundary of the
surface.

Isotopies: every properly embedded surface with dots is isotopic to one that is vertical near the
two discs; isotopic cobordisms have equally many dots; two tubes that change places on the way up
are not isotopic to the two straight tubes, because an isotopy fixes the points of the two discs.

Relations: a round sphere is zero, also beside other sheets, with one dot it is the identity of the
empty curve, and the identity of the circle is the sum of two pairs of discs with one dot.  So the
circle is the direct sum of two copies of the empty curve.  Closed curves may be put beside a fixed
curve, by an additive functor; so the same holds for a circle beside a curve.  A closed surface has
a value in the polynomials over `𝔽₂`, where a sphere with three dots is the variable, so spheres
with one, three, five, ... dots are linearly independent.

Spheres with three dots: such a sphere may be put anywhere, which makes the category linear over the
polynomials in `t`; two dots on a component may be exchanged for it; and the endomorphisms of the
empty curve are exactly the polynomials in `t`.

Links: the surfaces without dots are a functor from the category `BarNatan.EmbeddedCob3`; for closed
curves the category is equivalent to Wehrli's category `KhovanovB.Wehrli.CobEll` of abstract dotted
cobordisms.
-/

namespace ComparisonTheorems.WehrliEmbedded.EmbeddedSanity

open Set CategoryTheory BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 FurtherNotions
open FurtherNotions.AnnularCobordism (neck caps IsWindow IsSurfaceAt place)
open scoped ContDiff Polynomial Topology

noncomputable section

/-! ### Objects -/

/-- The empty curve, an object of the category without boundary points. -/
def emptyCurve : EmbeddedCobEll ∅ :=
  .of ∅ isSmoothing_empty

/-- The circle of radius `1 / 2`, an object of the category without boundary points. -/
def loopCurve : EmbeddedCobEll ∅ :=
  .of (Metric.sphere (0 : ℂ) (1 / 2)) isSmoothing_loop

/-- The real diameter of the disc, an object of the category with the boundary points `1`, `-1`. -/
def diameterCurve : EmbeddedCobEll {1, -1} :=
  .of {z : ℂ | z ∈ Metric.closedBall (0 : ℂ) 1 ∧ z.im = 0} isSmoothing_diameter

variable {P O₁ O₂ : Set ℂ}

/-- An object is the same as its curve. -/
theorem eq_of_curve_eq {O O' : EmbeddedCobEll P} (h : O.curve = O'.curve) : O = O' :=
  CategoryTheory.Quotient.ext (Subtype.ext h)

/-- The curve of the object that a curve is. -/
theorem curve_of (O : Set ℂ) (h : IsSmoothing P O) : (EmbeddedCobEll.of O h).curve = O :=
  rfl

/-- The empty curve and the circle are different objects. -/
theorem emptyCurve_ne_loopCurve : emptyCurve ≠ loopCurve := by
  intro h
  have h1 : (1 / 2 : ℂ) ∈ loopCurve.curve := by
    show (1 / 2 : ℂ) ∈ Metric.sphere (0 : ℂ) (1 / 2)
    rw [mem_sphere_iff_norm, sub_zero]
    norm_num
  rw [← h] at h1
  exact h1

/-- For an infinite set of boundary points there is no object. -/
theorem isEmpty_of_infinite (hP : P.Infinite) : IsEmpty (EmbeddedCobEll P) :=
  ⟨fun O => hP O.isSmoothing_curve.1⟩

/-- For boundary points off the unit circle there is no object. -/
theorem isEmpty_of_not_subset_sphere (hP : ¬ P ⊆ Metric.sphere (0 : ℂ) 1) :
    IsEmpty (EmbeddedCobEll P) :=
  ⟨fun O => hP fun z hz => by
    have h := O.isSmoothing_curve.2.2.2.2.symm ▸ hz
    exact h.2⟩

/-! ### Decorated cobordisms -/

/-- The first curve is the bottom and the second one is the top. -/
theorem mem_surface_iff (X : DecoratedCobordism P O₁ O₂) (z : ℂ) :
    ((z, (0 : ℝ)) ∈ X.surface ↔ z ∈ O₁) ∧ ((z, (1 : ℝ)) ∈ X.surface ↔ z ∈ O₂) :=
  ⟨X.isCobordism.2.2.2.2.2.1 z, X.isCobordism.2.2.2.2.2.2.1 z⟩

/-- No dot lies on the boundary of the surface: not on the side wall and not in one of the two
discs. -/
theorem dots_inside (X : DecoratedCobordism P O₁ O₂) {p : ℂ × ℝ} (hp : p ∈ X.dots) :
    ‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  have h := (X.dots_subset hp).2
  rw [interior_solidCylinder] at h
  exact ⟨mem_ball_zero_iff.1 h.1, h.2⟩

/-- A decorated cobordism between empty curves without points has no dots. -/
theorem dots_eq_empty (X : DecoratedCobordism P O₁ O₂) (h : X.surface = ∅) : X.dots = ∅ :=
  subset_empty_iff.1 (h ▸ X.dots_subset_surface)

/-- A surface without dots as a decorated cobordism. -/
def undotted {C : Set (ℂ × ℝ)} (h : IsCobordism P O₁ O₂ C) (hv : IsVertical C) :
    DecoratedCobordism P O₁ O₂ where
  surface := C
  dots := ∅
  isCobordism := h
  isVertical := hv
  finite_dots := finite_empty
  dots_subset := empty_subset _

/-- Example.  A disc from the circle, at the bottom, to the empty curve. -/
def cap : DecoratedCobordism ∅ loopCurve.curve emptyCurve.curve :=
  undotted LevelSurface.isCobordism_cap isVertical_cap

/-- Example.  A disc from the empty curve to the circle, at the top. -/
def cup : DecoratedCobordism ∅ emptyCurve.curve loopCurve.curve :=
  undotted LevelSurface.isCobordism_cup isVertical_cup

/-- Example.  A saddle, with four boundary points, between the two smoothings of a crossing. -/
def saddle : DecoratedCobordism {1, -1, Complex.I, -Complex.I} crossNegObj.1 crossPosObj.1 :=
  undotted (SaddleSurface.isCobordism_saddle crossNegObj.2 crossPosObj.2)
    SaddleSurface.exists_collar_saddle

/-- Example.  The curtain over the diameter with a dot in the middle. -/
def dottedCurtain : DecoratedCobordism {1, -1} diameterCurve.curve diameterCurve.curve where
  surface := curtain diameterCurve.curve
  dots := {(0, 1 / 2)}
  isCobordism := EmbeddedCob3.isCobordism_curtain diameterCurve.isSmoothing_curve
  isVertical := isVertical_curtain _
  finite_dots := finite_singleton _
  dots_subset := singleton_subset_iff.2
    ⟨⟨⟨Metric.mem_closedBall_self zero_le_one, rfl⟩, by norm_num⟩, by
      rw [interior_solidCylinder]
      exact ⟨Metric.mem_ball_self one_pos, by norm_num⟩⟩

/-- A hemisphere that hangs from the top disc is not the surface of a decorated cobordism: it is not
vertical near the top disc. -/
theorem surface_ne_hemisphere (X : DecoratedCobordism ∅ emptyCurve.curve loopCurve.curve) :
    X.surface ≠ {q | q ∈ solidCylinder ∧ ‖q.1‖ ^ 2 + (q.2 - 1) ^ 2 = 1 / 4} := fun h =>
  not_isVertical_hemisphere (h ▸ X.isVertical)

/-- The cap has its circle at the bottom, so it is not a cobordism from the empty curve to the
circle. -/
theorem surface_ne_cap (X : DecoratedCobordism ∅ emptyCurve.curve loopCurve.curve) :
    X.surface ≠ cap.surface := fun h => by
  have h : X.surface = LevelSurface.surface LevelSurface.capProfile := h
  exact not_isCobordism_cap_reversed (h ▸ X.isCobordism)

/-- Two round spheres that cross are not the surface of a decorated cobordism: at a point of their
common circle there is no tangent plane. -/
theorem surface_ne_crossing (X : DecoratedCobordism ∅ ∅ ∅) :
    X.surface ≠ {q | ‖q.1‖ ^ 2 + (q.2 - 7 / 20) ^ 2 = 1 / 16} ∪
      {q | ‖q.1‖ ^ 2 + (q.2 - 13 / 20) ^ 2 = 1 / 16} := by
  intro h
  set p : ℂ × ℝ := (⟨1 / 5, 0⟩, 1 / 2)
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := X.isCobordism.2.2.2.2.1 p (by
    rw [h]
    exact Or.inl (by norm_num [p, Complex.sq_norm, Complex.normSq_apply]))
  have key : ∀ (c : ℝ) (w : ℂ × ℝ), (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ((0 : ℂ), c) + a • (p - (0, c)) + b • w ∈ X.surface) → fderiv ℝ g p w = 0 := fun c w hs => by
    set γ : ℝ → ℂ × ℝ := fun s => ((0 : ℂ), c) + Real.cos s • (p - (0, c)) + Real.sin s • w
    have hγ : HasDerivAt γ w 0 :=
      ((((Real.hasDerivAt_cos 0).smul_const (p - (0, c))).const_add ((0 : ℂ), c)).add
        ((Real.hasDerivAt_sin 0).smul_const w)).congr_deriv (by simp)
    have h0 : γ 0 = p := by simp [γ]
    have h2 : HasDerivAt (g ∘ γ) (fderiv ℝ g p w) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (h0.symm ▸ (hg.differentiable (by simp) p).hasFDerivAt) hγ
    have h3 : g ∘ γ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (hU.mem_nhds (h0.symm ▸ hpU))] with s hsU
      exact (heq.subset ⟨hs _ _ (Real.cos_sq_add_sin_sq s), hsU⟩).2.2
    exact h2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq h3)
  have h1 := key (7 / 20) (⟨0, 1 / 4⟩, 0) fun a b hab => by
    rw [h]
    refine Or.inl ?_
    simp [p, Complex.sq_norm, Complex.normSq_apply]
    linear_combination hab / 16
  have h2 := key (7 / 20) (⟨-3 / 20, 0⟩, 1 / 5) fun a b hab => by
    rw [h]
    refine Or.inl ?_
    simp [p, Complex.sq_norm, Complex.normSq_apply]
    linear_combination hab / 16
  have h3 := key (13 / 20) (⟨3 / 20, 0⟩, 1 / 5) fun a b hab => by
    rw [h]
    refine Or.inr ?_
    simp [p, Complex.sq_norm, Complex.normSq_apply]
    linear_combination hab / 16
  obtain ⟨v, -, hne⟩ := hv p hpU
  refine hne ?_
  have : v = (4 * v.1.im) • ((⟨0, 1 / 4⟩ : ℂ), (0 : ℝ)) +
      (5 / 2 * v.2 - 10 / 3 * v.1.re) • ((⟨-3 / 20, 0⟩ : ℂ), (1 / 5 : ℝ)) +
      (5 / 2 * v.2 + 10 / 3 * v.1.re) • ((⟨3 / 20, 0⟩ : ℂ), (1 / 5 : ℝ)) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring
  rw [this, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
  simp

/-- The round sphere of radius `1 / 4` about the point `(i / 2, 1 / 2)` of the cylinder. -/
def roundSphere : Set (ℂ × ℝ) :=
  {q | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}

/-- Example.  A round sphere with dots, a decorated cobordism from the empty curve to itself. -/
def dottedSphere (D : Set (ℂ × ℝ)) (hD : D.Finite) (hDs : D ⊆ roundSphere) :
    DecoratedCobordism ∅ emptyCurve.curve emptyCurve.curve where
  surface := roundSphere
  dots := D
  isCobordism := isCobordism_roundSphere
  isVertical := isVertical_roundSphere
  finite_dots := hD
  dots_subset := fun p hp => by
    refine ⟨hDs hp, ?_⟩
    have h := CylinderModels.lt_of_sqDist_le (le_of_eq (hDs hp))
    rw [interior_solidCylinder]
    exact ⟨mem_ball_zero_iff.2 h.1, h.2.1, h.2.2.1⟩

/-- Every finite set of points of a round sphere is the set of dots of a decorated cobordism. -/
theorem exists_surface_eq_roundSphere {D : Set (ℂ × ℝ)} (hD : D.Finite) (hDs : D ⊆ roundSphere) :
    ∃ X : DecoratedCobordism ∅ ∅ ∅, X.surface = roundSphere ∧ X.dots = D :=
  ⟨dottedSphere D hD hDs, rfl, rfl⟩

/-- Example.  The curtain over the diameter and, beside it, a cup: a circle is born in the upper
half of the disc. -/
def curtainBesideCup : DecoratedCobordism {1, -1} (diameterCurve.curve ∪ ∅)
    (diameterCurve.curve ∪ shrinkCurve (Complex.I / 2) (1 / 2) loopCurve.curve) :=
  (DecoratedCobordism.id diameterCurve.isSmoothing_curve).beside cup (by norm_num) (by norm_num)
    fun q hq => by
      have h : q.1.im = 0 := hq.1.2
      have h1 := Complex.abs_im_le_norm (q.1 - Complex.I / 2)
      norm_num [h, abs_of_pos] at h1 ⊢
      exact h1

/-- Example.  The saddle at a crossing and, beside it, the curtain over a circle that stays. -/
def saddleBesideCurtain : DecoratedCobordism {1, -1, Complex.I, -Complex.I}
    (crossNegObj.1 ∪ shrinkCurve (⟨16 / 25, 12 / 25⟩ : ℂ) (1 / 10) loopCurve.curve)
    (crossPosObj.1 ∪ shrinkCurve (⟨16 / 25, 12 / 25⟩ : ℂ) (1 / 10) loopCurve.curve) :=
  saddle.beside (.id loopCurve.isSmoothing_curve) (by norm_num)
    (by rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num)
    fun ⟨z, t⟩ hq => by
      by_contra! h
      have h1 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h)).1
      have h2 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h)).1
      obtain ⟨⟨h3, -⟩, h5⟩ := SaddleSurface.mem_surface.1 hq
      have h4 : SaddleSurface.saddleProfile t ≤ 1 / 4 := by
        rcases lt_trichotomy t (1 / 2) with h | rfl | h
        · linarith [(SaddleSurface.saddleProfile_neg h).2]
        · rw [SaddleSurface.saddleProfile_of_mem] <;> norm_num
        · exact (SaddleSurface.saddleProfile_pos h).2
      have h6 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) h3
      simp only [Complex.sub_re, Complex.sub_im] at h1 h2
      nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 h6), sq_nonneg ‖z‖,
        mul_pos (neg_lt_iff_pos_add.1 h1) (neg_lt_iff_pos_add.1 h2)]

/-! ### Isotopies -/

/-- Isotopic decorated cobordisms have equally many dots. -/
theorem ncard_dots_eq {X Y : DecoratedCobordism P O₁ O₂} (h : X.Isotopic Y) :
    X.dots.ncard = Y.dots.ncard := by
  obtain ⟨H, -, hb, -, -, h⟩ := h
  rw [← h]
  exact ((hb 1 ⟨zero_le_one, le_rfl⟩).1.injOn.mono
    (X.dots_subset_surface.trans X.surface_subset)).ncard_image.symm

/-- Every compact surface properly embedded in the solid cylinder, with finitely many dots inside
it, is isotopic to a decorated cobordism, by an isotopy that fixes the boundary of the cylinder: it
is no restriction that decorated cobordisms are vertical near the two discs. -/
theorem exists_isotopic_vertical {C D : Set (ℂ × ℝ)} (hC : IsCobordism P O₁ O₂ C) (hD : D.Finite)
    (hDC : D ⊆ C ∩ interior solidCylinder) :
    ∃ (X : DecoratedCobordism P O₁ O₂) (H : ℝ → ℂ × ℝ → ℂ × ℝ),
      ContDiff ℝ ∞ (fun x : ℝ × ℂ × ℝ => H x.1 x.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, BijOn (H s) solidCylinder solidCylinder ∧
        ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → H s p = p) ∧
      (∀ p, H 0 p = p) ∧ H 1 '' C = X.surface ∧ H 1 '' D = X.dots := by
  -- the dots lie at levels away from the two discs
  obtain ⟨η, hη, hDη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ D, p.2 ∈ Icc η (1 - η) := by
    have h : ∀ p ∈ D, ∀ᶠ η : ℝ in 𝓝[>] 0, p.2 ∈ Icc η (1 - η) := fun p hp => by
      have h := (hDC hp).2
      rw [interior_solidCylinder] at h
      filter_upwards [Ioc_mem_nhdsGT h.2.1, Ioc_mem_nhdsGT (sub_pos.2 h.2.2)] with η h1 h2
      exact ⟨h1.2, by linarith [h2.2]⟩
    obtain ⟨η, h1, h2⟩ := (((Filter.eventually_all_finite hD).2 h).and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  obtain ⟨H, G, hH, -, hs, h0, hc, hv⟩ := exists_isVertical hC hη
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hD1 : H 1 '' D = D := by
    conv_rhs => rw [← image_id' D]
    exact image_congr fun p hp => (hs 1 one).2.2.2.2 p (hDη p hp)
  exact ⟨⟨H 1 '' C, D, hc, hv, hD, fun p hp =>
      ⟨⟨p, (hDC hp).1, (hs 1 one).2.2.2.2 p (hDη p hp)⟩, (hDC hp).2⟩⟩, H, hH,
    fun s hs' => ⟨⟨(hs s hs').1, fun p _ q _ h => by
        rw [← ((hs s hs').2.2.1 p).1, h, ((hs s hs').2.2.1 q).1],
      fun p hp => ⟨G s p, (hs s hs').2.1 hp, ((hs s hs').2.2.1 p).2⟩⟩, (hs s hs').2.2.2.1⟩,
    h0, rfl, hD1⟩

/-- **An isotopy fixes the two discs.**  Two tubes that change places on the way up are not isotopic
to two straight tubes over the same two loops. -/
theorem not_isotopic_halfTwist :
    ¬ (DecoratedCobordism.id isCobordism_halfTwist.1).Isotopic
      (undotted isCobordism_halfTwist isVertical_halfTwist) := by
  rintro ⟨H, hH, hb, -, h1, -⟩
  have h1 : H 1 '' curtain twoLoops = halfTwist := h1
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (1 / 4 : ℂ) ∈ twoLoops := by
    show ‖(1 / 4 : ℂ) ^ 2 - 1 / 4‖ = 3 / 16
    norm_num
  have hsub : ({1 / 4} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆ curtain twoLoops := by
    rintro q ⟨hq, ht⟩
    exact ⟨(mem_singleton_iff.1 hq).symm ▸ hz, ht⟩
  have hc : ContinuousOn (H 1) solidCylinder :=
    hH.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (by fun_prop) fun p hp => ⟨one, hp⟩
  have hcyl : curtain twoLoops ⊆ solidCylinder :=
    curtain_subset isCobordism_halfTwist.1.2.2.1
  have hfix : ∀ t : ℝ, t = 0 ∨ t = 1 →
      ((1 / 4 : ℂ), t) ∈ H 1 '' (({1 / 4} : Set ℂ) ×ˢ Icc (0 : ℝ) 1) := fun t ht => by
    have h2 : ((1 / 4 : ℂ), t) ∈ ({1 / 4} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 :=
      ⟨rfl, by rcases ht with rfl | rfl <;> norm_num⟩
    exact ⟨_, h2, (hb 1 one).2 _ (hcyl (hsub h2)) (Or.inr ht)⟩
  exact notMem_of_isPreconnected ((isPreconnected_singleton.prod isPreconnected_Icc).image _
    (hc.mono (hsub.trans hcyl))) (h1 ▸ image_mono hsub) (hfix 0 (Or.inl rfl)) (hfix 1 (Or.inr rfl))

/-- It is the top disc that matters: a continuous family of homeomorphisms that fix the side wall
and the bottom disc, but not the top disc, carries the two straight tubes to the two tubes that
change places. -/
theorem exists_family_halfTwist : ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ,
    ContinuousOn (fun x : ℝ × ℂ × ℝ => H x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ solidCylinder) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, BijOn (H s) solidCylinder solidCylinder ∧
      ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 → H s p = p) ∧
    (∀ p ∈ solidCylinder, H 0 p = p) ∧
    H 1 '' (DecoratedCobordism.id isCobordism_halfTwist.1).surface =
      (undotted isCobordism_halfTwist isVertical_halfTwist).surface := by
  obtain ⟨H, hH, hb, h0, h1⟩ := exists_untwist
  exact ⟨H, hH.continuousOn, fun s _ => hb s, fun p _ => h0 p, h1⟩

/-! ### The categories of cobordisms without dots -/

section Link

/-- A homeomorphism of the cylinder that fixes the two discs and moves the points of the side wall
only vertically need not fix the boundary; two decorated cobordisms that it carries to each other
are isotopic all the same. -/
theorem isotopic_of_bijOn {X Y : DecoratedCobordism P O₁ O₂} {g : ℂ × ℝ → ℂ × ℝ}
    (hg : ContinuousOn g solidCylinder) (hb : BijOn g solidCylinder solidCylinder)
    (hdisc : ∀ q ∈ solidCylinder, q.2 = 0 ∨ q.2 = 1 → g q = q)
    (hwall : ∀ q ∈ solidCylinder, ‖q.1‖ = 1 → (g q).1 = q.1) (h1 : g '' X.surface = Y.surface)
    (h2 : g '' X.dots = Y.dots) : X.Isotopic Y := by
  obtain ⟨h, hc, hb', hf, hs, hd⟩ := exists_bijOn_of_wall X.isCobordism X.finite_dots
    (fun q hq => ⟨interior_subset (X.dots_subset hq).2, by
      have := (X.dots_subset hq).2
      rw [interior_solidCylinder] at this
      exact mem_ball_zero_iff.1 this.1⟩) hg hb hdisc hwall
  obtain ⟨H, hH, hH', hH0, hH1⟩ := exists_family_of_bijOn hc hb' hf
  exact ⟨H, hH, hH', hH0, by rw [image_congr fun p hp => hH1 p (X.surface_subset hp), hs, h1],
    by rw [image_congr fun p hp => hH1 p (X.surface_subset (X.dots_subset_surface hp)), hd, h2]⟩

variable {X Y : DecoratedCobordism P O₁ O₂}

/-- Surfaces without dots that a smooth isotopy of the cylinder relative to its boundary carries to
each other are isotopic. -/
theorem isotopic_of_isotopic (hX : X.dots = ∅) (hY : Y.dots = ∅)
    (h : CylinderCobordism.Isotopic X.surface Y.surface) : X.Isotopic Y := by
  obtain ⟨H, G, hH, -, hs, h0, h1⟩ := h
  refine ⟨H, hH.continuousOn, fun s hs' => ⟨?_, (hs s hs').2.2.2⟩, h0, h1, by
    rw [hX, hY, image_empty]⟩
  obtain ⟨hm, hm', hi, -⟩ := hs s hs'
  exact InvOn.bijOn (f' := G s) ⟨fun p hp => (hi p hp).1, fun p hp => (hi p hp).2⟩ hm hm'

/-- Surfaces without dots that are the same morphism of the category `Cob³(P)` are isotopic: the
isotopies there move the points of the side wall vertically, here they fix them. -/
theorem isotopic_of_boundaryIsotopic (hX : X.dots = ∅) (hY : Y.dots = ∅)
    (h : EmbeddedCob3.BoundaryIsotopic X.surface Y.surface) : X.Isotopic Y := by
  obtain ⟨H, ε, hε, hH, hs, h0, h1⟩ := h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨G, -, hm, hm', hi⟩ := hs 1 one
  refine isotopic_of_bijOn (g := H 1) (hH.continuousOn.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p))
    (by fun_prop) fun p hp => ⟨one, hp⟩)
    (InvOn.bijOn (f' := G) ⟨fun p hp => (hi p hp).1, fun p hp => (hi p hp).2.1⟩ hm hm')
    (fun q hq h => (hi q hq).2.2.2 ?_) (fun q hq h => ((hi q hq).2.2.1 h).1) h1 (by
      rw [hX, hY, image_empty])
  rcases h with h | h
  · exact Or.inl (by rw [h]; exact hε)
  · exact Or.inr (by rw [h]; linarith)

/-- A curve as an object. -/
abbrev ofCurve (S : EmbeddedCob3.Smoothing P) : EmbeddedCobEll P :=
  EmbeddedCobEll.of S.1 S.2

/-- A morphism of `Cob³(P)` from `S'` to `S`, a surface with the top edge `S'` and the bottom edge
`S`, as a morphism from `S` to `S'`. -/
def ofHom {S S' : EmbeddedCob3.Smoothing P} (f : EmbeddedCob3.Hom S' S) : ofCurve S ⟶ ofCurve S' :=
  Quotient.lift (fun C : {C // IsCobordism P S.1 S'.1 C ∧ EmbeddedCob3.IsVertical C} =>
    EmbeddedCobEll.homMk (O := ofCurve S) (O' := ofCurve S') (undotted C.2.1 C.2.2))
    (fun _ _ h => EmbeddedCobEll.homMk_eq_of_isotopic (isotopic_of_boundaryIsotopic rfl rfl h)) f

/-- The curtain becomes the identity. -/
theorem ofHom_id (S : EmbeddedCob3.Smoothing P) : ofHom (EmbeddedCob3.Hom.id S) = 𝟙 (ofCurve S) :=
  EmbeddedCobEll.homMk_id (ofCurve S)

/-- A stack of surfaces without dots. -/
theorem undotted_comp {O₃ : Set ℂ} {C D : Set (ℂ × ℝ)} (hC : IsCobordism P O₁ O₂ C)
    (hCv : EmbeddedCob3.IsVertical C) (hD : IsCobordism P O₂ O₃ D)
    (hDv : EmbeddedCob3.IsVertical D) :
    (undotted hC hCv).comp (undotted hD hDv) = undotted
      (EmbeddedCob3.isCobordism_stack hD hDv hC hCv)
      (EmbeddedCob3.isVertical_stack hD.2.2.2.1 hC.2.2.2.1 hDv hCv) :=
  DecoratedCobordism.ext rfl (eq_empty_of_forall_notMem fun _ hp => hp.elim id id)

/-- Stacks become composites. -/
theorem ofHom_comp {S S' S'' : EmbeddedCob3.Smoothing P} (g : EmbeddedCob3.Hom S'' S')
    (f : EmbeddedCob3.Hom S' S) : ofHom (g.comp f) = ofHom f ≫ ofHom g := by
  obtain ⟨C, rfl⟩ := Quotient.exists_rep f
  obtain ⟨D, rfl⟩ := Quotient.exists_rep g
  have h := EmbeddedCobEll.homMk_comp (O₁ := ofCurve S) (O₂ := ofCurve S') (O₃ := ofCurve S'')
    (undotted C.2.1 C.2.2) (undotted D.2.1 D.2.2)
  exact (h.trans (congrArg (EmbeddedCobEll.homMk (O := ofCurve S) (O' := ofCurve S''))
    (undotted_comp C.2.1 C.2.2 D.2.1 D.2.2))).symm

/-- The **functor from the category `Cob³(P)`** of embedded cobordisms without dots.  A morphism
there goes from the top to the bottom. -/
def ofCob3 (P : Set ℂ) : (EmbeddedCob3 P)ᵒᵖ ⥤ EmbeddedCobEll P where
  obj S := ofCurve S.unop
  map f := ofHom f.unop
  map_id S := ofHom_id S.unop
  map_comp f g := ofHom_comp g.unop f.unop

end Link

/-! ### The sphere relation and the dot relation -/

/-- A ball is a window in the inside of the cylinder. -/
theorem isBall_of_isWindow {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) e) : IsBall e :=
  ⟨he.contDiff, he.injective, he.bijective_fderiv, by
    rw [interior_solidCylinder]
    exact he.range_subset⟩

/-- Only what lies in the ball counts: in the ball `e` a decorated cobordism is the surface `A` with
the dots `D` if and only if `e` carries `A` and `D` onto the parts of the surface and of the dots
that lie in the ball. -/
theorem looksLike_iff (X : DecoratedCobordism P O₁ O₂) {e : ℂ × ℝ → ℂ × ℝ} (he : IsBall e)
    {A D : Set (ℂ × ℝ)} :
    X.LooksLike e A D ↔ X.surface ∩ range e = e '' A ∧ X.dots ∩ range e = e '' D := by
  rw [← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range,
    he.2.1.image_injective.eq_iff, he.2.1.image_injective.eq_iff, DecoratedCobordism.LooksLike]

/-- A sphere that bounds a ball and has no dots is zero. -/
theorem homMk_of_sphere {X : DecoratedCobordism ∅ emptyCurve.curve emptyCurve.curve}
    {e : ℂ × ℝ → ℂ × ℝ} (he : IsBall e) (hX : e '' AnnularCobordism.sphere = X.surface)
    (hd : X.dots = ∅) : EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve) X = 0 :=
  EmbeddedCobEll.homMk_eq_zero he
    ⟨by rw [← hX, preimage_image_eq _ he.2.1], by rw [hd, preimage_empty]⟩

/-- A sphere that bounds a ball and has one dot is the identity of the empty curve. -/
theorem homMk_of_sphere_dot {X : DecoratedCobordism ∅ emptyCurve.curve emptyCurve.curve}
    {e : ℂ × ℝ → ℂ × ℝ} (he : IsBall e) (hX : e '' AnnularCobordism.sphere = X.surface) {p : ℂ × ℝ}
    (hd : X.dots = {p}) :
    EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve) X = 𝟙 emptyCurve := by
  obtain ⟨q, hq, rfl⟩ : p ∈ e '' AnnularCobordism.sphere :=
    hX ▸ X.dots_subset_surface (hd ▸ mem_singleton p)
  have h0 : curtain emptyCurve.curve = ∅ := curtain_empty
  rw [← EmbeddedCobEll.homMk_id]
  refine EmbeddedCobEll.homMk_eq_of_sphere (p := q) he ⟨?_, ?_⟩ ⟨?_, preimage_empty⟩ ⟨?_, ?_⟩
  · rw [← hX, preimage_image_eq _ he.2.1]
  · rw [hd, ← image_singleton, preimage_image_eq _ he.2.1]
  · show e ⁻¹' curtain emptyCurve.curve = ∅
    rw [h0, preimage_empty]
  · show X.surface \ range e = curtain emptyCurve.curve \ range e
    rw [h0, empty_sdiff, ← hX, sdiff_eq_empty]
    exact image_subset_range _ _
  · show X.dots \ range e = ∅ \ range e
    rw [hd, empty_sdiff, sdiff_eq_empty, singleton_subset_iff]
    exact mem_range_self q

/-- The round sphere is the unit sphere of a ball in the cylinder. -/
theorem exists_isBall_roundSphere :
    ∃ e, IsBall e ∧ e '' AnnularCobordism.sphere = roundSphere := by
  obtain ⟨e, he, hes⟩ := AnnularCobordism.exists_ballWindow
  let A : ℂ × ℝ → ℂ × ℝ := fun q => (Complex.I / 2 + (1 / 4 : ℝ) • q.1, 1 / 2 + (1 / 4 : ℝ) • q.2)
  have hA : ∀ q, HasFDerivAt A ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (ℂ × ℝ)) q := fun q => by
    have h1 : A = fun q => ((Complex.I / 2, 1 / 2) : ℂ × ℝ) + (1 / 4 : ℝ) • q := rfl
    rw [h1]
    exact ((hasFDerivAt_id q).const_smul (1 / 4 : ℝ)).const_add _
  have hAb : Function.Bijective ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (ℂ × ℝ)) :=
    (Units.mk0 (1 / 4 : ℝ) (by norm_num) • LinearEquiv.refl ℝ (ℂ × ℝ) :
      (ℂ × ℝ) ≃ₗ[ℝ] ℂ × ℝ).bijective
  have hAi : Function.Injective A := fun q q' h => by
    simp only [A, Prod.mk.injEq, add_right_inj, smul_right_inj (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h
    exact Prod.ext h.1 h.2
  have hw : IsWindow (Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) (A ∘ e) := by
    refine he.comp ?_ hAi (fun q => (hA q).fderiv ▸ hAb) fun q hq => ?_
    · exact (contDiff_const.add (contDiff_fst.const_smul _)).prodMk
        (contDiff_const.add (contDiff_snd.const_smul _))
    · have h1 := mem_ball_zero_iff.1 hq.1
      obtain ⟨h2, h3⟩ := hq.2
      refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), ?_, ?_⟩
      · rw [norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
        norm_num
        linarith
      · show 0 < 1 / 2 + (1 / 4 : ℝ) • q.2
        rw [smul_eq_mul]
        linarith
      · show 1 / 2 + (1 / 4 : ℝ) • q.2 < 1
        rw [smul_eq_mul]
        linarith
  refine ⟨A ∘ e, isBall_of_isWindow hw, ?_⟩
  rw [image_comp, hes]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
    show ‖Complex.I / 2 + (1 / 4 : ℝ) • p.1 - Complex.I / 2‖ ^ 2 +
      (1 / 2 + (1 / 4 : ℝ) • p.2 - 1 / 2) ^ 2 = 1 / 16
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, smul_eq_mul]
    norm_num
    linarith
  · intro hq
    have hq : ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16 := hq
    refine ⟨((4 : ℝ) • (q.1 - Complex.I / 2), 4 * (q.2 - 1 / 2)), ?_, ?_⟩
    · show ‖(4 : ℝ) • (q.1 - Complex.I / 2)‖ ^ 2 + (4 * (q.2 - 1 / 2)) ^ 2 = 1
      rw [norm_smul, mul_pow, mul_pow]
      norm_num
      linarith
    · refine Prod.ext ?_ ?_
      · show Complex.I / 2 + (1 / 4 : ℝ) • (4 : ℝ) • (q.1 - Complex.I / 2) = q.1
        rw [smul_smul]
        norm_num
      · show 1 / 2 + (1 / 4 : ℝ) • (4 * (q.2 - 1 / 2)) = q.2
        rw [smul_eq_mul]
        ring

/-- **The sphere relation.**  A round sphere without dots is the zero morphism. -/
theorem homMk_roundSphere : EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve)
    (dottedSphere ∅ finite_empty (empty_subset _)) = 0 := by
  obtain ⟨e, he, hes⟩ := exists_isBall_roundSphere
  exact homMk_of_sphere he hes rfl

/-- **The dot relation.**  A round sphere with one dot is the identity of the empty curve. -/
theorem homMk_roundSphere_dot {p : ℂ × ℝ} (hp : p ∈ roundSphere) :
    EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve)
      (dottedSphere {p} (finite_singleton p) (singleton_subset_iff.2 hp)) = 𝟙 emptyCurve := by
  obtain ⟨e, he, hes⟩ := exists_isBall_roundSphere
  exact homMk_of_sphere_dot he hes rfl

/-! ### The neck-cutting relation -/

/-- The squared radius, at the level `t` of the cylinder, of the two discs into which the curtain
over the circle of radius `1 / 2` is cut. -/
def cutProfile (t : ℝ) : ℝ :=
  AnnularCobordism.capProfile (4 * t - 2) / 4

/-- The two discs into which the curtain over the circle is cut meet each disc of the cylinder in
the circle. -/
theorem isCobordism_cut : IsCobordism ∅ (Metric.sphere (0 : ℂ) (1 / 2))
    (Metric.sphere (0 : ℂ) (1 / 2)) (LevelSurface.surface cutProfile) := by
  have hl : ContDiff ℝ ∞ fun t : ℝ => 4 * t - 2 := by fun_prop
  have h0 : cutProfile 0 = 1 / 4 := by
    rw [cutProfile, AnnularCobordism.capProfile_of_ge (by norm_num)]
  have h1 : cutProfile 1 = 1 / 4 := by
    rw [cutProfile, AnnularCobordism.capProfile_of_ge (by norm_num)]
  have h := LevelSurface.isCobordism_surface (ρ := cutProfile)
    ((AnnularCobordism.contDiff_capProfile.comp hl).div_const 4) (fun t _ => ?_) fun t _ ht => ?_
  · rwa [h0, h1, LevelSurface.setOf_norm_sq_eq_quarter] at h
  · have := AnnularCobordism.capProfile_le_three (4 * t - 2)
    rw [cutProfile]
    linarith
  · have ht' : AnnularCobordism.capProfile (4 * t - 2) = 0 := by
      rw [cutProfile] at ht
      linarith
    have h2 := AnnularCobordism.sq_eq_of_capProfile_eq_zero ht'
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have h3 : HasDerivAt cutProfile
        (deriv AnnularCobordism.capProfile (4 * t - 2) * (4 * 1) / 4) t :=
      (((AnnularCobordism.contDiff_capProfile.differentiable (by simp) _).hasDerivAt).comp t
        (((hasDerivAt_id t).const_mul 4).sub_const 2)).div_const 4
    rw [h3.deriv]
    have h4 := AnnularCobordism.deriv_capProfile_ne_zero ht'
    intro h5
    exact h4 (by linarith)

/-- The two discs are vertical near the two discs of the cylinder. -/
theorem isVertical_cut : IsVertical (LevelSurface.surface cutProfile) := by
  refine LevelSurface.exists_collar (ε := 1 / 4) (by norm_num) (fun t h0 h1 => Or.inl ?_)
    fun t h0 h1 => Or.inl ?_
  · rw [cutProfile, cutProfile, AnnularCobordism.capProfile_of_ge (by nlinarith),
      AnnularCobordism.capProfile_of_ge (by norm_num)]
  · rw [cutProfile, cutProfile, AnnularCobordism.capProfile_of_ge (by nlinarith),
      AnnularCobordism.capProfile_of_ge (by norm_num)]

/-- The lowest point of the upper disc and the highest point of the lower disc. -/
theorem mem_cut {t : ℝ} (h : t = 9 / 16 ∨ t = 7 / 16) :
    ((0 : ℂ), t) ∈ LevelSurface.surface cutProfile := by
  refine LevelSurface.mem_surface.2 ⟨?_, ?_⟩
  · rw [norm_zero]
    rcases h with rfl | rfl <;> norm_num
  · rw [cutProfile, norm_zero, AnnularCobordism.capProfile_of_le]
    all_goals rcases h with rfl | rfl <;> norm_num

/-- Example.  Two discs, one below the other, with a dot in the middle of one of them: a decorated
cobordism from the circle to itself. -/
def cutLoop (t : ℝ) (h : t = 9 / 16 ∨ t = 7 / 16) :
    DecoratedCobordism ∅ loopCurve.curve loopCurve.curve where
  surface := LevelSurface.surface cutProfile
  dots := {(0, t)}
  isCobordism := isCobordism_cut
  isVertical := isVertical_cut
  finite_dots := finite_singleton _
  dots_subset := singleton_subset_iff.2 ⟨mem_cut h, by
    rw [interior_solidCylinder]
    exact ⟨Metric.mem_ball_self one_pos, by rcases h with rfl | rfl <;> norm_num⟩⟩

/-- **The neck-cutting relation.**  The identity of the circle, an annulus, is the sum of two pairs
of discs, one with a dot on the upper disc and one with a dot on the lower disc. -/
theorem id_loopCurve : 𝟙 loopCurve = EmbeddedCobEll.homMk (cutLoop (9 / 16) (Or.inl rfl)) +
    EmbeddedCobEll.homMk (cutLoop (7 / 16) (Or.inr rfl)) := by
  obtain ⟨w, v, he, hw1, hw2, hv1, hv2⟩ := AnnularCobordism.exists_unitNeck
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have he' := he.comp (AnnularCobordism.contDiff_place 0 (1 / 2))
    (AnnularCobordism.injective_place 0 hr) (AnnularCobordism.bijective_fderiv_place 0 hr)
    (O' := Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) fun q hq => by
      refine ⟨?_, hq.2⟩
      have := mem_ball_zero_iff.1 hq.1
      rw [place, zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      linarith
  set e : ℂ × ℝ → ℂ × ℝ := place 0 (1 / 2) ∘ Prod.map w v with hedef
  have he1 : ∀ q, (e q).1 = (1 / 2 : ℝ) • w q.1 := fun q => zero_add _
  have he2 : ∀ q, (e q).2 = v q.2 := fun q => rfl
  have hn : ∀ z, ‖(1 / 2 : ℝ) • w z‖ = ‖w z‖ / 2 := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    ring
  have hw : ∀ z c, c ≤ 3 → (‖w z‖ ^ 2 = c ↔ ‖z‖ ^ 2 = c) := fun z c hc => by
    rcases le_or_gt ‖z‖ (7 / 4) with h | h
    · rw [hw1 z h]
    · exact iff_of_false (by nlinarith [hw2 z h]) (by nlinarith)
  have hv : ∀ t, AnnularCobordism.capProfile (4 * v t - 2) = AnnularCobordism.capProfile t :=
    fun t => by
      rcases le_or_gt |t| 1 with h | h
      · rw [hv1 t h]
      · have := hv2 t h
        rw [AnnularCobordism.capProfile_of_le_abs (t := t) (by linarith),
          AnnularCobordism.capProfile_of_le_abs (by linarith)]
  have hsq : ∀ z : ℂ, ‖z‖ = 1 ↔ ‖z‖ ^ 2 = 1 := fun z => by
    rw [pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
  -- what the two surfaces look like in the ball
  have hneck : e ⁻¹' curtain loopCurve.curve = neck := by
    ext q
    have hq := (he'.range_subset (mem_range_self q)).2
    have h1 : e q ∈ curtain loopCurve.curve ↔ ‖w q.1‖ = 1 := by
      refine ⟨fun h => ?_, fun h => ⟨?_, Ioo_subset_Icc_self hq⟩⟩
      · have := mem_sphere_zero_iff_norm.1 h.1
        rw [he1, hn] at this
        linarith
      · refine mem_sphere_zero_iff_norm.2 ?_
        rw [he1, hn, h]
    exact h1.trans ((hsq _).trans ((hw _ _ (by norm_num)).trans (hsq _).symm))
  have hcaps : e ⁻¹' LevelSurface.surface cutProfile = caps := by
    ext q
    have hq := he'.range_subset (mem_range_self q)
    have h1 : e q ∈ LevelSurface.surface cutProfile ↔
        ‖w q.1‖ ^ 2 = AnnularCobordism.capProfile q.2 := by
      rw [← hv q.2]
      refine ⟨fun h => ?_, fun h => ⟨⟨Metric.ball_subset_closedBall hq.1,
        Ioo_subset_Icc_self hq.2⟩, ?_⟩⟩
      · have := h.2
        rw [he1, hn, he2, cutProfile] at this
        linarith
      · rw [he1, hn, he2, cutProfile]
        linarith
    exact h1.trans (hw _ _ (AnnularCobordism.capProfile_le_three _))
  -- outside the ball they agree
  have hout : curtain loopCurve.curve \ range e = LevelSurface.surface cutProfile \ range e := by
    ext ⟨z, t⟩
    refine and_congr_left fun hq => ?_
    have h1 : (z, t) ∈ curtain loopCurve.curve ↔ ‖z‖ = 1 / 2 ∧ t ∈ Icc (0 : ℝ) 1 :=
      and_congr_left' mem_sphere_zero_iff_norm
    have h2 : (z, t) ∈ LevelSurface.surface cutProfile ↔
        (‖z‖ ≤ 1 ∧ t ∈ Icc (0 : ℝ) 1) ∧ ‖z‖ ^ 2 = cutProfile t := LevelSurface.mem_surface
    rw [h1, h2]
    rcases le_or_gt ‖z‖ (7 / 8) with hz | hz
    · have ht : 1 < |4 * t - 2| := by
        by_contra! ht
        refine hq ⟨((2 : ℝ) • z, 4 * t - 2), Prod.ext ?_ ?_⟩
        · rw [he1]
          show (1 / 2 : ℝ) • w ((2 : ℝ) • z) = z
          rw [hw1 _ (by rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith), smul_smul]
          norm_num
        · show v (4 * t - 2) = t
          linarith [hv1 _ ht]
      rw [cutProfile, AnnularCobordism.capProfile_of_le_abs (by linarith)]
      constructor
      · rintro ⟨h, ht'⟩
        exact ⟨⟨by linarith, ht'⟩, by rw [h]; norm_num⟩
      · rintro ⟨⟨-, ht'⟩, h⟩
        exact ⟨by nlinarith [norm_nonneg z], ht'⟩
    · refine iff_of_false (fun h => by linarith [h.1]) fun h => ?_
      have h3 := h.2
      have h4 := AnnularCobordism.capProfile_le_three (4 * t - 2)
      rw [cutProfile] at h3
      nlinarith
  have hdot : ∀ s : ℝ, |s| ≤ 1 → e (0, s) = (0, (s + 2) / 4) := fun s hs => by
    refine Prod.ext ?_ ?_
    · rw [he1, hw1 0 (by norm_num), smul_zero]
    · show v s = (s + 2) / 4
      linarith [hv1 s hs]
  have hdots : ∀ s t : ℝ, |s| ≤ 1 → t = (s + 2) / 4 → e ⁻¹' {((0 : ℂ), t)} = {((0 : ℂ), s)} :=
    fun s t hs ht => by
      rw [ht, ← hdot s hs, ← image_singleton, preimage_image_eq _ he'.injective]
  have hdout : ∀ s t : ℝ, |s| ≤ 1 → t = (s + 2) / 4 → ∅ \ range e = {((0 : ℂ), t)} \ range e :=
    fun s t hs ht => by
      rw [ht, ← hdot s hs, empty_sdiff, eq_comm, sdiff_eq_empty, singleton_subset_iff]
      exact mem_range_self _
  have a1 : |(1 / 4 : ℝ)| ≤ 1 := by norm_num [abs_of_pos]
  have a2 : |(-(1 / 4) : ℝ)| ≤ 1 := by
    rw [abs_neg]
    exact a1
  rw [← EmbeddedCobEll.homMk_id]
  exact EmbeddedCobEll.homMk_eq_add (p := (0, 1 / 4)) (q := (0, -(1 / 4))) (isBall_of_isWindow he')
    (by norm_num) (by norm_num) ⟨hneck, preimage_empty⟩
    ⟨hcaps, hdots (1 / 4) (9 / 16) a1 (by norm_num)⟩
    ⟨hcaps, hdots (-(1 / 4)) (7 / 16) a2 (by norm_num)⟩
    ⟨hout, hdout (1 / 4) (9 / 16) a1 (by norm_num)⟩
    ⟨hout, hdout (-(1 / 4)) (7 / 16) a2 (by norm_num)⟩

/-! ### Delooping -/

/-- The lowest point of the cup and the highest point of the cap. -/
theorem mem_pole : ((0 : ℂ), (1 / 2 : ℝ)) ∈ cap.surface ∩ interior solidCylinder ∧
    ((0 : ℂ), (1 / 2 : ℝ)) ∈ cup.surface ∩ interior solidCylinder := by
  have h : ((0 : ℂ), (1 / 2 : ℝ)) ∈ interior solidCylinder := by
    rw [interior_solidCylinder]
    exact ⟨Metric.mem_ball_self one_pos, by norm_num⟩
  refine ⟨⟨⟨interior_subset h, ?_⟩, h⟩, ⟨interior_subset h, ?_⟩, h⟩
  · show ‖(0 : ℂ)‖ ^ 2 = LevelSurface.capProfile (1 / 2)
    rw [LevelSurface.capProfile_of_ge (by norm_num), norm_zero]
    norm_num
  · show ‖(0 : ℂ)‖ ^ 2 = LevelSurface.capProfile (1 - 1 / 2)
    rw [LevelSurface.capProfile_of_ge (by norm_num), norm_zero]
    norm_num

/-- Example.  The cap with a dot at its highest point. -/
def dottedCap : DecoratedCobordism ∅ loopCurve.curve emptyCurve.curve where
  __ := cap
  dots := {(0, 1 / 2)}
  finite_dots := finite_singleton _
  dots_subset := singleton_subset_iff.2 mem_pole.1

/-- Example.  The cup with a dot at its lowest point. -/
def dottedCup : DecoratedCobordism ∅ emptyCurve.curve loopCurve.curve where
  __ := cup
  dots := {(0, 1 / 2)}
  finite_dots := finite_singleton _
  dots_subset := singleton_subset_iff.2 mem_pole.2

/-- The squared radius, at the level `t`, of the cap with the cup on top of it. -/
def capCupProfile (t : ℝ) : ℝ :=
  LevelSurface.capProfile (1 - |2 * t - 1|)

/-- At each level the cap with the cup on top of it is the circle whose squared radius is
`capCupProfile`. -/
theorem mem_capCup {z : ℂ} {t : ℝ} (h : (z, t) ∈ solidCylinder) :
    (z, t) ∈ stack cup.surface cap.surface ↔ ‖z‖ ^ 2 = capCupProfile t := by
  have hz : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 h.1
  have h0 : 0 ≤ t := h.2.1
  have h1 : t ≤ 1 := h.2.2
  show (z, 2 * t) ∈ LevelSurface.surface LevelSurface.capProfile ∨
    (z, 2 * t - 1) ∈ LevelSurface.surface LevelSurface.cupProfile ↔ _
  rw [LevelSurface.mem_surface, LevelSurface.mem_surface, LevelSurface.cupProfile, capCupProfile]
  rcases le_or_gt t (1 / 2) with h2 | h2
  · have h3 : 1 - |2 * t - 1| = 2 * t := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [h3]
    refine ⟨fun h => h.elim (fun h => h.2) fun h => ?_,
      fun h => Or.inl ⟨⟨hz, by linarith, by linarith⟩, h⟩⟩
    obtain rfl : t = 1 / 2 := by linarith [h.1.2.1]
    exact h.2.trans (congrArg _ (by norm_num))
  · have h3 : 1 - |2 * t - 1| = 1 - (2 * t - 1) := by rw [abs_of_pos (by linarith)]
    rw [h3]
    exact ⟨fun h => h.elim (fun h => by linarith [h.1.2.2]) fun h => h.2,
      fun h => Or.inr ⟨⟨hz, by linarith, by linarith⟩, h⟩⟩

/-- The cap with the cup on top of it, with a dot on one of the two discs, is isotopic to the two
discs into which the curtain over the circle is cut. -/
theorem isotopic_cutLoop {X : DecoratedCobordism ∅ loopCurve.curve loopCurve.curve}
    (hX : X.surface = stack cup.surface cap.surface) {s t : ℝ} (hs : X.dots = {(0, s)})
    (ht : t = 9 / 16 ∨ t = 7 / 16) (hst : ((2 * s - 1) ^ 3 + 1) / 2 = t) :
    X.Isotopic (cutLoop t ht) := by
  let φ : ℝ → ℝ := fun t => ((2 * t - 1) ^ 3 + 1) / 2
  have hφ : StrictMono φ := fun x y h => by
    have := (show Odd 3 by decide).strictMono_pow (show 2 * x - 1 < 2 * y - 1 by linarith)
    show _ / 2 < _ / 2
    linarith
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  have hφ1 : φ 1 = 1 := by norm_num [φ]
  have hφb : BijOn φ (Icc 0 1) (Icc 0 1) := by
    refine ⟨fun t ht => ⟨hφ0 ▸ hφ.monotone ht.1, hφ1 ▸ hφ.monotone ht.2⟩, hφ.injective.injOn, ?_⟩
    have h := intermediate_value_Icc zero_le_one hφc.continuousOn
    rwa [hφ0, hφ1] at h
  let f : ℝ → ℝ := capCupProfile
  let g : ℝ → ℝ := fun t => cutProfile (φ t)
  have hfc : Continuous f := LevelSurface.contDiff_capProfile.continuous.comp (by fun_prop)
  have hgc : Continuous g := by
    have h := AnnularCobordism.contDiff_capProfile.continuous
    show Continuous fun t => AnnularCobordism.capProfile (4 * φ t - 2) / 4
    fun_prop
  -- the two profiles have the same signs
  have hsign : ∀ t, f t < 0 ∧ g t < 0 ∨ f t = 0 ∧ g t = 0 ∨ 0 < f t ∧ 0 < g t := fun t => by
    have h1 : (4 * φ t - 2) ^ 2 = 4 * |2 * t - 1| ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]
      simp only [φ]
      ring
    have h2 : g t = AnnularCobordism.capProfile (4 * φ t - 2) / 4 := rfl
    have h3 : f t = LevelSurface.capProfile (1 - |2 * t - 1|) := rfl
    rcases lt_trichotomy |2 * t - 1| (1 / 2) with h | h | h
    · have h4 := pow_lt_pow_left₀ h (abs_nonneg _) (n := 6) (by norm_num)
      refine Or.inl ⟨?_, ?_⟩
      · rw [h3, LevelSurface.capProfile_of_ge (by linarith)]
        linarith
      · rw [h2, AnnularCobordism.capProfile_of_le (by linarith), h1]
        linarith
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [h3, LevelSurface.capProfile_of_ge (by linarith)]
        linarith
      · rw [h2, AnnularCobordism.capProfile_of_le (by rw [h1, h]; norm_num), h1, h]
        norm_num
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [h3]
        exact LevelSurface.capProfile_pos (by linarith)
      · have h4 := pow_lt_pow_left₀ h (by norm_num) (n := 6) (by norm_num)
        have h5 : 0 < AnnularCobordism.capProfile (4 * φ t - 2) := by
          rcases le_total ((4 * φ t - 2) ^ 2) (9 / 64) with h6 | h6
          · rw [AnnularCobordism.capProfile_of_le h6]
            linarith
          · exact one_pos.trans_le (AnnularCobordism.one_le_capProfile_of_eighth_le (by linarith))
        exact div_pos h5 (by norm_num)
  have hf1 : ∀ t, f t < 1 := fun t => (LevelSurface.capProfile_le _).trans_lt (by norm_num)
  have hg1 : ∀ t, g t < 1 := fun t => by
    have := AnnularCobordism.capProfile_le_three (4 * φ t - 2)
    show _ / 4 < 1
    linarith
  have hsqrt : ∀ {c : ℝ}, c < 1 → √c ∈ Ico (0 : ℝ) 1 := fun hc =>
    ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 (by linarith)⟩
  have hends : f 0 = g 0 ∧ f 1 = g 1 := by
    constructor
    all_goals
      show LevelSurface.capProfile _ = AnnularCobordism.capProfile _ / 4
      rw [LevelSurface.capProfile_of_le (by norm_num), AnnularCobordism.capProfile_of_ge (by
        first | rw [hφ0] | rw [hφ1]
        norm_num)]
  obtain ⟨h, hc, hb, hfix, hlev, hax, hcirc⟩ := exists_bijOn_radial (a := fun t => √(f t))
    (b := fun t => √(g t)) hfc.sqrt.continuousOn hgc.sqrt.continuousOn (fun t _ => hsqrt (hf1 t))
    (fun t _ => hsqrt (hg1 t)) (fun t _ => by
      rw [Real.sqrt_eq_zero', Real.sqrt_eq_zero']
      rcases hsign t with h | h | h
      exacts [iff_of_true h.1.le h.2.le, iff_of_true h.1.le h.2.le,
        iff_of_false h.1.not_ge h.2.not_ge]) (congrArg _ hends.1) (congrArg _ hends.2)
  have hbij : BijOn (Prod.map id φ ∘ h) solidCylinder solidCylinder :=
    ((bijOn_id _).prodMap hφb).comp hb
  refine isotopic_of_bijOn (g := Prod.map id φ ∘ h)
    ((continuous_id.prodMap hφc).comp_continuousOn hc) hbij (fun q hq h2 => ?_) (fun q hq h2 => ?_)
    ?_ ?_
  · show (_, φ (h q).2) = q
    rw [hfix q hq (Or.inr h2)]
    refine Prod.ext rfl ?_
    rcases h2 with h2 | h2
    exacts [h2 ▸ hφ0, h2 ▸ hφ1]
  · show (h q).1 = q.1
    rw [hfix q hq (Or.inl h2)]
  · have key : ∀ q ∈ solidCylinder,
        (q ∈ X.surface ↔ (Prod.map id φ ∘ h) q ∈ LevelSurface.surface cutProfile) := fun q hq => by
      have h1 : (Prod.map id φ ∘ h) q ∈ LevelSurface.surface cutProfile ↔
          ‖(h q).1‖ ^ 2 = g (h q).2 :=
        ⟨fun h2 => h2.2, fun h2 => ⟨hbij.mapsTo hq, h2⟩⟩
      rw [hlev] at h1
      rw [hX, mem_capCup hq, h1]
      rcases hsign q.2 with h2 | h2
      · exact iff_of_false (fun h3 => (sq_nonneg ‖q.1‖).not_gt (h3.trans_lt h2.1))
          fun h3 => (sq_nonneg ‖(h q).1‖).not_gt (h3.trans_lt h2.2)
      · have h3 : 0 ≤ f q.2 ∧ 0 ≤ g q.2 := by
          rcases h2 with h2 | h2
          exacts [⟨h2.1.ge, h2.2.ge⟩, ⟨h2.1.le, h2.2.le⟩]
        have h4 := hcirc q hq
        rw [eq_comm, Real.sqrt_eq_iff_eq_sq h3.2 (norm_nonneg _), eq_comm (b := √(f q.2)),
          Real.sqrt_eq_iff_eq_sq h3.1 (norm_nonneg _)] at h4
        exact eq_comm.trans (h4.symm.trans eq_comm)
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (key q (X.surface_subset hq)).1 hq
    · intro hp
      obtain ⟨q, hq, rfl⟩ := hbij.surjOn ((cutLoop t ht).surface_subset hp)
      exact ⟨q, (key q hq).2 hp, rfl⟩
  · rw [hs, image_singleton]
    show {Prod.map id φ (h (0, s))} = _
    rw [hax]
    exact congrArg (fun t => {((0 : ℂ), t)}) hst

/-- Stacking a dot in the middle of the lower or of the upper cobordism. -/
theorem stack_dot : stack ∅ {((0 : ℂ), (1 / 2 : ℝ))} = {((0 : ℂ), (1 / 4 : ℝ))} ∧
    stack {((0 : ℂ), (1 / 2 : ℝ))} ∅ = {((0 : ℂ), (3 / 4 : ℝ))} := by
  constructor
  · ext ⟨z, t⟩
    simp only [mem_stack, mem_singleton_iff, mem_empty_iff_false, or_false, Prod.mk.injEq]
    refine and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  · ext ⟨z, t⟩
    simp only [mem_stack, mem_singleton_iff, mem_empty_iff_false, false_or, Prod.mk.injEq]
    refine and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- A cap on top of a cup is a sphere that bounds a ball. -/
theorem exists_isBall_cup_cap : ∃ e, IsBall e ∧
    e '' AnnularCobordism.sphere = stack cap.surface cup.surface := by
  obtain ⟨e, he, hes⟩ := exists_isWindow_cup_cap
  exact ⟨e, isBall_of_isWindow he, hes⟩

/-- A cap on top of a cup is zero. -/
theorem homMk_cup_cap : EmbeddedCobEll.homMk cup ≫ EmbeddedCobEll.homMk cap = 0 := by
  obtain ⟨e, he, hes⟩ := exists_isBall_cup_cap
  rw [EmbeddedCobEll.homMk_comp]
  exact homMk_of_sphere he hes (eq_empty_of_forall_notMem fun _ hp => hp.elim id id)

/-- A cap on top of a cup, with one dot, is the identity of the empty curve. -/
theorem homMk_cup_cap_dot :
    EmbeddedCobEll.homMk dottedCup ≫ EmbeddedCobEll.homMk cap = 𝟙 emptyCurve ∧
      EmbeddedCobEll.homMk cup ≫ EmbeddedCobEll.homMk dottedCap = 𝟙 emptyCurve := by
  obtain ⟨e, he, hes⟩ := exists_isBall_cup_cap
  rw [EmbeddedCobEll.homMk_comp, EmbeddedCobEll.homMk_comp]
  exact ⟨homMk_of_sphere_dot he hes stack_dot.1, homMk_of_sphere_dot he hes stack_dot.2⟩

/-- The identity of the circle is the sum of the two pairs of a cap and a cup with one dot. -/
theorem homMk_cap_cup : EmbeddedCobEll.homMk cap ≫ EmbeddedCobEll.homMk dottedCup +
    EmbeddedCobEll.homMk dottedCap ≫ EmbeddedCobEll.homMk cup = 𝟙 loopCurve := by
  rw [EmbeddedCobEll.homMk_comp, EmbeddedCobEll.homMk_comp, id_loopCurve]
  exact congrArg₂ (· + ·)
    (EmbeddedCobEll.homMk_eq_of_isotopic
      (isotopic_cutLoop rfl stack_dot.2 (Or.inl rfl) (by norm_num)))
    (EmbeddedCobEll.homMk_eq_of_isotopic
      (isotopic_cutLoop rfl stack_dot.1 (Or.inr rfl) (by norm_num)))

/-- A cap on top of a cup, with a dot on each of them, is zero. -/
theorem homMk_cup_cap_dots :
    EmbeddedCobEll.homMk dottedCup ≫ EmbeddedCobEll.homMk dottedCap = 0 := by
  have h := congrArg (fun f => EmbeddedCobEll.homMk dottedCup ≫ f ≫ EmbeddedCobEll.homMk dottedCap)
    homMk_cap_cup
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.assoc] at h
  rw [homMk_cup_cap_dot.2, Category.comp_id, ← Category.assoc, homMk_cup_cap_dot.1,
    Category.id_comp] at h
  exact left_eq_add.1 h.symm

/-- **Delooping.**  The circle is the direct sum of two copies of the empty curve.  The projections
are the cap and the cap with a dot, the inclusions are the cup with a dot and the cup. -/
def deloop : Limits.BinaryBicone emptyCurve emptyCurve where
  pt := loopCurve
  fst := EmbeddedCobEll.homMk cap
  snd := EmbeddedCobEll.homMk dottedCap
  inl := EmbeddedCobEll.homMk dottedCup
  inr := EmbeddedCobEll.homMk cup
  inl_fst := homMk_cup_cap_dot.1
  inl_snd := homMk_cup_cap_dots
  inr_fst := homMk_cup_cap
  inr_snd := homMk_cup_cap_dot.2

/-- The circle is a direct sum of two copies of the empty curve. -/
def isBilimitDeloop : deloop.IsBilimit :=
  Limits.isBinaryBilimitOfTotal deloop homMk_cap_cup

/-! ### Closed curves beside a fixed curve -/

section Beside

variable (O : EmbeddedCobEll P) {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ‖c‖ + r ≤ 1)
  (h : ∀ z ∈ O.curve, r ≤ ‖z - c‖)

/-- The curtain over the curve `O` and, in the cylinder over the disc of radius `r` about `c`, a
small copy of `Y`. -/
def curtainBeside {Q Q' : Set ℂ} (Y : DecoratedCobordism ∅ Q Q') :
    DecoratedCobordism P (O.curve ∪ shrinkCurve c r Q) (O.curve ∪ shrinkCurve c r Q') :=
  (DecoratedCobordism.id O.isSmoothing_curve).beside Y hr hc fun q hq => h q.1 hq.1

/-- Stacks beside the curtain over `O`. -/
theorem curtainBeside_comp {Q₁ Q₂ Q₃ : Set ℂ} (Y : DecoratedCobordism ∅ Q₁ Q₂)
    (Z : DecoratedCobordism ∅ Q₂ Q₃) :
    (curtainBeside O hr hc h Y).comp (curtainBeside O hr hc h Z) =
      curtainBeside O hr hc h (Y.comp Z) := by
  refine (DecoratedCobordism.beside_comp_beside hr hc _ _).trans (DecoratedCobordism.ext
    (congrArg (· ∪ _) ?_) (congrArg (· ∪ _) (union_empty _)))
  ext ⟨z, t⟩
  show (z ∈ O.curve ∧ 0 ≤ 2 * t ∧ 2 * t ≤ 1) ∨ (z ∈ O.curve ∧ 0 ≤ 2 * t - 1 ∧ 2 * t - 1 ≤ 1) ↔
    z ∈ O.curve ∧ 0 ≤ t ∧ t ≤ 1
  rw [← and_or_left]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h <;> constructor <;> linarith
  · rcases le_total (2 * t) 1 with h1 | h1
    · exact Or.inl ⟨by linarith, h1⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- The curve `O` and, in the disc of radius `r` about `c`, a small copy of the closed curve `Q`. -/
def besideCurve (Q : EmbeddedCobEll ∅) : EmbeddedCobEll P :=
  .of (O.curve ∪ shrinkCurve c r Q.curve)
    (curtainBeside O hr hc h (.id Q.isSmoothing_curve)).isCobordism.1

/-- The small copies respect isotopies and the three local relations. -/
theorem existsUnique_besideMap (Q Q' : EmbeddedCobEll ∅) :
    ∃! f : (Q ⟶ Q') →ₗ[ZMod 2] (besideCurve O hr hc h Q ⟶ besideCurve O hr hc h Q'),
      ∀ Y, f (EmbeddedCobEll.homMk Y) = EmbeddedCobEll.homMk (curtainBeside O hr hc h Y) :=
  EmbeddedCobEll.existsUnique_linearMap _
    (fun _ _ hY => EmbeddedCobEll.homMk_eq_of_isotopic (hY.beside hr hc _))
    (fun _ _ he hX => EmbeddedCobEll.homMk_eq_zero (he.shrink hr hc) (hX.beside he hr hc _))
    (fun _ _ _ _ he hX hY ho => EmbeddedCobEll.homMk_eq_of_sphere (he.shrink hr hc)
      (hX.beside he hr hc _) (hY.beside he hr hc _) (ho.beside hr hc _))
    fun _ _ _ _ _ _ he hp hq hX hY hZ ho ho' => EmbeddedCobEll.homMk_eq_add (he.shrink hr hc) hp hq
      (hX.beside he hr hc _) (hY.beside he hr hc _) (hZ.beside he hr hc _) (ho.beside hr hc _)
      (ho'.beside hr hc _)

/-- **A functor from the closed curves.**  Closed curves and decorated cobordisms between them may
be put, in a small copy, beside the fixed curve `O` and the curtain over it. -/
def besideFunctor : EmbeddedCobEll ∅ ⥤ EmbeddedCobEll P where
  obj := besideCurve O hr hc h
  map {Q Q'} := (existsUnique_besideMap O hr hc h Q Q').choose
  map_id Q := by
    rw [← EmbeddedCobEll.homMk_id, (existsUnique_besideMap O hr hc h Q Q).choose_spec.1,
      ← EmbeddedCobEll.homMk_id]
    exact congrArg EmbeddedCobEll.homMk
      (DecoratedCobordism.ext (Set.ext fun _ => or_and_right.symm) (union_empty _))
  map_comp {Q₁ Q₂ Q₃} f g := by
    let F {Q Q'} := (existsUnique_besideMap O hr hc h Q Q').choose
    have hF : ∀ {Q Q' : EmbeddedCobEll ∅} (Y : DecoratedCobordism ∅ Q.curve Q'.curve),
      F (EmbeddedCobEll.homMk Y) = _ := fun {Q Q'} =>
        (existsUnique_besideMap O hr hc h Q Q').choose_spec.1
    have h1 : ∀ Y (g : Q₂ ⟶ Q₃), F (EmbeddedCobEll.homMk (O := Q₁) Y ≫ g) =
        F (EmbeddedCobEll.homMk Y) ≫ F g := fun Y => LinearMap.congr_fun
      (EmbeddedCobEll.linearMap_ext (f := F ∘ₗ Linear.leftComp (ZMod 2) _ (EmbeddedCobEll.homMk Y))
        (g := Linear.leftComp (ZMod 2) _ (F (EmbeddedCobEll.homMk Y)) ∘ₗ F) fun Z => by
          show F (EmbeddedCobEll.homMk Y ≫ EmbeddedCobEll.homMk Z) =
            F (EmbeddedCobEll.homMk Y) ≫ F (EmbeddedCobEll.homMk Z)
          rw [EmbeddedCobEll.homMk_comp, hF, hF, hF]
          exact (congrArg EmbeddedCobEll.homMk (curtainBeside_comp O hr hc h Y Z).symm).trans
            (EmbeddedCobEll.homMk_comp _ _).symm)
    exact LinearMap.congr_fun
      (EmbeddedCobEll.linearMap_ext (f := F ∘ₗ Linear.rightComp (ZMod 2) Q₁ g)
        (g := Linear.rightComp (ZMod 2) _ (F g) ∘ₗ F) fun Y => h1 Y g) f

/-- The values of the functor. -/
theorem besideFunctor_map_homMk {Q Q' : EmbeddedCobEll ∅}
    (Y : DecoratedCobordism ∅ Q.curve Q'.curve) :
    (besideFunctor O hr hc h).map (EmbeddedCobEll.homMk Y) =
      EmbeddedCobEll.homMk (curtainBeside O hr hc h Y) :=
  (existsUnique_besideMap O hr hc h Q Q').choose_spec.1 Y

instance : (besideFunctor O hr hc h).Additive where
  map_add {Q Q'} := map_add (existsUnique_besideMap O hr hc h Q Q').choose _ _

/-- **Delooping beside a curve.**  The curve `O` with a small circle beside it is the direct sum of
two copies of the curve `O`. -/
def isBilimitDeloopBeside : ((besideFunctor O hr hc h).mapBinaryBicone deloop).IsBilimit :=
  have := Limits.preservesBinaryBiproducts_of_preservesBiproducts (besideFunctor O hr hc h)
  Limits.isBinaryBilimitOfPreserves _ isBilimitDeloop

end Beside

/-! ### The value of a closed surface -/

/-- **The value of a closed dotted surface**: there is a linear function on the endomorphisms of the
empty curve, with values in the polynomials over `𝔽₂`, which carries a surface to the product over
its components of `t ^ m` for a sphere with `2 m + 1` dots and of `0` for the others. -/
theorem exists_value : ∃ ε : (emptyCurve ⟶ emptyCurve) →ₗ[ZMod 2] (ZMod 2)[X],
    ∀ X : DecoratedCobordism ∅ emptyCurve.curve emptyCurve.curve,
      ε (EmbeddedCobEll.homMk X) = closedValue X.surface X.dots :=
  exists_endValue isSmoothing_empty

/-- The identity of the empty curve is not zero. -/
theorem id_emptyCurve_ne_zero : 𝟙 emptyCurve ≠ 0 :=
  id_of_empty_ne_zero isSmoothing_empty

/-- The round sphere is a closed connected surface of Euler characteristic `2`, so its value is
`t ^ m` if it has `2 m + 1` dots. -/
theorem closedValue_roundSphere (D : Set (ℂ × ℝ)) (hDs : D ⊆ roundSphere) :
    closedValue roundSphere D = closedFactor 2 D.ncard := by
  obtain ⟨e, he, hes⟩ := exists_isBall_roundSphere
  have hw : IsWindow (interior solidCylinder) e := ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  rw [closedValue_of_isConnected, inter_eq_left.2 hDs, ← hes,
    AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (hw.isOpenEmbedding.isEmbedding.homeomorphImage AnnularCobordism.sphere).symm,
    AnnularCobordism.eulerCharacteristic_sphere]
  rw [← hes]
  exact AnnularCobordism.isConnected_sphere.image e he.1.continuous.continuousOn

/-- **The sphere with three dots is free.**  Spheres with one, three, five, ... dots are linearly
independent morphisms: no relation sets two dots on a component to zero, or three dots to one. -/
theorem linearIndependent_spheres (D : ℕ → Set (ℂ × ℝ)) (hD : ∀ m, (D m).Finite)
    (hDs : ∀ m, D m ⊆ roundSphere) (hcard : ∀ m, (D m).ncard = 2 * m + 1) :
    LinearIndependent (ZMod 2) fun m => EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve)
      (dottedSphere (D m) (hD m) (hDs m)) := by
  obtain ⟨ε, hε⟩ := exists_value
  refine LinearIndependent.of_comp ε ?_
  have h1 : ⇑ε ∘ (fun m => EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve)
      (dottedSphere (D m) (hD m) (hDs m))) = fun m => (Polynomial.X : (ZMod 2)[X]) ^ m := by
    funext m
    refine (hε _).trans ((closedValue_roundSphere (D m) (hDs m)).trans ?_)
    rw [hcard, closedFactor, if_pos (by simp)]
    congr 1
    omega
  have h2 := (Polynomial.basisMonomials (ZMod 2)).linearIndependent
  rw [Polynomial.coe_basisMonomials] at h2
  rw [h1]
  simpa only [Polynomial.monomial_one_right_eq_X_pow] using h2

/-! ### Spheres with three dots and the double dot relation -/

section DoubleDot

/-- The decorated cobordism `Y` is the disjoint union of `X` and of a sphere with three dots, which
bounds a ball off `X`. -/
def AddsSphere (X Y : DecoratedCobordism P O₁ O₂) : Prop :=
  ∃ e D, IsBall e ∧ D.ncard = 3 ∧ X.LooksLike e ∅ ∅ ∧
    Y.LooksLike e AnnularCobordism.sphere D ∧ Y.AgreeOff X e

/-- Both parts of a disjoint union on top of a surface. -/
theorem AddsSphere.comp_left {O₃ : Set ℂ} {Y Y' : DecoratedCobordism P O₂ O₃}
    (h : AddsSphere Y Y') (X : DecoratedCobordism P O₁ O₂) : AddsSphere (X.comp Y) (X.comp Y') := by
  obtain ⟨e, D, he, hD, hY, hY', ho⟩ := h
  exact ⟨_, D, he.squeeze (b := 1 / 2) (by norm_num) le_rfl, hD, hY.comp_left he X,
    hY'.comp_left he X, ho.comp_left X⟩

/-- Both parts of a disjoint union under a surface. -/
theorem AddsSphere.comp_right {O₃ : Set ℂ} {X X' : DecoratedCobordism P O₁ O₂}
    (h : AddsSphere X X') (Y : DecoratedCobordism P O₂ O₃) :
    AddsSphere (X.comp Y) (X'.comp Y) := by
  obtain ⟨e, D, he, hD, hX, hX', ho⟩ := h
  exact ⟨_, D, he.squeeze le_rfl (by norm_num), hD, hX.comp_right he Y, hX'.comp_right he Y,
    ho.comp_right Y⟩

variable {O O' : EmbeddedCobEll P} {X Y Z : DecoratedCobordism P O.curve O'.curve}

/-- The disjoint unions in terms of the local theory of decorated cobordisms. -/
theorem addsSphere_iff : AddsSphere X Y ↔ ∃ e, (localTheory O O').AddsSphere X e 3 Y := by
  constructor
  · rintro ⟨e, D, he, hD, hX, hY, ho⟩
    have hDs : D ⊆ AnnularCobordism.sphere := hY.1 ▸ hY.2 ▸ preimage_mono Y.dots_subset_surface
    have key : ∀ {A B S : Set (ℂ × ℝ)}, e ⁻¹' A = ∅ → e ⁻¹' B = S → B \ range e = A \ range e →
        B = A ∪ e '' S := fun {A B S} h1 h2 h3 =>
      AnnularCobordism.eq_of_preimage_eq (e := e) (by
        rw [h2, preimage_union, h1, empty_union, he.2.1.preimage_image]) (by
        rw [h3, union_sdiff_distrib, sdiff_eq_empty.2 (image_subset_range _ _), union_empty])
    exact ⟨e, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩, disjoint_right.2 (forall_mem_range.2 fun q hq =>
      notMem_empty q (hX.1.subset hq)), key hX.1 hY.1 ho.1, D, hDs, hD, key hX.2 hY.2 ho.2⟩
  · rintro ⟨e, h⟩
    obtain ⟨D, -, hn, hY⟩ := h.looksLike
    exact ⟨e, D, ⟨h.isWindow.contDiff, h.isWindow.injective, h.isWindow.bijective_fderiv,
      h.isWindow.range_subset⟩, hn, LocalTheory.looksLike_empty h.disjoint, hY, h.agreeOff⟩

/-- The inside of the cylinder is connected. -/
theorem isPreconnected_interior : IsPreconnected (interior solidCylinder) :=
  interior_solidCylinder ▸ ((convex_ball (0 : ℂ) 1).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected

/-- A sphere with three dots may be added to every decorated cobordism. -/
theorem exists_addsSphere (X : DecoratedCobordism P O.curve O'.curve) : ∃ Y, AddsSphere X Y := by
  have h0 : ((0, 1 / 2) : ℂ × ℝ) ∈ interior solidCylinder := by
    rw [interior_solidCylinder]
    exact ⟨Metric.mem_ball_self one_pos, by norm_num, by norm_num⟩
  obtain ⟨e, he, -, hd⟩ := (localTheory O O').exists_window_off X h0 Filter.univ_mem
  obtain ⟨Y, hY⟩ := LocalTheory.exists_addsSphere he hd 3
  exact ⟨Y, addsSphere_iff.2 ⟨e, hY⟩⟩

/-- **A sphere beside other sheets.**  A small sphere without dots may be put beside every decorated
cobordism, and the result is zero. -/
theorem exists_sphere_beside (X : DecoratedCobordism P O.curve O'.curve) :
    ∃ (e : ℂ × ℝ → ℂ × ℝ) (Y : DecoratedCobordism P O.curve O'.curve), IsBall e ∧
      Disjoint X.surface (range e) ∧ Y.surface = X.surface ∪ e '' AnnularCobordism.sphere ∧
      Y.dots = X.dots ∧ EmbeddedCobEll.homMk Y = 0 := by
  have h0 : ((0, 1 / 2) : ℂ × ℝ) ∈ interior solidCylinder := by
    rw [interior_solidCylinder]
    exact ⟨Metric.mem_ball_self one_pos, by norm_num, by norm_num⟩
  obtain ⟨e, he, -, hd⟩ := (localTheory O O').exists_window_off X h0 Filter.univ_mem
  obtain ⟨Y, h1, h2⟩ := LocalTheory.exists_addSphere he hd (empty_subset _) finite_empty
  rw [image_empty, union_empty] at h2
  have hb : IsBall e := ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩
  refine ⟨e, Y, hb, hd, h1, h2, EmbeddedCobEll.homMk_eq_zero hb ((looksLike_iff Y hb).2 ⟨?_, ?_⟩)⟩
  · rw [show Y.surface = _ from h1, union_inter_distrib_right, hd.inter_eq, empty_union,
      inter_eq_left.2 (image_subset_range _ _)]
  · rw [show Y.dots = _ from h2, image_empty]
    exact (hd.mono_left X.dots_subset_surface).inter_eq

/-- The place of a sphere with three dots does not matter. -/
theorem AddsSphere.homMk_eq (h : AddsSphere X Y) (h' : AddsSphere X Z) :
    EmbeddedCobEll.homMk Y = EmbeddedCobEll.homMk Z := by
  obtain ⟨e, he⟩ := addsSphere_iff.1 h
  obtain ⟨f, hf⟩ := addsSphere_iff.1 h'
  exact he.cls_eq_of_isPreconnected isPreconnected_interior hf

/-- A sphere with three dots beside the curtain over a curve. -/
def sphereAt (O : EmbeddedCobEll P) : O ⟶ O :=
  EmbeddedCobEll.homMk (exists_addsSphere (.id O.isSmoothing_curve)).choose

/-- A sphere with three dots may be added on top of a surface. -/
theorem AddsSphere.comp_sphereAt (h : AddsSphere X Y) :
    EmbeddedCobEll.homMk X ≫ sphereAt O' = EmbeddedCobEll.homMk Y := by
  rw [← Category.comp_id (EmbeddedCobEll.homMk Y), ← EmbeddedCobEll.homMk_id, sphereAt,
    EmbeddedCobEll.homMk_comp, EmbeddedCobEll.homMk_comp]
  exact ((exists_addsSphere (.id O'.isSmoothing_curve)).choose_spec.comp_left X).homMk_eq
    (h.comp_right _)

/-- A sphere with three dots may be added under a surface. -/
theorem AddsSphere.sphereAt_comp (h : AddsSphere X Y) :
    sphereAt O ≫ EmbeddedCobEll.homMk X = EmbeddedCobEll.homMk Y := by
  rw [← Category.id_comp (EmbeddedCobEll.homMk Y), ← EmbeddedCobEll.homMk_id, sphereAt,
    EmbeddedCobEll.homMk_comp, EmbeddedCobEll.homMk_comp]
  exact ((exists_addsSphere (.id O.isSmoothing_curve)).choose_spec.comp_right X).homMk_eq
    (h.comp_left _)

/-- The sphere with three dots, `t`, in the centre of the category. -/
def tripleSphere (P : Set ℂ) : CatCenter (EmbeddedCobEll P) where
  app := sphereAt
  naturality O O' f := by
    show f ≫ sphereAt O' = sphereAt O ≫ f
    have hf := EmbeddedCobEll.mem_span_homMk f
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨X, rfl⟩ := hf
      obtain ⟨Y, hY⟩ := exists_addsSphere X
      rw [hY.comp_sphereAt, hY.sphereAt_comp]
    | zero => simp
    | add f g _ _ hf hg => rw [Preadditive.add_comp, Preadditive.comp_add, hf, hg]
    | smul c f _ hf => rw [Linear.smul_comp, Linear.comp_smul, hf]

/-- The polynomials in `t` as elements of the centre. -/
def polynomialAction (P : Set ℂ) : (ZMod 2)[X] →+* CatCenter (EmbeddedCobEll P) :=
  Polynomial.eval₂RingHom' (Linear.toCatCenter (ZMod 2) (EmbeddedCobEll P)) (tripleSphere P)
    fun _ => show Commute _ _ from mul_comm' _ _

/-- The morphisms are modules over the polynomials in `t`, and the composition is bilinear. -/
abbrev linearPolynomial (P : Set ℂ) : Linear (ZMod 2)[X] (EmbeddedCobEll P) :=
  Linear.ofRingMorphism (polynomialAction P)

/-- The constant polynomials act as the scalars. -/
theorem C_smul (c : ZMod 2) (f : O ⟶ O') :
    letI := linearPolynomial P
    (Polynomial.C c : (ZMod 2)[X]) • f = c • f := by
  show (polynomialAction P (Polynomial.C c)).app O ≫ f = _
  rw [polynomialAction, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_C]
  show (c • 𝟙 O) ≫ f = _
  rw [Linear.smul_comp, Category.id_comp]

/-- **The action of `t`** is the disjoint union with a sphere with three dots, anywhere. -/
theorem AddsSphere.X_smul_homMk (h : AddsSphere X Y) :
    letI := linearPolynomial P
    (Polynomial.X : (ZMod 2)[X]) • EmbeddedCobEll.homMk X = EmbeddedCobEll.homMk Y := by
  refine Eq.trans ?_ h.sphereAt_comp
  show (polynomialAction P Polynomial.X).app O ≫ _ = _
  rw [polynomialAction, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X]
  rfl

/-- The inner part of a component of a decorated cobordism is connected. -/
theorem isPreconnected_component_inter_interior (X : DecoratedCobordism P O₁ O₂) {x : ℂ × ℝ}
    (hx : x ∈ X.surface) :
    IsPreconnected (connectedComponentIn X.surface x ∩ interior solidCylinder) := by
  obtain ⟨hc, hn, hK⟩ := (finite_pieces_of_isNeatSurface X.isCobordism.2.2.2.2.1
    X.isCobordism.2.2.1 X.surface_subset).2 _ (mem_image_of_mem _ hx)
  have : CompactSpace (connectedComponentIn X.surface x) := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace (connectedComponentIn X.surface x) := isConnected_iff_connectedSpace.1 hn
  obtain ⟨hm, hpl⟩ := isTopologicalManifold_of_isNeatSurface hc hK
  have h1 : ∀ q : connectedComponentIn X.surface x, (q : ℂ × ℝ) ∈ interior solidCylinder ↔
      q ∈ (TopManifold.boundary 2 (connectedComponentIn X.surface x))ᶜ := fun q => by
    have h2 := mem_solidCylinder'.1 (X.surface_subset (connectedComponentIn_subset _ _ q.2))
    rw [mem_compl_iff, hm.mem_boundary_iff, not_not, interior_solidCylinder]
    refine Iff.trans ⟨?_, fun h3 => ?_⟩ (hpl q).symm
    · rintro ⟨h3, h4⟩ (h5 | h5 | h5)
      exacts [(mem_ball_zero_iff.1 h3).ne h5, h4.1.ne' h5, h4.2.ne h5]
    · rw [not_or, not_or] at h3
      exact ⟨mem_ball_zero_iff.2 (h2.1.lt_of_ne h3.1), h2.2.1.lt_of_ne' h3.2.1,
        h2.2.2.lt_of_ne h3.2.2⟩
  convert (TopManifold.isPreconnected_compl_boundary hm).image _ continuous_subtype_val.continuousOn
  ext p
  exact ⟨fun hp => ⟨⟨p, hp.1⟩, (h1 _).1 hp.2, rfl⟩, fun ⟨q, hq, h⟩ => h ▸ ⟨q.2, (h1 q).2 hq⟩⟩

/-- **The double dot relation.**  Two dots on the same component of a decorated cobordism may be
removed if a sphere with three dots is added. -/
theorem homMk_eq_of_two_dots {x y : ℂ × ℝ} (hx : x ∈ X.dots) (hy : y ∈ X.dots) (hxy : x ≠ y)
    (h : y ∈ connectedComponentIn X.surface x) (hs : Y.surface = X.surface)
    (hd : Y.dots = X.dots \ {x, y}) (hZ : AddsSphere Y Z) :
    EmbeddedCobEll.homMk X = EmbeddedCobEll.homMk Z := by
  obtain ⟨e, he⟩ := addsSphere_iff.1 hZ
  have h1 := X.dots_subset hx
  refine (he.cls_eq_of_two_dots isPreconnected_interior hs.symm
    (isPreconnected_component_inter_interior X h1.1)
    (inter_subset_inter_left _ (hs ▸ connectedComponentIn_subset _ _))
    ⟨mem_connectedComponentIn h1.1, h1.2⟩ ⟨h, (X.dots_subset hy).2⟩ hxy ?_ ?_ ?_).symm
  · show x ∉ Y.dots
    simp [hd]
  · show y ∉ Y.dots
    simp [hd]
  · show X.dots = insert y (insert x Y.dots)
    rw [hd]
    ext z
    by_cases h2 : z = x
    · simp [h2, hx]
    · by_cases h3 : z = y <;> simp [h2, h3, hy]

/-- A sphere with three dots multiplies the value of a closed surface by the variable. -/
theorem closedValue_of_addsSphere {X Y : DecoratedCobordism ∅ ∅ ∅} (h : AddsSphere X Y) :
    closedValue Y.surface Y.dots = Polynomial.X * closedValue X.surface X.dots := by
  obtain ⟨e, D, he, hD, hX, hY, ho⟩ := h
  have hw : IsWindow (interior solidCylinder) e := ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  have hDs : D ⊆ AnnularCobordism.sphere := hY.1 ▸ hY.2 ▸ preimage_mono Y.dots_subset_surface
  have h1 : Y.dots ∩ e '' AnnularCobordism.sphere = e '' D := by
    rw [← image_preimage_inter, hY.2, inter_eq_left.2 hDs]
  have h2 : Y.surface \ range e = X.surface := by
    rw [ho.1, sdiff_eq_left, disjoint_right]
    rintro _ ⟨q, rfl⟩ hq
    exact hX.1.subset hq
  rw [closedValue_of_sphere (isHypersurface_surface Y) Y.isCobordism.2.2.1 hw.isOpenEmbedding hY.1,
    h1, h2, ncard_image_of_injective _ he.2.1, hD, closedFactor, if_pos ⟨rfl, by decide⟩]
  congr 1
  · exact pow_one _
  · refine closedValue_congr fun x hx => ?_
    have h3 : x ∉ range e := (h2.symm.subset hx).2
    simpa [h3] using Set.ext_iff.1 ho.2 x

/-- The value is linear over the polynomials in `t`. -/
theorem exists_linear_value :
    letI := linearPolynomial ∅
    ∃ ε : (emptyCurve ⟶ emptyCurve) →ₗ[(ZMod 2)[X]] (ZMod 2)[X],
      ∀ X : DecoratedCobordism ∅ emptyCurve.curve emptyCurve.curve,
        ε (EmbeddedCobEll.homMk X) = closedValue X.surface X.dots := by
  let _ := linearPolynomial ∅
  obtain ⟨ε, hε⟩ := exists_value
  have hX : ∀ f : emptyCurve ⟶ emptyCurve,
      ε ((Polynomial.X : (ZMod 2)[X]) • f) = Polynomial.X * ε f := fun f => by
    have hf := EmbeddedCobEll.mem_span_homMk f
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨X, rfl⟩ := hf
      obtain ⟨Y, hY⟩ := exists_addsSphere X
      rw [hY.X_smul_homMk, hε, hε]
      exact closedValue_of_addsSphere hY
    | zero => simp
    | add f g _ _ hf hg => rw [smul_add, map_add, hf, hg, map_add, mul_add]
    | smul c f _ hf =>
      rw [← C_smul, smul_comm, C_smul, C_smul, map_smul, hf, map_smul, mul_smul_comm]
  refine ⟨{ toFun := ε, map_add' := map_add ε, map_smul' := fun p f => ?_ }, hε⟩
  show ε (p • f) = p * ε f
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_mul]
  | monomial n a =>
    induction n with
    | zero => rw [Polynomial.monomial_zero_left, C_smul, map_smul, Polynomial.smul_eq_C_mul]
    | succ n ih => rw [← Polynomial.X_mul_monomial, mul_smul, hX, ih, mul_assoc]

/-- The inside of the cylinder is a ball. -/
theorem exists_isBall_range_eq : ∃ b, IsBall b ∧ range b = interior solidCylinder := by
  have h1 : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (c : F) {r : ℝ}, 0 < r →
      Function.Injective (OpenPartialHomeomorph.univBall c r) ∧
        range (OpenPartialHomeomorph.univBall c r) = Metric.ball c r := fun c r hr => by
    have h2 := OpenPartialHomeomorph.univBall_source c r
    refine ⟨injOn_univ.1 (h2 ▸ (OpenPartialHomeomorph.univBall c r).injOn), ?_⟩
    rw [← image_univ, ← h2, OpenPartialHomeomorph.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target c hr]
  obtain ⟨h2, h3⟩ := h1 (0 : ℂ) one_pos
  obtain ⟨h4, h5⟩ := h1 (1 / 2 : ℝ) (r := 1 / 2) (by norm_num)
  refine ⟨_, isBall_of_isWindow (isWindow_prodMap OpenPartialHomeomorph.contDiff_univBall
    OpenPartialHomeomorph.contDiff_univBall h2 h4
    (bijective_fderiv_univBall _ one_pos).1
    (bijective_fderiv_univBall _ (by norm_num)).1 h3.subset ?_), ?_⟩
  · rw [h5, Real.ball_eq_Ioo]
    norm_num
  · rw [range_prodMap, h3, h5, interior_solidCylinder, Real.ball_eq_Ioo]
    norm_num

/-- **The endomorphisms of the empty curve** are the polynomials in `t`: closed surfaces are
determined by their values. -/
theorem bijective_smul_id :
    letI := linearPolynomial ∅
    Function.Bijective fun p : (ZMod 2)[X] => p • 𝟙 emptyCurve := by
  let _ := linearPolynomial ∅
  let E : DecoratedCobordism ∅ emptyCurve.curve emptyCurve.curve := .id emptyCurve.isSmoothing_curve
  have hE : EmbeddedCobEll.homMk E = 𝟙 emptyCurve := EmbeddedCobEll.homMk_id _
  have hE0 : E.surface = ∅ := empty_prod
  obtain ⟨ε, hε⟩ := exists_linear_value
  have h1 : ε (𝟙 emptyCurve) = 1 := by
    rw [← hE, hε, hE0, closedValue_empty]
  refine ⟨fun p q h => ?_, fun f => ?_⟩
  · have h2 := congrArg ε h
    simpa [h1] using h2
  let N := LinearMap.range (LinearMap.toSpanSingleton (ZMod 2)[X] _ (𝟙 emptyCurve))
  have hN : ∀ k e T, (localTheory emptyCurve emptyCurve).AddsSphere E e (1 + 2 * k) T →
      EmbeddedCobEll.homMk T ∈ N := fun k e => by
    induction k with
    | zero => exact fun T hT => ⟨1, (one_smul _ _).trans (hT.cls_eq.trans hE).symm⟩
    | succ k ih =>
      intro T hT
      obtain ⟨D, hD, hn, hd⟩ := hT.exists_dots
      obtain ⟨x, _, hx, rfl, h1⟩ := eq_insert_of_ncard_eq_succ (n := 1 + 2 * k + 1) (hn.trans rfl)
      obtain ⟨y, D, hy, rfl, h2⟩ := eq_insert_of_ncard_eq_succ (n := 1 + 2 * k) h1
      have hi := hT.isWindow.injective
      have hd : T.dots = insert (e x) (insert (e y) (e '' D)) := hd.trans (by
        rw [image_insert_eq, image_insert_eq]
        exact empty_union _)
      -- two dots are removed
      let T' : DecoratedCobordism ∅ emptyCurve.curve emptyCurve.curve :=
        { T with
          dots := e '' D
          finite_dots := T.finite_dots.subset (hd ▸ by grind)
          dots_subset := (hd ▸ by grind : e '' D ⊆ T.dots).trans T.dots_subset }
      obtain ⟨Z, hZ⟩ := exists_addsSphere T'
      have h3 : e '' AnnularCobordism.sphere ⊆ T.surface :=
        subset_union_right.trans hT.carrier_eq.superset
      have h4 := (AnnularCobordism.isConnected_sphere.isPreconnected.image e
        hT.isWindow.contDiff.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem e (hD (mem_insert x _))) h3
      rw [homMk_eq_of_two_dots (Y := T') (x := e x) (y := e y) (hd ▸ by grind) (hd ▸ by grind)
        (fun h => hx (hi h ▸ mem_insert y D)) (h4 (mem_image_of_mem e (hD (by grind)))) rfl ?_ hZ,
        ← hZ.X_smul_homMk]
      · exact N.smul_mem _ (ih T' ⟨hT.isWindow, hT.disjoint, hT.carrier_eq, D, fun q hq =>
          hD (by grind), h2, (empty_union _).symm⟩)
      · show e '' D = T.dots \ {e x, e y}
        rw [hd]
        ext q
        have h5 : e x ∉ e '' D := fun h => hx (mem_insert_of_mem _ (hi.mem_set_image.1 h))
        have h6 : e y ∉ e '' D := fun h => hy (hi.mem_set_image.1 h)
        grind
  obtain ⟨b, hb, hbr⟩ := exists_isBall_range_eq
  have hw : IsWindow (interior solidCylinder) b := ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  have hf := EmbeddedCobEll.mem_span_homMk f
  show f ∈ N
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨X, rfl⟩ := hf
    have hX : X.surface ⊆ range b := hbr ▸ surface_subset_interior X
    refine LocalTheory.cls_mem_of_isCompact (L := localTheory emptyCurve emptyCurve)
      isPreconnected_interior N.toAddSubgroup hw (E := E) ⟨?_, preimage_empty⟩ hN
      (hw.isOpenEmbedding.isInducing.isCompact_preimage_iff hX |>.2 X.isCobordism.2.2.1) ⟨?_, ?_⟩
    · show b ⁻¹' E.surface = ∅
      rw [hE0, preimage_empty]
    · show X.surface \ range b = E.surface \ range b
      rw [hE0, sdiff_eq_empty.2 hX, empty_sdiff]
    · show X.dots \ range b = ∅ \ range b
      rw [sdiff_eq_empty.2 (X.dots_subset_surface.trans hX), empty_sdiff]
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact C_smul c f ▸ N.smul_mem _ hf

end DoubleDot

/-! ### The abstract category -/

/-- **The abstract form.**  The category of closed curves and embedded decorated cobordisms is
equivalent to Wehrli's category of abstract dotted cobordisms without boundary points. -/
theorem nonempty_equivalence_cobEll : Nonempty (EmbeddedCobEll ∅ ≌ KhovanovB.Wehrli.CobEll 0) := by
  have hi := Function.injective_of_subsingleton (![] : Fin 0 → ℂ)
  obtain ⟨F, hF, hL⟩ := exists_forgetsEmbedding_linear hi fun i => i.elim0
  have hfull : F.Full := ⟨(hF.bijective_map_of_injective hi _ _).2⟩
  have hfaithful : F.Faithful := ⟨fun h => (hF.bijective_map_of_injective hi _ _).1 h⟩
  have hsurj := hF.essSurj (fun i => i.elim0) hi fun i => i.elim0
  have he : F.IsEquivalence := { }
  rw [← range_eq_empty (![] : Fin 0 → ℂ)]
  exact ⟨F.asEquivalence⟩

end

end ComparisonTheorems.WehrliEmbedded.EmbeddedSanity

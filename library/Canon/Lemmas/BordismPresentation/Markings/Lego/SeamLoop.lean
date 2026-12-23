/-
The seam between the two sides of a curve with one pair of pants on both of them.
-/
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceModel
import Canon.Lemmas.BordismPresentation.Markings.PieceType.SideModel
import Canon.Lemmas.Surface.CrossOnce
import Canon.Surface.LegoGraph

/-!
# The closed seam of a one-holed torus

In a chart of a pair of pants with both holes over the curve `c` the seam between the holes
closes up, at the point of `c`, to a simple closed curve.  Next to each hole turn the seam about
the centre of the hole: this gives coordinates of the two sides in which the seam and the curve
are the axes, and they match along `c`.  So the closed seam crosses `c` once.

## Main results

* `BordismPresentation.Markings.map_leftPoint_eq_rightPoint`
* `BordismPresentation.Markings.isSimpleClosedCurve_longitude`
* `BordismPresentation.Markings.crossOnce_longitude`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Topology Surface Surface.Planar

noncomputable section

namespace BordismPresentation.Markings

/-- The coordinates at the right hole: `x` along the seam, `y` turns about the centre. -/
def rightCoord (p : ℝ × ℝ) : ℂ :=
  1 + Complex.exp (p.2 * Complex.I) * (-(p.1 : ℂ) - Complex.I / 2)

/-- The coordinates at the left hole: `x` along the seam, `y` turns about the centre. -/
def leftCoord (p : ℝ × ℝ) : ℂ :=
  -1 + Complex.exp (p.2 * Complex.I) * ((p.1 : ℂ) - Complex.I / 2)

/-- The right coordinates are continuous. -/
theorem continuous_rightCoord : Continuous rightCoord := by
  unfold rightCoord
  fun_prop

/-- The left coordinates are continuous. -/
theorem continuous_leftCoord : Continuous leftCoord := by
  unfold leftCoord
  fun_prop

/-- The distance of a point of the coordinates from the centre. -/
theorem sq_norm_coord (x : ℝ) :
    ‖(x : ℂ) - Complex.I / 2‖ ^ 2 = x ^ 2 + 1 / 4 ∧
      ‖-(x : ℂ) - Complex.I / 2‖ ^ 2 = x ^ 2 + 1 / 4 := by
  constructor <;> simp [Complex.sq_norm, Complex.normSq_apply] <;> ring

/-- Distances from the two centres, at the two sides. -/
theorem sq_norm_sub_coord (p : ℝ × ℝ) :
    ‖rightCoord p - 1‖ ^ 2 = p.1 ^ 2 + 1 / 4 ∧ ‖leftCoord p + 1‖ ^ 2 = p.1 ^ 2 + 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [rightCoord, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      (sq_norm_coord p.1).2]
  · rw [leftCoord, neg_add_cancel_comm, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      (sq_norm_coord p.1).1]

/-- The coordinates at the origin of each hole are its circle. -/
theorem coord_zero (y : ℝ) :
    rightCoord (0, y) = 1 + (Circle.exp y : ℂ) * (-Complex.I / 2) ∧
      leftCoord (0, y) = -1 + (Circle.exp y : ℂ) * (-Complex.I / 2) := by
  constructor <;> simp [rightCoord, leftCoord, Circle.coe_exp, neg_div]

/-- Off the circle a small piece of the coordinates lies inside the pair of pants. -/
theorem coord_mem_open {p : ℝ × ℝ} (h0 : 0 < p.1) (h1 : p.1 < 1 / 2) :
    rightCoord p ∈ openHoledDisc 2 pantsHoles ∧ leftCoord p ∈ openHoledDisc 2 pantsHoles := by
  obtain ⟨hr, hl⟩ := sq_norm_sub_coord p
  have hpos := norm_nonneg (rightCoord p - 1)
  have hpos' := norm_nonneg (leftCoord p + 1)
  have hrlt : ‖rightCoord p - 1‖ < 1 := by nlinarith
  have hrgt : 1 / 2 < ‖rightCoord p - 1‖ := by nlinarith
  have hllt : ‖leftCoord p + 1‖ < 1 := by nlinarith
  have hlgt : 1 / 2 < ‖leftCoord p + 1‖ := by nlinarith
  have a1 := norm_add_le (rightCoord p - 1) 1
  have a2 := norm_sub_le (rightCoord p + 1) (rightCoord p - 1)
  have a3 := norm_add_le (leftCoord p + 1) (-1)
  have a4 := norm_sub_le (leftCoord p + 1) (leftCoord p - 1)
  norm_num at a1 a2 a3 a4
  rw [mem_openHoledDisc_pants, mem_openHoledDisc_pants]
  exact ⟨⟨by linarith, by linarith, hrgt⟩, by linarith, hlgt, by linarith⟩

/-- On the seam the coordinates are the seam. -/
theorem eq_coord_of_im {z : ℂ} (hz : z.im = -(1 / 2)) :
    z = rightCoord (1 - z.re, 0) ∧ z = leftCoord (1 + z.re, 0) := by
  constructor <;> apply Complex.ext <;> simp [rightCoord, leftCoord, hz]

/-- The coordinates at one side are injective on a half strip. -/
theorem coord_inj {p q : ℝ × ℝ} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) (hp' : |p.2| < 2) (hq' : |q.2| < 2) :
    (rightCoord p = rightCoord q → p = q) ∧ (leftCoord p = leftCoord q → p = q) := by
  have key : ∀ u : ℂ, u ≠ 0 →
      Complex.exp (p.2 * Complex.I) * u = Complex.exp (q.2 * Complex.I) * u → p.2 = q.2 := by
    intro u hu h
    have h' : Circle.exp p.2 = Circle.exp q.2 := by
      refine Circle.ext ?_
      simpa [Circle.coe_exp] using mul_right_cancel₀ hu h
    exact Circle.exp_injOn_Icc (a := -2) (b := 2) (by linarith [Real.pi_gt_three])
      ⟨(abs_lt.1 hp').1.le, (abs_lt.1 hp').2.le⟩ ⟨(abs_lt.1 hq').1.le, (abs_lt.1 hq').2.le⟩ h'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : p.1 = q.1 := by
      have hn := (sq_norm_sub_coord p).1
      rw [h, (sq_norm_sub_coord q).1] at hn
      nlinarith
    refine Prod.ext e (key (-(p.1 : ℂ) - Complex.I / 2) ?_ ?_)
    · intro h0
      simpa using congrArg Complex.im h0
    · have := add_left_cancel h
      rw [← e] at this
      exact this
  · have e : p.1 = q.1 := by
      have hn := (sq_norm_sub_coord p).2
      rw [h, (sq_norm_sub_coord q).2] at hn
      nlinarith
    refine Prod.ext e (key ((p.1 : ℂ) - Complex.I / 2) ?_ ?_)
    · intro h0
      simpa using congrArg Complex.im h0
    · have := add_left_cancel h
      rw [← e] at this
      exact this

/-- The longitude is the part of the line at height `-1/2` between the holes. -/
theorem mem_longitude {z : ℂ} : z ∈ longitude ↔ z.im = -(1 / 2) ∧ -1 ≤ z.re ∧ z.re ≤ 1 := by
  rw [longitude, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    simp [leftPoint, rightPoint]
    constructor <;> [skip; constructor] <;> linarith
  · rintro ⟨hi, hl, hr⟩
    refine ⟨(z.re + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [leftPoint, rightPoint, hi] <;> ring

/-- Between its ends the longitude lies inside the pair of pants. -/
theorem longitude_mem_open {z : ℂ} (hz : z ∈ longitude) (hl : z.re ≠ -1) (hr : z.re ≠ 1) :
    z ∈ openHoledDisc 2 pantsHoles := by
  obtain ⟨hi, h1, h2⟩ := mem_longitude.1 hz
  have e : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have n0 := e z
  have n1 := e (z + 1)
  have n2 := e (z - 1)
  simp [hi] at n0 n1 n2
  rw [mem_openHoledDisc_pants]
  have h1' : 0 < (z.re + 1) ^ 2 := by
    have := mul_self_pos.2 (show z.re + 1 ≠ 0 by intro h; exact hl (by linarith))
    nlinarith
  have h2' : 0 < (z.re - 1) ^ 2 := by
    have := mul_self_pos.2 (show z.re - 1 ≠ 0 by intro h; exact hr (by linarith))
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [norm_nonneg z]
  · nlinarith [norm_nonneg (z + 1)]
  · nlinarith [norm_nonneg (z - 1)]

/-- The coordinates of the two holes do not overlap. -/
theorem left_ne_right {p q : ℝ × ℝ} (hp : 0 < p.1) (hp' : p.1 < 1 / 2) (hq : 0 < q.1)
    (hq' : q.1 < 1 / 2) : leftCoord p ≠ rightCoord q := by
  intro h
  have h1 := (sq_norm_sub_coord p).2
  have h2 := (sq_norm_sub_coord q).1
  rw [h] at h1
  have a := norm_sub_le (rightCoord q + 1) (rightCoord q - 1)
  norm_num at a
  have b1 : ‖rightCoord q + 1‖ < 1 := by nlinarith [norm_nonneg (rightCoord q + 1)]
  have b2 : ‖rightCoord q - 1‖ < 1 := by nlinarith [norm_nonneg (rightCoord q - 1)]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {D : Set (Set S)} {V c : Set S} {φ : ℂ → S}

/-- A cut of a marking contains one point of the marking, and no marked point of the boundary. -/
theorem subsingleton_points_inter {M : Marking X} (hc : c ∈ M.curves) :
    ((M.points ∪ X.markedPoints) ∩ c).Subsingleton := by
  have h : ∀ x ∈ (M.points ∪ X.markedPoints) ∩ c, x ∈ M.points := fun x hx =>
    hx.1.resolve_right fun hm =>
      disjoint_left.1 (M.disjoint_boundary c hc) hx.2 (X.markedPoints_subset hm)
  exact fun x hx y hy => (M.existsUnique_point c hc).unique ⟨h x hx, hx.2⟩ ⟨h y hy, hy.2⟩

variable (hc : c ∈ D) (hφ : IsPieceChart X D V 2 pantsHoles φ)
  (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c) (hV : (V ∩ c).Subsingleton)
include hc hφ hh hV

omit hc in
/-- The ends of the seam between the holes go to the point of the curve. -/
theorem map_leftPoint_eq_rightPoint : φ leftPoint = φ rightPoint ∧ φ leftPoint ∈ c := by
  have hl : φ leftPoint ∈ c := (hh (-1) (by simp [pantsHoles])).subset
    (mem_image_of_mem _ (by simp [holeCircle, leftPoint, sub_eq_add_neg, add_comm (-1 : ℂ)]))
  have hr : φ rightPoint ∈ c := (hh 1 (by simp [pantsHoles])).subset
    (mem_image_of_mem _ (by simp [holeCircle, rightPoint]))
  exact ⟨hV ⟨hφ.2.2.2.2.2 (by simp [PantsModel.vertices_eq]), hl⟩
    ⟨hφ.2.2.2.2.2 (by simp [PantsModel.vertices_eq]), hr⟩, hl⟩

omit hc in
/-- The closed seam runs inside the pair of pants, apart from the point of the curve. -/
theorem image_longitude_subset : φ '' longitude ⊆ φ '' openHoledDisc 2 pantsHoles ∪ c := by
  obtain ⟨he, hlc⟩ := map_leftPoint_eq_rightPoint hφ hh hV
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hi, -, -⟩ := mem_longitude.1 hz
  by_cases hl : z.re = -1
  · rw [show z = leftPoint from Complex.ext (by simp [leftPoint, hl]) (by simp [leftPoint, hi])]
    exact Or.inr hlc
  by_cases hr : z.re = 1
  · rw [show z = rightPoint from Complex.ext (by simp [rightPoint, hr]) (by simp [rightPoint, hi]),
      ← he]
    exact Or.inr hlc
  exact Or.inl (mem_image_of_mem φ (longitude_mem_open hz hl hr))

omit hh hV in
/-- A point of the seam goes to the curve only at the ends. -/
theorem map_notMem_curve {z : ℂ} (hz : z ∈ openHoledDisc 2 pantsHoles) : φ z ∉ c := by
  intro h
  obtain ⟨x, -, hU⟩ := hφ.2.2.1
  exact connectedComponentIn_subset _ _ (hU.subset (mem_image_of_mem φ hz)) (Or.inr ⟨c, hc, h⟩)

/-- **The closed seam** is a simple closed curve. -/
theorem isSimpleClosedCurve_longitude : IsSimpleClosedCurve (φ '' longitude) := by
  have := X.t2Space
  obtain ⟨he, hlc⟩ := map_leftPoint_eq_rightPoint hφ hh hV
  let g : ℝ → ℂ := fun t => ((2 * t - 1 : ℝ) : ℂ) - Complex.I / 2
  have hgm : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ longitude := fun t ht =>
    mem_longitude.2 ⟨by simp [g], by simp [g]; linarith [ht.1],
      by simp [g]; linarith [ht.2]⟩
  have hgo : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ openHoledDisc 2 pantsHoles := fun t ht =>
    longitude_mem_open (hgm t (Ioo_subset_Icc_self ht)) (by simp [g]; linarith [ht.1])
      (by simp [g]; linarith [ht.2])
  have hgc : longitude ⊆ holedDisc 2 pantsHoles := by
    intro z hz
    by_cases hl : z.re = -1
    · rw [show z = leftPoint from Complex.ext (by simp [leftPoint, hl])
        (by simp [leftPoint, (mem_longitude.1 hz).1])]
      exact PantsModel.carrier_eq ▸
        (PantsModel.vertices_subset (by simp [PantsModel.vertices_eq])).1
    by_cases hr : z.re = 1
    · rw [show z = rightPoint from Complex.ext (by simp [rightPoint, hr])
        (by simp [rightPoint, (mem_longitude.1 hz).1])]
      exact PantsModel.carrier_eq ▸
        (PantsModel.vertices_subset (by simp [PantsModel.vertices_eq])).1
    exact PantsModel.carrier_eq ▸ PantsModel.pants.inner_subset_carrier
      (PantsModel.inner_eq.symm ▸ longitude_mem_open hz hl hr)
  have h01 : φ (g 0) = φ (g (0 + 1)) := by
    have e0 : g 0 = leftPoint := by apply Complex.ext <;> simp [g, leftPoint]
    have e1 : g (0 + 1) = rightPoint := by apply Complex.ext <;> norm_num [g, rightPoint]
    rw [e0, e1, he]
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let F : AddCircle (1 : ℝ) → S := AddCircle.liftIco 1 0 (φ ∘ g)
  have hFc : Continuous F := AddCircle.liftIco_continuous h01 (hφ.1.comp
    (by fun_prop : ContinuousOn g _) fun t ht => hgc (hgm t (by simpa using ht)))
  have hFi : Function.Injective F := by
    intro a b h
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) (0 + 1), (s : AddCircle (1 : ℝ)) = a :=
      ⟨_, (AddCircle.equivIco 1 0 a).2, (AddCircle.equivIco 1 0).symm_apply_apply a⟩
    obtain ⟨t, ht, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) (0 + 1), (s : AddCircle (1 : ℝ)) = b :=
      ⟨_, (AddCircle.equivIco 1 0 b).2, (AddCircle.equivIco 1 0).symm_apply_apply b⟩
    simp only [F, AddCircle.liftIco_coe_apply hs, AddCircle.liftIco_coe_apply ht,
      Function.comp_apply] at h
    rw [zero_add] at hs ht
    suffices s = t by rw [this]
    have h0 : φ (g 0) ∈ c := by
      have e0 : g 0 = leftPoint := by apply Complex.ext <;> simp [g, leftPoint]
      rwa [e0]
    rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
    · rfl
    · exact absurd (h ▸ h0) (map_notMem_curve hc hφ (hgo t ⟨ht0, ht.2⟩))
    · exact absurd (h.symm ▸ h0) (map_notMem_curve hc hφ (hgo s ⟨hs0, hs.2⟩))
    · have := congrArg Complex.re (hφ.2.1 (hgo s ⟨hs0, hs.2⟩) (hgo t ⟨ht0, ht.2⟩) h)
      simp [g] at this
      linarith
  refine ⟨F ∘ (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm,
    ((hFc.comp (Homeomorph.continuous _)).isClosedEmbedding
      (hFi.comp (Homeomorph.injective _))).isEmbedding, ?_⟩
  rw [range_comp, (Homeomorph.surjective _).range_eq, image_univ]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) (0 + 1), (s : AddCircle (1 : ℝ)) = a :=
      ⟨_, (AddCircle.equivIco 1 0 a).2, (AddCircle.equivIco 1 0).symm_apply_apply a⟩
    simp only [F, AddCircle.liftIco_coe_apply hs]
    exact mem_image_of_mem φ (hgm s ⟨hs.1, by linarith [hs.2]⟩)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hi, h1, h2⟩ := mem_longitude.1 hz
    rcases h2.eq_or_lt with h2 | h2
    · refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      simp only [F, AddCircle.liftIco_coe_apply (show (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) by norm_num)]
      rw [Function.comp_apply, h01]
      exact congrArg φ (Complex.ext (by norm_num [g, h2]) (by norm_num [g, hi]))
    · refine ⟨(((z.re + 1) / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      simp only [F, AddCircle.liftIco_coe_apply
        (show (z.re + 1) / 2 ∈ Ico (0 : ℝ) (0 + 1) from ⟨by linarith, by linarith⟩)]
      exact congrArg φ (Complex.ext (by simp [g]; ring) (by norm_num [g, hi]))

/-- **The closed seam crosses the curve once.** -/
theorem crossOnce_longitude [FiniteDimensional ℝ E] : CrossOnce c (φ '' longitude) := by
  have := X.t2Space
  obtain ⟨he, hlc⟩ := map_leftPoint_eq_rightPoint hφ hh hV
  set P := openHoledDisc 2 pantsHoles with hP
  have hclosed : ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → p.1 < 1 / 2 →
      rightCoord p ∈ holedDisc 2 pantsHoles ∧ leftCoord p ∈ holedDisc 2 pantsHoles := by
    intro p h0 h1
    obtain ⟨hr, hl⟩ := sq_norm_sub_coord p
    have a1 := norm_add_le (rightCoord p - 1) 1
    have a2 := norm_sub_le (rightCoord p + 1) (rightCoord p - 1)
    have a3 := norm_add_le (leftCoord p + 1) (-1)
    have a4 := norm_sub_le (leftCoord p + 1) (leftCoord p - 1)
    norm_num at a1 a2 a3 a4
    rw [mem_closedPants, mem_closedPants]
    have hn := norm_nonneg (rightCoord p - 1)
    have hn' := norm_nonneg (leftCoord p + 1)
    exact ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith, by nlinarith⟩
  -- matching the two circles
  have hLmem : ∀ z : Circle, -1 + (z : ℂ) * (-Complex.I / 2) ∈ holeCircle (-1) := fun z => by
    simp [holeCircle, Circle.norm_coe]
  have hRmem : ∀ z : Circle, 1 + (z : ℂ) * (-Complex.I / 2) ∈ holeCircle 1 := fun z => by
    simp [holeCircle, Circle.norm_coe]
  have hCl : holeCircle (-1) ∈ circles 2 pantsHoles := by simp [circles, pantsHoles, holeCircle]
  have hCr : holeCircle 1 ∈ circles 2 pantsHoles := by simp [circles, pantsHoles, holeCircle]
  have hsub : ∀ {C : Set ℂ}, C ∈ circles 2 pantsHoles → C ⊆ holedDisc 2 pantsHoles := by
    intro C hC
    obtain ⟨k, rfl⟩ := PantsModel.circles_eq ▸ hC
    exact PantsModel.carrier_eq ▸ PantsModel.pants.sphere_subset_carrier k
  set eL : Circle → S := fun z => φ (-1 + (z : ℂ) * (-Complex.I / 2)) with heL
  set eR : Circle → S := fun z => φ (1 + (z : ℂ) * (-Complex.I / 2)) with heR
  have hI : (-Complex.I / 2 : ℂ) ≠ 0 := by simp
  have hLemb : IsEmbedding eL :=
    ((hφ.1.comp_continuous (by fun_prop) fun z => hsub hCl (hLmem z)).isClosedEmbedding
      fun z w h => Circle.ext (mul_right_cancel₀ hI
        (add_left_cancel ((hφ.2.2.2.2.1 _ hCl).1 (hLmem z) (hLmem w) h)))).isEmbedding
  have hRemb : IsEmbedding eR :=
    ((hφ.1.comp_continuous (by fun_prop) fun z => hsub hCr (hRmem z)).isClosedEmbedding
      fun z w h => Circle.ext (mul_right_cancel₀ hI
        (add_left_cancel ((hφ.2.2.2.2.1 _ hCr).1 (hRmem z) (hRmem w) h)))).isEmbedding
  have hrange : ∀ (a : ℂ) (e : Circle → S), a ∈ pantsHoles →
      (∀ z : Circle, e z = φ (a + (z : ℂ) * (-Complex.I / 2))) → range e = c := by
    intro a e ha hea
    rw [← hh a ha]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, by simp [holeCircle, Circle.norm_coe], (hea z).symm⟩
    · rintro ⟨u, hu, rfl⟩
      rw [holeCircle, mem_sphere, dist_eq_norm] at hu
      have hz : (u - a) / (-Complex.I / 2) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_div, hu]
        simp
      refine ⟨⟨_, hz⟩, (hea ⟨_, hz⟩).trans (congrArg φ ?_)⟩
      show a + (u - a) / (-Complex.I / 2) * (-Complex.I / 2) = u
      rw [div_mul_cancel₀ _ hI]
      ring
  have hrr : range eR = range eL :=
    (hrange 1 eR (by simp [pantsHoles]) fun z => rfl).trans
      (hrange (-1) eL (by simp [pantsHoles]) fun z => rfl).symm
  let τ : Circle ≃ₜ Circle :=
    hRemb.toHomeomorph.trans ((Homeomorph.setCongr hrr).trans hLemb.toHomeomorph.symm)
  have hτ : ∀ z, eL (τ z) = eR z := fun z => by
    show ((hLemb.toHomeomorph (hLemb.toHomeomorph.symm
      ((Homeomorph.setCongr hrr) (hRemb.toHomeomorph z))) : range eL) : S) = eR z
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hτ1 : τ 1 = 1 := hLemb.injective (by
    rw [hτ]
    simpa [eL, eR, leftPoint, rightPoint, sub_eq_add_neg, neg_div] using he.symm)
  -- the turn at the left hole
  set σ : ℝ → ℝ := fun y => Complex.arg (τ (Circle.exp y)) with hσ
  have hσexp : ∀ y, Circle.exp (σ y) = τ (Circle.exp y) := fun y => Circle.exp_arg _
  have hσ0 : σ 0 = 0 := by simp [σ, hτ1]
  obtain ⟨δ, hδ, hδ1, hσc⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ y, |y| < δ →
      (τ (Circle.exp y) : ℂ) ∈ Complex.slitPlane ∧ |σ y| < 2 := by
    have h1 : ContinuousAt (fun y : ℝ => (τ (Circle.exp y) : ℂ)) 0 := by fun_prop
    have h1' : ∀ᶠ y in 𝓝 (0 : ℝ), (τ (Circle.exp y) : ℂ) ∈ Complex.slitPlane :=
      h1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [hτ1]))
    have h2 : ContinuousAt σ 0 := (Complex.continuousAt_arg (by simp [hτ1])).comp h1
    have h2' : ∀ᶠ y in 𝓝 (0 : ℝ), |σ y| < 2 :=
      h2.abs.eventually_lt_const (show |σ 0| < 2 by rw [hσ0]; norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h1'.and h2')
    exact ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun y hy => hball (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact hy.trans_le (min_le_left _ _))⟩
  have hσcont : ContinuousOn σ {y | |y| < δ} := fun y hy =>
    (ContinuousAt.comp (g := Complex.arg) (f := fun y : ℝ => (τ (Circle.exp y) : ℂ))
      (Complex.continuousAt_arg (hσc y hy).1) (by fun_prop)).continuousWithinAt
  have hσinj : ∀ {a b : ℝ}, |a| < δ → |b| < δ → σ a = σ b → a = b := fun {a b} ha hb h =>
    Circle.exp_injOn_Icc (a := -2) (b := 2) (by linarith [Real.pi_gt_three])
      ⟨by linarith [(abs_lt.1 ha).1], by linarith [(abs_lt.1 ha).2]⟩
      ⟨by linarith [(abs_lt.1 hb).1], by linarith [(abs_lt.1 hb).2]⟩
      (τ.injective (by rw [← hσexp, ← hσexp, h]))
  -- the chart
  set ψ : ℝ × ℝ → S := fun p =>
    if 0 ≤ p.1 then φ (rightCoord p) else φ (leftCoord (-p.1, σ p.2)) with hψ
  set ε := min δ (1 / 2) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  set B := ball (0 : ℝ × ℝ) ε with hB
  have hBm : ∀ {p : ℝ × ℝ}, p ∈ B → |p.1| < 1 / 2 ∧ |p.2| < δ := by
    intro p hp
    rw [hB, mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
      Real.norm_eq_abs] at hp
    exact ⟨hp.1.trans_le (min_le_right _ _), hp.2.trans_le (min_le_left _ _)⟩
  have hψc : ∀ p ∈ B, p.1 ≤ 0 → ψ p = φ (leftCoord (-p.1, σ p.2)) := by
    intro p hp hp0
    rcases hp0.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · obtain ⟨x, y⟩ := p
      obtain rfl : x = 0 := h
      simp only [ψ, le_refl, if_true, neg_zero, (coord_zero _).1, (coord_zero _).2, hσexp]
      exact (hτ _).symm
  have hψout : ∀ p ∈ B, p.1 ≠ 0 → ψ p ∈ φ '' P := by
    intro p hp hp0
    obtain ⟨h1, h2⟩ := hBm hp
    rw [abs_lt] at h1
    rcases lt_or_gt_of_ne hp0 with h | h
    · rw [hψc p hp h.le]
      exact mem_image_of_mem φ (coord_mem_open (by linarith) (by linarith)).2
    · exact ⟨_, (coord_mem_open h (by linarith)).1, (if_pos h.le).symm⟩
  have hψ0 : ∀ p ∈ B, p.1 = 0 → ψ p ∈ c := by
    intro p _ hp0
    obtain ⟨x, y⟩ := p
    obtain rfl : x = 0 := hp0
    simp only [ψ, le_refl, if_true, (coord_zero _).1]
    exact (hrange 1 eR (by simp [pantsHoles]) fun z => rfl).subset ⟨Circle.exp y, rfl⟩
  have hnot : ∀ x ∈ φ '' P, x ∉ c := by
    rintro _ ⟨z, hz, rfl⟩
    exact map_notMem_curve hc hφ hz
  have hψcont : ContinuousOn ψ B := by
    have hR : ContinuousOn (fun p => φ (rightCoord p)) (B ∩ {p | 0 ≤ p.1}) :=
      hφ.1.comp continuous_rightCoord.continuousOn fun p hp =>
        (hclosed hp.2 ((le_abs_self _).trans_lt (hBm hp.1).1)).1
    have hL : ContinuousOn (fun p => φ (leftCoord (-p.1, σ p.2))) (B ∩ {p | p.1 ≤ 0}) :=
      hφ.1.comp (continuous_leftCoord.comp_continuousOn
        ((continuous_fst.neg.continuousOn).prodMk (hσcont.comp continuous_snd.continuousOn
          fun p hp => (hBm hp.1).2))) fun p hp =>
        (hclosed (by simpa using hp.2) ((neg_le_abs _).trans_lt (hBm hp.1).1)).2
    intro p hp
    have hcov : B ⊆ (B ∩ {p | 0 ≤ p.1}) ∪ (B ∩ {p | p.1 ≤ 0}) := fun q hq =>
      (le_total 0 q.1).imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h⟩
    refine (ContinuousWithinAt.union ?_ ?_).mono hcov
    · by_cases h : 0 ≤ p.1
      · exact (hR p ⟨hp, h⟩).congr (fun q hq => if_pos hq.2) (if_pos h)
      · refine continuousWithinAt_of_notMem_closure fun hmem => h ?_
        exact (isClosed_le continuous_const continuous_fst).closure_subset
          (closure_mono inter_subset_right hmem)
    · by_cases h : p.1 ≤ 0
      · exact (hL p ⟨hp, h⟩).congr (fun q hq => hψc q hq.1 hq.2) (hψc p hp h)
      · refine continuousWithinAt_of_notMem_closure fun hmem => h ?_
        exact (isClosed_le continuous_fst continuous_const).closure_subset
          (closure_mono inter_subset_right hmem)
  have habs : ∀ {p}, p ∈ B → |p.2| < 2 := fun {p} hp => ((hBm hp).2.trans_le hδ1).trans one_lt_two
  have hψinj : InjOn ψ B := by
    intro p hp q hq h
    obtain ⟨p1, p2⟩ := hBm hp
    obtain ⟨q1, q2⟩ := hBm hq
    rw [abs_lt] at p1 q1
    by_cases hp0 : p.1 = 0
    · by_cases hq0 : q.1 = 0
      · obtain ⟨x, y⟩ := p
        obtain ⟨x', y'⟩ := q
        obtain rfl : x = 0 := hp0
        obtain rfl : x' = 0 := hq0
        simp only [ψ, le_refl, if_true, (coord_zero _).1] at h
        exact Prod.ext rfl (Circle.exp_injOn_Icc (a := -2) (b := 2)
          (by linarith [Real.pi_gt_three]) (abs_le.1 (habs hp).le) (abs_le.1 (habs hq).le)
          (hRemb.injective h))
      · exact absurd (h ▸ hψ0 p hp hp0) (hnot _ (hψout q hq hq0))
    · by_cases hq0 : q.1 = 0
      · exact absurd (h.symm ▸ hψ0 q hq hq0) (hnot _ (hψout p hp hp0))
      · rcases lt_or_gt_of_ne hp0 with hp' | hp' <;> rcases lt_or_gt_of_ne hq0 with hq' | hq'
        · rw [hψc p hp hp'.le, hψc q hq hq'.le] at h
          have e := (coord_inj (p := (-p.1, σ p.2)) (q := (-q.1, σ q.2)) (by linarith)
            (by linarith) (hσc _ p2).2 (hσc _ q2).2).2
            (hφ.2.1 (coord_mem_open (by linarith) (by linarith)).2
              (coord_mem_open (by linarith) (by linarith)).2 h)
          simp only [Prod.mk.injEq, neg_inj] at e
          exact Prod.ext e.1 (hσinj p2 q2 e.2)
        · rw [hψc p hp hp'.le, show ψ q = _ from if_pos hq'.le] at h
          have e := hφ.2.1 (coord_mem_open (by linarith) (by linarith)).2
            (coord_mem_open hq' (by linarith)).1 h
          exact absurd e (left_ne_right (by linarith) (by linarith) hq' (by linarith))
        · rw [hψc q hq hq'.le, show ψ p = _ from if_pos hp'.le] at h
          have e := hφ.2.1 (coord_mem_open (by linarith) (by linarith)).2
            (coord_mem_open hp' (by linarith)).1 h.symm
          exact absurd e (left_ne_right (by linarith) (by linarith) hp' (by linarith))
        · rw [show ψ p = _ from if_pos hp'.le, show ψ q = _ from if_pos hq'.le] at h
          exact (coord_inj hp'.le hq'.le (habs hp) (habs hq)).1
            (hφ.2.1 (coord_mem_open hp' (by linarith)).1 (coord_mem_open hq' (by linarith)).1 h)
  have hopen : IsOpenEmbedding (ψ ∘ planeShrink ε) := by
    have hm : MapsTo (planeShrink ε) univ B := fun p _ => planeShrink_mem_ball hε0 p
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hψcont.comp_continuous (isOpenEmbedding_planeShrink hε0).continuous fun p => hm trivial)
      (fun a b h => (isOpenEmbedding_planeShrink hε0).injective (hψinj (hm trivial) (hm trivial) h))
      fun O hO => ?_
    let e := Complex.equivRealProdCLM.toHomeomorph
    have hO' : IsOpen (planeShrink ε '' O) := (isOpenEmbedding_planeShrink hε0).isOpenMap O hO
    have hsubB : planeShrink ε '' O ⊆ B := image_subset_iff.2 fun p _ => hm trivial
    rw [image_comp, show ψ '' (planeShrink ε '' O) =
      (ψ ∘ e) '' (e ⁻¹' (planeShrink ε '' O)) by
        rw [image_comp, image_preimage_eq _ e.surjective]]
    exact isOpen_image_planeMap I X.finrank_eq_two (hO'.preimage e.continuous)
      (hψcont.comp e.continuous.continuousOn fun p hp => hsubB hp)
      (hψinj.comp e.injective.injOn fun p hp => hsubB hp)
  have hlong : ∀ p ∈ B, ψ p ∈ φ '' longitude ↔ p.2 = 0 := by
    intro p hp
    obtain ⟨p1, p2⟩ := hBm hp
    rw [abs_lt] at p1
    constructor
    · rintro ⟨z, hz, hzp⟩
      by_cases hp0 : p.1 = 0
      · obtain ⟨x, y⟩ := p
        obtain rfl : x = 0 := hp0
        by_contra hy
        have hy1 : eR (Circle.exp y) = eR 1 := by
          have hzc : φ z ∈ c := hzp ▸ hψ0 _ hp rfl
          have : φ z = φ rightPoint := by
            obtain ⟨hi, -, -⟩ := mem_longitude.1 hz
            by_cases hl : z.re = -1
            · rw [show z = leftPoint from Complex.ext (by simp [leftPoint, hl])
                (by simp [leftPoint, hi]), he]
            by_cases hr : z.re = 1
            · rw [show z = rightPoint from Complex.ext (by simp [rightPoint, hr])
                (by simp [rightPoint, hi])]
            exact absurd hzc (map_notMem_curve hc hφ (longitude_mem_open hz hl hr))
          rw [this] at hzp
          simp only [ψ, le_refl, if_true, (coord_zero _).1] at hzp
          simpa [eR, rightPoint, sub_eq_add_neg, neg_div] using hzp.symm
        have := Circle.exp_injOn_Icc (a := -2) (b := 2) (by linarith [Real.pi_gt_three])
          (abs_le.1 (habs hp).le) (by norm_num : (0 : ℝ) ∈ Icc (-2 : ℝ) 2)
          (by simpa using hRemb.injective hy1)
        exact hy this
      · obtain ⟨hi, hzl, hzr⟩ := mem_longitude.1 hz
        have hzc : φ z ∉ c := hzp ▸ hnot _ (hψout p hp hp0)
        have hzP : z ∈ P := by
          refine longitude_mem_open hz (fun hl => hzc ?_) fun hr => hzc ?_
          · rw [show z = leftPoint from Complex.ext (by simp [leftPoint, hl])
              (by simp [leftPoint, hi])]
            exact hlc
          · rw [show z = rightPoint from Complex.ext (by simp [rightPoint, hr])
              (by simp [rightPoint, hi]), ← he]
            exact hlc
        rcases lt_or_gt_of_ne hp0 with h | h
        · rw [hψc p hp h.le] at hzp
          have e := hφ.2.1 hzP (coord_mem_open (by linarith) (by linarith)).2 hzp
          have e' : ‖z + 1‖ ^ 2 = p.1 ^ 2 + 1 / 4 := by
            rw [e, (sq_norm_sub_coord _).2]; simp
          rw [Complex.sq_norm, Complex.normSq_apply] at e'
          simp [hi] at e'
          have hu : 1 + z.re = -p.1 := by nlinarith
          have := (eq_coord_of_im hi).2
          rw [hu, e] at this
          have := (coord_inj (p := (-p.1, σ p.2)) (q := (-p.1, 0)) (by linarith) (by linarith)
            (hσc _ p2).2 (by norm_num)).2 this
          simp only [Prod.mk.injEq, true_and] at this
          exact hσinj p2 (by simpa using hδ) (this.trans hσ0.symm)
        · rw [show ψ p = _ from if_pos h.le] at hzp
          have e := hφ.2.1 hzP (coord_mem_open h (by linarith)).1 hzp
          have e' : ‖z - 1‖ ^ 2 = p.1 ^ 2 + 1 / 4 := by
            rw [e, (sq_norm_sub_coord _).1]
          rw [Complex.sq_norm, Complex.normSq_apply] at e'
          simp [hi] at e'
          have hu : 1 - z.re = p.1 := by nlinarith
          have := (eq_coord_of_im hi).1
          rw [hu, e] at this
          have := (coord_inj (p := p) (q := (p.1, 0)) h.le h.le (habs hp) (by norm_num)).1 this
          exact congrArg Prod.snd this
    · intro hy
      obtain ⟨x, y⟩ := p
      obtain rfl : y = 0 := hy
      dsimp only at p1
      by_cases hx : 0 ≤ x
      · refine ⟨rightCoord (x, 0), mem_longitude.2 ⟨?_, ?_, ?_⟩, (if_pos hx).symm⟩ <;>
          simp [rightCoord] <;> linarith
      · rw [hψc _ hp (le_of_not_ge hx)]
        refine ⟨leftCoord (-x, σ 0), mem_longitude.2 ?_, rfl⟩
        rw [hσ0]
        refine ⟨?_, ?_, ?_⟩ <;> simp [leftCoord] <;> linarith
  have hcurve : ∀ p ∈ B, ψ p ∈ c ↔ p.1 = 0 := fun p hp =>
    ⟨fun h => by_contra fun h0 => hnot _ (hψout p hp h0) h, hψ0 p hp⟩
  refine CrossOnce.symm ⟨ψ ∘ planeShrink ε, hopen, ?_, ?_, ?_⟩
  · have h00 : ψ (planeShrink ε (0, 0)) = φ rightPoint := by
      rw [show planeShrink ε (0, 0) = ((0, 0) : ℝ × ℝ) from planeShrink_zero ε]
      simp only [ψ, le_refl, if_true]
      exact congrArg φ (Complex.ext (by simp [rightCoord, rightPoint])
        (by simp [rightCoord, rightPoint]))
    rw [Function.comp_apply, h00]
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨mem_image_of_mem φ
      (mem_longitude.2 (by norm_num [rightPoint])), he ▸ hlc⟩)
    rintro _ ⟨⟨z, hz, rfl⟩, hzc⟩
    obtain ⟨hi, -, -⟩ := mem_longitude.1 hz
    by_cases hl : z.re = -1
    · rw [mem_singleton_iff, show z = leftPoint from Complex.ext (by simp [leftPoint, hl])
        (by simp [leftPoint, hi]), he]
    by_cases hr : z.re = 1
    · rw [mem_singleton_iff, show z = rightPoint from Complex.ext (by simp [rightPoint, hr])
        (by simp [rightPoint, hi])]
    exact absurd hzc (map_notMem_curve hc hφ (longitude_mem_open hz hl hr))
  · ext p
    simp only [mem_preimage, Function.comp_apply, hlong _ (planeShrink_mem_ball hε0 p)]
    exact planeShrink_snd_eq_zero hε0 p
  · ext p
    simp only [mem_preimage, Function.comp_apply, hcurve _ (planeShrink_mem_ball hε0 p)]
    exact planeShrink_fst_eq_zero hε0 p

end BordismPresentation.Markings

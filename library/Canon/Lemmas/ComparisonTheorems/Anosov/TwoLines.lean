/-
Two parallel lines with opposite flows, on which the integers act by translations.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.Integers
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Two lines

The flow space of the integers consists of two lines, for the two orders of the two ends of the
integers.  Here it is a pair of parallel lines in the plane, on which the integers act by
translations along the lines, and the flow runs in opposite directions.

## Main definitions

* `ComparisonTheorems.Anosov.TwoLines`: the two lines, with the action of the integers.
* `ComparisonTheorems.Anosov.TwoLines.flow`: the flow.
* `ComparisonTheorems.Anosov.TwoLines.ends`: the ends of the flow lines.
-/

open Set Topology

namespace ComparisonTheorems.Anosov

open Integers

/-- Two parallel lines. -/
@[ext]
structure TwoLines where
  /-- The sign that tells the line. -/
  side : ℤˣ
  /-- The coordinate along the line. -/
  height : ℝ

namespace TwoLines

/-- The line with the sign `ε` consists of the points of the plane with the first coordinate `ε`. -/
def toPlane (p : TwoLines) : ℤ × ℝ := (p.side, p.height)

/-- Different points of the two lines are different points of the plane. -/
theorem toPlane_injective : Function.Injective toPlane := fun _ _ h =>
  TwoLines.ext (Units.ext (congrArg Prod.fst h)) (congrArg Prod.snd h)

noncomputable instance : MetricSpace TwoLines :=
  .induced toPlane toPlane_injective inferInstance

/-- The distance of the two lines is that of the plane. -/
theorem isometry_toPlane : Isometry toPlane := fun _ _ => rfl

/-- The two lines form a closed subset of the plane. -/
theorem isClosedEmbedding_toPlane : IsClosedEmbedding toPlane := by
  refine ⟨isometry_toPlane.isEmbedding, ?_⟩
  have h : range toPlane = (fun p : ℤ × ℝ => p.1) ⁻¹' {n | IsUnit n} :=
    Set.ext fun p => ⟨by rintro ⟨q, rfl⟩; exact q.side.isUnit,
      fun ⟨e, h⟩ => ⟨⟨e, p.2⟩, Prod.ext h rfl⟩⟩
  rw [h]
  exact (isClosed_discrete _).preimage continuous_fst

instance : ProperSpace TwoLines :=
  isometry_toPlane.lipschitz.properSpace isClosedEmbedding_toPlane.isProperMap

/-- The sign of the line is continuous. -/
theorem continuous_side : Continuous fun p : TwoLines => (p.side : ℤ) :=
  continuous_fst.comp isClosedEmbedding_toPlane.continuous

/-- The coordinate along the lines is continuous. -/
theorem continuous_height : Continuous height :=
  continuous_snd.comp isClosedEmbedding_toPlane.continuous

/-- The integers act by translations along the lines. -/
instance : MulAction (Multiplicative ℤ) TwoLines where
  smul n p := ⟨p.side, p.height + n.toAdd⟩
  one_smul p := TwoLines.ext rfl (by show p.height + ((0 : ℤ) : ℝ) = _; simp)
  mul_smul n k p := TwoLines.ext rfl (by
    show p.height + ((n.toAdd + k.toAdd : ℤ) : ℝ) = p.height + k.toAdd + n.toAdd
    push_cast
    ring)

/-- Translations keep each of the two lines. -/
@[simp]
theorem side_smul (n : Multiplicative ℤ) (p : TwoLines) : (n • p).side = p.side := rfl

/-- The integer `n` translates by `n`. -/
@[simp]
theorem height_smul (n : Multiplicative ℤ) (p : TwoLines) :
    (n • p).height = p.height + n.toAdd := rfl

instance : IsIsometricSMul (Multiplicative ℤ) TwoLines where
  isometry_smul n := Isometry.of_dist_eq fun p q => by
    show max (dist (p.side : ℤ) q.side) (dist (p.height + n.toAdd) (q.height + n.toAdd)) =
      max (dist (p.side : ℤ) q.side) (dist p.height q.height)
    rw [dist_add_right]

instance : ProperlyDiscontinuousSMul (Multiplicative ℤ) TwoLines where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨a, ha⟩ := (hK.image continuous_height).isBounded.exists_norm_le
    obtain ⟨b, hb⟩ := (hL.image continuous_height).isBounded.exists_norm_le
    refine ((finite_Icc (-⌈a + b⌉) ⌈a + b⌉).image Multiplicative.ofAdd).subset ?_
    rintro n ⟨_, ⟨p, hp, rfl⟩, hq⟩
    have h1 := abs_le.1 (ha _ (mem_image_of_mem _ hp))
    have h2 := abs_le.1 (hb _ (mem_image_of_mem _ hq))
    rw [height_smul] at h2
    have h3 := Int.le_ceil (a + b)
    refine ⟨n.toAdd, ⟨?_, ?_⟩, rfl⟩ <;> rify <;> linarith

/-- The translates of some compact set cover the two lines. -/
theorem exists_isCompact :
    ∃ K : Set TwoLines, IsCompact K ∧ ∀ u, ∃ g : Multiplicative ℤ, g • u ∈ K := by
  refine ⟨_, isClosedEmbedding_toPlane.isCompact_preimage
    ((isCompact_Icc (a := (-1 : ℤ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))),
    fun u => ⟨.ofAdd (-⌊u.height⌋), ?_, ?_⟩⟩
  · rcases Int.units_eq_one_or u.side with h | h <;> simp [toPlane, h]
  · have h1 := Int.floor_le u.height
    have h2 := (Int.lt_floor_add_one u.height).le
    simp only [toPlane, height_smul, toAdd_ofAdd, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩

/-- The flow runs up on the line with the sign `1` and down on that with the sign `-1`. -/
def flow : Flow ℝ TwoLines where
  toFun t p := ⟨p.side, p.height + p.side * t⟩
  cont' := by
    refine isometry_toPlane.isEmbedding.continuous_iff.2 ?_
    have h1 := continuous_side.comp (continuous_snd (X := ℝ) (Y := TwoLines))
    have h2 := continuous_height.comp (continuous_snd (X := ℝ) (Y := TwoLines))
    exact h1.prodMk (h2.add ((continuous_of_discreteTopology.comp h1).mul continuous_fst))
  map_add' s t p := TwoLines.ext rfl (by
    show p.height + p.side * (s + t) = p.height + p.side * t + p.side * s
    ring)
  map_zero' p := TwoLines.ext rfl (by show p.height + p.side * 0 = _; ring)

/-- The flow keeps each of the two lines. -/
@[simp]
theorem side_flow (t : ℝ) (p : TwoLines) : (flow t p).side = p.side := rfl

/-- The flow has speed `1`, in the direction that the sign of the line gives. -/
@[simp]
theorem height_flow (t : ℝ) (p : TwoLines) : (flow t p).height = p.height + p.side * t := rfl

/-- The flow commutes with the translations. -/
theorem flow_smul (t : ℝ) (n : Multiplicative ℤ) (p : TwoLines) :
    flow t (n • p) = n • flow t p :=
  TwoLines.ext rfl (add_right_comm _ _ _)

/-- At integral times the flow moves the points as the integers do. -/
theorem flow_natCast (n : ℕ) (p : TwoLines) :
    flow n p = Multiplicative.ofAdd (p.side * n : ℤ) • p :=
  TwoLines.ext rfl (by simp)

/-- The two ends of the line through a point, in the order of the flow. -/
def ends (p : TwoLines) : {x : GroupBoundary gen × GroupBoundary gen // x.1 ≠ x.2} :=
  ⟨(point (-p.side), point p.side), fun h => by
    have h1 := congrArg Units.val (bijective_point.1 h)
    rw [Units.val_neg] at h1
    have h2 := p.side.ne_zero
    omega⟩

/-- Two points have the same ordered pair of ends exactly when they lie on the same line. -/
theorem ends_eq_ends_iff (p q : TwoLines) : ends p = ends q ↔ p.side = q.side :=
  ⟨fun h => bijective_point.1 (congrArg (fun x => x.1.2) h), fun h => by simp only [ends, h]⟩

/-- Two points have the same ordered pair of ends exactly when the flow takes one to the other. -/
theorem ends_eq_iff (p q : TwoLines) : ends p = ends q ↔ ∃ t, flow t p = q := by
  rw [ends_eq_ends_iff]
  refine ⟨fun h => ⟨p.side * (q.height - p.height), TwoLines.ext h ?_⟩, ?_⟩
  · have h1 : (p.side * p.side : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self p.side
    rw [height_flow]
    linear_combination (q.height - p.height) * h1
  · rintro ⟨t, rfl⟩
    rfl

/-- The projection to the two lines is a quotient map. -/
theorem isQuotientMap_of_side {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {f : TwoLines → Y} (hf : ∀ p q, p.side = q.side → f p = f q) (hs : Function.Surjective f) :
    IsQuotientMap f := by
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun V => ⟨fun _ => isOpen_discrete V,
    fun _ => isOpen_iff_mem_nhds.2 fun p hp => ?_⟩, hs⟩
  filter_upwards [continuous_side.continuousAt.preimage_mem_nhds
    ((isOpen_discrete {(p.side : ℤ)}).mem_nhds rfl)] with q hq
  rwa [mem_preimage, hf q p (Units.ext hq)]

/-- The ordered pairs of distinct ends form the quotient of the two lines by the flow. -/
theorem isQuotientMap_ends : IsQuotientMap ends := by
  refine isQuotientMap_of_side (fun p q => (ends_eq_ends_iff p q).2) fun x => ?_
  obtain ⟨⟨x, y⟩, h⟩ := x
  obtain ⟨a, rfl⟩ := bijective_point.2 x
  obtain ⟨b, rfl⟩ := bijective_point.2 y
  have h1 : -b = a := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> first | rfl | exact (h rfl).elim
  exact ⟨⟨b, 0⟩, by simp only [ends, h1]⟩

/-- A part of a flow line stays close to the translates of a point at integral times. -/
theorem hausdorffEDist_ne_top (u : TwoLines) {I : Set ℝ} {r : ℕ → Multiplicative ℤ} {f : ℕ → ℝ}
    (hf : ∀ i, f i ∈ I) (hr : ∀ i, ((r i).toAdd : ℝ) = u.side * f i)
    (hI : ∀ t ∈ I, ∃ i, |t - f i| ≤ 1) :
    Metric.hausdorffEDist ((flow · u) '' I) (range fun i => r i • u) ≠ ⊤ := by
  have h1 : (fun i => r i • u) = fun i => flow (f i) u := funext fun i =>
    TwoLines.ext rfl (by rw [height_smul, height_flow, hr])
  rw [h1]
  refine ((Metric.hausdorffEDist_le_of_mem_edist (r := 1) ?_ ?_).trans_lt ENNReal.one_lt_top).ne
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := hI t ht
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [edist_dist, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
    · simp [toPlane]
    · show |u.height + u.side * t - (u.height + u.side * f i)| ≤ 1
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
      rcases Int.units_eq_one_or u.side with h | h <;> simpa [h] using hi
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨f i, hf i, rfl⟩, by simp⟩

/-- The past of a point runs to the first end of its line. -/
theorem exists_ray_fst (u : TwoLines) : ∃ r : GeodesicRay gen, r.endpoint = (ends u).1.1 ∧
    Metric.hausdorffEDist ((flow · u) '' Iic 0) (range fun i => r.1 i • u) ≠ ⊤ :=
  ⟨ray 0 (-u.side), rfl, hausdorffEDist_ne_top u (f := fun i => -i) (by simp) (by simp [ray])
    fun t ht => ⟨⌊-t⌋₊, by
      have h1 := Nat.floor_le (neg_nonneg.2 (mem_Iic.1 ht))
      have h2 := Nat.lt_floor_add_one (-t)
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩⟩⟩

/-- The future of a point runs to the second end of its line. -/
theorem exists_ray_snd (u : TwoLines) : ∃ r : GeodesicRay gen, r.endpoint = (ends u).1.2 ∧
    Metric.hausdorffEDist ((flow · u) '' Ici 0) (range fun i => r.1 i • u) ≠ ⊤ :=
  ⟨ray 0 u.side, rfl, hausdorffEDist_ne_top u (f := fun i => i) (by simp) (by simp [ray])
    fun t ht => ⟨⌊t⌋₊, by
      have h1 := Nat.floor_le (mem_Ici.1 ht)
      have h2 := Nat.lt_floor_add_one t
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩⟩⟩

/-- The coordinates along the lines differ by at most the distance of the points. -/
theorem abs_height_sub_le (p q : TwoLines) : |p.height - q.height| ≤ dist p q :=
  le_max_right (dist (p.side : ℤ) q.side) (dist p.height q.height)

/-- A part of the future of a point stays close to the translates of the point by a ray only if the
ray has the second end of the line, and a part of the past only if the ray has the first end. -/
theorem endpoint_eq_of_hausdorffEDist_ne_top {u : TwoLines} {I : Set ℝ} {δ : ℤˣ}
    (hI : ∀ t ∈ I, 0 ≤ (δ : ℝ) * t) {r : GeodesicRay gen}
    (h : Metric.hausdorffEDist ((flow · u) '' I) (range fun i => r.1 i • u) ≠ ⊤) :
    r.endpoint = point (δ * u.side) := by
  obtain ⟨n, ε, rfl⟩ := eq_ray r
  rw [endpoint_ray]
  by_contra hne
  have hε : ε ≠ δ * u.side := fun h => hne (h ▸ rfl)
  obtain ⟨i, hi⟩ := exists_nat_gt
    (Metric.hausdorffDist ((flow · u) '' I) (range fun i => (ray n ε).1 i • u) + 1 + |(n : ℝ)|)
  obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' (mem_range_self i) (lt_add_one _) h
  have h2 := abs_lt.1 ((abs_height_sub_le _ _).trans_lt h1)
  have h3 := hI t ht
  have h4 := abs_le.1 (le_refl |(n : ℝ)|)
  rw [height_flow, height_smul, show (ray n ε).1 i = .ofAdd (n + ε * i) from rfl, toAdd_ofAdd] at h2
  rcases Int.units_eq_one_or u.side with hu | hu <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rw [hu] at hε h2 <;> push_cast at h2 h3 <;>
    first | exact hε rfl | linarith

end TwoLines

end ComparisonTheorems.Anosov

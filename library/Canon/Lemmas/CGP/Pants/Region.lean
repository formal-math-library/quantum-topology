/-
First cohomology of the complement of the graph of the pants in space.
-/
import Canon.CGP.Pants
import Canon.Lemmas.AlgebraicTopology.LocalPotential
import Canon.Lemmas.AlgebraicTopology.RelativeValues

/-!
# Classes on the region of the pants without its graph

The region of the pants without the points of its graph is covered by its two halves `0 ≤ x₂`
and `x₂ ≤ 0`, each of which is moved to its pole on the outer sphere within itself.  Every point
of their common part is joined within it to the lowest point of the outer sphere or to one of
three points on the circles of radius `1/4` around the three segments of the first axis.  So a
class of degree one which vanishes on loops of these three circles and on paths of negative
height between its base points is zero.

## Main definitions

* `CGP.Pants.graphSet`: the points of the graph of the pants.
* `CGP.Pants.graphCompl`: the region of the pants without them.

## Main results

* `CGP.Pants.eq_zero_of_circles_of_south`: the criterion for a class to be zero.
-/

open Set Topology RibbonGraphB AlgebraicTopology

noncomputable section

namespace CGP.Pants

/-- The first coordinate of the ribbon from the left sphere to the coupon, as a function of its
height. -/
def legX (z : ℝ) : ℝ :=
  -2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) (z - 1)

/-- The first coordinate of the left leg depends continuously on the height. -/
theorem continuous_legX : Continuous legX :=
  continuous_const.add (continuous_const.mul
    ((contDiff_smoothStep _ _).continuous.comp (continuous_id.sub continuous_const)))

/-- The left leg stays in `[-2, -1/2]`. -/
theorem legX_mem (z : ℝ) : -2 ≤ legX z ∧ legX z ≤ -1 / 2 := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (z - 1)
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) (z - 1)
  constructor <;> simp only [legX] <;> linarith

/-- Below the height `1` the left leg is continued by the vertical line through the centre of the
left sphere. -/
theorem legX_of_le {z : ℝ} (hz : z ≤ 1) : legX z = -2 := by
  rw [legX, smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- The points of the graph of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, with the ends of the
ribbons: the first axis in the region, the legs of non-zero exponent, and the coupon. -/
def graphSet (k l j : ℤ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 = 0 ∧ ((p.2.2 = 0 ∧ p ∈ pantsRegion) ∨
    (k ≠ 0 ∧ p.2.2 ∈ Icc 1 2 ∧ p.1 = legX p.2.2) ∨
    (l ≠ 0 ∧ p.2.2 ∈ Icc 1 2 ∧ p.1 = -legX p.2.2) ∨
    (j ≠ 0 ∧ p.1 = 0 ∧ p.2.2 ∈ Icc 3 4) ∨
    (p.1 ∈ Icc (-1) 1 ∧ p.2.2 ∈ Icc 2 3))}

/-- The region of the pants without the points of the graph. -/
def graphCompl (k l j : ℤ) : Set (ℝ × ℝ × ℝ) :=
  pantsRegion \ graphSet k l j

/-- The squared distance from `(c, 0, 0)`. -/
def sqDist (c : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (q.1 - c) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2

/-- The region of the pants in terms of the squared distances from the three centres. -/
theorem mem_pantsRegion_iff_sqDist (q : ℝ × ℝ × ℝ) :
    q ∈ pantsRegion ↔ sqDist 0 q ≤ 16 ∧ 1 ≤ sqDist (-2) q ∧ 1 ≤ sqDist 2 q := by
  simp only [pantsRegion, sqDist, mem_ofPred_eq, sub_neg_eq_add, sub_zero]
  norm_num

/-- The squared distance depends continuously on the point. -/
theorem continuous_sqDist (c : ℝ) : Continuous (sqDist c) := by
  unfold sqDist
  fun_prop

/-- The squared distance is not negative. -/
theorem sqDist_nonneg (c : ℝ) (q : ℝ × ℝ × ℝ) : 0 ≤ sqDist c q := by
  unfold sqDist
  positivity

/-- The region of the pants is closed. -/
theorem isClosed_pantsRegion : IsClosed pantsRegion := by
  have e : pantsRegion = {q | sqDist 0 q ≤ 16} ∩ {q | 1 ≤ sqDist (-2) q} ∩
      {q | 1 ≤ sqDist 2 q} := by
    ext q
    rw [mem_pantsRegion_iff_sqDist]
    simp [and_assoc]
  rw [e]
  exact ((isClosed_le (continuous_sqDist 0) continuous_const).inter
    (isClosed_le continuous_const (continuous_sqDist _))).inter
    (isClosed_le continuous_const (continuous_sqDist _))

/-- The points of the graph form a closed set. -/
theorem isClosed_graphSet (k l j : ℤ) : IsClosed (graphSet k l j) := by
  have hX : Continuous fun p : ℝ × ℝ × ℝ => p.1 := continuous_fst
  have hZ : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.snd
  have hL : Continuous fun p : ℝ × ℝ × ℝ => legX p.2.2 := continuous_legX.comp hZ
  have hz : ∀ a b : ℝ, IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc a b} := fun a b =>
    isClosed_Icc.preimage hZ
  exact (isClosed_eq continuous_snd.fst continuous_const).inter
    (((isClosed_eq hZ continuous_const).inter isClosed_pantsRegion).union
      ((isClosed_const.inter ((hz 1 2).inter (isClosed_eq hX hL))).union
        ((isClosed_const.inter ((hz 1 2).inter (isClosed_eq hX hL.neg))).union
          ((isClosed_const.inter ((isClosed_eq hX continuous_const).inter (hz 3 4))).union
            ((isClosed_Icc.preimage hX).inter (hz 2 3))))))

/-- A point with non-zero second coordinate, or of negative height, is not a point of the
graph. -/
theorem notMem_graphSet_of_ne_or_neg {k l j : ℤ} {p : ℝ × ℝ × ℝ}
    (h : p.2.1 ≠ 0 ∨ p.2.2 < 0) : p ∉ graphSet k l j := by
  rintro ⟨h0, h1⟩
  replace h := h.resolve_left (not_not_intro h0)
  rcases h1 with ⟨hz, -⟩ | ⟨-, hz, -⟩ | ⟨-, hz, -⟩ | ⟨-, -, hz⟩ | ⟨-, hz⟩
  · linarith
  · linarith [hz.1]
  · linarith [hz.1]
  · linarith [hz.1]
  · linarith [hz.1]

/-- A point of the region whose height lies strictly between `0` and `1` is not a point of the
graph. -/
theorem notMem_graphSet_of_height {k l j : ℤ} {p : ℝ × ℝ × ℝ} (h0 : 0 < p.2.2)
    (h1 : p.2.2 < 1) : p ∉ graphSet k l j := by
  rintro ⟨-, ⟨hz, -⟩ | ⟨-, hz, -⟩ | ⟨-, hz, -⟩ | ⟨-, -, hz⟩ | ⟨-, hz⟩⟩
  · linarith
  · linarith [hz.1]
  · linarith [hz.1]
  · linarith [hz.1]
  · linarith [hz.1]

/-- The square root of `16` is `4`. -/
theorem sqrt_sixteen : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### The plane part -/

/-- The part of the plane of second coordinate `0` in the region, off the graph. -/
def planeCompl (k l j : ℤ) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ graphCompl k l j ∧ p.2.1 = 0}

/-- Every point of negative height in the plane part is joined within the points of negative
height of the plane part to the lowest point of the outer sphere. -/
theorem joinedIn_bottom {k l j : ℤ} {p : ℝ × ℝ × ℝ} (hp : p ∈ planeCompl k l j)
    (hz : p.2.2 < 0) :
    JoinedIn (planeCompl k l j ∩ {q | q.2.2 < 0}) p (0, 0, -4) := by
  obtain ⟨X, Y, Z⟩ := p
  obtain ⟨⟨hreg, -⟩, hY⟩ := hp
  change Y = 0 at hY
  change Z < 0 at hz
  subst hY
  obtain ⟨h4, hl, hr⟩ := hreg
  simp only at h4 hl hr
  have hnn : 0 ≤ 16 - X ^ 2 := by nlinarith
  have hs : Real.sqrt (16 - X ^ 2) ^ 2 = 16 - X ^ 2 := Real.sq_sqrt hnn
  have hs0 := Real.sqrt_nonneg (16 - X ^ 2)
  have hlow : -Z ≤ Real.sqrt (16 - X ^ 2) := by nlinarith
  have hmem : ∀ (x z : ℝ), x ^ 2 + z ^ 2 ≤ 16 → 1 ≤ (x + 2) ^ 2 + z ^ 2 →
      1 ≤ (x - 2) ^ 2 + z ^ 2 → z < 0 →
      ((x, 0, z) : ℝ × ℝ × ℝ) ∈ planeCompl k l j ∩ {q | q.2.2 < 0} := fun x z h1 h2 h3 h4' =>
    ⟨⟨⟨⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩,
      notMem_graphSet_of_ne_or_neg (Or.inr h4')⟩, rfl⟩, h4'⟩
  have s1 : JoinedIn (planeCompl k l j ∩ {q | q.2.2 < 0}) (X, 0, Z)
      (X, 0, -Real.sqrt (16 - X ^ 2)) := by
    refine JoinedIn.ofLine
      (f := fun t : ℝ => (X, (0 : ℝ), (1 - t) * Z + t * -Real.sqrt (16 - X ^ 2)))
      (Continuous.continuousOn (by fun_prop)) (by simp) (by simp)
      (image_subset_iff.2 fun t ht => ?_)
    have hle : (1 - t) * Z + t * -Real.sqrt (16 - X ^ 2) ≤ Z := by nlinarith [ht.1]
    have hge : -Real.sqrt (16 - X ^ 2) ≤ (1 - t) * Z + t * -Real.sqrt (16 - X ^ 2) := by
      nlinarith [ht.2]
    exact hmem _ _ (by nlinarith) (by nlinarith) (by nlinarith) (lt_of_le_of_lt hle hz)
  refine s1.trans (JoinedIn.ofLine
    (f := fun t : ℝ => ((1 - t) * X, (0 : ℝ), -Real.sqrt (16 - ((1 - t) * X) ^ 2)))
    (Continuous.continuousOn (by fun_prop)) (by simp) ?_
    (image_subset_iff.2 fun t ht => ?_))
  · norm_num [sqrt_sixteen]
  have hx : ((1 - t) * X) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg X)
      (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))
  have hpos : 0 < 16 - ((1 - t) * X) ^ 2 := by nlinarith
  have hs' : Real.sqrt (16 - ((1 - t) * X) ^ 2) ^ 2 = 16 - ((1 - t) * X) ^ 2 :=
    Real.sq_sqrt hpos.le
  exact hmem _ _ (by nlinarith) (by nlinarith) (by nlinarith)
    (neg_neg_of_pos (Real.sqrt_pos.2 hpos))

/-- The reflection of space in the plane of first coordinate `0`. -/
def reflect (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-p.1, p.2.1, p.2.2)

/-- The reflection exchanges the roles of `k` and `l`. -/
theorem reflect_mem_planeCompl {k l j : ℤ} {p : ℝ × ℝ × ℝ} :
    reflect p ∈ planeCompl k l j ↔ p ∈ planeCompl l k j := by
  obtain ⟨X, Y, Z⟩ := p
  have hreg : reflect (X, Y, Z) ∈ pantsRegion ↔ (X, Y, Z) ∈ pantsRegion := by
    simp only [reflect, mem_pantsRegion_iff_sqDist, sqDist]
    have e1 : (-X - 0) ^ 2 = (X - 0) ^ 2 := by ring
    have e2 : (-X - -2) ^ 2 = (X - 2) ^ 2 := by ring
    have e3 : (-X - 2) ^ 2 = (X - -2) ^ 2 := by ring
    rw [e1, e2, e3]
    tauto
  have hg : reflect (X, Y, Z) ∈ graphSet k l j ↔ (X, Y, Z) ∈ graphSet l k j := by
    have hreg' : ((-X, Y, Z) : ℝ × ℝ × ℝ) ∈ pantsRegion ↔ (X, Y, Z) ∈ pantsRegion := hreg
    have e4 : -X ∈ Icc (-1 : ℝ) 1 ↔ X ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have a1 : -X = legX Z ↔ X = -legX Z := neg_eq_iff_eq_neg
    have a2 : -X = -legX Z ↔ X = legX Z := neg_inj
    have a3 : -X = 0 ↔ X = 0 := neg_eq_zero
    simp only [graphSet, reflect, mem_ofPred_eq, hreg', e4, a1, a2, a3]
    exact and_congr_right fun _ => or_congr_right or_left_comm
  exact and_congr_left' (and_congr hreg (not_congr hg))

/-- On the left of a point of the plane part which is on the left of the legs and of the coupon,
at the same height, all points of the region are in the plane part. -/
theorem left_mem {k l j : ℤ} {X Z x : ℝ}
    (hp : ((X, 0, Z) : ℝ × ℝ × ℝ) ∈ planeCompl k l j) (hz : 0 < Z)
    (h2 : Z < 2 → X ≤ legX Z) (h3 : 2 ≤ Z → Z ≤ 3 → X < -1) (h4 : 3 < Z → X ≤ 0)
    (hx : x ≤ X) (hx4 : x ^ 2 + Z ^ 2 ≤ 16) :
    ((x, 0, Z) : ℝ × ℝ × ℝ) ∈ planeCompl k l j := by
  obtain ⟨⟨⟨hb, hl, hr⟩, hg⟩, -⟩ := hp
  norm_num at hb hl hr
  have hX0 : X ≤ 0 := by
    rcases lt_or_ge Z 2 with h | h
    · linarith [h2 h, (legX_mem Z).2]
    rcases le_or_gt Z 3 with h' | h'
    · linarith [h3 h h']
    · exact h4 h'
  have hL : 1 ≤ (x + 2) ^ 2 + Z ^ 2 := by
    rcases lt_or_ge Z 1 with h | h
    · have h5 := h2 (by linarith)
      rw [legX_of_le h.le] at h5
      nlinarith
    · nlinarith
  have hR : 1 ≤ (x - 2) ^ 2 + Z ^ 2 := by nlinarith
  refine ⟨⟨⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩, ?_⟩, rfl⟩
  rintro ⟨-, h⟩
  simp only [mem_Icc] at h
  rcases h with ⟨h, -⟩ | ⟨hk, ⟨h1, h12⟩, hxz⟩ | ⟨-, -, hxz⟩ | ⟨hj, hx0, h1, h14⟩ |
      ⟨⟨hx1, -⟩, h1, h13⟩
  · linarith
  · rcases h12.lt_or_eq with h | h
    · have hxX : x = X := le_antisymm hx (by linarith [h2 h])
      subst hxX
      exact hg ⟨rfl, Or.inr (Or.inl ⟨hk, ⟨h1, h12⟩, hxz⟩)⟩
    · have h5 := h3 h.ge (by linarith)
      have h' := smoothStep_of_ge (a := 1 / 3) (b := 2 / 3) (t := Z - 1) (by norm_num)
        (by linarith)
      rw [legX, h'] at hxz
      linarith
  · linarith [(legX_mem Z).2]
  · rcases h1.lt_or_eq with h | h
    · have hxX : x = X := le_antisymm hx (by linarith [h4 h])
      subst hxX
      exact hg ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, hx0, h1, h14⟩)))⟩
    · linarith [h3 (by linarith) h.ge]
  · linarith [h3 h1 h13]

/-- The left half of the outer circle at positive height is in the plane part, but for its top
point when this is on the graph. -/
theorem arc_mem {k l j : ℤ} {z : ℝ} (hz0 : 0 < z) (hz4 : z ≤ 4)
    (htop : z = 4 → ((0, 0, 4) : ℝ × ℝ × ℝ) ∉ graphSet k l j) :
    ((-Real.sqrt (16 - z ^ 2), 0, z) : ℝ × ℝ × ℝ) ∈ planeCompl k l j := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (16 - z ^ 2) := ⟨_, rfl⟩
  have e : s ^ 2 = 16 - z ^ 2 := hs ▸ Real.sq_sqrt (by nlinarith)
  have e0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  rw [← hs]
  have e4 : s ≤ 4 := by nlinarith
  refine ⟨⟨⟨by norm_num; linarith, by norm_num; nlinarith, by norm_num; nlinarith⟩, ?_⟩, rfl⟩
  rintro ⟨-, h⟩
  simp only [mem_Icc] at h
  rcases h with ⟨h, -⟩ | ⟨-, ⟨-, h12⟩, hxz⟩ | ⟨-, -, hxz⟩ | ⟨hj, hx0, h1, -⟩ |
      ⟨⟨hx1, -⟩, -, h13⟩
  · linarith
  · have h5 := (legX_mem z).1
    have h6 : s ≤ 2 := by linarith
    nlinarith
  · linarith [(legX_mem z).2]
  · have hz' : z = 4 := by nlinarith
    exact htop hz' ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, rfl, by norm_num, le_rfl⟩)))⟩
  · have h6 : s ≤ 1 := by linarith
    nlinarith

/-- Every point of the plane part on the left of the legs and of the coupon is joined within it
to `(-7/2, 0, 1/4)`. -/
theorem joinedIn_left {k l j : ℤ} {X Z : ℝ}
    (hp : ((X, 0, Z) : ℝ × ℝ × ℝ) ∈ planeCompl k l j) (hz : 0 < Z)
    (h2 : Z < 2 → X ≤ legX Z) (h3 : 2 ≤ Z → Z ≤ 3 → X < -1) (h4 : 3 < Z → X ≤ 0) :
    JoinedIn (planeCompl k l j) (X, 0, Z) (-7 / 2, 0, 1 / 4) := by
  have hb := hp.1.1.1
  norm_num at hb
  have hs : Real.sqrt (16 - Z ^ 2) ^ 2 = 16 - Z ^ 2 := Real.sq_sqrt (by nlinarith)
  have hXlow : -Real.sqrt (16 - Z ^ 2) ≤ X :=
    neg_le.1 (Real.le_sqrt_of_sq_le (by linarith [neg_sq X]))
  have hZ4 : Z ≤ 4 := by nlinarith
  have s1 : JoinedIn (planeCompl k l j) (X, 0, Z) (-Real.sqrt (16 - Z ^ 2), 0, Z) := by
    refine JoinedIn.ofLine
      (f := fun t : ℝ => ((1 - t) * X + t * -Real.sqrt (16 - Z ^ 2), (0 : ℝ), Z))
      (Continuous.continuousOn (by fun_prop)) (by simp) (by simp)
      (image_subset_iff.2 fun t ht => left_mem hp hz h2 h3 h4 (by nlinarith [ht.1]) ?_)
    have h1 : (1 - t) * X + t * -Real.sqrt (16 - Z ^ 2) ≤ X := by nlinarith [ht.1]
    have h5 : -Real.sqrt (16 - Z ^ 2) ≤ (1 - t) * X + t * -Real.sqrt (16 - Z ^ 2) := by
      nlinarith [ht.2]
    rcases le_total 0 ((1 - t) * X + t * -Real.sqrt (16 - Z ^ 2)) with h | h <;> nlinarith
  have htop : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * Z + t * (1 / 4) = 4 →
      ((0, 0, 4) : ℝ × ℝ × ℝ) ∉ graphSet k l j := by
    intro t ht h
    have hZ' : Z = 4 := by nlinarith [ht.1, ht.2]
    have hX : X = 0 := by nlinarith
    rw [← hZ']
    have := hp.1.2
    rwa [hX] at this
  have s2 : JoinedIn (planeCompl k l j) (-Real.sqrt (16 - Z ^ 2), 0, Z)
      (-Real.sqrt (16 - (1 / 4) ^ 2), 0, 1 / 4) := by
    refine JoinedIn.ofLine
      (f := fun t : ℝ =>
        (-Real.sqrt (16 - ((1 - t) * Z + t * (1 / 4)) ^ 2), (0 : ℝ), (1 - t) * Z + t * (1 / 4)))
      (Continuous.continuousOn (by fun_prop)) (by simp) (by simp)
      (image_subset_iff.2 fun t ht => arc_mem (by nlinarith [ht.1, ht.2])
        (by nlinarith [ht.1, ht.2]) (htop t ht))
  refine (s1.trans s2).trans (JoinedIn.ofLine
    (f := fun t : ℝ => ((1 - t) * -Real.sqrt (16 - (1 / 4) ^ 2) + t * (-7 / 2), (0 : ℝ),
      (1 / 4 : ℝ)))
    (Continuous.continuousOn (by fun_prop)) (by simp) (by simp)
    (image_subset_iff.2 fun t ht => ?_))
  obtain ⟨s, hs'⟩ : ∃ s, s = Real.sqrt (16 - (1 / 4 : ℝ) ^ 2) := ⟨_, rfl⟩
  have e : s ^ 2 = 16 - (1 / 4) ^ 2 := hs' ▸ Real.sq_sqrt (by norm_num)
  have e0 : 7 / 2 ≤ s := hs' ▸ Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x, x = (1 - t) * -s + t * (-7 / 2) := ⟨_, rfl⟩
  have h1 : x ≤ -7 / 2 := by nlinarith [ht.2]
  have h5 : -s ≤ x := by nlinarith [ht.1]
  rw [mem_preimage, ← hs', ← hx]
  exact ⟨⟨⟨by norm_num; nlinarith, by norm_num; nlinarith, by norm_num; nlinarith⟩,
    notMem_graphSet_of_height (by norm_num) (by norm_num)⟩, rfl⟩

/-- A point of the region between the two legs, below the coupon and of positive height, is in
the plane part. -/
theorem middle_mem {k l j : ℤ} {x z : ℝ} (h0 : 0 < z) (h1 : z < 2) (h2 : legX z < x)
    (h3 : x < -legX z) (h4 : x ^ 2 + z ^ 2 ≤ 16) (h5 : 1 ≤ (x + 2) ^ 2 + z ^ 2)
    (h6 : 1 ≤ (x - 2) ^ 2 + z ^ 2) : ((x, 0, z) : ℝ × ℝ × ℝ) ∈ planeCompl k l j := by
  refine ⟨⟨⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩, ?_⟩, rfl⟩
  rintro ⟨-, h⟩
  simp only [mem_Icc] at h
  rcases h with ⟨h, -⟩ | ⟨-, -, hxz⟩ | ⟨-, -, hxz⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ <;> linarith

/-- Every point of the plane part between the two legs is joined within it to `(0, 0, 1/4)`. -/
theorem joinedIn_middle {k l j : ℤ} {X Z : ℝ}
    (hp : ((X, 0, Z) : ℝ × ℝ × ℝ) ∈ planeCompl k l j) (hz : 0 < Z) (hz2 : Z < 2)
    (hx : legX Z < X) (hx' : X < -legX Z) :
    JoinedIn (planeCompl k l j) (X, 0, Z) (0, 0, 1 / 4) := by
  obtain ⟨⟨⟨hb, hl, hr⟩, -⟩, -⟩ := hp
  norm_num at hb hl hr
  obtain ⟨hlow, hneg⟩ := legX_mem Z
  have s1 : JoinedIn (planeCompl k l j) (X, 0, Z) (0, 0, Z) := by
    refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t) * X, (0 : ℝ), Z))
      (Continuous.continuousOn (by fun_prop)) (by simp) (by simp)
      (image_subset_iff.2 fun t ht => ?_)
    obtain ⟨x, hx0⟩ : ∃ x, x = (1 - t) * X := ⟨_, rfl⟩
    rw [mem_preimage, ← hx0]
    have hsq : x ^ 2 ≤ X ^ 2 := by
      rw [hx0, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg X)
        (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))
    rcases le_total 0 X with h | h
    · have h1 : x ≤ X := hx0 ▸ mul_le_of_le_one_left h (by linarith [ht.1])
      have h2 : 0 ≤ x := hx0 ▸ mul_nonneg (by linarith [ht.2]) h
      have h7 : (2 - X) ^ 2 ≤ (2 - x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact middle_mem hz hz2 (by linarith) (by linarith) (by linarith)
        (by nlinarith) (by linarith [sub_sq_comm 2 X, sub_sq_comm 2 x])
    · have h1 : X ≤ x := hx0 ▸ le_mul_of_le_one_left h (by linarith [ht.1])
      have h2 : x ≤ 0 := hx0 ▸ mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) h
      have h7 : (X + 2) ^ 2 ≤ (x + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact middle_mem hz hz2 (by linarith) (by linarith) (by linarith) (by linarith)
        (by nlinarith)
  refine s1.trans (JoinedIn.ofLine
    (f := fun t : ℝ => ((0 : ℝ), (0 : ℝ), (1 - t) * Z + t * (1 / 4)))
    (Continuous.continuousOn (by fun_prop)) (by simp) (by simp)
    (image_subset_iff.2 fun t ht => ?_))
  obtain ⟨z, hz0⟩ : ∃ z, z = (1 - t) * Z + t * (1 / 4) := ⟨_, rfl⟩
  rw [mem_preimage, ← hz0]
  have h1 : 0 < z := by nlinarith [ht.1, ht.2]
  have h2 : z < 2 := by nlinarith [ht.1, ht.2]
  have h3 := (legX_mem z).2
  exact middle_mem h1 h2 (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)

/-- Every point of the plane part is joined within it to the lowest point of the outer sphere or
to one of the points `(-7/2, 0, 1/4)`, `(0, 0, 1/4)`, `(7/2, 0, 1/4)`. -/
theorem joinedIn_of_mem_planeCompl {k l j : ℤ} {p : ℝ × ℝ × ℝ} (hp : p ∈ planeCompl k l j) :
    JoinedIn (planeCompl k l j) p (0, 0, -4) ∨
      ∃ x₀ ∈ ({-7 / 2, 0, 7 / 2} : Set ℝ), JoinedIn (planeCompl k l j) p (x₀, 0, 1 / 4) := by
  obtain ⟨X, Y, Z⟩ := p
  obtain rfl : Y = 0 := hp.2
  rcases lt_trichotomy Z 0 with hz | hz | hz
  · exact Or.inl ((joinedIn_bottom hp hz).mono inter_subset_left)
  · exact absurd ⟨rfl, Or.inl ⟨hz, hp.1.1⟩⟩ hp.1.2
  refine Or.inr ?_
  have right : (Z < 2 → -legX Z ≤ X) → (2 ≤ Z → Z ≤ 3 → 1 < X) → (3 < Z → 0 ≤ X) →
      JoinedIn (planeCompl k l j) (X, 0, Z) (7 / 2, 0, 1 / 4) := by
    intro h2 h3 h4
    have hq : reflect (-X, 0, Z) = (X, 0, Z) := by simp [reflect]
    have hp' : ((-X, 0, Z) : ℝ × ℝ × ℝ) ∈ planeCompl l k j :=
      reflect_mem_planeCompl.1 (hq.symm ▸ hp)
    have h := joinedIn_left hp' hz (fun h => by linarith [h2 h])
      (fun h h' => by linarith [h3 h h']) (fun h => by linarith [h4 h])
    obtain ⟨γ, hγ⟩ := h
    refine ⟨(γ.map (f := reflect) (by unfold reflect; fun_prop)).cast hq.symm
      (by norm_num [reflect]), fun t => ?_⟩
    exact reflect_mem_planeCompl.2 (hγ t)
  rcases lt_or_ge Z 2 with h | h
  · rcases le_or_gt X (legX Z) with hx | hx
    · exact ⟨-7 / 2, by simp, joinedIn_left hp hz (fun _ => hx) (fun h' => by linarith)
        (fun h' => by linarith)⟩
    rcases le_or_gt (-legX Z) X with hx' | hx'
    · exact ⟨7 / 2, by simp, right (fun _ => hx') (fun h' => by linarith) (fun h' => by linarith)⟩
    · exact ⟨0, by simp, joinedIn_middle hp hz h hx hx'⟩
  rcases le_or_gt Z 3 with h' | h'
  · have hc : X < -1 ∨ 1 < X := by
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact hp.1.2 ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, h, h'⟩)))⟩
    rcases hc with hx | hx
    · exact ⟨-7 / 2, by simp, joinedIn_left hp hz (fun h2 => absurd h2 h.not_gt)
        (fun _ _ => hx) (fun h3 => absurd h3 h'.not_gt)⟩
    · exact ⟨7 / 2, by simp, right (fun h2 => absurd h2 h.not_gt) (fun _ _ => hx)
        (fun h3 => absurd h3 h'.not_gt)⟩
  rcases le_or_gt X 0 with hx | hx
  · exact ⟨-7 / 2, by simp, joinedIn_left hp hz (fun h2 => absurd h2 h.not_gt)
      (fun _ h3 => absurd h3 h'.not_ge) (fun _ => hx)⟩
  · exact ⟨7 / 2, by simp, right (fun h2 => absurd h2 h.not_gt)
      (fun _ h3 => absurd h3 h'.not_ge) (fun _ => hx.le)⟩

/-! ### The two halves -/

/-- The point to which `x` is moved at the time `t` on the way from the pole `(0, 4 σ, 0)` of
its half to itself: first along the outer sphere to the point above or below `x`, then along
the second axis. -/
def halfMove (σ t : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (min 1 (2 * t) * x.1,
    (1 - min 1 (2 * (1 - t))) * x.2.1 + min 1 (2 * (1 - t)) *
      (σ * Real.sqrt (16 - (min 1 (2 * t) * x.1) ^ 2 - (min 1 (2 * t) * x.2.2) ^ 2)),
    min 1 (2 * t) * x.2.2)

/-- The height in the direction of the pole of the point moved to on the way to `(X, Y, Z)`:
inequalities between squares. -/
theorem moved_sq {σ Y a s : ℝ} (hσ : σ ^ 2 = 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hside : 0 ≤ σ * Y)
    (hle : σ * Y ≤ s) :
    Y ^ 2 ≤ ((1 - a) * Y + a * (σ * s)) ^ 2 ∧ ((1 - a) * Y + a * (σ * s)) ^ 2 ≤ s ^ 2 := by
  have e : σ * ((1 - a) * Y + a * (σ * s)) = (1 - a) * (σ * Y) + a * s := by
    linear_combination a * s * hσ
  have hsq : ∀ y : ℝ, y ^ 2 = (σ * y) ^ 2 := fun y => by rw [mul_pow, hσ, one_mul]
  have h1 : σ * Y ≤ (1 - a) * (σ * Y) + a * s := by nlinarith
  have h2 : (1 - a) * (σ * Y) + a * s ≤ s := by nlinarith
  rw [hsq Y, hsq ((1 - a) * Y + a * (σ * s)), e]
  exact ⟨pow_le_pow_left₀ hside h1 2, pow_le_pow_left₀ (hside.trans h1) h2 2⟩

/-- A point of a half is moved within the complement of the graph in its half. -/
theorem halfMove_mem {k l j : ℤ} {σ t : ℝ} (hσ : σ ^ 2 = 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ graphCompl k l j) (hside : 0 ≤ σ * x.2.1) :
    halfMove σ t x ∈ graphCompl k l j ∧ 0 ≤ σ * (halfMove σ t x).2.1 := by
  obtain ⟨X, Y, Z⟩ := x
  obtain ⟨hxr, hg⟩ := hx
  rw [mem_pantsRegion_iff_sqDist] at hxr
  obtain ⟨hb, hl, hr⟩ := hxr
  simp only [sqDist, sub_neg_eq_add, sub_zero] at hb hl hr
  change 0 ≤ σ * Y at hside
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (2 * t) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = min 1 (2 * (1 - t)) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ le_min zero_le_one (by linarith [ht.1])
  have hm1 : m ≤ 1 := hm ▸ min_le_left _ _
  have ha0 : 0 ≤ a := ha ▸ le_min zero_le_one (by linarith [ht.2])
  have ha1 : a ≤ 1 := ha ▸ min_le_left _ _
  have hma : m = 1 ∨ a = 1 := by
    rcases le_total (1 : ℝ) (2 * t) with h | h
    · exact Or.inl (hm ▸ min_eq_left h)
    · exact Or.inr (ha ▸ min_eq_left (by linarith))
  have hXZ : (m * X) ^ 2 + (m * Z) ^ 2 ≤ X ^ 2 + Z ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hm0 hm1)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (16 - (m * X) ^ 2 - (m * Z) ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 16 - (m * X) ^ 2 - (m * Z) ^ 2 :=
    hs ▸ Real.sq_sqrt (by linarith [sq_nonneg Y])
  have hle : σ * Y ≤ s := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hs0 ?_
    rw [mul_pow, hσ, one_mul]
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - a) * Y + a * (σ * s) := ⟨_, rfl⟩
  obtain ⟨hy1, hy2⟩ := moved_sq hσ ha0 ha1 hside hle
  rw [← hy] at hy1 hy2
  have hσy : σ * y = (1 - a) * (σ * Y) + a * s := by
    rw [hy]
    linear_combination a * s * hσ
  simp only [halfMove, ← hm, ← ha, ← hs, ← hy]
  refine ⟨⟨?_, ?_⟩, hσy ▸ add_nonneg (mul_nonneg (by linarith) hside) (mul_nonneg ha0 hs0)⟩
  · rw [mem_pantsRegion_iff_sqDist]
    simp only [sqDist, sub_neg_eq_add, sub_zero]
    refine ⟨by linarith, ?_⟩
    rcases hma with h | h
    · subst h
      simp only [one_mul]
      constructor <;> linarith
    · have hys : y ^ 2 = s ^ 2 := by
        rw [hy, h]
        simp [mul_pow, hσ]
      have hX4 : (m * X) ^ 2 ≤ 4 ^ 2 := by linarith [sq_nonneg Y, sq_nonneg Z, sq_nonneg (m * Z)]
      have hX : -4 ≤ m * X ∧ m * X ≤ 4 := abs_le_of_sq_le_sq' hX4 (by norm_num)
      rw [hys, hs2]
      constructor <;> linarith [hX.1, hX.2, show (m * X + 2) ^ 2 = (m * X) ^ 2 + 4 * (m * X) + 4 by
        ring, show (m * X - 2) ^ 2 = (m * X) ^ 2 - 4 * (m * X) + 4 by ring]
  · intro hmem
    have h0 : y = 0 := hmem.1
    have hY0 : Y = 0 := by
      rw [h0] at hy1
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg Y))
    rcases hm1.lt_or_eq with h | h
    · have ha' : a = 1 := hma.resolve_left h.ne
      rw [h0, mul_zero, ha', sub_self, zero_mul, zero_add, one_mul] at hσy
      rw [← hσy] at hs2
      have h2 : m ^ 2 < 1 := pow_lt_one₀ hm0 h two_ne_zero
      have h5 : X ^ 2 + Z ^ 2 ≤ 16 := by linarith [sq_nonneg Y]
      rw [mul_pow, mul_pow] at hs2
      nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg m)]
    · subst h
      refine hg ?_
      subst h0 hY0
      simpa only [one_mul] using hmem

/-- The values of a cocycle in a half are the differences of a potential, which may be
normalised at any point of the half. -/
theorem exists_halfPotential {k l j : ℤ} {A : Type*} [AddCommGroup A]
    {φ : (TopCat.toSSet.obj (TopCat.of ↥(graphCompl k l j))).obj
      (Opposite.op (SimplexCategory.mk 1)) → A}
    (hφ : φ ∈ SingularCochain.oneCocycles ↥(graphCompl k l j) A) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (b₀ : ↥(graphCompl k l j)) :
    ∃ g : ↥(graphCompl k l j) → A, g b₀ = 0 ∧
      ∀ (a b : ↥(graphCompl k l j)) (δ : Path a b), (∀ t, 0 ≤ σ * (δ t).1.2.1) →
        φ (SingularSimplex.ofPath δ) = g b - g a := by
  classical
  have hq : ((0, 4 * σ, 0) : ℝ × ℝ × ℝ) ∈ graphCompl k l j := by
    refine ⟨⟨?_, ?_, ?_⟩, notMem_graphSet_of_ne_or_neg (Or.inl ?_)⟩
    · norm_num [mul_pow, hσ]
    · norm_num [mul_pow, hσ]
    · norm_num [mul_pow, hσ]
    · intro h
      nlinarith [show 4 * σ = 0 from h]
  let N : Set ↥(graphCompl k l j) := {x | 0 ≤ σ * x.1.2.1}
  have hc : Continuous fun q : unitInterval × N => halfMove σ (q.1 : ℝ) q.2.1.1 := by
    unfold halfMove
    fun_prop
  let K : C(unitInterval × N, ↥(graphCompl k l j)) :=
    ⟨fun q => ⟨halfMove σ (q.1 : ℝ) q.2.1.1, (halfMove_mem hσ q.1.2 q.2.1.2 q.2.2).1⟩,
      hc.subtype_mk _⟩
  have h0 : ∀ x, K (0, x) = ⟨(0, 4 * σ, 0), hq⟩ := fun x => Subtype.ext <| by
    show halfMove σ ((0 : unitInterval) : ℝ) x.1.1 = _
    norm_num [halfMove, sqrt_sixteen, mul_comm]
  have h1 : ∀ x : N, K (1, x) = x := fun x => Subtype.ext <| by
    show halfMove σ ((1 : unitInterval) : ℝ) x.1.1 = _
    norm_num [halfMove]
  let P : ∀ x : N, Path (⟨(0, 4 * σ, 0), hq⟩ : ↥(graphCompl k l j)) x.1 := fun x =>
    { toFun := fun t => K (t, x)
      continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
      source' := h0 x
      target' := h1 x }
  let g : ↥(graphCompl k l j) → A := fun x =>
    if h : x ∈ N then φ (SingularSimplex.ofPath (P ⟨x, h⟩)) else 0
  refine ⟨fun x => g x - g b₀, sub_self _, fun a b δ hδ => ?_⟩
  have ha : a ∈ N := δ.source ▸ hδ 0
  have hb : b ∈ N := δ.target ▸ hδ 1
  have key := SingularCochain.map_ofPath_eq_sub_of_cone hφ K h0 h1 δ hδ (P ⟨a, ha⟩) (P ⟨b, hb⟩)
    (fun t => congrArg (fun y => K (t, y)) (Subtype.ext δ.source.symm))
    (fun t => congrArg (fun y => K (t, y)) (Subtype.ext δ.target.symm))
  rw [key]
  simp only [g, dif_pos ha, dif_pos hb]
  abel

/-! ### Gluing -/

/-- Radial projection from `(c, 0, 0)` to outside the open ball of radius `1` around it. -/
def push (c : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (c + max 1 (Real.sqrt (sqDist c q)) / Real.sqrt (sqDist c q) * (q.1 - c),
    max 1 (Real.sqrt (sqDist c q)) / Real.sqrt (sqDist c q) * q.2.1,
    max 1 (Real.sqrt (sqDist c q)) / Real.sqrt (sqDist c q) * q.2.2)

/-- Radial projection into the closed ball of radius `4`. -/
def shrink (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (4 / max 4 (Real.sqrt (sqDist 0 q))) • q

/-- The radial projection into the ball lands in it, keeps the sign of the second coordinate,
and fixes the ball. -/
theorem shrink_spec (q : ℝ × ℝ × ℝ) :
    sqDist 0 (shrink q) ≤ 16 ∧ (∀ σ : ℝ, 0 ≤ σ * q.2.1 → 0 ≤ σ * (shrink q).2.1) ∧
      (sqDist 0 q ≤ 16 → shrink q = q) := by
  have hm : 0 < max 4 (Real.sqrt (sqDist 0 q)) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk : 0 < 4 / max 4 (Real.sqrt (sqDist 0 q)) := by positivity
  refine ⟨?_, fun σ h => ?_, fun h => ?_⟩
  · have e : sqDist 0 (shrink q) = (4 / max 4 (Real.sqrt (sqDist 0 q))) ^ 2 * sqDist 0 q := by
      simp only [sqDist, shrink, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hm 2)]
    nlinarith [Real.sq_sqrt (sqDist_nonneg 0 q), le_max_right 4 (Real.sqrt (sqDist 0 q)),
      Real.sqrt_nonneg (sqDist 0 q)]
  · simp only [shrink, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    nlinarith
  · have h' : Real.sqrt (sqDist 0 q) ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rw [shrink, max_eq_left h', div_self (by norm_num), one_smul]

/-- The projection from a centre `(c, 0, 0)` of a hole lands outside the hole, stays in the ball
and outside the other hole, keeps the sign of the second coordinate, and fixes the points outside
the hole. -/
theorem push_spec {c : ℝ} (hc : c ^ 2 = 4) {q : ℝ × ℝ × ℝ} (h0 : 0 < sqDist c q)
    (hb : sqDist 0 q ≤ 16) :
    1 ≤ sqDist c (push c q) ∧ sqDist 0 (push c q) ≤ 16 ∧
      (∀ σ : ℝ, 0 ≤ σ * q.2.1 → 0 ≤ σ * (push c q).2.1) ∧
      (1 ≤ sqDist c q → push c q = q) ∧
      (sqDist c q < 1 → 1 ≤ sqDist (-c) (push c q)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt (sqDist c q) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.2 h0
  have hρ2 : ρ ^ 2 = sqDist c q := hρ ▸ Real.sq_sqrt h0.le
  have hfix : 1 ≤ sqDist c q → push c q = q := fun h => by
    have h' : 1 ≤ Real.sqrt (sqDist c q) := Real.one_le_sqrt.2 h
    rw [push, max_eq_right h', div_self (by positivity)]
    simp
  have hsign : ∀ σ : ℝ, 0 ≤ σ * q.2.1 → 0 ≤ σ * (push c q).2.1 := fun σ h => by
    have hk : 0 ≤ max 1 (Real.sqrt (sqDist c q)) / Real.sqrt (sqDist c q) := by positivity
    simp only [push]
    nlinarith
  rcases le_or_gt 1 (sqDist c q) with h | h
  · refine ⟨?_, ?_, hsign, hfix, fun h' => absurd h' h.not_gt⟩ <;> rw [hfix h] <;> assumption
  have hρ1 : ρ < 1 := hρ ▸ (Real.sqrt_lt' one_pos).2 (by simpa using h)
  have he : push c q = (c + (q.1 - c) / ρ, q.2.1 / ρ, q.2.2 / ρ) := by
    rw [push, ← hρ, max_eq_left hρ1.le]
    simp only [one_div]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  have e1 : ((q.1 - c) / ρ) ^ 2 + (q.2.1 / ρ) ^ 2 + (q.2.2 / ρ) ^ 2 = 1 := by
    field_simp
    rw [hρ2]
    rfl
  rw [he]
  simp only [sqDist]
  obtain ⟨u, hu⟩ : ∃ u, u = (q.1 - c) / ρ := ⟨_, rfl⟩
  rw [← hu] at e1 ⊢
  have hu1 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.2.1 / ρ), sq_nonneg (q.2.2 / ρ)]
  have hcu : (c * u) ^ 2 ≤ 4 := by rw [mul_pow, hc]; linarith
  have hcu' : -2 ≤ c * u ∧ c * u ≤ 2 := by constructor <;> nlinarith
  refine ⟨by nlinarith, by nlinarith, fun σ hσ => ?_, fun h' => absurd h' (not_le.2 h),
    fun _ => by nlinarith⟩
  show 0 ≤ σ * (q.2.1 / ρ)
  rw [← mul_div_assoc]
  exact div_nonneg hσ hρ0.le

/-- Near a point of the region there is a continuous projection onto the region which fixes it
and keeps the sign of the second coordinate. -/
theorem exists_projection {p : ℝ × ℝ × ℝ} (hp : p ∈ pantsRegion) :
    ∃ R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∃ W ∈ 𝓝 p, ContinuousOn R W ∧
      (∀ q ∈ W, R q ∈ pantsRegion ∧ ∀ σ : ℝ, 0 ≤ σ * q.2.1 → 0 ≤ σ * (R q).2.1) ∧
      ∀ q ∈ pantsRegion, R q = q := by
  have hsh : Continuous shrink := by
    unfold shrink
    have hm : Continuous fun q : ℝ × ℝ × ℝ => max 4 (Real.sqrt (sqDist 0 q)) :=
      continuous_const.max (Real.continuous_sqrt.comp (continuous_sqDist 0))
    exact ((continuous_const (y := (4 : ℝ))).div hm fun q =>
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne').smul continuous_id
  have hp' := (mem_pantsRegion_iff_sqDist p).1 hp
  let W : Set (ℝ × ℝ × ℝ) := {q | 0 < sqDist (-2) (shrink q)} ∩ {q | 0 < sqDist 2 (shrink q)}
  have hW : IsOpen W := (isOpen_lt continuous_const ((continuous_sqDist _).comp hsh)).inter
    (isOpen_lt continuous_const ((continuous_sqDist _).comp hsh))
  have hpW : p ∈ W := by
    show 0 < sqDist (-2) (shrink p) ∧ 0 < sqDist 2 (shrink p)
    rw [(shrink_spec p).2.2 hp'.1]
    constructor <;> linarith
  have hfirst : ∀ q ∈ W, 0 < sqDist 2 (push (-2) (shrink q)) := by
    rintro q ⟨h1, h2⟩
    have := push_spec (c := -2) (by norm_num) h1 (shrink_spec q).1
    rcases le_or_gt 1 (sqDist (-2) (shrink q)) with h | h
    · rwa [this.2.2.2.1 h]
    · have h5 := this.2.2.2.2 h
      rw [neg_neg] at h5
      linarith
  refine ⟨fun q => push 2 (push (-2) (shrink q)), W, hW.mem_nhds hpW, ?_, fun q hq => ?_,
    fun q hq => ?_⟩
  · have hpush : ∀ c : ℝ, ContinuousOn (push c) {q | 0 < sqDist c q} := fun c => by
      have hk : ContinuousOn
          (fun q => max 1 (Real.sqrt (sqDist c q)) / Real.sqrt (sqDist c q))
          {q | 0 < sqDist c q} :=
        (continuous_const.max (Real.continuous_sqrt.comp (continuous_sqDist c))).continuousOn.div
          (Real.continuous_sqrt.comp (continuous_sqDist c)).continuousOn
          fun q hq => (Real.sqrt_pos.2 hq).ne'
      exact (continuousOn_const.add (hk.mul
        (continuous_fst.sub continuous_const).continuousOn)).prodMk
        ((hk.mul continuous_snd.fst.continuousOn).prodMk
          (hk.mul continuous_snd.snd.continuousOn))
    exact (hpush 2).comp ((hpush (-2)).comp hsh.continuousOn fun q hq => hq.1) hfirst
  · obtain ⟨hb, hsign, -⟩ := shrink_spec q
    obtain ⟨h1, hb1, hs1, -, -⟩ := push_spec (c := -2) (by norm_num) hq.1 hb
    obtain ⟨h2, hb2, hs2, hfix2, hother⟩ := push_spec (c := 2) (by norm_num) (hfirst q hq) hb1
    refine ⟨(mem_pantsRegion_iff_sqDist _).2 ⟨hb2, ?_, h2⟩, fun σ h => hs2 σ (hs1 σ (hsign σ h))⟩
    show 1 ≤ sqDist (-2) (push 2 (push (-2) (shrink q)))
    rcases le_or_gt 1 (sqDist 2 (push (-2) (shrink q))) with h | h
    · rwa [hfix2 h]
    · exact hother h
  · obtain ⟨hb, hl, hr⟩ := (mem_pantsRegion_iff_sqDist q).1 hq
    show push 2 (push (-2) (shrink q)) = q
    rw [(shrink_spec q).2.2 hb, (push_spec (c := -2) (by norm_num) (by linarith) hb).2.2.2.1 hl,
      (push_spec (c := 2) (by norm_num) (by linarith) hb).2.2.2.1 hr]

/-- A function which is a potential in both halves is a potential. -/
theorem map_ofPath_eq_sub_of_halves {k l j : ℤ} {A : Type*} [AddCommGroup A]
    {φ : (TopCat.toSSet.obj (TopCat.of ↥(graphCompl k l j))).obj
      (Opposite.op (SimplexCategory.mk 1)) → A}
    (hφ : φ ∈ SingularCochain.oneCocycles ↥(graphCompl k l j) A)
    (g : ↥(graphCompl k l j) → A)
    (hg : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ (a b : ↥(graphCompl k l j)) (δ : Path a b),
      (∀ t, 0 ≤ σ * (δ t).1.2.1) → φ (SingularSimplex.ofPath δ) = g b - g a)
    {a b : ↥(graphCompl k l j)} (γ : Path a b) :
    φ (SingularSimplex.ofPath γ) = g b - g a := by
  refine SingularCochain.map_ofPath_eq_sub_of_local hφ g (fun p => ?_) γ
  obtain ⟨R, W, hW, hRc, hR, hfix⟩ := exists_projection p.2.1
  have hRp : R p.1 = p.1 := hfix _ p.2.1
  have hopen : R ⁻¹' (graphSet k l j)ᶜ ∈ 𝓝 p.1 :=
    (hRc.continuousAt hW).preimage_mem_nhds
      ((isClosed_graphSet k l j).isOpen_compl.mem_nhds (by rw [hRp]; exact p.2.2))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hW hopen)
  obtain ⟨η, hη, hηε, hside⟩ : ∃ η > (0 : ℝ), η ≤ ε ∧ ∀ q ∈ Metric.ball p.1 η,
      ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 ≤ σ * p.1.2.1 ∧ 0 ≤ σ * q.2.1 := by
    rcases eq_or_ne p.1.2.1 0 with h | h
    · refine ⟨ε, hε, le_rfl, fun q _ => ?_⟩
      rcases le_total 0 q.2.1 with h' | h'
      · exact ⟨1, by norm_num, by simp [h], by simpa using h'⟩
      · exact ⟨-1, by norm_num, by simp [h], by simpa using h'⟩
    · refine ⟨min ε |p.1.2.1|, lt_min hε (abs_pos.2 h), min_le_left _ _, fun q hq => ?_⟩
      have hd : |q.2.1 - p.1.2.1| < |p.1.2.1| := by
        refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (Metric.mem_ball.1 hq) (min_le_right _ _))
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact (norm_fst_le (q - p.1).2).trans (norm_snd_le (q - p.1))
      rcases h.lt_or_gt with h' | h'
      · refine ⟨-1, by norm_num, by linarith, ?_⟩
        rw [abs_of_neg h', abs_lt] at hd
        linarith [hd.2]
      · refine ⟨1, by norm_num, by linarith, ?_⟩
        rw [abs_of_pos h', abs_lt] at hd
        linarith [hd.1]
  let N : Set ↥(graphCompl k l j) := {x | x.1 ∈ Metric.ball p.1 η}
  have hN : N ∈ 𝓝 p :=
    (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hη)
  refine ⟨N, hN, fun a' b' δ hδ => ?_⟩
  have hsegm : ∀ q : unitInterval × N,
      (1 - (q.1 : ℝ)) • p.1 + (q.1 : ℝ) • q.2.1.1 ∈ W ∩ R ⁻¹' (graphSet k l j)ᶜ := fun q =>
    hball (Metric.ball_subset_ball hηε ((convex_ball p.1 η) (Metric.mem_ball_self hη) q.2.2
      (by linarith [q.1.2.2]) q.1.2.1 (by ring)))
  let K : C(unitInterval × N, ↥(graphCompl k l j)) :=
    ⟨fun q => ⟨R ((1 - (q.1 : ℝ)) • p.1 + (q.1 : ℝ) • q.2.1.1),
        ⟨(hR _ (hsegm q).1).1, (hsegm q).2⟩⟩,
      (hRc.comp_continuous (by fun_prop) fun q => (hsegm q).1).subtype_mk _⟩
  have h0 : ∀ x, K (0, x) = p := fun x => Subtype.ext (by simp [K, hRp])
  have h1 : ∀ x : N, K (1, x) = x := fun x => Subtype.ext (by simp [K, hfix _ x.1.2.1])
  let P : ∀ x : N, Path p x.1 := fun x =>
    { toFun := fun t => K (t, x)
      continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
      source' := h0 x
      target' := h1 x }
  have hP : ∀ x : N, φ (SingularSimplex.ofPath (P x)) = g x.1 - g p := fun x => by
    obtain ⟨σ, hσ, hp1, hx1⟩ := hside _ x.2
    refine hg σ hσ _ _ (P x) fun t => ?_
    refine (hR _ (hsegm (t, x)).1).2 σ ?_
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    rw [mul_add, mul_left_comm σ, mul_left_comm σ]
    exact add_nonneg (mul_nonneg (by linarith [t.2.2]) hp1) (mul_nonneg t.2.1 hx1)
  have ha : a' ∈ N := δ.source ▸ hδ 0
  have hb : b' ∈ N := δ.target ▸ hδ 1
  rw [SingularCochain.map_ofPath_eq_sub_of_cone hφ K h0 h1 δ hδ (P ⟨a', ha⟩) (P ⟨b', hb⟩)
    (fun t => congrArg (fun y => K (t, y)) (Subtype.ext δ.source.symm))
    (fun t => congrArg (fun y => K (t, y)) (Subtype.ext δ.target.symm)), hP, hP]
  abel

/-- A path in the complement which lifts a curve of a subset of it. -/
theorem exists_path_of_joinedIn {k l j : ℤ} {S : Set (ℝ × ℝ × ℝ)}
    (hS : S ⊆ graphCompl k l j) {a b : ↥(graphCompl k l j)} (h : JoinedIn S a.1 b.1) :
    ∃ γ : Path a b, ∀ t, (γ t).1 ∈ S :=
  ⟨{ toFun := fun t => ⟨h.somePath t, hS (h.somePath_mem t)⟩
     continuous_toFun := h.somePath.continuous.subtype_mk _
     source' := Subtype.ext h.somePath.source
     target' := Subtype.ext h.somePath.target }, fun t => h.somePath_mem t⟩

/-- **A class on the region without the graph is zero** when it vanishes on the loops of the
circles of radius `1/4` around the three segments of the first axis and, its base points being
of negative height, on the paths of negative height between base points. -/
theorem eq_zero_of_circles_of_south {k l j : ℤ} {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {T : Set ↥(graphCompl k l j)}
    (hT : ∀ x ∈ T, x.1.2.2 < 0)
    (d : relativeCohomology R ↥(graphCompl k l j) A T 1)
    (hcirc : ∀ x₀ ∈ ({-7 / 2, 0, 7 / 2} : Set ℝ), ∀ (x : ↥(graphCompl k l j)) (γ : Path x x),
      (∀ t, (γ t).1.1 = x₀ ∧ (γ t).1.2.1 ^ 2 + (γ t).1.2.2 ^ 2 = (1 / 4) ^ 2) →
        relativeCohomology.evalLoop R A T γ d = 0)
    (hsouth : ∀ (x y : ↥(graphCompl k l j)) (hx : x ∈ T) (hy : y ∈ T) (γ : Path x y),
      (∀ t, (γ t).1.2.2 < 0) → relativeCohomology.evalPath R A T hx hy γ d = 0) :
    d = 0 := by
  classical
  induction d using Submodule.Quotient.induction_on with
  | H φ =>
  have hφ := relativeCocycles_mem_oneCocycles T φ
  have hplane : planeCompl k l j ⊆ graphCompl k l j := fun _ hp => hp.1
  have hbout : ((0, 0, -4) : ℝ × ℝ × ℝ) ∈ graphCompl k l j :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩,
      notMem_graphSet_of_ne_or_neg (Or.inr (by norm_num))⟩
  let b₀ : ↥(graphCompl k l j) := ⟨_, hbout⟩
  obtain ⟨g₁, hg₁0, hg₁⟩ := exists_halfPotential hφ (σ := 1) (by norm_num) b₀
  obtain ⟨g₂, hg₂0, hg₂⟩ := exists_halfPotential hφ (σ := -1) (by norm_num) b₀
  have hD : ∀ a b : ↥(graphCompl k l j), JoinedIn (planeCompl k l j) a.1 b.1 →
      g₁ a - g₂ a = g₁ b - g₂ b := by
    intro a b h
    obtain ⟨γ, hγ⟩ := exists_path_of_joinedIn hplane h
    have h1 := hg₁ a b γ fun t => by rw [(hγ t).2]; simp
    have h2 := hg₂ a b γ fun t => by rw [(hγ t).2]; simp
    rw [← sub_eq_zero] at h1 ⊢
    rw [h2] at h1
    rw [← h1]
    abel
  have hq : ∀ x₀ ∈ ({-7 / 2, 0, 7 / 2} : Set ℝ),
      ∀ hm : ((x₀, 0, 1 / 4) : ℝ × ℝ × ℝ) ∈ graphCompl k l j,
        g₁ ⟨_, hm⟩ = g₂ ⟨_, hm⟩ := by
    intro x₀ hx₀ hm
    have hx₀' : x₀ = -7 / 2 ∨ x₀ = 0 ∨ x₀ = 7 / 2 := by simpa using hx₀
    have hc : ∀ y z : ℝ, y ^ 2 + z ^ 2 = (1 / 4) ^ 2 →
        ((x₀, y, z) : ℝ × ℝ × ℝ) ∈ graphCompl k l j := by
      intro y z h
      refine ⟨?_, ?_⟩
      · rcases hx₀' with rfl | rfl | rfl <;>
          refine ⟨?_, ?_, ?_⟩ <;> norm_num at h ⊢ <;> nlinarith
      · rcases eq_or_ne y 0 with rfl | hy
        · have hz : z = 1 / 4 ∨ z = -(1 / 4) := sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
          rcases hz with rfl | rfl
          · exact notMem_graphSet_of_height (by norm_num) (by norm_num)
          · exact notMem_graphSet_of_ne_or_neg (Or.inr (by norm_num))
        · exact notMem_graphSet_of_ne_or_neg (Or.inl hy)
    have hlow : ((x₀, 0, -(1 / 4)) : ℝ × ℝ × ℝ) ∈ graphCompl k l j := hc _ _ (by norm_num)
    have htrig : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ θ : ℝ,
        (σ * (Real.sin θ / 4)) ^ 2 + (Real.cos θ / 4) ^ 2 = (1 / 4) ^ 2 := fun σ hσ θ => by
      rw [mul_pow, hσ]
      linear_combination (1 / 16 : ℝ) * Real.sin_sq_add_cos_sq θ
    let Γ : ∀ σ : ℝ, σ ^ 2 = 1 → Path (⟨_, hm⟩ : ↥(graphCompl k l j)) ⟨_, hlow⟩ := fun σ hσ =>
      { toFun := fun t => ⟨(x₀, σ * (Real.sin (Real.pi * (t : ℝ)) / 4),
          Real.cos (Real.pi * (t : ℝ)) / 4), hc _ _ (htrig σ hσ _)⟩
        continuous_toFun := (by fun_prop : Continuous fun t : unitInterval =>
          ((x₀, σ * (Real.sin (Real.pi * (t : ℝ)) / 4),
            Real.cos (Real.pi * (t : ℝ)) / 4) : ℝ × ℝ × ℝ)).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp; norm_num) }
    have hside : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1) (t : unitInterval),
        0 ≤ σ * (Γ σ hσ t).1.2.1 := fun σ hσ t => by
      show 0 ≤ σ * (σ * (Real.sin (Real.pi * (t : ℝ)) / 4))
      rw [← mul_assoc, ← sq, hσ, one_mul]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2))
        (by norm_num)
    have hloop := hcirc x₀ hx₀ _ ((Γ 1 (by norm_num)).trans (Γ (-1) (by norm_num)).symm)
      fun t => by
        rw [Path.trans_apply]
        split_ifs <;> exact ⟨rfl, htrig _ (by norm_num) _⟩
    change φ.1 (SingularSimplex.ofPath _) = 0 at hloop
    rw [SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_symm hφ,
      hg₁ _ _ _ (hside 1 (by norm_num)), hg₂ _ _ _ (hside (-1) (by norm_num))] at hloop
    have hlo := hD ⟨_, hlow⟩ b₀
      ((joinedIn_bottom ⟨hlow, rfl⟩ (by norm_num)).mono inter_subset_left)
    rw [hg₁0, hg₂0, sub_zero, sub_eq_zero] at hlo
    rw [hlo, ← sub_eq_zero] at hloop
    have h' : g₂ ⟨_, hm⟩ - g₁ ⟨_, hm⟩ = 0 := by
      rw [← hloop]
      abel
    exact (sub_eq_zero.1 h').symm
  have hzero : ∀ x : ↥(graphCompl k l j), x.1.2.1 = 0 → g₁ x = g₂ x := by
    intro x hx
    rw [← sub_eq_zero]
    rcases joinedIn_of_mem_planeCompl (k := k) (l := l) (j := j) ⟨x.2, hx⟩ with h | ⟨x₀, hx₀, h⟩
    · rw [hD x b₀ h, hg₁0, hg₂0, sub_zero]
    · rw [hD x ⟨_, h.target_mem.1⟩ h, sub_eq_zero]
      exact hq x₀ hx₀ _
  let g : ↥(graphCompl k l j) → A := fun x => if 0 ≤ x.1.2.1 then g₁ x else g₂ x
  have hgpot : ∀ (a b : ↥(graphCompl k l j)) (γ : Path a b),
      φ.1 (SingularSimplex.ofPath γ) = g b - g a := by
    intro a b γ
    refine map_ofPath_eq_sub_of_halves hφ g (fun σ hσ a b δ hδ => ?_) γ
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · have e : ∀ x : ↥(graphCompl k l j), 0 ≤ (1 : ℝ) * x.1.2.1 → g x = g₁ x := fun x hx =>
        if_pos (by simpa using hx)
      rw [hg₁ a b δ hδ, e a (δ.source ▸ hδ 0), e b (δ.target ▸ hδ 1)]
    · have e : ∀ x : ↥(graphCompl k l j), 0 ≤ (-1 : ℝ) * x.1.2.1 → g x = g₂ x := fun x hx => by
        simp only [g]
        split_ifs with h
        · exact hzero x (by linarith)
        · rfl
      rw [hg₂ a b δ hδ, e a (δ.source ▸ hδ 0), e b (δ.target ▸ hδ 1)]
  have hTval : ∀ x y, x ∈ T → y ∈ T → g x = g y := by
    intro x y hx hy
    -- a path of negative height between the two points
    have hj : ∀ z, z ∈ T → ∃ γ : Path z b₀, ∀ t, (γ t).1.2.2 < 0 := by
      intro z hz
      obtain ⟨⟨hb, hl, hr⟩, -⟩ := z.2
      have hneg := hT z hz
      obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (16 - z.1.1 ^ 2 - z.1.2.1 ^ 2) := ⟨_, rfl⟩
      have hn : 0 ≤ 16 - z.1.1 ^ 2 - z.1.2.1 ^ 2 := by nlinarith
      have hs2 : s ^ 2 = 16 - z.1.1 ^ 2 - z.1.2.1 ^ 2 := hs ▸ Real.sq_sqrt hn
      have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 (by nlinarith)
      have hlow : -s ≤ z.1.2.2 := by nlinarith
      have hmem : ∀ q : ℝ × ℝ × ℝ, q ∈ pantsRegion → q.2.2 < 0 →
          q ∈ graphCompl k l j ∩ {q | q.2.2 < 0} := fun q hq hq' =>
        ⟨⟨hq, notMem_graphSet_of_ne_or_neg (Or.inr hq')⟩, hq'⟩
      have s1 : JoinedIn (graphCompl k l j ∩ {q | q.2.2 < 0}) z.1 (z.1.1, z.1.2.1, -s) := by
        refine JoinedIn.ofLine (f := fun t : ℝ => (z.1.1, z.1.2.1, (1 - t) * z.1.2.2 + t * -s))
          (Continuous.continuousOn (by fun_prop)) (by simp) (by simp)
          (image_subset_iff.2 fun t ht => ?_)
        have hle : (1 - t) * z.1.2.2 + t * -s ≤ z.1.2.2 := by nlinarith [ht.1]
        have hge : -s ≤ (1 - t) * z.1.2.2 + t * -s := by nlinarith [ht.2]
        refine hmem _ ⟨?_, ?_, ?_⟩ (lt_of_le_of_lt hle hneg) <;> simp only <;> nlinarith
      have s2 : JoinedIn (graphCompl k l j ∩ {q | q.2.2 < 0}) (z.1.1, z.1.2.1, -s) b₀.1 := by
        refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t) * z.1.1, (1 - t) * z.1.2.1,
            -Real.sqrt (16 - ((1 - t) * z.1.1) ^ 2 - ((1 - t) * z.1.2.1) ^ 2)))
          (Continuous.continuousOn (by fun_prop)) (by simp [← hs]) (by norm_num [b₀, sqrt_sixteen])
          (image_subset_iff.2 fun t ht => ?_)
        have h1 : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
        have hp : 0 < 16 - ((1 - t) * z.1.1) ^ 2 - ((1 - t) * z.1.2.1) ^ 2 := by
          nlinarith [mul_le_of_le_one_left
            (add_nonneg (sq_nonneg z.1.1) (sq_nonneg z.1.2.1)) h1]
        refine hmem _ ⟨?_, ?_, ?_⟩ (neg_neg_of_pos (Real.sqrt_pos.2 hp)) <;>
          simp only [neg_sq, Real.sq_sqrt hp.le]
        · linarith
        · nlinarith
        · nlinarith
      obtain ⟨γ, hγ⟩ := exists_path_of_joinedIn inter_subset_left (s1.trans s2)
      exact ⟨γ, fun t => (hγ t).2⟩
    obtain ⟨γx, hγx⟩ := hj x hx
    obtain ⟨γy, hγy⟩ := hj y hy
    have h := hsouth x y hx hy (γx.trans γy.symm) fun t => by
      rw [Path.trans_apply]
      split_ifs
      · exact hγx _
      · rw [Path.symm_apply]
        exact hγy _
    change φ.1 (SingularSimplex.ofPath _) = 0 at h
    rw [hgpot, sub_eq_zero] at h
    exact h.symm
  refine relativeCohomology.eq_zero_of_evalLoop_of_evalPath T _ (fun x γ => ?_)
    fun x y hx hy γ => ?_
  · change φ.1 (SingularSimplex.ofPath γ) = 0
    rw [hgpot, sub_self]
  · change φ.1 (SingularSimplex.ofPath γ) = 0
    rw [hgpot, hTval x y hx hy, sub_self]

end CGP.Pants

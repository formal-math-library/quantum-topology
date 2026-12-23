import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.CirclePair
import Canon.Lemmas.Bordism.Higher.Cup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed paths of framed circles

Edges of the space of framed one-dimensional bordisms made of one circle at rest, with any
intervals and any rescaling of its framing, and of two circles about opposite points, at rest or
exchanging places by half a turn.  For each of them the facts that a loop of a mapping class
asks for are recorded: the manifold at each time, the gaps between it and the intervals, and the
framing.

## Main definitions

* `HigherBord.restIntervals`, `HigherBord.driftIntervals`: a constant pair of intervals, and
  one whose last interval drifts away.
* `HigherBord.stillCircleEdge w I`: one circle at rest.
* `HigherBord.expWeight`, `HigherBord.expWeightTurned`: two weights exchanged by half a turn.
* `HigherBord.PairMotion`, `HigherBord.PairMotion.edge`: two circles about opposite moving
  points; `HigherBord.swapMotion` exchanges them, `HigherBord.stillMotion` leaves them at rest.
-/

open scoped ContDiff Manifold Simplicial
open CategoryTheory Opposite Bundle

noncomputable section

namespace HigherBord

/-- The constant intervals `[0, 1/4] ≤ [3/4, 1]` over the extended one-simplex. -/
def restIntervals : IntSimplex 1 1 :=
  IntSimplex.constPair 1 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The intervals `[0, 1/4]` and `[3/4 + u, 1 + u]`, the drift `u` growing from `0` at time `0`
to `1` at time `1`. -/
def driftIntervals : IntSimplex 1 1 where
  a j s := if j = 0 then 0 else 3 / 4 + Real.smoothTransition (s.1 1)
  b j s := if j = 0 then 1 / 4 else 1 + Real.smoothTransition (s.1 1)
  smooth_a j := by
    split
    · exact ExtSimplex.isSmooth_const 0
    · exact (ExtSimplex.isSmooth_coord 1).comp_contDiff
        (contDiff_const.add Real.smoothTransition.contDiff)
  smooth_b j := by
    split
    · exact ExtSimplex.isSmooth_const _
    · exact (ExtSimplex.isSmooth_coord 1).comp_contDiff
        (contDiff_const.add Real.smoothTransition.contDiff)
  lt j s := by
    split
    · norm_num
    · linarith
  a_mono i j hij s := by
    have := Real.smoothTransition.nonneg (s.1 1)
    match i, j, hij with
    | 0, 0, _ => rfl
    | 0, 1, _ => simp; linarith
    | 1, 0, h => exact absurd h (by decide)
    | 1, 1, _ => rfl
  b_mono i j hij s := by
    have := Real.smoothTransition.nonneg (s.1 1)
    match i, j, hij with
    | 0, 0, _ => rfl
    | 0, 1, _ => simp; linarith
    | 1, 0, h => exact absurd h (by decide)
    | 1, 1, _ => rfl

/-- The first of the resting intervals ends below the circles. -/
theorem restIntervals_b_zero (s : ExtSimplex 1) : restIntervals.b 0 s < 3 / 8 := by
  show (1 / 4 : ℝ) < 3 / 8
  norm_num

/-- The last of the resting intervals starts above the circles. -/
theorem restIntervals_a_one (s : ExtSimplex 1) : 5 / 8 < restIntervals.a 1 s := by
  show (5 / 8 : ℝ) < 3 / 4
  norm_num

/-- The first of the drifting intervals ends below the circles. -/
theorem driftIntervals_b_zero (s : ExtSimplex 1) : driftIntervals.b 0 s < 3 / 8 := by
  show (if (0 : Fin 2) = 0 then (1 / 4 : ℝ) else 1 + Real.smoothTransition (s.1 1)) < 3 / 8
  norm_num

/-- The last of the drifting intervals starts above the circles. -/
theorem driftIntervals_a_one (s : ExtSimplex 1) : 5 / 8 < driftIntervals.a 1 s := by
  have := Real.smoothTransition.nonneg (s.1 1)
  show 5 / 8 < (if (1 : Fin 2) = 0 then (0 : ℝ) else 3 / 4 + Real.smoothTransition (s.1 1))
  rw [if_neg (by decide)]
  linarith

/-- The height of an embedded circle lies between `3/8` and `5/8`. -/
theorem circleAt_height (a b : ℝ) (y : UnitCircle) :
    3 / 8 ≤ (circleAt a b y).2 0 ∧ (circleAt a b y).2 0 ≤ 5 / 8 := by
  rw [circleAt_apply]
  exact circleSet_height (circleEmbedding_mem y)

/-- Every point of a circle at given centre carries the triple with the zero vector. -/
theorem circleTriple_zero (w : CircleWeight) (a b : ℝ) (y : UnitCircle) {l : ℕ}
    (s : ExtSimplex l) :
    CircleTriple w a b
      (((Total.toInf ((circleAt a b y).1, (circleAt a b y).2, s),
        ((0 : ℕ → ℝ), (0 : Fin 1 → ℝ))), (⟨PUnit.unit, (0 : EuclideanSpace ℝ (Fin 1))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))))) := by
  obtain ⟨h1, h2, h3, -⟩ := circleTriple_circleAt w a b y 0 s
  exact ⟨h1, h2, h3, by simp, fun i _ => rfl, by simp⟩

/-! ### One circle at rest -/

/-- The path that stays at the origin. -/
def restPath : CirclePath :=
  ⟨fun _ => 0, fun _ => 0, contDiff_const, contDiff_const, fun _ => by norm_num,
    fun _ => by norm_num⟩

/-- A single path stays apart from itself. -/
theorem circlesApart_unit : CirclesApart fun _ : Unit => restPath :=
  fun _ _ h => absurd (Subsingleton.elim _ _) h

/-- One circle about the origin at rest, with the framing rescaled by `w`, over given
intervals. -/
def stillCircleEdge (w : CircleWeight) (I : IntSimplex 1 1) (h0 : ∀ s, I.b 0 s < 3 / 8)
    (h1 : ∀ s, 5 / 8 < I.a 1 s) :=
  circlesEdge (fun _ : Unit => restPath) w I h0 h1 circlesApart_unit

section Still

variable (w : CircleWeight) {I : IntSimplex 1 1} {h0 : ∀ s, I.b 0 s < 3 / 8}
  {h1 : ∀ s, 5 / 8 < I.a 1 s}

/-- The circle at rest with the constant intervals has equal faces. -/
theorem stillCircleEdge_δ_eq :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)).δ 1
        (stillCircleEdge w restIntervals restIntervals_b_zero restIntervals_a_one) =
      (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)).δ 0
        (stillCircleEdge w restIntervals restIntervals_b_zero restIntervals_a_one) :=
  circlesEdge_δ_eq (fun _ => ⟨rfl, rfl⟩) (Equiv.refl _) fun _ => ⟨rfl, rfl⟩

/-- The manifold of the circle at rest, at every time, is the embedded circle. -/
theorem support_stillCircleEdge (f : ℝ → UnitCircle → UnitCircle)
    (hf : ∀ t, Function.Surjective (f t)) :
    GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) ((stillCircleEdge w I h0 h1).1.2 0) =
      Set.range (fun q : ExtSimplex 1 × UnitCircle =>
        Total.toInf ((circleAt 0 0 (f (q.1.1 1) q.2)).1,
          (circleAt 0 0 (f (q.1.1 1) q.2)).2, q.1)) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨-, hc, hb, hp, -⟩ := (mem_circlesEdge_iff z).1 hz
    obtain ⟨y, e1, e2⟩ := exists_circleAt_eq hc hb hp
    obtain ⟨x, hx⟩ := hf (z.1.1.2.2.1 1) y
    refine ⟨(z.1.1.2.2, x), ?_⟩
    show Total.toInf ((circleAt 0 0 (f (z.1.1.2.2.1 1) x)).1,
      (circleAt 0 0 (f (z.1.1.2.2.1 1) x)).2, z.1.1.2.2) = z.1.1
    rw [hx]
    exact Prod.ext e1 (Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact e2) rfl)
  · rintro ⟨⟨s, x⟩, rfl⟩
    exact ⟨_, (mem_circlesEdge_iff _).2 ⟨(), circleTriple_zero w 0 0 _ s⟩, rfl⟩

/-- The circle at rest lies strictly between its two intervals. -/
theorem stillCircleEdge_gap (s : ExtSimplex 1) (y : UnitCircle) (i : Fin 1) :
    ((stillCircleEdge w I h0 h1).1.1 i).b 0 s < (circleAt 0 0 y).2 i ∧
      (circleAt 0 0 y).2 i < ((stillCircleEdge w I h0 h1).1.1 i).a (Fin.last _) s := by
  obtain ⟨e1, e2⟩ := circleAt_height 0 0 y
  rw [Fin.fin_one_eq_zero i]
  exact ⟨lt_of_lt_of_le (h0 s) e1, lt_of_le_of_lt e2 (h1 s)⟩

end Still

/-! ### Two weights exchanged by half a turn -/

/-- The weight `exp p` at the position `(p, q)` relative to the centre. -/
def expWeight : CircleWeight :=
  ⟨fun q => Real.exp q.1, Real.continuous_exp.comp continuous_fst, fun _ => Real.exp_ne_zero _⟩

/-- The weight `exp (-p)`: the weight `exp p` turned by half a turn. -/
def expWeightTurned : CircleWeight :=
  ⟨fun q => Real.exp (-q.1), Real.continuous_exp.comp continuous_fst.neg,
    fun _ => Real.exp_ne_zero _⟩

/-! ### Two circles about opposite points -/

/-- A motion of two circles about opposite points `(g t, h t)` and `(-g t, -h t)`, which do
not meet. -/
structure PairMotion where
  /-- The first coordinate of the first centre. -/
  g : ℝ → ℝ
  /-- The second coordinate of the first centre. -/
  h : ℝ → ℝ
  contDiff_g : ContDiff ℝ ∞ g
  contDiff_h : ContDiff ℝ ∞ h
  abs_g_le : ∀ t, |g t| ≤ 1
  abs_h_le : ∀ t, |h t| ≤ 1
  apart : ∀ t, h t = 0 → 1 / 8 < |g t|

/-- The exchange of two circles by half a turn about the point between their centres. -/
def swapMotion : PairMotion where
  g t := Real.cos (Real.pi * t) / 4
  h t := Real.sin (Real.pi * t) / 4
  contDiff_g := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 4
  contDiff_h := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 4
  abs_g_le t := by
    have := abs_le.1 (Real.abs_cos_le_one (Real.pi * t))
    rw [abs_le]
    constructor <;> linarith
  abs_h_le t := by
    have := abs_le.1 (Real.abs_sin_le_one (Real.pi * t))
    rw [abs_le]
    constructor <;> linarith
  apart t ht := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
    have h2 : Real.sin (Real.pi * t) = 0 := by linarith
    rw [h2] at h1
    rcases abs_cases (Real.cos (Real.pi * t) / 4) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
      nlinarith

/-- Two circles at rest, about `(1/4, 0)` and `(-1/4, 0)`. -/
def stillMotion : PairMotion where
  g _ := 1 / 4
  h _ := 0
  contDiff_g := contDiff_const
  contDiff_h := contDiff_const
  abs_g_le _ := by norm_num
  abs_h_le _ := by norm_num
  apart _ _ := by norm_num

namespace PairMotion

variable (μ : PairMotion)

/-- The path of the centre of either circle. -/
def path (β : Bool) : CirclePath where
  fst t := (if β then 1 else -1) * μ.g t
  snd t := (if β then 1 else -1) * μ.h t
  contDiff_fst := contDiff_const.mul μ.contDiff_g
  contDiff_snd := contDiff_const.mul μ.contDiff_h
  abs_fst_le t := by cases β <;> simpa using μ.abs_g_le t
  abs_snd_le t := by cases β <;> simpa using μ.abs_h_le t

/-- The two paths stay apart. -/
theorem circlesApart : CirclesApart μ.path := by
  intro β β' hne t ht
  cases β <;> cases β' <;> simp [path] at hne ht ⊢
  · have := μ.apart t (by linarith)
    rcases abs_cases (μ.g t) with ⟨e, h⟩ | ⟨e, h⟩ <;>
      rcases abs_cases (-μ.g t - μ.g t) with ⟨e', h'⟩ | ⟨e', h'⟩ <;> linarith
  · have := μ.apart t (by linarith)
    rcases abs_cases (μ.g t) with ⟨e, h⟩ | ⟨e, h⟩ <;>
      rcases abs_cases (μ.g t + μ.g t) with ⟨e', h'⟩ | ⟨e', h'⟩ <;> linarith

/-- The edge of two moving circles, with the framings by the rotation velocities and resting
intervals. -/
def edge :=
  circlesEdge μ.path CircleWeight.one restIntervals restIntervals_b_zero restIntervals_a_one
    μ.circlesApart

/-- The embedding of two circles at a time. -/
def map (t : ℝ) : CirclePair → (Fin 2 → ℝ) × (Fin 1 → ℝ) := circlePairMap μ.g μ.h t

/-- The embeddings are smooth in time and point together. -/
theorem contMDiff_map :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) ∞
      (fun q : ℝ × CirclePair => μ.map q.1 q.2) :=
  contMDiff_circlePairMap μ.contDiff_g μ.contDiff_h

/-- The embeddings have injective differentials. -/
theorem injective_mfderiv_map (t : ℝ) (x : CirclePair) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (μ.map t) x) :=
  injective_mfderiv_circlePairMap μ.contDiff_g μ.contDiff_h t x

/-- The embeddings are injective. -/
theorem injective_map (t : ℝ) : Function.Injective (μ.map t) := by
  intro x y e
  have key : ∀ p q : UnitCircle,
      circleAt (1 * μ.g t) (1 * μ.h t) p ≠ circleAt (-1 * μ.g t) (-1 * μ.h t) q := by
    intro p q e
    rw [circleAt_apply, circleAt_apply] at e
    have e0 : 1 * μ.g t + (circleEmbedding p).1 0 = -1 * μ.g t + (circleEmbedding q).1 0 :=
      congrFun (congrArg Prod.fst e) 0
    have e1 : 1 * μ.h t = -1 * μ.h t := congrFun (congrArg Prod.fst e) 1
    have hp : |(circleEmbedding p).1 0| ≤ 1 / 8 := abs_circleRel_fst_le p
    have hq : |(circleEmbedding q).1 0| ≤ 1 / 8 := abs_circleRel_fst_le q
    have h := μ.apart t (by linarith)
    rcases abs_cases (μ.g t) with ⟨c, h'⟩ | ⟨c, h'⟩ <;>
      linarith [abs_le.1 hp, abs_le.1 hq]
  match x, y, e with
  | .inl p, .inl q, e => exact congrArg Sum.inl (injective_circleAt _ _ e)
  | .inr p, .inr q, e => exact congrArg Sum.inr (injective_circleAt _ _ e)
  | .inl p, .inr q, e => exact absurd e (key p q)
  | .inr p, .inl q, e => exact absurd e.symm (key q p)

/-- The centre of the circle of a component, by the path of that component. -/
theorem path_circlePairSign (x : CirclePair) :
    ∃ β, ∀ t, (μ.path β).fst t = circlePairSign x * μ.g t ∧
      (μ.path β).snd t = circlePairSign x * μ.h t := by
  cases x
  · exact ⟨true, fun t => ⟨rfl, rfl⟩⟩
  · exact ⟨false, fun t => ⟨rfl, rfl⟩⟩

/-- The manifold of the edge at each time is the image of the embedding of that time. -/
theorem support_edge :
    GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (μ.edge.1.2 0) =
      Set.range (fun q : ExtSimplex 1 × CirclePair =>
        Total.toInf ((μ.map (q.1.1 1) q.2).1, (μ.map (q.1.1 1) q.2).2, q.1)) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨β, hc, hb, hp, -⟩ := (mem_circlesEdge_iff z).1 hz
    obtain ⟨y, e1, e2⟩ := exists_circleAt_eq hc hb hp
    refine ⟨(z.1.1.2.2, if β then Sum.inl y else Sum.inr y),
      Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl)⟩
    · cases β <;> exact e1
    · rw [Fin.fin_one_eq_zero i]
      cases β <;> exact e2
  · rintro ⟨⟨s, x⟩, rfl⟩
    obtain ⟨β, hβ⟩ := μ.path_circlePairSign x
    obtain ⟨h1, h2⟩ := hβ (s.1 1)
    refine ⟨((Total.toInf ((μ.map (s.1 1) x).1, (μ.map (s.1 1) x).2, s),
        ((0 : ℕ → ℝ), (0 : Fin 1 → ℝ))), ⟨PUnit.unit, (0 : EuclideanSpace ℝ (Fin 1))⟩),
      (mem_circlesEdge_iff _).2 ⟨β, ?_⟩, rfl⟩
    show CircleTriple _ ((μ.path β).fst (s.1 1)) ((μ.path β).snd (s.1 1)) _
    rw [h1, h2]
    exact circleTriple_zero _ _ _ (circlePairPoint x) s

/-- The circles lie strictly between the intervals. -/
theorem edge_gap (s : ExtSimplex 1) (t : ℝ) (x : CirclePair) (i : Fin 1) :
    (μ.edge.1.1 i).b 0 s < (μ.map t x).2 i ∧
      (μ.map t x).2 i < (μ.edge.1.1 i).a (Fin.last _) s := by
  obtain ⟨e1, e2⟩ := circleAt_height (circlePairSign x * μ.g t) (circlePairSign x * μ.h t)
    (circlePairPoint x)
  rw [Fin.fin_one_eq_zero i]
  exact ⟨lt_of_lt_of_le (restIntervals_b_zero s) e1,
    lt_of_le_of_lt e2 (restIntervals_a_one s)⟩

/-- The edge frames the embedded circles by their rotation velocities. -/
theorem mem_edge (s : ExtSimplex 1) (x : CirclePair) (v : EuclideanSpace ℝ (Fin 1)) :
    ((Total.toInf ((μ.map (s.1 1) x).1, (μ.map (s.1 1) x).2, s),
        (extendZero 2 (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (μ.map (s.1 1)) x
            (circlePairFraming CircleWeight.one x v)).1,
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (μ.map (s.1 1)) x
            (circlePairFraming CircleWeight.one x v)).2)),
        (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ μ.edge.1.2 0 := by
  obtain ⟨β, hβ⟩ := μ.path_circlePairSign x
  refine (mem_circlesEdge_iff _).2 ⟨β, ?_⟩
  rw [(hβ _).1, (hβ _).2]
  show CircleTriple _ (circlePairSign x * μ.g (s.1 1)) (circlePairSign x * μ.h (s.1 1))
    ((Total.toInf ((μ.map (s.1 1) x).1, (μ.map (s.1 1) x).2, s), _), _)
  rw [show mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (μ.map (s.1 1)) x
      (circlePairFraming CircleWeight.one x v) = _ from
    mfderiv_circlePairMap μ.contDiff_g μ.contDiff_h (s.1 1) x _]
  cases x <;> exact circleTriple_circleAt CircleWeight.one _ _ _ v s

end PairMotion

/-- Two circles at rest make an edge with equal faces. -/
theorem stillMotion_δ_eq :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)).δ 1
        stillMotion.edge =
      (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)).δ 0
        stillMotion.edge :=
  circlesEdge_δ_eq (fun _ => ⟨rfl, rfl⟩) (Equiv.refl _) fun _ => ⟨rfl, rfl⟩

/-- Exchanging two circles makes an edge with equal faces. -/
theorem swapMotion_δ_eq :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)).δ 1
        swapMotion.edge =
      (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)).δ 0
        swapMotion.edge := by
  refine circlesEdge_δ_eq (fun _ => ⟨rfl, rfl⟩) (Equiv.swap true false) fun β => ?_
  cases β <;> simp [PairMotion.path, swapMotion] <;> norm_num

/-- The two circles at time `1` of the exchange are those at time `0`, exchanged. -/
theorem swapMotion_map_one (x : CirclePair) : swapMotion.map 1 x = swapMotion.map 0 x.swap := by
  cases x <;> simp [PairMotion.map, circlePairMap, circlePairSign, circlePairPoint, swapMotion] <;>
    norm_num

/-- At time `0` the exchange starts at the two circles at rest. -/
theorem swapMotion_map_zero : swapMotion.map 0 = stillMotion.map 0 := by
  funext x
  simp [PairMotion.map, circlePairMap, swapMotion, stillMotion]

end HigherBord

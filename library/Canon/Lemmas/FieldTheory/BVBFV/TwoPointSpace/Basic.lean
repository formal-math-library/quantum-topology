/-
The compactified configuration space of two points of a manifold with boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.Manifold.CornerGluing

/-!
# The two-point space of a manifold with boundary

For a manifold `M` with boundary the compactified space `C₂(M)` of pairs of distinct points is a
manifold with corners: the product `M × M` blown up along the pairs `(x, x)` of points `x` of the
boundary, and then along the diagonal.  It is glued here from the standard coordinates of these
blow-ups.

In a chart with values in the half space two points are `h + z₀ e₀` and `h + z₁ e₀ + z'`, where `h`
lies in the boundary hyperplane.  The first blow-up writes the vector `z = (z₀, z₁, z')` as a
multiple `t ≥ 0` of a vector with one entry `±1`.  The second writes the difference of the points,
relative to the distance `t` of the first point from the boundary, as a multiple `r ≥ 0` of such a
vector.

If `M` is compact, the space is compact and Hausdorff (`BVBFV.TwoPointSpace.compactSpace`,
`BVBFV.TwoPointSpace.t2Space`), and the pairs of distinct points are dense in it
(`BVBFV.TwoPointSpace.dense_blowDown_preimage`).  For `M` in a Euclidean half space it is the
closure of the set of these pairs, each with the direction between its points and the relative
height of the first (`BVBFV.TwoPointSpace.exists_isClosedEmbedding_range_eq_closure`).

## Main definitions

* `BVBFV.TwoPointPiece`: the kinds of coordinates.
* `BVBFV.TwoPointSpace n M`: the two-point space, with its structure of a manifold with corners.
* `BVBFV.TwoPointSpace.blowDown`: the map to the pairs of points.

## Main results

* `BVBFV.TwoPointSpace.contMDiff_blowDown`: this map is smooth.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace BVBFV

universe u

instance {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [T2Space H] [T2Space H'] :
    T2Space (ModelProd H H') := inferInstanceAs (T2Space (H × H'))

instance {m : ℕ} : T2Space (EuclideanQuadrant m) :=
  inferInstanceAs (T2Space { x : EuclideanSpace ℝ (Fin m) // ∀ i : Fin m, 0 ≤ x i })

/-- The vector space of the coordinates of a two-point space: a point `h` of the boundary hyperplane
and `n + 2` numbers. -/
abbrev PairCoordinates (n : ℕ) : Type := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 2))

/-- The model space of two-point spaces: the last `n + 2` coordinates are not negative. -/
abbrev TwoPointModel (n : ℕ) : Type :=
  ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanQuadrant (n + 2))

/-- The model with corners of two-point spaces. -/
abbrev twoPointModel (n : ℕ) : ModelWithCorners ℝ (PairCoordinates n) (TwoPointModel n) :=
  (𝓡 n).prod (modelWithCornersEuclideanQuadrant (n + 2))

/-- The model space of pairs of points. -/
abbrev HalfSpacePair (n : ℕ) : Type :=
  ModelProd (EuclideanHalfSpace (n + 1)) (EuclideanHalfSpace (n + 1))

variable {n : ℕ}

/-- The first blow-up.  The vector `z = (z₀, z₁, z')` has `k`-th entry `ε` and its other entries are
coordinates, shifted by `c` in `z'`; the `k`-th coordinate is the scale `t`.  The two points are
`h + t z₀ e₀` and `h + t (z₁ e₀ + z')`. -/
def cornerPair (k : Fin (n + 2)) (ε : ℤˣ) (c : ℝ) (x : PairCoordinates n) : NearbyPair n :=
  let z : Fin (n + 2) → ℝ :=
    Function.update (fun j => x.2 j - if 1 < j.1 then c else 0) k (ε : ℤ)
  (x.1, x.2 k, z 0 • EuclideanSpace.single 0 1, 1,
    WithLp.toLp 2 (Fin.cons (z 1 - z 0) fun j => z j.succ.succ))

/-- The second blow-up.  The vector `w` has `l`-th entry `ε` and its other entries are coordinates
shifted by `c`; the remaining coordinates are the scales `t` and `r`.  The two points are
`h + t e₀` and `h + t (e₀ + r w)`. -/
def diagonalPair (l : Fin (n + 1)) (ε : ℤˣ) (c : ℝ) (x : PairCoordinates n) : NearbyPair n :=
  (x.1, x.2 0, EuclideanSpace.single 0 1, x.2 l.succ,
    WithLp.toLp 2 (Function.update (fun j => x.2 j.succ - c) l (ε : ℤ)))

theorem contDiff_cornerPair (k : Fin (n + 2)) (ε : ℤˣ) (c : ℝ) :
    ContDiff ℝ ∞ (cornerPair k ε c) := by
  have hz : ∀ j : Fin (n + 2), ContDiff ℝ ∞ fun x : PairCoordinates n =>
      Function.update (fun j => x.2 j - if 1 < j.1 then c else 0) k ((ε : ℤ) : ℝ) j := by
    intro j
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hj]
      fun_prop
  refine contDiff_fst.prodMk (ContDiff.prodMk (by fun_prop) (ContDiff.prodMk
    ((hz 0).smul contDiff_const) (contDiff_const.prodMk (contDiff_euclidean.2 fun j => ?_))))
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (hz 1).sub (hz 0)
  · exact hz j.succ.succ

theorem contDiff_diagonalPair (l : Fin (n + 1)) (ε : ℤˣ) (c : ℝ) :
    ContDiff ℝ ∞ (diagonalPair l ε c) := by
  refine contDiff_fst.prodMk (ContDiff.prodMk (by fun_prop) (contDiff_const.prodMk
    (ContDiff.prodMk (by fun_prop) (contDiff_euclidean.2 fun j => ?_))))
  by_cases hj : j = l
  · subst hj
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne hj]
    fun_prop

/-- The kinds of coordinates of the two-point space of `M`.  A number `c` shifts those coordinates
that may have either sign. -/
inductive TwoPointPiece (M : Type u) (n : ℕ) : Type u
  /-- Distinct points, the first in the chart at `x₀` and the second in the chart at `y₀`. -/
  | apart (x₀ y₀ : M) (c : ℝ)
  /-- Points of the chart at `x₀` in the coordinates of the first blow-up. -/
  | boundary (x₀ : M) (k : Fin (n + 2)) (ε : ℤˣ) (c : ℝ)
  /-- Points of the chart at `x₀` in the coordinates of the second blow-up. -/
  | diagonal (x₀ : M) (l : Fin (n + 1)) (ε : ℤˣ) (c : ℝ)

namespace TwoPointPiece

variable {M : Type u}

/-- The points at which the charts of the first and of the second point are taken. -/
def center : TwoPointPiece M n → M × M
  | apart x₀ y₀ _ => (x₀, y₀)
  | boundary x₀ _ _ _ => (x₀, x₀)
  | diagonal x₀ _ _ _ => (x₀, x₀)

/-- The two points in these charts. -/
def coords : TwoPointPiece M n → PairCoordinates n →
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))
  | apart _ _ c, x => (WithLp.toLp 2 (Fin.cons (x.2 0) x.1),
      WithLp.toLp 2 (Fin.cons (x.2 1) fun j => x.2 j.succ.succ - c))
  | boundary _ k ε c, x => nearbyPairMap (cornerPair k ε c x)
  | diagonal _ l ε c, x => nearbyPairMap (diagonalPair l ε c x)

theorem contDiff_coords (i : TwoPointPiece M n) : ContDiff ℝ ∞ i.coords := by
  cases i with
  | apart x₀ y₀ c =>
    refine ContDiff.prodMk (contDiff_euclidean.2 fun j => ?_) (contDiff_euclidean.2 fun j => ?_)
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        fun_prop
      · simp only [Fin.cons_succ]
        fun_prop
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        fun_prop
      · simp only [Fin.cons_succ]
        fun_prop
  | boundary x₀ k ε c => exact contDiff_nearbyPairMap.comp (contDiff_cornerPair k ε c)
  | diagonal x₀ l ε c => exact contDiff_nearbyPairMap.comp (contDiff_diagonalPair l ε c)

/-- The coordinates that may vanish. -/
def active : TwoPointPiece M n → Set (Fin (n + 2))
  | apart _ _ _ => {0, 1}
  | boundary _ k _ _ => {0, 1, k}
  | diagonal _ l _ _ => {0, l.succ}

/-- The two points as points of the half space. -/
def halfSpacePair (i : TwoPointPiece M n) (x : TwoPointModel n) : HalfSpacePair n :=
  ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).symm (i.coords (twoPointModel n x))

theorem continuous_halfSpacePair (i : TwoPointPiece M n) : Continuous i.halfSpacePair :=
  (ModelWithCorners.continuous_symm _).comp
    (i.contDiff_coords.continuous.comp (twoPointModel n).continuous)

variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The chart of the pairs of points. -/
def pairChart (i : TwoPointPiece M n) : OpenPartialHomeomorph (M × M) (HalfSpacePair n) :=
  chartAt (HalfSpacePair n) i.center

/-- The two points of `M`. -/
def pair (i : TwoPointPiece M n) (x : TwoPointModel n) : M × M :=
  i.pairChart.symm (i.halfSpacePair x)

/-- The conditions on the coordinates.  In the first blow-up the points are not yet equal, and `z₀`,
`z₁` are not negative; in the second the second point is not on the boundary. -/
def allowed : TwoPointPiece M n → Set (TwoPointModel n)
  | apart x₀ y₀ c => {x | ((apart x₀ y₀ c).pair x).1 ≠ ((apart x₀ y₀ c).pair x).2}
  | boundary _ k ε c => {x | (1 < k.1 ∨ ε = 1) ∧
      (cornerPair k ε c (twoPointModel n x)).2.2.2.2 ≠ 0}
  | diagonal _ l ε c => {x | 0 < ((diagonalPair l ε c (twoPointModel n x)).2.2.1 +
      (diagonalPair l ε c (twoPointModel n x)).2.2.2.1 •
        (diagonalPair l ε c (twoPointModel n x)).2.2.2.2) 0}

/-- The coordinates of the points of the two-point space seen by a piece. -/
def domain (i : TwoPointPiece M n) : Set (TwoPointModel n) :=
  {x | (∀ j ∉ i.active, 0 < x.2.1 j) ∧ i.halfSpacePair x ∈ i.pairChart.target ∧ x ∈ i.allowed}

theorem isOpen_domain [T2Space M] (i : TwoPointPiece M n) : IsOpen i.domain := by
  have h1 : IsOpen {x : TwoPointModel n | ∀ j ∉ i.active, 0 < x.2.1 j} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
    refine isOpen_lt continuous_const ?_
    exact (EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have h2 : IsOpen {x : TwoPointModel n | i.halfSpacePair x ∈ i.pairChart.target} :=
    i.pairChart.open_target.preimage i.continuous_halfSpacePair
  refine h1.inter ?_
  cases i with
  | apart x₀ y₀ c =>
    exact ((apart x₀ y₀ c).pairChart.isOpen_inter_preimage_symm
      (isOpen_ne_fun continuous_fst continuous_snd)).preimage (continuous_halfSpacePair _)
  | boundary x₀ k ε c =>
    refine h2.inter (isOpen_const.and (isOpen_ne_fun ?_ continuous_const))
    exact (contDiff_cornerPair k ε c).continuous.snd.snd.snd.snd.comp (twoPointModel n).continuous
  | diagonal x₀ l ε c =>
    have h := (contDiff_diagonalPair l ε c).continuous.comp (twoPointModel n).continuous
    exact h2.inter (isOpen_lt continuous_const ((EuclideanSpace.proj
      (0 : Fin (n + 1))).continuous.comp (h.snd.snd.fst.add
        (h.snd.snd.snd.fst.smul h.snd.snd.snd.snd))))

/-- The coordinates of a piece that stand for pairs of distinct points. -/
def core (i : TwoPointPiece M n) : Set (TwoPointModel n) :=
  {x ∈ i.domain | (i.pair x).1 ≠ (i.pair x).2}

theorem cornerPair_mem_nearbyScales {x₀ : M} {k : Fin (n + 2)} {ε : ℤˣ} {c : ℝ}
    {x : TwoPointModel n} (hx : x ∈ (boundary x₀ k ε c : TwoPointPiece M n).domain) :
    cornerPair k ε c (twoPointModel n x) ∈ nearbyScales n := by
  obtain ⟨-, -, hε, hw⟩ := hx
  have hz : ∀ j : Fin (n + 2), j.1 ≤ 1 → 0 ≤ Function.update
      (fun j => x.2.1 j - if 1 < j.1 then c else 0) k ((ε : ℤ) : ℝ) j := by
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      simp [hε.resolve_left hj.not_gt]
    · rw [Function.update_of_ne hjk, if_neg hj.not_gt, sub_zero]
      exact x.2.2 j
  have e (a : ℝ) : (a • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = a := by simp
  refine ⟨x.2.2 k, zero_le_one, hw, (hz 0 (by simp)).trans_eq (e _).symm,
    (hz 1 (by simp)).trans_eq ?_, Or.inr one_pos⟩
  exact ((congrArg₂ (· + ·) (e _) (one_mul _)).trans (add_sub_cancel _ _)).symm

theorem diagonalPair_mem_nearbyScales {x₀ : M} {l : Fin (n + 1)} {ε : ℤˣ} {c : ℝ}
    {x : TwoPointModel n} (hx : x ∈ (diagonal x₀ l ε c : TwoPointPiece M n).domain) :
    diagonalPair l ε c (twoPointModel n x) ∈ nearbyScales n := by
  obtain ⟨-, -, h⟩ := hx
  refine ⟨x.2.2 0, x.2.2 l.succ, fun h0 => ?_, ?_, h.le, Or.inl ?_⟩
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v l) h0
    simp [diagonalPair] at this
  · simp [diagonalPair]
  · simp [diagonalPair]

theorem coords_mem_range {i : TwoPointPiece M n} {x : TwoPointModel n} (hx : x ∈ i.domain) :
    i.coords (twoPointModel n x) ∈ range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) := by
  rw [ModelWithCorners.range_prod]
  cases i with
  | apart x₀ y₀ c =>
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ⟨x.2.2 0, x.2.2 1⟩
  | boundary x₀ k ε c => exact nearbyPairMap_mem_range (cornerPair_mem_nearbyScales hx)
  | diagonal x₀ l ε c => exact nearbyPairMap_mem_range (diagonalPair_mem_nearbyScales hx)

theorem apply_halfSpacePair {i : TwoPointPiece M n} {x : TwoPointModel n} (hx : x ∈ i.domain) :
    (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)) (i.halfSpacePair x) = i.coords (twoPointModel n x) :=
  ModelWithCorners.right_inv _ (coords_mem_range hx)

/-- Two points of one chart differ if their coordinates do. -/
theorem pair_fst_ne_snd_iff {i : TwoPointPiece M n} (hi : i.center.1 = i.center.2)
    {x : TwoPointModel n} (hx : x ∈ i.domain) : (i.pair x).1 ≠ (i.pair x).2 ↔
      (i.coords (twoPointModel n x)).1 ≠ (i.coords (twoPointModel n x)).2 := by
  have ht : i.halfSpacePair x ∈ ((chartAt (EuclideanHalfSpace (n + 1)) i.center.1).prod
      (chartAt (EuclideanHalfSpace (n + 1)) i.center.2)).target := hx.2.1
  have hp : i.pair x =
      ((chartAt (EuclideanHalfSpace (n + 1)) i.center.1).symm (i.halfSpacePair x).1,
        (chartAt (EuclideanHalfSpace (n + 1)) i.center.2).symm (i.halfSpacePair x).2) := rfl
  rw [OpenPartialHomeomorph.prod_target, ← hi] at ht
  rw [hp, ← hi, ← apply_halfSpacePair hx]
  exact (((chartAt _ i.center.1).symm.injOn.eq_iff ht.1 ht.2).trans
    (𝓡∂ (n + 1)).injective.eq_iff.symm).not

theorem nearbyPairMap_fst_eq_snd_iff {c : NearbyPair n} (hw : c.2.2.2.2 ≠ 0) :
    (nearbyPairMap c).1 = (nearbyPairMap c).2 ↔ c.2.1 * c.2.2.2.1 = 0 := by
  rw [nearbyPairMap_sub, add_eq_left, smul_eq_zero, neg_eq_zero, or_iff_left hw]

/-- In the coordinates of the first blow-up the points are equal where the scale vanishes. -/
theorem boundary_pair_ne_iff {x₀ : M} {k : Fin (n + 2)} {ε : ℤˣ} {c : ℝ} {x : TwoPointModel n}
    (hx : x ∈ (boundary x₀ k ε c : TwoPointPiece M n).domain) :
    ((boundary x₀ k ε c).pair x).1 ≠ ((boundary x₀ k ε c).pair x).2 ↔ x.2.1 k ≠ 0 :=
  (pair_fst_ne_snd_iff rfl hx).trans ((nearbyPairMap_fst_eq_snd_iff hx.2.2.2).trans
    (by rw [show (cornerPair k ε c (twoPointModel n x)).2.2.2.1 = 1 from rfl, mul_one]; rfl)).not

/-- In the coordinates of the second blow-up the points are equal where a scale vanishes. -/
theorem diagonal_pair_ne_iff {x₀ : M} {l : Fin (n + 1)} {ε : ℤˣ} {c : ℝ} {x : TwoPointModel n}
    (hx : x ∈ (diagonal x₀ l ε c : TwoPointPiece M n).domain) :
    ((diagonal x₀ l ε c).pair x).1 ≠ ((diagonal x₀ l ε c).pair x).2 ↔
      x.2.1 0 ≠ 0 ∧ x.2.1 l.succ ≠ 0 :=
  ((pair_fst_ne_snd_iff rfl hx).trans (nearbyPairMap_fst_eq_snd_iff
    (diagonalPair_mem_nearbyScales hx).2.2.1).not).trans mul_ne_zero_iff

theorem mem_core_of_pos {i : TwoPointPiece M n} {x : TwoPointModel n} (hx : x ∈ i.domain)
    (h : ∀ j, 0 < x.2.1 j) : x ∈ i.core := by
  refine ⟨hx, ?_⟩
  cases i with
  | apart x₀ y₀ c => exact hx.2.2
  | boundary x₀ k ε c => exact (boundary_pair_ne_iff hx).2 (h k).ne'
  | diagonal x₀ l ε c => exact (diagonal_pair_ne_iff hx).2 ⟨(h 0).ne', (h l.succ).ne'⟩

theorem dense_pos (n : ℕ) : Dense {x : TwoPointModel n | ∀ j, 0 < x.2.1 j} := by
  intro x
  have hf : Continuous fun s : ℝ => ((x.1, ⟨x.2.1 + |s| • WithLp.toLp 2 fun _ => 1, fun j => by
      simpa using add_nonneg (x.2.2 j) (abs_nonneg s)⟩) : TwoPointModel n) := by
    refine continuous_const.prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  have h0 := hf.tendsto 0
  simp only [abs_zero, zero_smul, add_zero] at h0
  refine mem_closure_of_tendsto (h0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) j
  simpa using add_pos_of_nonneg_of_pos (x.2.2 j) (abs_pos.2 hs.ne')

/-- Pairs of distinct points are dense in every piece. -/
theorem subset_closure_core [T2Space M] (i : TwoPointPiece M n) : i.domain ⊆ closure i.core :=
  ((dense_pos n).open_subset_closure_inter i.isOpen_domain).trans
    (closure_mono fun _ hx => mem_core_of_pos hx.1 hx.2)

theorem update_shift_injective {ι : Type*} [DecidableEq ι] {k : ι} {ε : ℤˣ} {a b τ : ι → ℝ}
    (hk : a k ≠ 0) (h : ∀ j, a k * Function.update (fun j => a j - τ j) k ((ε : ℤ) : ℝ) j =
      b k * Function.update (fun j => b j - τ j) k ((ε : ℤ) : ℝ) j) : a = b := by
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := by simp
  have h1 : a k = b k := mul_right_cancel₀ hε (by simpa using h k)
  refine funext fun j => ?_
  by_cases hj : j = k
  · rw [hj, h1]
  · have := h j
    rw [Function.update_of_ne hj, Function.update_of_ne hj, ← h1] at this
    simpa using mul_left_cancel₀ hk this

theorem eq_of_nearbyPairMap_cornerPair {k : Fin (n + 2)} {ε : ℤˣ} {c : ℝ}
    {x y : PairCoordinates n} (hk : x.2 k ≠ 0)
    (h : nearbyPairMap (cornerPair k ε c x) = nearbyPairMap (cornerPair k ε c y)) : x = y := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' := fun j => congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h1
  have h2' := fun j => congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h2
  have hh : x.1 = y.1 := PiLp.ext fun j => by
    simpa [nearbyPairMap, cornerPair] using h1' j.succ
  refine Prod.ext hh (PiLp.ext (congrFun (update_shift_injective (ε := ε)
    (τ := fun j => if 1 < j.1 then c else 0) hk fun j => ?_)))
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simpa [nearbyPairMap, cornerPair] using h1' 0
  · simpa [nearbyPairMap, cornerPair, ← mul_add] using h2' 0
  · simpa [nearbyPairMap, cornerPair, hh] using h2' j.succ

theorem eq_of_nearbyPairMap_diagonalPair {l : Fin (n + 1)} {ε : ℤˣ} {c : ℝ}
    {x y : PairCoordinates n} (ht : x.2 0 ≠ 0) (hr : x.2 l.succ ≠ 0)
    (h : nearbyPairMap (diagonalPair l ε c x) = nearbyPairMap (diagonalPair l ε c y)) : x = y := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' := fun j => congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h1
  have hh : x.1 = y.1 := PiLp.ext fun j => by
    simpa [nearbyPairMap, diagonalPair] using h1' j.succ
  have ht' : x.2 0 = y.2 0 := by simpa [nearbyPairMap, diagonalPair] using h1' 0
  have h3 : (fun j : Fin (n + 1) => x.2 j.succ) = fun j => y.2 j.succ := by
    refine update_shift_injective (k := l) (ε := ε) (τ := fun _ => c) hr fun j => ?_
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h2
    simpa [nearbyPairMap, diagonalPair, hh, ← ht', ht, mul_add] using this
  exact Prod.ext hh (PiLp.ext fun j => Fin.cases ht' (congrFun h3) j)

/-- A pair of distinct points has one set of coordinates in a piece. -/
theorem injOn_pair (i : TwoPointPiece M n) : InjOn i.pair i.core := by
  rintro x ⟨hx, hne⟩ y ⟨hy, -⟩ hxy
  have hc : i.coords (twoPointModel n x) = i.coords (twoPointModel n y) := by
    rw [← apply_halfSpacePair hx, ← apply_halfSpacePair hy,
      i.pairChart.symm.injOn hx.2.1 hy.2.1 hxy]
  refine (twoPointModel n).injective ?_
  cases i with
  | apart x₀ y₀ c =>
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hc
    have h1' := fun j => congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h1
    have h2' := fun j => congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h2
    refine Prod.ext (PiLp.ext fun j => h1' j.succ) (PiLp.ext fun j => ?_)
    refine Fin.cases (h1' 0) (fun j => Fin.cases (h2' 0) (fun j => ?_) j) j
    exact sub_left_injective (h2' j.succ)
  | boundary x₀ k ε c =>
    exact eq_of_nearbyPairMap_cornerPair ((boundary_pair_ne_iff hx).1 hne) hc
  | diagonal x₀ l ε c =>
    obtain ⟨ht, hr⟩ := (diagonal_pair_ne_iff hx).1 hne
    exact eq_of_nearbyPairMap_diagonalPair ht hr hc

/-- The pair of points depends smoothly on the coordinates. -/
theorem contMDiffOn_pair [IsManifold (𝓡∂ (n + 1)) ∞ M] (i : TwoPointPiece M n) :
    ContMDiffOn (twoPointModel n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ i.pair i.domain := by
  have h1 : ContMDiff (twoPointModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) ∞ fun x => i.coords (twoPointModel n x) :=
    i.contDiff_coords.contMDiff.comp (twoPointModel n).contMDiff
  refine (contMDiffOn_extChartAt_symm (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) i.center).comp
    h1.contMDiffOn fun x hx => ?_
  rw [extChartAt_target]
  exact ⟨hx.2.1, coords_mem_range hx⟩

end TwoPointPiece

variable (n) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [T2Space M]

/-- The pieces of the two-point space of `M`, with the pairs of distinct points as their cores. -/
def twoPointPieces : Manifold.GluingPieces.{u} (TwoPointModel n) (M × M) where
  Index := TwoPointPiece M n
  dom i := ⟨i.domain, i.isOpen_domain⟩
  core := TwoPointPiece.core
  subset_closure := TwoPointPiece.subset_closure_core
  param := TwoPointPiece.pair
  injOn := TwoPointPiece.injOn_pair

/-- The **two-point space** `C₂(M)` of an `(n + 1)`-dimensional manifold `M` with boundary: the
compactified configuration space of two points, a manifold with corners. -/
abbrev TwoPointSpace : Type u := (twoPointPieces n M).Space (twoPointModel n)

namespace TwoPointSpace

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The pair of points of `M` below a point of the two-point space. -/
def blowDown : TwoPointSpace n M → M × M :=
  (twoPointPieces n M).desc (twoPointModel n) fun i =>
    (TwoPointPiece.contMDiffOn_pair (M := M) i).continuousOn

/-- The map to the pairs of points is smooth. -/
theorem contMDiff_blowDown :
    ContMDiff (twoPointModel n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ (blowDown n M) :=
  Manifold.GluingPieces.contMDiff_desc TwoPointPiece.contMDiffOn_pair

end TwoPointSpace

end BVBFV

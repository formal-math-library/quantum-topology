import Canon.Lemmas.Bordism.OpenClosedStrip
import Canon.Lemmas.Bordism.OpenClosedHexagon
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The hexagon as a morphism from two intervals to one interval

The bottom side of the hexagon is the target interval, the two other black sides are the source
intervals: with `false` the left one is the first, as in the multiplication, with `true` the
right one is the first, the multiplication after the exchange of the factors. The three coloured
sides carry arbitrary colours.

* `OpenClosedHexagon.disc`: the representative of either disc.
* `OpenClosedHexagon.unitDisc`: the same with a single colour.
* `OpenClosedHexagon.nonempty_homeomorph_disc`: the hexagon is homeomorphic to the closed disc.
-/

open Set Topology Manifold ChartedSpace Filter Module
open scoped ContDiff

noncomputable section

namespace OpenClosedHexagon

/-- The first coordinate of the point of an interval's edge over the origin of the line. -/
def shift : Bool → Fin 3 → ℝ
  | false => ![-3 / 2, -3 / 2, -9 / 2]
  | true => ![1 / 2, -7 / 2, -9 / 2]

/-- The slope of the second coordinate along an interval's edge. -/
def slope : Bool → Fin 3 → ℝ
  | false => ![2, -2, 0]
  | true => ![-2, 2, 0]

/-- The second coordinate of the point of an interval's edge over the origin of the line. -/
def height : Bool → Fin 3 → ℝ
  | false => ![-1 / 2, 11 / 2, 0]
  | true => ![7 / 2, -5 / 2, 0]

/-- The side that an interval goes to. -/
def sideOf : Bool → Fin 3 → Fin 6
  | false => ![4, 2, 0]
  | true => ![2, 4, 0]

/-- The affine map that takes the interval `i` onto its side. -/
def piece (s : Bool) (i : Fin 3) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mat 2 0 (slope s i) 0 q + !₂[shift s i, height s i]

/-- The interval to which a point of the line is nearest. -/
def pieceIdx (q : EuclideanSpace ℝ (Fin 2)) : Fin 3 :=
  if q 0 < 3 / 2 then 0 else if q 0 < 5 / 2 then 1 else 2

/-- The parametrisation of the three black sides. -/
def sidesMap (s : Bool) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  piece s (pieceIdx q) q

/-- The three standard intervals of two sources and one target. -/
def threeIntervals : Set (EuclideanSpace ℝ (Fin 2)) :=
  stdOneManifold 0 ([1, 1] : List (Fin 2)).get ∪ stdOneManifold 2 ([1] : List (Fin 2)).get

/-- The standard direction of the intervals, reversed on the two sources. -/
def direction (i : Fin 3) : EuclideanSpace ℝ (Fin 2) := ![!₂[-1, 0], !₂[-1, 0], !₂[1, 0]] i

/-- Membership in the three intervals. -/
theorem mem_threeIntervals {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ threeIntervals ↔
      q 1 = 0 ∧ ∃ i : Fin 3, ((i : ℕ) : ℝ) + 3 / 4 ≤ q 0 ∧ q 0 ≤ ((i : ℕ) : ℝ) + 5 / 4 := by
  simp only [threeIntervals, stdOneManifold, mem_union, mem_iUnion, Fin.exists_fin_succ,
    List.length_cons, List.length_nil, Nat.reduceAdd]
  simp
  norm_num
  constructor
  · rintro ((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩)
    · exact ⟨a, Or.inl ⟨by linarith, c⟩⟩
    · exact ⟨a, Or.inr (Or.inl ⟨by linarith, c⟩)⟩
    · exact ⟨a, Or.inr (Or.inr ⟨by linarith, c⟩)⟩
  · rintro ⟨a, ⟨b, c⟩ | ⟨b, c⟩ | ⟨b, c⟩⟩
    · exact Or.inl (Or.inl ⟨a, by linarith, c⟩)
    · exact Or.inl (Or.inr ⟨a, by linarith, c⟩)
    · exact Or.inr ⟨a, by linarith, c⟩

/-- The index of the nearest interval is constant on each interval. -/
theorem pieceIdx_eq {q : EuclideanSpace ℝ (Fin 2)} {i : Fin 3}
    (h : ((i : ℕ) : ℝ) + 1 / 2 ≤ q 0) (h' : q 0 < ((i : ℕ) : ℝ) + 3 / 2) : pieceIdx q = i := by
  unfold pieceIdx
  fin_cases i <;> simp at h h' <;> split_ifs <;> first | rfl | (exfalso; linarith)

/-- The coordinates of `piece`. -/
theorem piece_apply (s : Bool) (i : Fin 3) (q : EuclideanSpace ℝ (Fin 2)) :
    piece s i q 0 = 2 * q 0 + shift s i ∧ piece s i q 1 = slope s i * q 0 + height s i := by
  constructor <;> simp [piece, mat_apply]

/-- Each interval lands on its side of the hexagon. -/
theorem side_piece (s : Bool) (i : Fin 3) {q : EuclideanSpace ℝ (Fin 2)}
    (h : ((i : ℕ) : ℝ) + 3 / 4 ≤ q 0) (h' : q 0 ≤ ((i : ℕ) : ℝ) + 5 / 4) :
    side (sideOf s i) (piece s i q) = 0 ∧
      (∀ k, 0 ≤ side k (piece s i q)) ∧
      (∀ k, ((i : ℕ) : ℝ) + 3 / 4 < q 0 → q 0 < ((i : ℕ) : ℝ) + 5 / 4 → k ≠ sideOf s i →
        0 < side k (piece s i q)) := by
  obtain ⟨e0, e1⟩ := piece_apply s i q
  simp only [side, e0, e1]
  refine ⟨?_, fun k => ?_, fun k g g' hk => ?_⟩
  · cases s <;> fin_cases i <;>
      simp [sideOf, shift, slope, height, coeffX, coeffY, coeffOne] <;> linarith
  · cases s <;> fin_cases i <;> fin_cases k <;>
      simp [shift, slope, height, coeffX, coeffY, coeffOne] at h h' ⊢ <;> linarith
  · cases s <;> fin_cases i <;> fin_cases k <;>
      simp [sideOf, shift, slope, height, coeffX, coeffY, coeffOne] at g g' hk ⊢ <;> linarith

/-- The linear part of a piece moves the interval's direction counterclockwise along the
boundary: the side before falls back and the side after comes nearer. -/
theorem sideLin_direction (s : Bool) (i : Fin 3) (k : Fin 6) :
    (k = sideOf s i →
      coeffX k * (mat 2 0 (slope s i) 0 (direction i) 0) +
        coeffY k * (mat 2 0 (slope s i) 0 (direction i) 1) = 0) ∧
    (k = sideOf s i + 1 →
      coeffX k * (mat 2 0 (slope s i) 0 (direction i) 0) +
        coeffY k * (mat 2 0 (slope s i) 0 (direction i) 1) < 0) ∧
    (k + 1 = sideOf s i →
      0 < coeffX k * (mat 2 0 (slope s i) 0 (direction i) 0) +
        coeffY k * (mat 2 0 (slope s i) 0 (direction i) 1)) := by
  simp only [mat_apply]
  cases s <;> fin_cases i <;> fin_cases k <;>
    simp [sideOf, slope, direction, coeffX, coeffY]

/-- The parametrised sides lie in the hexagon. -/
theorem side_sidesMap_nonneg (s : Bool) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ threeIntervals)
    (k : Fin 6) : 0 ≤ side k (sidesMap s q) := by
  obtain ⟨-, i, h, h'⟩ := mem_threeIntervals.1 hq
  rw [sidesMap, pieceIdx_eq (i := i) (by linarith) (by linarith)]
  exact (side_piece s i h h').2.1 k

/-- The chart of the three intervals. -/
def sidesChart (s : Bool) (p : threeIntervals) : Hex :=
  mk (sidesMap s p.1) (side_sidesMap_nonneg s p.2)

/-- The inverse of the chart, on the three black sides. -/
def sidesInv (s : Bool) (x : Hex) : EuclideanSpace ℝ (Fin 2) :=
  if val x 1 < 1 / 2 then !₂[(val x 0 + 9 / 2) / 2, 0]
  else if val x 0 < 3 / 2 then !₂[(val x 0 - shift s (if s then 1 else 0)) / 2, 0]
  else !₂[(val x 0 - shift s (if s then 0 else 1)) / 2, 0]

/-- `sidesInv` is a left inverse of the chart. -/
theorem sidesInv_sidesChart (s : Bool) (p : threeIntervals) :
    sidesInv s (sidesChart s p) = p.1 := by
  obtain ⟨q, hq⟩ := p
  obtain ⟨h0, i, h, h'⟩ := mem_threeIntervals.1 hq
  obtain ⟨e0, e1⟩ := piece_apply s i q
  have hv : val (sidesChart s ⟨q, hq⟩) = piece s i q := by
    show sidesMap s q = _
    rw [sidesMap, pieceIdx_eq (i := i) (by linarith) (by linarith)]
  ext j
  simp only [sidesInv, hv, e0, e1]
  cases s <;> fin_cases i <;> simp [shift, slope, height] at h h' ⊢ <;>
    (try split_ifs) <;> first | (exfalso; linarith) | (fin_cases j <;> simp [h0] <;> linarith)

/-- The black sides are the range of the chart. -/
theorem range_sidesChart (s : Bool) : range (sidesChart s) = faces.face 0 := by
  ext x
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨-, i, h, h'⟩ := mem_threeIntervals.1 hq
    refine mem_face.2 ⟨sideOf s i, ?_, ?_⟩
    · cases s <;> fin_cases i <;> rfl
    · show side (sideOf s i) (sidesMap s q) = 0
      rw [sidesMap, pieceIdx_eq (i := i) (by linarith) (by linarith)]
      exact (side_piece s i h h').1
  · intro hx
    obtain ⟨k, hk, hk0⟩ := mem_face.1 hx
    obtain ⟨i, rfl⟩ : ∃ i, sideOf s i = k := by
      cases s <;> fin_cases k <;> simp [sideOf, Fin.exists_fin_succ] at hk ⊢
    have h0 := side_nonneg 0 x; have h1 := side_nonneg 1 x; have h2 := side_nonneg 2 x
    have h3 := side_nonneg 3 x; have h4 := side_nonneg 4 x; have h5 := side_nonneg 5 x
    have hI : ((i : ℕ) : ℝ) + 3 / 4 ≤ (val x 0 - shift s i) / 2 ∧
        (val x 0 - shift s i) / 2 ≤ ((i : ℕ) : ℝ) + 5 / 4 ∧
        slope s i * ((val x 0 - shift s i) / 2) + height s i = val x 1 := by
      cases s <;> fin_cases i <;>
        simp [side, sideOf, shift, slope, height, coeffX, coeffY, coeffOne] at * <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    let q : EuclideanSpace ℝ (Fin 2) := !₂[(val x 0 - shift s i) / 2, 0]
    have hq : q ∈ threeIntervals :=
      mem_threeIntervals.2 ⟨by simp [q], i, by simpa [q] using hI.1, by simpa [q] using hI.2.1⟩
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    show sidesMap s q = val x
    rw [sidesMap, pieceIdx_eq (i := i) (by simp [q]; linarith [hI.1])
      (by simp [q]; linarith [hI.2.1])]
    obtain ⟨e0, e1⟩ := piece_apply s i q
    ext j
    fin_cases j
    · show piece s i q 0 = _
      rw [e0]
      simp [q]
      ring
    · show piece s i q 1 = _
      rw [e1]
      simpa [q] using hI.2.2

/-- The inclusion of the hexagon in the plane is smooth. -/
theorem contMDiff_val : ContMDiff (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞ val := by
  intro x
  have he : val = coordInv (chartCorner x) ∘
      extChartAt (modelWithCornersEuclideanQuadrant 2) x := funext fun y =>
    (coordInv_coord (chartCorner x) (val y)).symm
  rw [he]
  exact (show ContDiff ℝ ∞ (coordInv (chartCorner x)) by
    unfold coordInv; fun_prop).contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt

/-- The inverse is smooth along the black sides. -/
theorem contMDiffOn_sidesInv (s : Bool) :
    ContMDiffOn (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞ (sidesInv s) (faces.face 0) := by
  intro x hx
  rw [← range_sidesChart s] at hx
  obtain ⟨⟨q, hq⟩, rfl⟩ := hx
  obtain ⟨-, i, h, h'⟩ := mem_threeIntervals.1 hq
  have hv : val (sidesChart s ⟨q, hq⟩) = piece s i q := by
    show sidesMap s q = _
    rw [sidesMap, pieceIdx_eq (i := i) (by linarith) (by linarith)]
  have hc : ∀ c : ℝ, ContMDiff (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞
      (fun x : Hex => (!₂[(val x 0 - c) / 2, 0] : EuclideanSpace ℝ (Fin 2))) := fun c => by
    refine ContMDiff.comp (g := fun p : EuclideanSpace ℝ (Fin 2) =>
      (!₂[(p 0 - c) / 2, 0] : EuclideanSpace ℝ (Fin 2))) ?_ contMDiff_val
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  have hmem : range (sidesChart s) = faces.face 0 := range_sidesChart s
  have hev : sidesInv s =ᶠ[𝓝[faces.face 0] (sidesChart s ⟨q, hq⟩)]
      fun x => !₂[(val x 0 - shift s i) / 2, 0] := by
    have ho : {y : Hex | dist (val y) (piece s i q) < 1 / 4} ∈ 𝓝 (sidesChart s ⟨q, hq⟩) :=
      (isOpen_lt (continuous_val.dist continuous_const) continuous_const).mem_nhds
        (by show dist (val _) _ < _; rw [hv, dist_self]; norm_num)
    filter_upwards [inter_mem_nhdsWithin _ ho] with y hy
    obtain ⟨⟨p, hp⟩, rfl⟩ := hmem.symm ▸ hy.1
    obtain ⟨hp1, j, g, g'⟩ := mem_threeIntervals.1 hp
    have hd : dist (val (sidesChart s ⟨p, hp⟩)) (piece s i q) < 1 / 4 := hy.2
    have hvp : val (sidesChart s ⟨p, hp⟩) = piece s j p := by
      show sidesMap s p = _
      rw [sidesMap, pieceIdx_eq (i := j) (by linarith) (by linarith)]
    have hji : j = i := by
      by_contra hne
      have hd0 := lt_of_le_of_lt (PiLp.norm_apply_le (piece s j p - piece s i q) 0)
        (by rw [← dist_eq_norm, ← hvp]; exact hd)
      have hd1 := lt_of_le_of_lt (PiLp.norm_apply_le (piece s j p - piece s i q) 1)
        (by rw [← dist_eq_norm, ← hvp]; exact hd)
      obtain ⟨a0, a1⟩ := piece_apply s i q
      obtain ⟨b0, b1⟩ := piece_apply s j p
      rw [PiLp.sub_apply, a0, b0, Real.norm_eq_abs, abs_lt] at hd0
      rw [PiLp.sub_apply, a1, b1, Real.norm_eq_abs, abs_lt] at hd1
      cases s <;> fin_cases i <;> fin_cases j <;>
        simp [shift, slope, height] at hne h h' g g' hd0 hd1 <;>
        linarith [hd0.1, hd0.2, hd1.1, hd1.2]
    subst hji
    rw [sidesInv_sidesChart, hvp, (piece_apply s j p).1]
    ext l
    fin_cases l <;> simp [hp1]
  exact (hc _).contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq hev
    (hev.eq_of_nhdsWithin (hmem ▸ ⟨_, rfl⟩))

/-- The chart is smooth along the intervals, and at the points that are no corners it is
orientation preserving for the boundary orientation with the outward vector first. -/
theorem sidesChart_clauses (s : Bool) (τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hτ : ∀ q ∈ threeIntervals, τ q = direction (pieceIdx q)) (p : threeIntervals) :
    ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞
        (Function.extend Subtype.val (sidesChart s) fun _ => sidesChart s p) threeIntervals p ∧
      (cornerIndex (m := 2) (sidesChart s p) = 1 →
        ∀ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
          b 1 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
            (Function.extend Subtype.val (sidesChart s) fun _ => sidesChart s p)
            threeIntervals p (τ p) →
          EuclideanQuadrant.IsOutward
            (extChartAt (modelWithCornersEuclideanQuadrant 2) (sidesChart s p) (sidesChart s p))
            (b 0) →
          b.orientation = ColouredUnitSquare.stdBasis.orientation) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨hp1, i, h, h'⟩ := mem_threeIntervals.1 hp
  have hidx : pieceIdx p = i := pieceIdx_eq (by linarith) (by linarith)
  set F := Function.extend Subtype.val (sidesChart s) fun _ => sidesChart s ⟨p, hp⟩
  set k := chartCorner (sidesChart s ⟨p, hp⟩)
  set L := (lin k).comp (mat 2 0 (slope s i) 0)
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | ((i : ℕ) : ℝ) + 1 / 2 < q 0 ∧ q 0 < ((i : ℕ) : ℝ) + 3 / 2}
  have hU : U ∈ 𝓝 p := ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)).mem_nhds
      ⟨show _ < p 0 by linarith, show p 0 < _ by linarith⟩
  have hFp : ∀ q (hq : q ∈ threeIntervals), F q = sidesChart s ⟨q, hq⟩ := fun q hq =>
    Subtype.val_injective.extend_apply (sidesChart s) _ ⟨q, hq⟩
  have hval : ∀ q ∈ threeIntervals ∩ U, val (F q) = piece s i q := fun q hq => by
    rw [hFp q hq.1]
    show sidesMap s q = _
    rw [sidesMap, pieceIdx_eq hq.2.1.le hq.2.2]
  have hext : ∀ q ∈ threeIntervals ∩ U,
      extChartAt (modelWithCornersEuclideanQuadrant 2) (F p) (F q) =
        L q + (lin k !₂[shift s i, height s i] + cst k) := fun q hq => by
    show coord (chartCorner (F p)) (val (F q)) = _
    rw [hval q hq, hFp p hp]
    show lin k (piece s i q) + cst k = _
    rw [piece, map_add, add_assoc]
    rfl
  have hpU : p ∈ threeIntervals ∩ U := ⟨hp, mem_of_mem_nhds hU⟩
  have hcont : ContinuousWithinAt F (threeIntervals ∩ U) p := by
    refine (Topology.IsInducing.subtypeVal : Topology.IsInducing val).continuousWithinAt_iff.2 ?_
    exact ((by unfold piece; fun_prop : Continuous (piece s i))).continuousWithinAt.congr
      (fun q hq => hval q hq) (hval p hpU)
  have hsm : ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ F
      (threeIntervals ∩ U) p := by
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont, ?_⟩
    exact (show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) =>
        L q + (lin k !₂[shift s i, height s i] + cst k) by fun_prop).contMDiff.contMDiffAt
      |>.contMDiffWithinAt.congr hext (hext p hpU)
  have hsm' : ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ F threeIntervals
      p := (contMDiffWithinAt_inter hU).1 hsm
  refine ⟨hsm', fun hc b hb hout => ?_⟩
  have hin : ((i : ℕ) : ℝ) + 3 / 4 < p 0 ∧ p 0 < ((i : ℕ) : ℝ) + 5 / 4 := by
    have hz : val (sidesChart s ⟨p, hp⟩) = piece s i p := by
      rw [← hFp p hp]
      exact hval p hpU
    rw [cornerIndex_eq_card_zeros] at hc
    constructor <;> by_contra hcon
    · have hx : p 0 = ((i : ℕ) : ℝ) + 3 / 4 := le_antisymm (not_lt.1 hcon) h
      have hsub : ({sideOf s i, if i = 2 then sideOf s i - 1 else sideOf s i + 1} :
          Finset (Fin 6)) ⊆ zeros (sidesChart s ⟨p, hp⟩) := by
        obtain ⟨e0, e1⟩ := piece_apply s i p
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and, hz, side, e0, e1, hx]
        rcases hj with rfl | rfl <;> cases s <;> fin_cases i <;>
          simp [sideOf, shift, slope, height, coeffX, coeffY, coeffOne] <;> norm_num
      have := Finset.card_le_card hsub
      rw [hc, Finset.card_pair (by cases s <;> fin_cases i <;> decide)] at this
      omega
    · have hx : p 0 = ((i : ℕ) : ℝ) + 5 / 4 := le_antisymm h' (not_lt.1 hcon)
      have hsub : ({sideOf s i, if i = 2 then sideOf s i + 1 else sideOf s i - 1} :
          Finset (Fin 6)) ⊆ zeros (sidesChart s ⟨p, hp⟩) := by
        obtain ⟨e0, e1⟩ := piece_apply s i p
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and, hz, side, e0, e1, hx]
        rcases hj with rfl | rfl <;> cases s <;> fin_cases i <;>
          simp [sideOf, shift, slope, height, coeffX, coeffY, coeffOne] <;> norm_num
      have := Finset.card_le_card hsub
      rw [hc, Finset.card_pair (by cases s <;> fin_cases i <;> decide)] at this
      omega
  -- the derivative along the interval
  set m := min (p 0 - (((i : ℕ) : ℝ) + 3 / 4)) (((i : ℕ) : ℝ) + 5 / 4 - p 0)
  have hm : 0 < m := lt_min (by linarith [hin.1]) (by linarith [hin.2])
  have hd : m • direction i ∈ tangentConeAt ℝ (threeIntervals ∩ U) p := by
    have hy : segment ℝ p (p + m • direction i) ⊆ threeIntervals ∩ U := by
      rw [segment_eq_image']
      rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hm1 : m ≤ p 0 - (((i : ℕ) : ℝ) + 3 / 4) := min_le_left _ _
      have hm2 : m ≤ ((i : ℕ) : ℝ) + 5 / 4 - p 0 := min_le_right _ _
      have htm : t * m ≤ m := mul_le_of_le_one_left hm.le ht1
      have htm0 : 0 ≤ t * m := mul_nonneg ht0 hm.le
      refine ⟨mem_threeIntervals.2 ⟨?_, i, ?_, ?_⟩, ?_, ?_⟩ <;>
        (try simp [hp1]) <;> fin_cases i <;> simp [direction] <;>
        linarith
    have hcone := mem_tangentConeAt_of_segment_subset hy
    rwa [add_sub_cancel_left] at hcone
  have hD := (hsm.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
  have hset : (extChartAt (𝓡 2) p).symm ⁻¹' (threeIntervals ∩ U) ∩ range (𝓡 2) =
      threeIntervals ∩ U := by simp [chartAt_self_eq]
  rw [hset] at hD
  have hA : HasFDerivWithinAt
      (writtenInExtChartAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) p F) L
      (threeIntervals ∩ U) p :=
    (L.hasFDerivAt.add_const _).hasFDerivWithinAt.congr (fun q hq => hext q hq) (hext p hpU)
  have hval' : mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F threeIntervals p
      (direction i) = L (direction i) := by
    rw [← mfderivWithin_inter hU]
    have hD' : HasFDerivWithinAt
        (writtenInExtChartAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) p F)
        (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F (threeIntervals ∩ U) p :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (threeIntervals ∩ U) p := hD
    have he := OpenClosedStrip.eqOn_tangentConeAt_of_hasFDerivWithinAt hD' hA hd
    have h1 := ((mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F (threeIntervals ∩ U)
      p : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).map_smul m (direction i))
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hm.ne'
      (h1.symm.trans (he.trans (L.map_smul m (direction i))))
  rw [hτ p hp, hidx, hval'] at hb
  obtain ⟨hzero, -, hpos⟩ := side_piece s i h h'
  have hx : val (sidesChart s ⟨p, hp⟩) = piece s i p := by
    rw [← hFp p hp]
    exact hval p hpU
  refine Eq.symm ((Basis.orientation_eq_iff_det_pos ColouredUnitSquare.stdBasis b).2 ?_)
  rw [ColouredUnitSquare.det_stdBasis, hb]
  obtain ⟨j, hj, hv⟩ := hout
  change coord k (val (sidesChart s ⟨p, hp⟩)) j = 0 at hj
  have hke : sideOf s i = k ∨ sideOf s i = k + 1 := by
    fin_cases j
    · refine Or.inl (by_contra fun e => ?_)
      exact (hpos k hin.1 hin.2 (Ne.symm e)).ne' (by rw [← hx, ← coord_zero]; exact hj)
    · refine Or.inr (by_contra fun e => ?_)
      exact (hpos (k + 1) hin.1 hin.2 (Ne.symm e)).ne' (by rw [← hx, ← coord_one]; exact hj)
  have hL : ∀ w, L w = !₂[coeffX k * mat 2 0 (slope s i) 0 w 0 +
        coeffY k * mat 2 0 (slope s i) 0 w 1,
      coeffX (k + 1) * mat 2 0 (slope s i) 0 w 0 +
        coeffY (k + 1) * mat 2 0 (slope s i) 0 w 1] := fun w => by
    show lin k _ = _
    rw [lin, mat_apply]
    rfl
  rw [hL]
  rcases hke with e | e
  · have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exfalso
        change coord k (val (sidesChart s ⟨p, hp⟩)) 1 = 0 at hj
        rw [coord_one] at hj
        refine (hpos (k + 1) hin.1 hin.2 ?_).ne' (by rw [← hx]; exact hj)
        rw [e]
        exact (by decide : ∀ k : Fin 6, k + 1 ≠ k) k
    subst hj0
    have a := (sideLin_direction s i k).1 e.symm
    have c := (sideLin_direction s i (k + 1)).2.1 (by rw [e])
    simp [a]
    nlinarith
  · have hj1 : j = 1 := by
      fin_cases j
      · exfalso
        change coord k (val (sidesChart s ⟨p, hp⟩)) 0 = 0 at hj
        rw [coord_zero] at hj
        refine (hpos k hin.1 hin.2 ?_).ne' (by rw [← hx]; exact hj)
        rw [e]
        exact (by decide : ∀ k : Fin 6, k ≠ k + 1) k
      · rfl
    subst hj1
    have a := (sideLin_direction s i (k + 1)).1 e.symm
    have c := (sideLin_direction s i k).2.2 e.symm
    simp [a]
    nlinarith

/-- The coloured side of a point of `∂₁`: `0` on the left, `1` on the right, `2` on the top. -/
def arcIdx (x : faces.face 1) : Fin 3 :=
  if 3 / 2 < val x.1 1 then 2 else if val x.1 0 < 3 / 2 then 0 else 1

/-- The coloured sides are separated. -/
theorem arc_cases (x : faces.face 1) :
    (arcIdx x = 0 ∧ val x.1 1 < 3 / 2 ∧ val x.1 0 < 3 / 2) ∨
      (arcIdx x = 1 ∧ val x.1 1 < 3 / 2 ∧ 3 / 2 < val x.1 0) ∨
      (arcIdx x = 2 ∧ 3 / 2 < val x.1 1) := by
  obtain ⟨k, hk, hk0⟩ := mem_face.1 x.2
  have h0 := side_nonneg 0 x.1; have h1 := side_nonneg 1 x.1; have h2 := side_nonneg 2 x.1
  have h3 := side_nonneg 3 x.1; have h4 := side_nonneg 4 x.1; have h5 := side_nonneg 5 x.1
  have h : 3 / 2 < val x.1 1 ∨ (val x.1 1 < 3 / 2 ∧ val x.1 0 < 3 / 2) ∨
      (val x.1 1 < 3 / 2 ∧ 3 / 2 < val x.1 0) := by
    fin_cases k <;> simp [side, coeffX, coeffY, coeffOne] at hk hk0 h0 h1 h2 h3 h4 h5
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  rcases h with g | ⟨g, g'⟩ | ⟨g, g'⟩
  · exact Or.inr (Or.inr ⟨if_pos g, g⟩)
  · exact Or.inl ⟨(if_neg g.not_gt).trans (if_pos g'), g, g'⟩
  · exact Or.inr (Or.inl ⟨(if_neg g.not_gt).trans (if_neg g'.not_gt), g, g'⟩)

/-- The side is locally constant on the coloured boundary. -/
theorem continuous_arcIdx : Continuous arcIdx := by
  have hv : ∀ j, Continuous fun x : faces.face 1 => val x.1 j := fun j =>
    (PiLp.continuous_apply 2 _ j).comp (continuous_val.comp continuous_subtype_val)
  refine continuous_discrete_rng.2 fun k => ?_
  have he : arcIdx ⁻¹' {k} = ![{x | val x.1 1 < 3 / 2} ∩ {x | val x.1 0 < 3 / 2},
      {x | val x.1 1 < 3 / 2} ∩ {x | 3 / 2 < val x.1 0}, {x | 3 / 2 < val x.1 1}] k := by
    ext x
    rcases arc_cases x with ⟨e, g, g'⟩ | ⟨e, g, g'⟩ | ⟨e, g⟩ <;> fin_cases k <;>
      simp [not_lt_of_gt, *]
  rw [he]
  fin_cases k
  · exact (isOpen_lt (hv 1) continuous_const).inter (isOpen_lt (hv 0) continuous_const)
  · exact (isOpen_lt (hv 1) continuous_const).inter (isOpen_lt continuous_const (hv 0))
  · exact isOpen_lt continuous_const (hv 1)

/-- The coloured side of a given number. -/
def arcSide : Fin 3 → Fin 6 := ![5, 1, 3]

/-- A point of `∂₁` lies on the side of its number. -/
theorem side_arcSide (x : faces.face 1) : side (arcSide (arcIdx x)) (val x.1) = 0 := by
  obtain ⟨k, hk, hk0⟩ := mem_face.1 x.2
  have h0 := side_nonneg 0 x.1; have h1 := side_nonneg 1 x.1; have h2 := side_nonneg 2 x.1
  have h3 := side_nonneg 3 x.1; have h4 := side_nonneg 4 x.1; have h5 := side_nonneg 5 x.1
  rcases arc_cases x with ⟨e, g, g'⟩ | ⟨e, g, g'⟩ | ⟨e, g⟩ <;> rw [e] <;> fin_cases k <;>
    simp [arcSide, side, coeffX, coeffY, coeffOne] at hk hk0 h0 h1 h2 h3 h4 h5 ⊢ <;> linarith

/-- Two points of the coloured boundary are in one component exactly when they are on one side. -/
theorem mk_eq_iff (x y : faces.face 1) :
    (ConnectedComponents.mk x : ConnectedComponents (faces.face 1)) = .mk y ↔
      arcIdx x = arcIdx y := by
  refine ⟨fun h => congrArg continuous_arcIdx.connectedComponentsLift h, fun h => ?_⟩
  set k := arcSide (arcIdx x)
  have hk : (k : ℕ) % 2 = 1 := by
    have : ∀ i, ((arcSide i : Fin 6) : ℕ) % 2 = 1 := by decide
    exact this _
  have hsub : edge k ⊆ faces.face 1 := fun z hz => mem_face.2 ⟨k, hk, hz⟩
  have hpre : IsPreconnected (Subtype.val ⁻¹' edge k : Set (faces.face 1)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hsub, ← closure_openEdge]
    exact (isPreconnected_openEdge k).closure
  rw [ConnectedComponents.coe_eq_coe']
  refine hpre.subset_connectedComponent (x := y) ?_ (side_arcSide x)
  show side (arcSide (arcIdx x)) _ = 0
  rw [h]
  exact side_arcSide y

/-- The hexagon is a disc. -/
theorem nonempty_homeomorph_disc :
    Nonempty (Hex ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∀ k, 0 ≤ side k p}
  have hc : Convex ℝ K := fun p hp q hq t u ht hu htu k => by
    rw [side_combination k p q htu]
    exact add_nonneg (mul_nonneg ht (hp k)) (mul_nonneg hu (hq k))
  have hb : Bornology.IsBounded K := by
    have : CompactSpace K := inferInstanceAs (CompactSpace Hex)
    exact (isCompact_iff_compactSpace.2 this).isBounded
  have ho : IsOpen {p : EuclideanSpace ℝ (Fin 2) | ∀ k, 0 < side k p} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_side k)
  have hne : (interior K).Nonempty := ⟨!₂[3 / 2, 1],
    interior_maximal (t := {p | ∀ k, 0 < side k p}) (fun p hp k => (hp k).le) ho fun k => by
      fin_cases k <;> norm_num [side, coeffX, coeffY, coeffOne]⟩
  have hcl : IsClosed K := by
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_side k)
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  obtain ⟨h, -, he, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [hcl.closure_eq] at he
  let e := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have heB : e '' B = Metric.closedBall (0 : ℂ) 1 := by
    show Complex.orthonormalBasisOneI.repr.symm '' Metric.closedBall 0 1 = _
    rw [LinearIsometryEquiv.image_closedBall, map_zero]
  exact ⟨(h.image K).trans ((Homeomorph.setCongr he).trans
    ((e.image B).trans (Homeomorph.setCongr heB)))⟩

variable {S : Type*}

/-- The hexagon with the colours `a` on the left, `b` on the right and `c` at the top. -/
def cobordism (a b c : S) : OpenClosedCobordism.{0} S where
  carrier := Hex
  faces := faces
  orientation := orientation
  colouring := ![a, b, c] ∘ continuous_arcIdx.connectedComponentsLift

/-- The colour of a point. -/
theorem cobordism_colouring (a b c : S) (x : faces.face 1) :
    (cobordism a b c).colouring (ConnectedComponents.mk x) = ![a, b, c] (arcIdx x) := rfl

/-- The two source intervals, coloured as the sides next to them. -/
def sourceObject (s : Bool) (a b c : S) : OpenClosedObject S where
  length := ([1, 1] : List (Fin 2)).length
  seq := ([1, 1] : List (Fin 2)).get
  colourPlus j := some (cond s (![b, c] j) (![c, b] j))
  colourMinus j := some (cond s (![c, a] j) (![a, c] j))
  isSome_colourPlus j := by simp; fin_cases j <;> rfl
  isSome_colourMinus j := by simp; fin_cases j <;> rfl

/-- The target interval, coloured as the sides next to it. -/
def targetObject (a b : S) : OpenClosedObject S where
  length := ([1] : List (Fin 2)).length
  seq := ([1] : List (Fin 2)).get
  colourPlus _ := some b
  colourMinus _ := some a
  isSome_colourPlus j := by simp
  isSome_colourMinus j := by simp

/-- The direction of the black boundary is `direction`. -/
theorem blackTangent_eq (x y : OpenClosedObject S) (hx : stdOneManifold 0 x.seq =
      stdOneManifold 0 ([1, 1] : List (Fin 2)).get)
    (hs : ∀ q, stdTangent 0 x.seq q = !₂[1, 0])
    (ht : ∀ q, stdTangent x.length y.seq q = !₂[1, 0])
    (q : EuclideanSpace ℝ (Fin 2)) (hq : q ∈ threeIntervals) :
    x.blackTangent y q = direction (pieceIdx q) := by
  obtain ⟨h0, i, h, h'⟩ := mem_threeIntervals.1 hq
  have hmem : q ∈ stdOneManifold 0 x.seq ↔ i ≠ 2 := by
    rw [hx]
    simp [stdOneManifold, Fin.exists_fin_succ, h0]
    norm_num
    fin_cases i <;> simp at h h' ⊢ <;> first
      | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩
      | (constructor <;> intros <;> linarith)
  rw [OpenClosedObject.blackTangent, pieceIdx_eq (i := i) (by linarith) (by linarith)]
  by_cases hi : i = 2
  · rw [if_neg (fun e => hmem.1 e hi), ht, hi]
    rfl
  · rw [if_pos (hmem.2 hi), hs]
    ext j
    fin_cases i <;> first | exact absurd rfl hi | (fin_cases j <;> simp [direction])

/-- The point of the hexagon under a point of the three intervals. -/
theorem val_sidesChart (s : Bool) (i : Fin 3) {u : ℝ} (h : ((i : ℕ) : ℝ) + 3 / 4 ≤ u)
    (h' : u ≤ ((i : ℕ) : ℝ) + 5 / 4) (hq : !₂[u, 0] ∈ threeIntervals) :
    val (sidesChart s ⟨!₂[u, 0], hq⟩) 0 = 2 * u + shift s i ∧
      val (sidesChart s ⟨!₂[u, 0], hq⟩) 1 = slope s i * u + height s i := by
  have e := pieceIdx_eq (q := !₂[u, 0]) (i := i) (by simp; linarith) (by simp; linarith)
  show sidesMap s !₂[u, 0] 0 = _ ∧ sidesMap s !₂[u, 0] 1 = _
  rw [sidesMap, e]
  simpa using piece_apply s i !₂[u, 0]

/-- The ends of the intervals are on the coloured boundary; this gives their colours. -/
theorem end_colour (s : Bool) (a b c : S) (i : Fin 3) (t : Bool)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ threeIntervals)
    (e : q = !₂[((i : ℕ) : ℝ) + cond t (5 / 4) (3 / 4), 0]) :
    ∃ h : sidesChart s ⟨q, hq⟩ ∈ faces.face 1,
      (cobordism a b c).colouring (ConnectedComponents.mk ⟨_, h⟩) = ![a, b, c]
        (cond s (cond t ![1, 2, 1] ![2, 0, 0] i) (cond t ![2, 1, 1] ![0, 2, 0] i)) := by
  subst e
  obtain ⟨e0, e1⟩ := val_sidesChart s i (by cases t <;> norm_num)
    (by cases t <;> norm_num) hq
  refine ⟨mem_face.2 ⟨if t = decide (i = 2) then sideOf s i + 1 else sideOf s i - 1, ?_, ?_⟩,
    congrArg ![a, b, c] ?_⟩
  · cases s <;> fin_cases i <;> cases t <;> rfl
  · rw [side, e0, e1]
    cases s <;> fin_cases i <;> cases t <;>
      simp [sideOf, shift, slope, height, coeffX, coeffY, coeffOne] <;> norm_num
  · show arcIdx _ = _
    simp only [arcIdx, e0, e1]
    cases s <;> fin_cases i <;> cases t <;> simp [shift, slope, height] <;> norm_num

/-- The black boundary of a morphism between the objects of the hexagon. -/
theorem blackBoundary_eq (s : Bool) (a b c : S) :
    (sourceObject s a b c).blackBoundary (targetObject a b) = threeIntervals := rfl

/-- The hexagon as a representative of a morphism from two intervals to one. The multiplication is
`disc false`; in `disc true` the right interval is the first factor. -/
def disc (s : Bool) (a b c : S) :
    OpenClosedObject.HomRep.{0} (sourceObject s a b c) (targetObject a b) where
  cob := cobordism a b c
  chart := sidesChart s
  isBoundaryChart := by
    refine ⟨subset_rfl, ?_, range_sidesChart s,
      ⟨sidesInv s, contMDiffOn_sidesInv s, sidesInv_sidesChart s⟩,
      fun p => sidesChart_clauses s _ (blackTangent_eq _ _ rfl (fun q => ?_) fun q => ?_) p⟩
    · simpa using isClopen_univ
    · exact if_neg fun ⟨j, hj, _⟩ => by fin_cases j <;> simp [sourceObject] at hj
    · exact if_neg fun ⟨j, hj, _⟩ => by fin_cases j; simp [targetObject] at hj
  equips_source j _ := by
    have hq : ∀ t : unitInterval,
        !₂[((j : ℕ) : ℝ) + 5 / 4 - (t : ℝ) / 2, 0] ∈ threeIntervals := fun t =>
      mem_threeIntervals.2 ⟨rfl, ⟨j, by have := j.2; simp [sourceObject] at this; omega⟩,
        by simp; linarith [t.2.2], by simp; linarith [t.2.1]⟩
    refine ⟨_, _, rfl, rfl, fun t => sidesChart s ⟨_, hq t⟩, ?_, fun t _ => rfl⟩
    have hlt : (j : ℕ) < 3 := by have := j.2; simp [sourceObject] at this; omega
    obtain ⟨h1, c1⟩ := end_colour s a b c ⟨j, hlt⟩ false (hq 1) (by norm_num; ring)
    obtain ⟨h0, c0⟩ := end_colour s a b c ⟨j, hlt⟩ true (hq 0) (by norm_num)
    refine ⟨h1, h0, c1.trans ?_, c0.trans ?_⟩ <;> cases s <;> fin_cases j <;> rfl
  equips_target j _ := by
    have hj : (j : ℕ) = 0 := by have := j.2; simp [targetObject] at this; omega
    have hq : ∀ t : unitInterval,
        !₂[((sourceObject s a b c).length : ℝ) + (j : ℕ) + 3 / 4 + (t : ℝ) / 2, 0] ∈
          threeIntervals := fun t =>
      mem_threeIntervals.2 ⟨rfl, 2, by simp [sourceObject, hj]; linarith [t.2.1],
        by simp [sourceObject, hj]; linarith [t.2.2]⟩
    refine ⟨_, _, rfl, rfl, fun t => sidesChart s ⟨_, hq t⟩, ?_, fun t _ => rfl⟩
    obtain ⟨h1, c1⟩ := end_colour s a b c 2 true (hq 1)
      (by simp [sourceObject, hj]; norm_num)
    obtain ⟨h0, c0⟩ := end_colour s a b c 2 false (hq 0) (by simp [sourceObject, hj])
    refine ⟨h1, h0, c1.trans ?_, c0.trans ?_⟩ <;> cases s <;> rfl

/-- With a single colour: the hexagon between the objects that carry the sources and the target of
the multiplication. -/
def unitDisc (s : Bool) : OpenClosedObject.HomRep.{0}
    (OpenClosedObject.ofSeq ([1, 1] : List (Fin 2)).get)
    (OpenClosedObject.ofSeq ([1] : List (Fin 2)).get) where
  cob := (disc s () () ()).cob
  chart := (disc s () () ()).chart
  isBoundaryChart := (disc s () () ()).isBoundaryChart
  equips_source j hj := by
    obtain ⟨u, v, -, -, h⟩ := (disc s () () ()).equips_source j hj
    exact ⟨u, v, if_pos hj, if_pos hj, h⟩
  equips_target j hj := by
    obtain ⟨u, v, -, -, h⟩ := (disc s () () ()).equips_target j hj
    exact ⟨u, v, if_pos hj, if_pos hj, h⟩

end OpenClosedHexagon

/-
The band graph of a plumbed chain of curves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# The band graph of a chain

Plumbed bands about the curves `0, …, n` of a chain give a band graph: its squares are the squares
`0, …, n - 1` in which neighbouring bands cross, and its edges are the `2 n` pieces of the middle
lines between the squares.  The edge `0` runs round the first curve, the edge `2 n - 1` round the
last, and the edges `2 k + 1` and `2 k + 2` make up the curve `k + 1` otherwise.

## Main definitions

* `Canon.Skein.ChainGraph.Plumbing`: plumbed bands along a chain;
* `Canon.Skein.ChainGraph.Plumbing.graph`: their band graph.

## Main results

* `Canon.Skein.ChainGraph.Plumbing.isBandGraph`: it is a band graph.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ChainGraph

open BandModel Canon.Skein.Torus

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The coordinates `(x, y)` of the point `p` stretched by `α` and `β` and moved along by `c`. -/
def stretch (c α β : ℝ) (p : Plane) : ℝ × ℝ := (c + α * p 0, β * p 1)

lemma hasFDerivAt_stretch (c α β : ℝ) (p : Plane) :
    HasFDerivAt (stretch c α β) ((α • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).prod
      (β • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) p :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul α).const_add c).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul β)

lemma contDiff_stretch (c α β : ℝ) : ContDiff ℝ ∞ (stretch c α β) :=
  contDiff_iff_contDiffAt.2 fun p => by unfold stretch; fun_prop

/-- Stretching by positive factors is positive. -/
lemma preservesOrientationAt_stretch {c α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : Plane) :
    PreservesOrientationAt (standardOrientation 2) planeManifoldOrientation (stretch c α β) p := by
  have happ : ∀ v : Plane, ((α • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).prod
      (β • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) v = (α * v 0, β * v 1) := fun v => by simp
  show PreservesOrientation
    (differential (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (stretch c α β) p).toLinearMap (euclideanOrientation 2)
    planeOrientation
  rw [differential, mfderiv_eq_fderiv, (hasFDerivAt_stretch c α β p).fderiv]
  refine preservesOrientation_of_isPositiveFrame ⟨fun v w h => ?_, fun z => ⟨!₂[z.1 / α, z.2 / β],
    ?_⟩⟩ (isPositiveFrame_orientation_self _) (by simp) ?_
  · simp only [ContinuousLinearMap.coe_coe, happ, Prod.mk.injEq] at h
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hα.ne' h.1
    · exact mul_left_cancel₀ hβ.ne' h.2
  · simp [hα.ne', hβ.ne', mul_div_cancel₀]
  · rw [planeOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex,
      Basis.det_apply, Matrix.det_fin_two]
    simp [frameMap, Basis.toMatrix_apply, finCongr]
    positivity

/-- Plumbed bands of one width about the curves `0, …, n` of a chain on an oriented surface: each
band is near parameter zero the band before near the parameter `time`, turned by a quarter; these
squares are all that neighbours share, and other bands are disjoint. -/
structure Plumbing (o : ManifoldOrientation (𝓡 2) F) (n : ℕ) where
  /-- The bands. -/
  band : ℕ → ℝ × ℝ → F
  /-- The parameter at which a band meets the next. -/
  time : ℕ → ℝ
  /-- The half width of the bands. -/
  radius : ℝ
  one_le : 1 ≤ n
  radius_pos : 0 < radius
  radius_lt : radius < 1 / 16
  isBandOn : ∀ i ≤ n, IsBandOn (EuclideanSpace ℝ (Fin 2)) (band i) radius
  positive : ∀ i ≤ n, ∀ q ∈ strip radius,
    PreservesOrientationAt planeManifoldOrientation o (band i) q
  four_mul_radius_lt : ∀ i < n, 4 * radius < time i ∧ time i < 1 - 4 * radius
  cross : ∀ i < n, ∀ h s : ℝ, |h| < radius → |s| < radius →
    band (i + 1) (h, s) = band i (time i - s, h)
  overlap : ∀ i < n, ∀ p ∈ strip radius, ∀ q ∈ strip radius, band i p = band (i + 1) q →
    ∃ m m' : ℤ, |q.1 - m'| < radius ∧ p = (time i - q.2 + m, q.1 - m')
  apart : ∀ i j, i + 1 < j → j ≤ n → Disjoint (band i '' strip radius) (band j '' strip radius)

namespace Plumbing

variable {o : ManifoldOrientation (𝓡 2) F} {n : ℕ} (P : Plumbing o n)

/-- The scale of the squares. -/
def scale : ℝ := P.radius / 4

/-- The curve on which the edge `e` runs. -/
def curveOf (e : ℕ) : ℕ := (e + 1) / 2

/-- The parameter at which the edge `e` leaves its first square. -/
def startTime (e : ℕ) : ℝ := if e % 2 = 1 then 0 else P.time (e / 2)

/-- The parameter at which the edge `e` reaches its last square. -/
def stopTime (e : ℕ) : ℝ :=
  if e % 2 = 1 then (if (e + 1) / 2 < n then P.time ((e + 1) / 2) else 1)
  else if e = 0 then P.time 0 + 1 else 1

/-- The band graph of a plumbed chain. -/
@[reducible] def graph : BandData F where
  numVertices := n
  numEdges := 2 * n
  disc v p := P.band (v + 1) (stretch 0 P.scale P.scale p)
  band e p := P.band (curveOf e)
    (stretch (P.startTime e + P.scale) P.scale (P.scale / 2) p)
  src e := ⟨e / 2, by omega⟩
  tgt e := ⟨if (e : ℕ) % 2 = 1 then min (((e : ℕ) + 1) / 2) (n - 1) else (e : ℕ) / 2 - 1,
    by split_ifs <;> omega⟩
  srcSide e := if (e : ℕ) % 2 = 1 then 0 else 3
  tgtSide e := if (e : ℕ) % 2 = 1 then (if ((e : ℕ) + 1) / 2 < n then 1 else 2)
    else if (e : ℕ) = 0 then 1 else 2
  width := 1 / 2
  length e := (P.stopTime e - P.startTime e) / P.scale - 2

lemma scale_pos : 0 < P.scale := div_pos P.radius_pos (by norm_num)

lemma scale_lt : P.scale < 1 / 64 := by
  have := P.radius_lt
  unfold scale
  linarith

/-- The four kinds of edges. -/
lemma edge_cases (e : Fin P.graph.numEdges) :
    ((e : ℕ) = 0 ∧ curveOf e = 0 ∧ P.startTime e = P.time 0 ∧ P.stopTime e = P.time 0 + 1) ∨
    (∃ k, (e : ℕ) = 2 * k + 1 ∧ k + 1 < n ∧ curveOf e = k + 1 ∧ P.startTime e = 0 ∧
      P.stopTime e = P.time (k + 1)) ∨
    (∃ k, (e : ℕ) = 2 * k + 1 ∧ k + 1 = n ∧ curveOf e = k + 1 ∧ P.startTime e = 0 ∧
      P.stopTime e = 1) ∨
    ∃ k, (e : ℕ) = 2 * k + 2 ∧ k + 1 < n ∧ curveOf e = k + 1 ∧
      P.startTime e = P.time (k + 1) ∧ P.stopTime e = 1 := by
  have he : (e : ℕ) < 2 * n := e.isLt
  rcases Nat.even_or_odd' (e : ℕ) with ⟨k, hk | hk⟩
  · rcases k with - | k
    · exact .inl ⟨hk, by simp [curveOf, hk], by simp [startTime, hk], by simp [stopTime, hk]⟩
    · refine .inr (.inr (.inr ⟨k, by omega, by omega, by simp [curveOf]; omega, ?_, ?_⟩))
      · rw [startTime, if_neg (by omega), show (e : ℕ) / 2 = k + 1 by omega]
      · rw [stopTime, if_neg (by omega), if_neg (by omega)]
  · have hc : curveOf e = k + 1 := by simp [curveOf]; omega
    have hs : P.startTime e = 0 := if_pos (by omega)
    by_cases hn : k + 1 < n
    · refine .inr (.inl ⟨k, hk, hn, hc, hs, ?_⟩)
      rw [stopTime, if_pos (by omega), if_pos (by omega), show ((e : ℕ) + 1) / 2 = k + 1 by omega]
    · refine .inr (.inr (.inl ⟨k, hk, by omega, hc, hs, ?_⟩))
      rw [stopTime, if_pos (by omega), if_neg (by omega)]

lemma curveOf_le (e : Fin P.graph.numEdges) : curveOf e ≤ n := by
  have : (e : ℕ) < 2 * n := e.isLt
  simp only [curveOf]
  omega

/-- An edge is long and does not run once round its curve twice. -/
lemma startTime_bounds (e : Fin P.graph.numEdges) :
    0 ≤ P.startTime e ∧ P.startTime e + 3 * P.scale ≤ P.stopTime e ∧
      P.stopTime e ≤ P.startTime e + 1 ∧ (0 < curveOf e → P.stopTime e ≤ 1) := by
  have hr := P.radius_pos
  have hr' := P.radius_lt
  rcases P.edge_cases e with ⟨-, hc, hs, ht⟩ | ⟨k, -, hk, hc, hs, ht⟩ | ⟨k, -, -, hc, hs, ht⟩ |
    ⟨k, -, hk, hc, hs, ht⟩ <;> rw [hs, ht, scale]
  · obtain ⟨h1, -⟩ := P.four_mul_radius_lt 0 P.one_le
    exact ⟨by linarith, by linarith, le_rfl, fun h => absurd h (by omega)⟩
  · obtain ⟨h1, h2⟩ := P.four_mul_radius_lt _ hk
    exact ⟨le_rfl, by linarith, by linarith, fun _ => by linarith⟩
  · exact ⟨le_rfl, by linarith, by linarith, fun _ => le_rfl⟩
  · obtain ⟨h1, h2⟩ := P.four_mul_radius_lt _ hk
    exact ⟨by linarith, by linarith, by linarith, fun _ => le_rfl⟩

/-- Where the band of an edge runs. -/
lemma stretch_bandBox {e : Fin P.graph.numEdges} {p : Plane}
    (hp : p ∈ bandBox (P.graph.length e)) :
    P.startTime e + P.scale / 2 < (stretch (P.startTime e + P.scale) P.scale (P.scale / 2) p).1 ∧
      (stretch (P.startTime e + P.scale) P.scale (P.scale / 2) p).1 <
        P.stopTime e - P.scale / 2 ∧
      |(stretch (P.startTime e + P.scale) P.scale (P.scale / 2) p).2| < P.scale / 2 ∧
      stretch (P.startTime e + P.scale) P.scale (P.scale / 2) p ∈ strip P.radius := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hδ := P.scale_pos
  have hL : P.scale * P.graph.length e = P.stopTime e - P.startTime e - 2 * P.scale := by
    show P.scale * ((P.stopTime e - P.startTime e) / P.scale - 2) = _
    field_simp
  have h1' := mul_lt_mul_of_pos_left h1 hδ
  have h0' := mul_lt_mul_of_pos_left h0 hδ
  rw [mul_add, hL] at h1'
  have h3 : |(stretch (P.startTime e + P.scale) P.scale (P.scale / 2) p).2| < P.scale / 2 := by
    show |P.scale / 2 * p 1| < _
    rw [abs_mul, abs_of_pos (half_pos hδ)]
    exact mul_lt_of_lt_one_right (half_pos hδ) h2
  refine ⟨?_, ?_, h3, ?_⟩
  · simp only [stretch]; linarith
  · simp only [stretch]; linarith
  · show |(stretch _ _ _ p).2| < P.radius
    have := P.radius_pos
    unfold scale at h3 ⊢
    linarith

/-- The two coordinates of a point of a square are small. -/
lemma abs_scale_mul_lt {q : Plane} (hq : q ∈ vertexBox) (i : Fin 2) :
    |P.scale * q i| < P.radius := by
  rw [abs_mul, abs_of_pos P.scale_pos]
  have h := mul_lt_mul_of_pos_left (hq i) P.scale_pos
  have := P.radius_pos
  unfold scale at h ⊢
  linarith

lemma stretch_vertexBox {q : Plane} (hq : q ∈ vertexBox) :
    stretch 0 P.scale P.scale q ∈ strip P.radius :=
  P.abs_scale_mul_lt hq 1

/-- A square in the band before. -/
lemma disc_eq {v : Fin P.graph.numVertices} {q : Plane} (hq : q ∈ vertexBox) :
    P.graph.disc v q = P.band v (P.time v - P.scale * q 1, P.scale * q 0) := by
  show P.band ((v : ℕ) + 1) (stretch 0 P.scale P.scale q) = _
  rw [stretch, zero_add]
  exact P.cross v v.isLt _ _ (P.abs_scale_mul_lt hq 0) (P.abs_scale_mul_lt hq 1)

/-- A band stretched over a region of width less than one is a positive patch. -/
lemma isPositivePatch_stretch {i : ℕ} (hi : i ≤ n) {c α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {s : Set Plane} (hmaps : MapsTo (stretch c α β) s (strip P.radius))
    (hsmall : ∀ p ∈ s, ∀ q ∈ s, |α * (q 0 - p 0)| < 1) :
    IsPositivePatch o s (P.band i ∘ stretch c α β) := by
  have hb := P.isBandOn i hi
  have hsm := fun p hp => (hb.contMDiffAt _ (hmaps hp)).comp p
    ((contDiff_stretch c α β).contMDiff.contMDiffAt)
  refine ⟨fun p hp => (hsm p hp).contMDiffWithinAt, fun p hp q hq h => ?_,
    fun p _ => BoundarylessManifold.isInteriorPoint, fun p hp => ?_⟩
  · obtain ⟨h2, m, hm⟩ := hb.injective_mod _ (hmaps hp) _ (hmaps hq) h
    simp only [stretch] at h2 hm
    obtain rfl : m = 0 := int_eq_zero_of_abs_lt (by
      rw [show (m : ℝ) = α * (q 0 - p 0) by linear_combination -hm]
      exact hsmall p hp q hq)
    ext j
    fin_cases j
    · show p 0 = q 0
      exact mul_left_cancel₀ hα.ne' (by push_cast at hm; linarith)
    · exact mul_left_cancel₀ hβ.ne' h2
  · exact (P.positive i hi _ (hmaps hp)).comp (preservesOrientationAt_stretch hα hβ p)
      ((hb.contMDiffAt _ (hmaps hp)).mdifferentiableAt (by simp))
      ((contDiff_stretch c α β).contMDiff.contMDiffAt.mdifferentiableAt (by simp))

/-- The start of an edge in the coordinates of its first square. -/
lemma band_start (e : Fin P.graph.numEdges) {p : Plane} (h₀ : -1 ≤ p 0) (h₁ : p 0 ≤ 1)
    (h₂ : |p 1| < 1) : P.graph.band e p =
      P.graph.disc (P.graph.src e) (outPort (P.graph.srcSide e) P.graph.width p) := by
  have hq : ∀ k, outPort k P.graph.width p ∈ vertexBox := fun k i => by
    have h2' := abs_lt.1 h₂
    fin_cases k <;> fin_cases i <;>
      simp [outPort, quarterTurn, graph, abs_mul, abs_lt] <;>
      first
        | linarith
        | (constructor <;> linarith)
  rcases Nat.even_or_odd' (e : ℕ) with ⟨k, hk | hk⟩
  · rw [show P.graph.srcSide e = 3 from if_neg (by omega), P.disc_eq (hq 3)]
    show P.band (curveOf e) _ = P.band ((e : ℕ) / 2) _
    rw [show curveOf e = (e : ℕ) / 2 by simp [curveOf]; omega, startTime, if_neg (by omega)]
    congr 1
    simp [stretch, outPort, quarterTurn, graph]
    exact ⟨by ring, by ring⟩
  · rw [show P.graph.srcSide e = 0 from if_pos (by omega)]
    show P.band (curveOf e) _ = P.band ((e : ℕ) / 2 + 1) (stretch 0 P.scale P.scale _)
    rw [show curveOf e = (e : ℕ) / 2 + 1 by simp [curveOf]; omega, startTime, if_pos (by omega)]
    congr 1
    simp [stretch, outPort, quarterTurn, graph]
    exact ⟨by ring, by ring⟩

/-- The end of an edge in the coordinates of its last square. -/
lemma band_end (e : Fin P.graph.numEdges) {p : Plane} (h₀ : P.graph.length e - 1 ≤ p 0)
    (h₁ : p 0 ≤ P.graph.length e + 1) (h₂ : |p 1| < 1) : P.graph.band e p =
      P.graph.disc (P.graph.tgt e)
        (inPort (P.graph.tgtSide e) P.graph.width (P.graph.length e) p) := by
  have hq : ∀ k, inPort k P.graph.width (P.graph.length e) p ∈ vertexBox := fun k i => by
    have h2' := abs_lt.1 h₂
    fin_cases k <;> fin_cases i <;>
      simp [inPort, quarterTurn, show P.graph.width = 1 / 2 from rfl, abs_mul, abs_lt] <;>
      first
        | linarith
        | (constructor <;> linarith)
  have hδ := P.scale_pos.ne'
  have hper : ∀ i ≤ n, ∀ x y : ℝ, P.band i (x + 1, y) = P.band i (x, y) :=
    fun i hi => (P.isBandOn i hi).periodic
  have hL : P.graph.length e = (P.stopTime e - P.startTime e) / P.scale - 2 := rfl
  rcases P.edge_cases e with ⟨he, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩ |
    ⟨k, he, hk, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩
  · rw [show P.graph.tgtSide e = 1 by simp [graph, he], P.disc_eq (hq 1)]
    show P.band (curveOf e) _ = P.band (_ : ℕ) _
    rw [hc, show ((P.graph.tgt e : Fin _) : ℕ) = 0 by simp [graph, he], hs, ← hper 0 (by omega) (_ - _)]
    congr 1
    simp [stretch, inPort, quarterTurn, hL, hs, ht, show P.graph.width = 1 / 2 from rfl]
    exact ⟨by field_simp; ring, by ring⟩
  · rw [show P.graph.tgtSide e = 1 by simp [graph, he]; omega, P.disc_eq (hq 1)]
    show P.band (curveOf e) _ = P.band (_ : ℕ) _
    rw [hc, show ((P.graph.tgt e : Fin _) : ℕ) = k + 1 by simp [graph, he]; omega, hs]
    congr 1
    simp [stretch, inPort, quarterTurn, hL, hs, ht, show P.graph.width = 1 / 2 from rfl]
    exact ⟨by field_simp; ring, by ring⟩
  · rw [show P.graph.tgtSide e = 2 by simp [graph, he]; omega]
    show P.band (curveOf e) _ = P.band ((_ : ℕ) + 1) (stretch 0 P.scale P.scale _)
    rw [hc, show ((P.graph.tgt e : Fin _) : ℕ) = k by simp [graph, he]; omega, hs]
    conv_rhs => rw [stretch, ← hper (k + 1) (by omega)]
    congr 1
    simp [stretch, inPort, quarterTurn, hL, hs, ht, show P.graph.width = 1 / 2 from rfl]
    exact ⟨by field_simp; ring, by ring⟩
  · rw [show P.graph.tgtSide e = 2 by simp [graph, he]]
    show P.band (curveOf e) _ = P.band ((_ : ℕ) + 1) (stretch 0 P.scale P.scale _)
    rw [hc, show ((P.graph.tgt e : Fin _) : ℕ) = k by simp [graph, he], hs]
    conv_rhs => rw [stretch, ← hper (k + 1) (by omega)]
    congr 1
    simp [stretch, inPort, quarterTurn, hL, hs, ht, show P.graph.width = 1 / 2 from rfl]
    exact ⟨by field_simp; ring, by ring⟩

/-- A band meets the squares only at its ends. -/
lemma band_square (e : Fin P.graph.numEdges) (v : Fin P.graph.numVertices) {p : Plane}
    (hp : p ∈ bandBox (P.graph.length e))
    (h : P.graph.band e p ∈ P.graph.disc v '' vertexSquare) :
    (p 0 ≤ 0 ∧ v = P.graph.src e) ∨ (P.graph.length e ≤ p 0 ∧ v = P.graph.tgt e) := by
  obtain ⟨q, hq, hqp⟩ := h
  have hqb : q ∈ vertexBox := fun i => (hq i).trans_lt (by norm_num)
  obtain ⟨hx₁, hx₂, hy, hstrip⟩ := P.stretch_bandBox hp
  set z := stretch (P.startTime e + P.scale) P.scale (P.scale / 2) p with hz
  obtain ⟨-, -, hlen, hone⟩ := P.startTime_bounds e
  have hδ := P.scale_pos
  have hδr : P.scale = P.radius / 4 := rfl
  have hr := P.radius_pos
  have hδ1 := P.scale_lt
  have hv : (v : ℕ) < n := v.isLt
  have hQ : ∀ i, |P.scale * q i| ≤ P.scale := fun i => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (hq i)
  have hle : ∀ a, z.1 ≤ a + P.scale → P.startTime e = a → p 0 ≤ 0 := fun a h ha => by
    simp only [hz, stretch, ha] at h
    by_contra hcon
    nlinarith [not_le.1 hcon]
  have hge : ∀ a, a - P.scale ≤ z.1 → P.stopTime e = a → P.graph.length e ≤ p 0 := fun a h ha => by
    simp only [hz, stretch] at h
    show (P.stopTime e - P.startTime e) / P.scale - 2 ≤ p 0
    rw [sub_le_iff_le_add, div_le_iff₀ hδ]
    linarith
  have hB : P.band (curveOf e) z = P.band ((v : ℕ) + 1) (stretch 0 P.scale P.scale q) := hqp.symm
  have hA : P.band (curveOf e) z = P.band v (P.time v - P.scale * q 1, P.scale * q 0) :=
    hqp.symm.trans (P.disc_eq hqb)
  rcases lt_trichotomy (curveOf e) (v : ℕ) with hlt | heq | hgt
  · exact (disjoint_left.1 (P.apart _ ((v : ℕ) + 1) (by omega) hv) ⟨z, hstrip, rfl⟩
      ⟨_, P.stretch_vertexBox hqb, hB.symm⟩).elim
  · -- the band of the curve before the crossing
    rw [heq] at hA
    obtain ⟨-, m, hm⟩ := (P.isBandOn v hv.le).injective_mod _ (P.abs_scale_mul_lt hqb 0) _ hstrip
      hA.symm
    simp only at hm
    obtain ⟨hq1, hq2⟩ := abs_le.1 (hQ 1)
    obtain ⟨ht₁, ht₂⟩ := P.four_mul_radius_lt v hv
    rcases P.edge_cases e with ⟨he, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩ |
      ⟨k, he, hk, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩
    · have hv0 : (v : ℕ) = 0 := by omega
      rw [hv0] at hm ht₁ ht₂
      rw [hs] at hx₁
      rw [ht] at hx₂
      have h1 : -1 < (m : ℝ) := by linarith
      have h2 : (m : ℝ) < 2 := by linarith
      rcases (show m = 0 ∨ m = 1 by
        have : -1 < m := by exact_mod_cast h1
        have : m < 2 := by exact_mod_cast h2
        omega) with rfl | rfl <;> push_cast at hm
      · exact .inl ⟨hle _ (by linarith) hs, Fin.ext (by simp [graph, he, hv0])⟩
      · exact .inr ⟨hge _ (by linarith) ht, Fin.ext (by simp [graph, he, hv0])⟩
    · rw [show (v : ℕ) = k + 1 by omega] at hm ht₁ ht₂
      rw [hs] at hx₁
      rw [ht] at hx₂
      obtain rfl : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact .inr ⟨hge _ (by push_cast at hm; linarith) ht, Fin.ext (by simp [graph, he]; omega)⟩
    · omega
    · rw [show (v : ℕ) = k + 1 by omega] at hm ht₁ ht₂
      rw [hs] at hx₁
      rw [ht] at hx₂
      obtain rfl : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact .inl ⟨hle _ (by push_cast at hm; linarith) hs, Fin.ext (by simp [graph, he]; omega)⟩
  · rcases Nat.lt_or_ge ((v : ℕ) + 1) (curveOf e) with hfar | hnear
    · exact (disjoint_left.1 (P.apart v _ hfar (P.curveOf_le e))
        ⟨_, P.abs_scale_mul_lt hqb 0, hA.symm⟩ ⟨z, hstrip, rfl⟩).elim
    · -- the band of the curve after the crossing
      have heq : curveOf e = (v : ℕ) + 1 := by omega
      rw [heq] at hB
      obtain ⟨-, m, hm⟩ := (P.isBandOn _ hv).injective_mod _ (P.stretch_vertexBox hqb) _ hstrip
        hB.symm
      simp only [stretch, zero_add] at hm
      obtain ⟨hq1, hq2⟩ := abs_le.1 (hQ 0)
      have hone' := hone (by omega)
      have h1 : -1 < (m : ℝ) := by
        have := (P.startTime_bounds e).1
        linarith
      have h2 : (m : ℝ) < 2 := by linarith
      rcases (show m = 0 ∨ m = 1 by
        have : -1 < m := by exact_mod_cast h1
        have : m < 2 := by exact_mod_cast h2
        omega) with rfl | rfl <;> push_cast at hm
      · rcases P.edge_cases e with ⟨he, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩ |
          ⟨k, he, hk, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩
        · omega
        · exact .inl ⟨hle 0 (by linarith) hs, Fin.ext (by simp [graph, he]; omega)⟩
        · exact .inl ⟨hle 0 (by linarith) hs, Fin.ext (by simp [graph, he]; omega)⟩
        · rw [hs] at hx₁
          linarith [(P.four_mul_radius_lt _ hk).1]
      · rcases P.edge_cases e with ⟨he, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩ |
          ⟨k, he, hk, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩
        · omega
        · rw [ht] at hx₂
          linarith [(P.four_mul_radius_lt _ hk).2]
        · exact .inr ⟨hge 1 (by linarith) ht, Fin.ext (by simp [graph, he]; omega)⟩
        · exact .inr ⟨hge 1 (by linarith) ht, Fin.ext (by simp [graph, he]; omega)⟩

/-- **The band graph of a chain.** -/
theorem isBandGraph : IsBandGraph o P.graph := by
  have hδ := P.scale_pos
  refine ⟨by norm_num [graph], by norm_num [graph], fun e => ?_, fun v => ?_, ?_, fun e => ?_, ?_,
    fun e p hp h => P.band_start e (by linarith [hp.1]) (by linarith) hp.2.2,
    fun e p hp h => P.band_end e (by linarith) (by linarith [hp.2.1]) hp.2.2,
    fun e v p hp h => P.band_square e v hp h⟩
  · obtain ⟨-, h3, -⟩ := P.startTime_bounds e
    show 1 ≤ (P.stopTime e - P.startTime e) / P.scale - 2
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith
  · refine P.isPositivePatch_stretch (by have := v.isLt; exact this) hδ hδ
      (fun q hq => P.stretch_vertexBox hq) fun p hp q hq => ?_
    have h := abs_lt.1 (P.abs_scale_mul_lt hp 0)
    have h' := abs_lt.1 (P.abs_scale_mul_lt hq 0)
    have := P.radius_lt
    rw [abs_lt]
    constructor <;> linarith
  · intro v v' hne
    refine disjoint_left.2 ?_
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · rw [P.disc_eq hp] at hqp
      exact disjoint_left.1 (P.apart v ((v' : ℕ) + 1) (by omega) v'.isLt)
        ⟨_, P.abs_scale_mul_lt hp 0, rfl⟩ ⟨_, P.stretch_vertexBox hq, hqp⟩
    · rw [P.disc_eq hq] at hqp
      exact disjoint_left.1 (P.apart v' ((v : ℕ) + 1) (by omega) v.isLt)
        ⟨_, P.abs_scale_mul_lt hq 0, hqp⟩ ⟨_, P.stretch_vertexBox hp, rfl⟩
  · refine P.isPositivePatch_stretch (P.curveOf_le e) hδ (half_pos hδ)
      (fun p hp => (P.stretch_bandBox hp).2.2.2) fun p hp q hq => ?_
    obtain ⟨h1, h2, -⟩ := P.stretch_bandBox hp
    obtain ⟨h3, h4, -⟩ := P.stretch_bandBox hq
    obtain ⟨-, -, hlen, -⟩ := P.startTime_bounds e
    simp only [stretch] at h1 h2 h3 h4
    rw [abs_lt]
    constructor <;> nlinarith
  · -- two edges on neighbouring curves meet only inside the squares
    have hnext : ∀ (e e' : Fin P.graph.numEdges) (p q : Plane),
        p ∈ bandBox (P.graph.length e) → q ∈ bandBox (P.graph.length e') →
        curveOf e' = curveOf e + 1 → P.graph.band e p ≠ P.graph.band e' q := by
      intro e e' p q hp hq hc h
      obtain ⟨-, -, hy, hps⟩ := P.stretch_bandBox hp
      obtain ⟨hx₁, hx₂, -, hqs⟩ := P.stretch_bandBox hq
      obtain ⟨h0, -, -, h1⟩ := P.startTime_bounds e'
      have h1 := h1 (by omega)
      obtain ⟨m, m', hm', hpm⟩ := P.overlap (curveOf e) (by have := P.curveOf_le e'; omega)
        _ hps _ hqs (by rw [← hc]; exact h)
      rw [hpm] at hy
      obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
      simp only at hy1 hy2
      have hδ1 := P.scale_lt
      have hm0 : -1 < (m' : ℝ) := by linarith
      have hm1 : (m' : ℝ) < 2 := by linarith
      rcases (show m' = 0 ∨ m' = 1 by
        have : -1 < m' := by exact_mod_cast hm0
        have : m' < 2 := by exact_mod_cast hm1
        omega) with rfl | rfl <;> push_cast at hy1 hy2 <;> linarith
    intro e e' hne
    refine disjoint_left.2 ?_
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    obtain ⟨hp₁, hp₂, -, hps⟩ := P.stretch_bandBox hp
    obtain ⟨hq₁, hq₂, -, hqs⟩ := P.stretch_bandBox hq
    rcases lt_trichotomy (curveOf e) (curveOf e') with h | h | h
    · rcases Nat.lt_or_ge (curveOf e + 1) (curveOf e') with h' | h'
      · exact disjoint_left.1 (P.apart _ _ h' (P.curveOf_le e')) ⟨_, hps, rfl⟩ ⟨_, hqs, hqp⟩
      · exact hnext e e' p q hp hq (by omega) hqp.symm
    · obtain ⟨-, m, hm⟩ := (P.isBandOn _ (P.curveOf_le e)).injective_mod _ hps _ hqs
        (hqp.symm.trans (by rw [h]))
      have hne' : (e : ℕ) ≠ e' := fun h => hne (Fin.ext h)
      have h' : ((e : ℕ) + 1) / 2 = ((e' : ℕ) + 1) / 2 := h
      obtain ⟨hδ', hz⟩ := And.intro hδ (int_eq_zero_of_abs_lt (m := m))
      rcases P.edge_cases e with ⟨he, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩ |
        ⟨k, he, hk, hc, hs, ht⟩ | ⟨k, he, hk, hc, hs, ht⟩ <;>
      rcases P.edge_cases e' with ⟨he', hc', hs', ht'⟩ | ⟨k', he', hk', hc', hs', ht'⟩ |
        ⟨k', he', hk', hc', hs', ht'⟩ | ⟨k', he', hk', hc', hs', ht'⟩ <;>
      first
        | omega
        | (obtain rfl : k = k' := by omega
           simp only [stretch, hs, ht, hs', ht'] at hp₁ hp₂ hq₁ hq₂ hm
           obtain ⟨ht₁, ht₂⟩ := P.four_mul_radius_lt _ hk
           obtain rfl := hz (abs_lt.2 ⟨by linarith, by linarith⟩)
           push_cast at hm
           linarith)
    · rcases Nat.lt_or_ge (curveOf e' + 1) (curveOf e) with h' | h'
      · exact disjoint_left.1 (P.apart _ _ h' (P.curveOf_le e)) ⟨_, hqs, hqp⟩ ⟨_, hps, rfl⟩
      · exact hnext e' e q p hq hp (by omega) hqp

end Plumbing

end Canon.Skein.ChainGraph

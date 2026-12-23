/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Cells

/-!
# The five coordinates of the points of the ball

A point of a tetrahedron has five weights at the points of the pentagon.  The tetrahedra of one
side meet exactly where the weights agree.  The floor and the roof are the unions of the three
lower and of the three upper triangles, where the weights are determined by the point of the plane;
they make the frontier of the ball, so the two sides meet there where the weights agree.

## Main definitions

* `DefectTQFT.MoveBall.weight`: the weights.
* `DefectTQFT.MoveBall.layerSide`: the side of a quadrilateral.

## Main results

* `DefectTQFT.MoveBall.cellMap_eq_iff`: the points of one side.
* `DefectTQFT.MoveBall.cellMap_eq_of_weight_eq`, `DefectTQFT.MoveBall.weight_eq_of_frontier`: the
  common points of the two sides.
* `DefectTQFT.MoveBall.cellMap_mem_frontier_iff`: the frontier.
* `DefectTQFT.MoveBall.exists_cellMap_side`: each side covers the ball.
-/

open Set
open scoped Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex)

/-- The point with given weights at the vertices has these weights. -/
theorem bary_sum_smul_vertex {u : Fin 4 → ℝ} (h : ∑ a, u a = 1) :
    bary (∑ a, u a • vertex a) = u := by
  simp only [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [bary, vertex, Fin.sum_univ_four] <;> linarith

/-- The five weights of a point of the tetrahedron of a quadrilateral. -/
def weight (l : Fin 5) (w : ℝ × ℝ × ℝ) (i : Fin 5) : ℝ :=
  ∑ a, if quad l a = i then bary w a else 0

/-- The side of a quadrilateral: `true` for the three that omit the points `0`, `2` and `3`. -/
def layerSide (l : Fin 5) : Bool :=
  decide (l ≠ 1 ∧ l ≠ 4)

/-- Weights on one of the three triangles of the floor. -/
def OnFloor (u : Fin 5 → ℝ) : Prop :=
  u 4 = 0 ∧ u 0 = 0 ∨ u 4 = 0 ∧ u 2 = 0 ∨ u 1 = 0 ∧ u 2 = 0

/-- Weights on one of the three triangles of the roof. -/
def OnRoof (u : Fin 5 → ℝ) : Prop :=
  u 4 = 0 ∧ u 3 = 0 ∨ u 1 = 0 ∧ u 0 = 0 ∨ u 1 = 0 ∧ u 3 = 0

theorem weight_nonneg (l : Fin 5) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) (i : Fin 5) :
    0 ≤ weight l w i :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hw a; exact le_rfl]

theorem weight_quad (l : Fin 5) (w : ℝ × ℝ × ℝ) (a : Fin 4) :
    weight l w (quad l a) = bary w a := by
  simp [weight, (quad_injective l).eq_iff]

theorem weight_self (l : Fin 5) (w : ℝ × ℝ × ℝ) : weight l w l = 0 := by
  simp [weight, quad_ne]

theorem sum_weight (l : Fin 5) (w : ℝ × ℝ × ℝ) : ∑ i, weight l w i = 1 := by
  simp [weight, Finset.sum_comm (γ := Fin 5), DualModel.sum_bary]

theorem place_eq_sum (l : Fin 5) (w : ℝ × ℝ × ℝ) :
    place l w = ∑ i, weight l w i • position i := by
  simp [place, weight, Finset.sum_smul, Finset.sum_comm (γ := Fin 5), ite_smul]

theorem weight_injective (l : Fin 5) {w w' : ℝ × ℝ × ℝ} (h : weight l w = weight l w') :
    w = w' := by
  rw [← DualModel.sum_bary_smul_vertex w, ← DualModel.sum_bary_smul_vertex w']
  simp only [← weight_quad l, h]

variable (τ : Fin 5 → ℝ × ℝ → ℝ)

/-- **On the floor the weights are those of the point of the plane.** -/
theorem eq_of_onFloor {u u' : Fin 5 → ℝ} (h : OnFloor u) (h' : OnFloor u') (hu : ∀ i, 0 ≤ u i)
    (hu' : ∀ i, 0 ≤ u' i) (hs : ∑ i, u i = 1) (hs' : ∑ i, u' i = 1)
    (hp : ∑ i, u i • position i = ∑ i, u' i • position i) : u = u' := by
  simp [Fin.sum_univ_five, position] at hs hs' hp
  obtain ⟨hx, hy⟩ := hp
  funext i
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;>
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hu 0, hu 1, hu 2, hu 3, hu 4, hu' 0, hu' 1, hu' 2, hu' 3, hu' 4]

/-- **On the roof the weights are those of the point of the plane.** -/
theorem eq_of_onRoof {u u' : Fin 5 → ℝ} (h : OnRoof u) (h' : OnRoof u') (hu : ∀ i, 0 ≤ u i)
    (hu' : ∀ i, 0 ≤ u' i) (hs : ∑ i, u i = 1) (hs' : ∑ i, u' i = 1)
    (hp : ∑ i, u i • position i = ∑ i, u' i • position i) : u = u' := by
  simp [Fin.sum_univ_five, position] at hs hs' hp
  obtain ⟨hx, hy⟩ := hp
  funext i
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;>
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hu 0, hu 1, hu 2, hu 3, hu 4, hu' 0, hu' 1, hu' 2, hu' 3, hu' 4]

/-- Nothing of the side is below the layer over the point. -/
def FloorFree (l : Fin 5) (p : ℝ × ℝ) : Prop :=
  ![quadDepth 2 p ≤ 0, quadDepth 4 p ≤ 0, True, quadDepth 2 p ≤ 0 ∧ quadDepth 0 p ≤ 0, True] l

/-- Nothing of the side is above the layer over the point. -/
def RoofFree (l : Fin 5) (p : ℝ × ℝ) : Prop :=
  ![quadDepth 3 p ≤ 0, True, quadDepth 0 p ≤ 0 ∧ quadDepth 3 p ≤ 0, True, quadDepth 1 p ≤ 0] l

theorem quadDepth_nonpos_of_roof {p : ℝ × ℝ} (hp : pentagonDepth p ≤ 0) (j : Fin 5) :
    quadDepth j p ≤ 0 :=
  not_lt.1 fun h => by linarith [pentagonDepth_ge j h.le le_rfl]

theorem mass_eq_zero_iff {j : Fin 5} {p : ℝ × ℝ} : mass j p = 0 ↔ quadDepth j p ≤ 0 := by
  rw [mass, mul_eq_zero_iff_left (share_pos j).ne', ← not_lt, ← quadWeight_pos_iff, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (quadWeight_nonneg j p)⟩

theorem lowerLevel_eq_zero_iff (l : Fin 5) (p : ℝ × ℝ) :
    lowerLevel l p = 0 ↔ FloorFree l p := by
  have n := fun j => mass_nonneg j p
  rcases le_or_gt (pentagonDepth p) 0 with hp | hp
  · have h := quadDepth_nonpos_of_roof hp
    simp only [lowerLevel, roofLevel_eq_zero hp, zero_mul, true_iff]
    fin_cases l <;> simp [FloorFree, h]
  · rw [lowerLevel, mul_eq_zero_iff_left (roofLevel_pos_iff.2 hp).ne', div_eq_zero_iff,
      or_iff_left (massSide_pos l hp).ne']
    fin_cases l <;>
      simp [FloorFree, massBelow, add_eq_zero_iff_of_nonneg (n _) (n _), mass_eq_zero_iff]

theorem upperLevel_eq_roofLevel_iff (l : Fin 5) (p : ℝ × ℝ) :
    upperLevel l p = roofLevel p ↔ RoofFree l p := by
  have n := fun j => mass_nonneg j p
  rcases le_or_gt (pentagonDepth p) 0 with hp | hp
  · have h := quadDepth_nonpos_of_roof hp
    simp only [upperLevel, roofLevel_eq_zero hp, zero_mul, true_iff]
    fin_cases l <;> simp [RoofFree, h]
  · rw [upperLevel, mul_eq_left₀ (roofLevel_pos_iff.2 hp).ne', div_eq_one_iff_eq
      (massSide_pos l hp).ne']
    fin_cases l <;>
      simp [RoofFree, massBelow, massSide, add_eq_zero_iff_of_nonneg (n _) (n _),
        mass_eq_zero_iff, add_assoc]

theorem lowerDepth_eq_zero_iff {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    lowerDepth v = 0 ↔ bary v 0 = 0 ∨ bary v 2 = 0 := by
  rw [lowerDepth_eq, mul_eq_zero_iff_left (by norm_num : (4 : ℝ) ≠ 0), min_eq_iff]
  exact ⟨fun h => h.imp And.left And.left,
    fun h => h.imp (fun e => ⟨e, e ▸ hv 2⟩) fun e => ⟨e, e ▸ hv 0⟩⟩

theorem upperDepth_eq_zero_iff {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    upperDepth v = 0 ↔ bary v 1 = 0 ∨ bary v 3 = 0 := by
  rw [upperDepth_eq, mul_eq_zero_iff_left (by norm_num : (4 : ℝ) ≠ 0), min_eq_iff]
  exact ⟨fun h => h.imp And.left And.left,
    fun h => h.imp (fun e => ⟨e, e ▸ hv 3⟩) fun e => ⟨e, e ▸ hv 1⟩⟩

theorem onFloor_of_floorFree (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    lowerDepth v = 0 ∧ FloorFree l (place l v) → OnFloor (weight l v) := by
  rw [lowerDepth_eq_zero_iff hv]
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  have hs := DualModel.sum_bary v
  simp only [Fin.sum_univ_four] at hs
  fin_cases l <;>
    simp [FloorFree, OnFloor, weight, place, quadDepth, sideForm, edgeForm, quad, position,
      Fin.sum_univ_four] <;> intros <;> casesm* _ ∧ _, _ ∨ _ <;>
    first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)
      | (left; constructor <;> linarith)
      | (right; left; constructor <;> linarith)
      | (right; right; constructor <;> linarith)

theorem floorFree_of_onFloor (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    OnFloor (weight l v) → lowerDepth v = 0 ∧ FloorFree l (place l v) := by
  rw [lowerDepth_eq_zero_iff hv]
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  have hs := DualModel.sum_bary v
  simp only [Fin.sum_univ_four] at hs
  fin_cases l <;>
    simp [FloorFree, OnFloor, weight, place, quadDepth, sideForm, edgeForm, quad, position,
      Fin.sum_univ_four] <;> intros <;> casesm* _ ∧ _, _ ∨ _ <;>
    (repeat' refine And.intro ?_ ?_) <;>
    first
      | (left; linarith)
      | (right; linarith)
      | (left; left; linarith)
      | (left; right; linarith)
      | (right; left; linarith)
      | (right; right; linarith)

theorem onRoof_of_roofFree (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    upperDepth v = 0 ∧ RoofFree l (place l v) → OnRoof (weight l v) := by
  rw [upperDepth_eq_zero_iff hv]
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  have hs := DualModel.sum_bary v
  simp only [Fin.sum_univ_four] at hs
  fin_cases l <;>
    simp [RoofFree, OnRoof, weight, place, quadDepth, sideForm, edgeForm, quad, position,
      Fin.sum_univ_four] <;> intros <;> casesm* _ ∧ _, _ ∨ _ <;>
    first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)
      | (left; constructor <;> linarith)
      | (right; left; constructor <;> linarith)
      | (right; right; constructor <;> linarith)

theorem roofFree_of_onRoof (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    OnRoof (weight l v) → upperDepth v = 0 ∧ RoofFree l (place l v) := by
  rw [upperDepth_eq_zero_iff hv]
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  have hs := DualModel.sum_bary v
  simp only [Fin.sum_univ_four] at hs
  fin_cases l <;>
    simp [RoofFree, OnRoof, weight, place, quadDepth, sideForm, edgeForm, quad, position,
      Fin.sum_univ_four] <;> intros <;> casesm* _ ∧ _, _ ∨ _ <;>
    (repeat' refine And.intro ?_ ?_) <;>
    first
      | (left; linarith)
      | (right; linarith)
      | (left; left; linarith)
      | (left; right; linarith)
      | (right; left; linarith)
      | (right; right; linarith)

/-- **The floor.** -/
theorem fibreHeight_eq_zero_iff (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    fibreHeight τ l v = 0 ↔ OnFloor (weight l v) := by
  rw [← Iff.intro (onFloor_of_floorFree l hv) (floorFree_of_onFloor l hv), ← lowerLevel_eq_zero_iff,
    ← layerMap_eq_lowerLevel_iff τ l hv]
  have := (fibreHeight_mem τ l hv).1
  have := lowerLevel_nonneg l (place l v)
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => by linarith⟩

/-- **The roof.** -/
theorem fibreHeight_eq_roofLevel_iff (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    fibreHeight τ l v = roofLevel (place l v) ↔ OnRoof (weight l v) := by
  rw [← Iff.intro (onRoof_of_roofFree l hv) (roofFree_of_onRoof l hv), ← upperLevel_eq_roofLevel_iff,
    ← layerMap_eq_upperLevel_iff τ l hv]
  have := (fibreHeight_mem τ l hv).2
  have := upperLevel_le l (place l v)
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => by linarith⟩

/-! ### The tetrahedra of one side -/

/-- The layer `k` is below the layer `l` on their side. -/
def IsBelow (k l : Fin 5) : Prop :=
  k = 4 ∧ l = 1 ∨ k = 2 ∧ l = 0 ∨ k = 0 ∧ l = 3 ∨ k = 2 ∧ l = 3

theorem layerSide_cases {k l : Fin 5} (h : layerSide k = layerSide l) :
    k = l ∨ IsBelow k l ∨ IsBelow l k := by
  revert k l
  unfold IsBelow layerSide
  decide

/-- The part of the plane over which two layers of a side may meet. -/
def GapFree (k l : Fin 5) (p : ℝ × ℝ) : Prop :=
  k = 2 ∧ l = 3 → quadDepth 0 p ≤ 0

theorem upperLevel_le_lowerLevel {k l : Fin 5} (h : IsBelow k l) (p : ℝ × ℝ) :
    upperLevel k p ≤ lowerLevel l p ∧ (upperLevel k p = lowerLevel l p ↔ GapFree k l p) := by
  obtain ⟨-, e₄, -, -, e₂, e₀, -⟩ := upperLevel_chain p
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [e₄, GapFree]
  · simp [e₂, GapFree]
  · simp [e₀, GapFree]
  · rw [← e₀, e₂]
    refine ⟨lowerLevel_le_upperLevel 0 p, fun he _ => not_lt.1 fun hd => ?_,
      fun hg => (upperLevel_eq_lowerLevel (hg ⟨rfl, rfl⟩)).symm⟩
    exact (lowerLevel_lt_upperLevel (by linarith [pentagonDepth_ge 0 hd.le le_rfl]) hd).ne he

theorem weight_eq_of_gapFree {k l : Fin 5} (h : IsBelow k l) {v v' : ℝ × ℝ × ℝ} (hv : v ∈ solid)
    (hv' : v' ∈ solid) (hB : upperDepth v = 0) (hA : lowerDepth v' = 0)
    (hp : place k v = place l v') (hg : GapFree k l (place k v)) : weight k v = weight l v' := by
  rw [upperDepth_eq_zero_iff hv] at hB
  rw [lowerDepth_eq_zero_iff hv'] at hA
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  have k₀ := hv' 0
  have k₁ := hv' 1
  have k₂ := hv' 2
  have k₃ := hv' 3
  have hs := DualModel.sum_bary v
  have hs' := DualModel.sum_bary v'
  simp only [Fin.sum_univ_four] at hs hs'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [GapFree, quadDepth, sideForm, edgeForm, place, quad, position, Fin.sum_univ_four]
      at hp hg <;>
    simp [funext_iff, Fin.forall_fin_succ, weight, quad, Fin.sum_univ_four] <;>
    casesm* _ ∧ _, _ ∨ _ <;> (repeat' refine And.intro ?_ ?_) <;> linarith

theorem gapFree_of_weight_eq {k l : Fin 5} (h : IsBelow k l) {v v' : ℝ × ℝ × ℝ} (hv : v ∈ solid)
    (hv' : v' ∈ solid) (he : weight k v = weight l v') :
    upperDepth v = 0 ∧ lowerDepth v' = 0 ∧ GapFree k l (place k v) := by
  rw [upperDepth_eq_zero_iff hv, lowerDepth_eq_zero_iff hv']
  have hl : weight k v l = 0 := by rw [he, weight_self]
  have hk : weight l v' k = 0 := by rw [← he, weight_self]
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  have hs := DualModel.sum_bary v
  simp only [Fin.sum_univ_four] at hs
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [weight, quad, Fin.sum_univ_four] at hl hk <;>
    refine ⟨by simp [hl], by simp [hk], fun h => ?_⟩ <;>
    simp at h
  simp [quadDepth, sideForm, edgeForm, place, quad, position, Fin.sum_univ_four]
  left; left; linarith

/-- **Two straightened tetrahedra of a side meet where their weights agree.** -/
theorem layerMap_eq_iff_of_isBelow {k l : Fin 5} (h : IsBelow k l) {v v' : ℝ × ℝ × ℝ}
    (hv : v ∈ solid) (hv' : v' ∈ solid) :
    layerMap τ k v = layerMap τ l v' ↔ weight k v = weight l v' := by
  obtain ⟨hle, heq⟩ := upperLevel_le_lowerLevel h (place k v)
  constructor
  · intro e
    simp only [layerMap, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hp : place k v = place l v' := Prod.ext e₁ e₂
    have u₁ := (fibreHeight_mem τ k hv).2
    have u₂ := (fibreHeight_mem τ l hv').1
    rw [← hp] at u₂
    exact weight_eq_of_gapFree h hv hv'
      ((layerMap_eq_upperLevel_iff τ k hv).1 (by linarith))
      ((layerMap_eq_lowerLevel_iff τ l hv').1 (by rw [← hp]; linarith)) hp
      (heq.1 (by linarith))
  · intro e
    obtain ⟨hB, hA, hg⟩ := gapFree_of_weight_eq h hv hv' e
    have hp : place k v = place l v' := by rw [place_eq_sum, place_eq_sum, e]
    simp only [layerMap, fibreHeight_upper τ k hv hB, fibreHeight_lower τ l hA, ← hp, heq.2 hg]

/-- A straightened point on the boundary is not moved. -/
theorem straighten_eq_of_bary_eq_zero (l : Fin 5) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) {a : Fin 4}
    (h : bary (straighten 1 (quadSlope l) w) a = 0) : straighten 1 (quadSlope l) w = w := by
  have he := straighten_boundary (c := 1) (e := quadSlope l) h
  exact straighten_injOn (isSlope_quadSlope l).isScale (straighten_mem (isSlope_quadSlope l).isScale hw) hw he

/-- A point with a vanishing weight off its own place is not moved. -/
theorem straighten_eq_of_weight_eq_zero {l m : Fin 5} (hm : m ≠ l) {w : ℝ × ℝ × ℝ}
    (h : weight l w m = 0) : straighten 1 (quadSlope l) w = w := by
  obtain ⟨a, rfl⟩ := (by decide : ∀ j i : Fin 5, i ≠ j → ∃ a, quad j a = i) l m hm
  rw [weight_quad] at h
  exact straighten_boundary h

/-- The weights of straightened points agree when those of the points do. -/
theorem weight_straighten_eq_iff {k l : Fin 5} (hkl : k ≠ l) {w w' : ℝ × ℝ × ℝ} (hw : w ∈ solid)
    (hw' : w' ∈ solid) :
    weight k (straighten 1 (quadSlope k) w) = weight l (straighten 1 (quadSlope l) w') ↔
      weight k w = weight l w' := by
  constructor <;> intro h
  · have hl : weight k (straighten 1 (quadSlope k) w) l = 0 := by rw [h, weight_self]
    have hk : weight l (straighten 1 (quadSlope l) w') k = 0 := by rw [← h, weight_self]
    have e : ∀ {j m : Fin 5}, j ≠ m → ∀ {x}, x ∈ solid →
        weight j (straighten 1 (quadSlope j) x) m = 0 → straighten 1 (quadSlope j) x = x :=
      fun {j m} hjm {x} hx hm => straighten_injOn (isSlope_quadSlope j).isScale
        (straighten_mem (isSlope_quadSlope j).isScale hx) hx (straighten_eq_of_weight_eq_zero hjm.symm hm)
    rwa [e hkl hw hl, e hkl.symm hw' hk] at h
  · rwa [straighten_eq_of_weight_eq_zero hkl.symm (by rw [h, weight_self]),
      straighten_eq_of_weight_eq_zero hkl (by rw [← h, weight_self])]

/-- **The tetrahedra of one side meet where the weights agree.** -/
theorem cellMap_eq_iff {k l : Fin 5} (hkl : layerSide k = layerSide l) {w w' : ℝ × ℝ × ℝ}
    (hw : w ∈ solid) (hw' : w' ∈ solid) :
    cellMap τ k w = cellMap τ l w' ↔ weight k w = weight l w' := by
  rcases eq_or_ne k l with rfl | hne
  · exact ⟨fun h => by rw [injOn_cellMap τ k hw hw' h], fun h => by rw [weight_injective k h]⟩
  have hv := straighten_mem (isSlope_quadSlope k).isScale hw
  have hv' := straighten_mem (isSlope_quadSlope l).isScale hw'
  rw [← weight_straighten_eq_iff hne hw hw']
  rcases (layerSide_cases hkl).resolve_left hne with h | h
  · exact layerMap_eq_iff_of_isBelow τ h hv hv'
  · exact eq_comm.trans ((layerMap_eq_iff_of_isBelow τ h hv' hv).trans eq_comm)

/-! ### The frontier and the two sides -/

theorem mem_frontier_ballSpace_iff {x : ℝ × ℝ × ℝ} (hx : x ∈ ballSpace) :
    x ∈ frontier ballSpace ↔ x.2.2 = 0 ∨ x.2.2 = roofLevel (x.1, x.2.1) := by
  rw [isCompact_ballSpace.isClosed.frontier_eq, mem_sdiff, and_iff_right hx,
    mem_interior_iff_mem_nhds]
  constructor
  · intro h
    by_contra! hne
    obtain ⟨h₀, h₁⟩ := hne
    refine h ?_
    have hp : Continuous fun y : ℝ × ℝ × ℝ => (y.1, y.2.1) := by fun_prop
    have hz : Continuous fun y : ℝ × ℝ × ℝ => y.2.2 := by fun_prop
    filter_upwards [hz.continuousAt.eventually (lt_mem_nhds (hx.2.1.lt_of_ne h₀.symm)),
      (hz.continuousAt.sub (continuous_roofLevel.comp hp).continuousAt).eventually
        (gt_mem_nhds (show x.2.2 - roofLevel (x.1, x.2.1) < 0 by
          linarith [hx.2.2.lt_of_ne h₁]))] with y hy hy'
    simp only [Pi.sub_apply, Function.comp_apply] at hy'
    exact ⟨(roofLevel_pos_iff.1 (by linarith)).le, hy.le, by linarith⟩
  · intro h hn
    have hc : Continuous fun t : ℝ => (x.1, x.2.1, x.2.2 + t) := by fun_prop
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
      (show ballSpace ∈ 𝓝 (x.1, x.2.1, x.2.2 + 0) by simpa using hn))
    have h₁ := hb (show -(ε / 2) ∈ Metric.ball (0 : ℝ) ε by simp [abs_of_pos hε]; linarith)
    have h₂ := hb (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by simp [abs_of_pos hε]; linarith)
    rcases h with h | h
    · linarith [h₁.2.1]
    · linarith [h₂.2.2]

/-- The weights are on the floor or the roof when one of the other side vanishes. -/
theorem onFloor_or_onRoof_iff {l : Fin 5} {u : Fin 5 → ℝ} (hl : u l = 0) :
    (OnFloor u ∨ OnRoof u) ↔ ∃ m, layerSide m ≠ layerSide l ∧ u m = 0 := by
  constructor
  · intro h
    fin_cases l <;> simp [Fin.exists_fin_succ, layerSide, OnFloor, OnRoof] at h hl ⊢ <;> tauto
  · rintro ⟨m, hm, hm0⟩
    fin_cases l <;> fin_cases m <;> simp [layerSide, OnFloor, OnRoof] at hm hl hm0 ⊢ <;> tauto

theorem onFloor_or_onRoof_straighten (l : Fin 5) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    OnFloor (weight l (straighten 1 (quadSlope l) w)) ∨
      OnRoof (weight l (straighten 1 (quadSlope l) w)) ↔
      OnFloor (weight l w) ∨ OnRoof (weight l w) := by
  rw [onFloor_or_onRoof_iff (weight_self l _), onFloor_or_onRoof_iff (weight_self l w)]
  refine exists_congr fun m => and_congr_right fun hm => ?_
  have hne : m ≠ l := fun h => hm (by rw [h])
  constructor <;> intro h
  · rwa [straighten_injOn (isSlope_quadSlope l).isScale (straighten_mem (isSlope_quadSlope l).isScale hw) hw
      (straighten_eq_of_weight_eq_zero hne h)] at h
  · rwa [straighten_eq_of_weight_eq_zero hne h]

/-- **The frontier**: where a weight of the other side vanishes. -/
theorem cellMap_mem_frontier_iff (l : Fin 5) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    cellMap τ l w ∈ frontier ballSpace ↔
      ∃ m, layerSide m ≠ layerSide l ∧ weight l w m = 0 := by
  have hv := straighten_mem (isSlope_quadSlope l).isScale hw
  rw [← onFloor_or_onRoof_iff (weight_self l w), ← onFloor_or_onRoof_straighten l hw,
    mem_frontier_ballSpace_iff (cellMap_mem τ l hw), ← fibreHeight_eq_zero_iff τ l hv,
    ← fibreHeight_eq_roofLevel_iff τ l hv]
  rfl

/-- **The common points of the two sides have equal weights and conversely.** -/
theorem cellMap_eq_of_weight_eq {k l : Fin 5} (hkl : layerSide k ≠ layerSide l)
    {w w' : ℝ × ℝ × ℝ} (hw : w ∈ solid) (hw' : w' ∈ solid) (h : weight k w = weight l w') :
    cellMap τ k w = cellMap τ l w' := by
  have hne : k ≠ l := fun e => hkl (by rw [e])
  have hv := straighten_mem (isSlope_quadSlope k).isScale hw
  have hv' := straighten_mem (isSlope_quadSlope l).isScale hw'
  have he := (weight_straighten_eq_iff hne hw hw').2 h
  have hp : place k (straighten 1 (quadSlope k) w) = place l (straighten 1 (quadSlope l) w') := by
    rw [place_eq_sum, place_eq_sum, he]
  show layerMap τ k _ = layerMap τ l _
  refine Prod.ext (congrArg Prod.fst hp :) (Prod.ext (congrArg Prod.snd hp :) ?_)
  show fibreHeight τ k _ = fibreHeight τ l _
  have hl : weight k (straighten 1 (quadSlope k) w) l = 0 := by rw [he, weight_self]
  rcases (onFloor_or_onRoof_iff (weight_self k _)).2 ⟨l, hkl.symm, hl⟩ with hf | hr
  · rw [(fibreHeight_eq_zero_iff τ k hv).2 hf, (fibreHeight_eq_zero_iff τ l hv').2 (he ▸ hf)]
  · rw [(fibreHeight_eq_roofLevel_iff τ k hv).2 hr, (fibreHeight_eq_roofLevel_iff τ l hv').2 (he ▸ hr),
      hp]

/-- **Equal points of the frontier have equal weights.** -/
theorem weight_eq_of_frontier {k l : Fin 5} {w w' : ℝ × ℝ × ℝ} (hw : w ∈ solid)
    (hw' : w' ∈ solid) (h : cellMap τ k w = cellMap τ l w')
    (hf : cellMap τ k w ∈ frontier ballSpace) : weight k w = weight l w' := by
  rcases eq_or_ne k l with rfl | hne
  · rw [injOn_cellMap τ k hw hw' h]
  have hv := straighten_mem (isSlope_quadSlope k).isScale hw
  have hv' := straighten_mem (isSlope_quadSlope l).isScale hw'
  rw [← weight_straighten_eq_iff hne hw hw']
  have hfl := (mem_frontier_ballSpace_iff (cellMap_mem τ k hw)).1 hf
  simp only [cellMap, layerMap, Prod.mk.injEq] at h hfl
  obtain ⟨e₁, e₂, e₃⟩ := h
  have hp := Prod.ext e₁ e₂
  have hsum : ∀ j x, ∑ i, weight j x i • position i = place j x := fun j x =>
    (place_eq_sum j x).symm
  rcases hfl with h₀ | h₁
  · exact eq_of_onFloor ((fibreHeight_eq_zero_iff τ k hv).1 h₀)
      ((fibreHeight_eq_zero_iff τ l hv').1 (e₃ ▸ h₀)) (weight_nonneg k hv) (weight_nonneg l hv')
      (sum_weight k _) (sum_weight l _) (by rw [hsum, hsum, hp])
  · exact eq_of_onRoof ((fibreHeight_eq_roofLevel_iff τ k hv).1 h₁)
      ((fibreHeight_eq_roofLevel_iff τ l hv').1 (by rw [← hp, ← e₃]; exact h₁))
      (weight_nonneg k hv) (weight_nonneg l hv') (sum_weight k _) (sum_weight l _)
      (by rw [hsum, hsum, hp])

/-- The quadrilaterals of either side cover the pentagon. -/
theorem quadDepth_nonneg_cover {p : ℝ × ℝ} (hp : 0 ≤ pentagonDepth p) :
    (0 ≤ quadDepth 1 p ∨ 0 ≤ quadDepth 4 p) ∧
      (0 ≤ quadDepth 0 p ∨ 0 ≤ quadDepth 2 p ∨ 0 ≤ quadDepth 3 p) := by
  simp [pentagonDepth, edgeForm, position] at hp
  obtain ⟨⟨p₀, p₁⟩, p₂, p₃, p₄⟩ := hp
  simp [quadDepth, sideForm, edgeForm, quad, position]
  constructor
  · by_contra! h
    obtain ⟨h₁, h₄⟩ := h
    rcases le_total p.2 0 with hy | hy
    · linarith [h₁ ⟨by linarith, by linarith⟩ (by linarith)]
    · linarith [h₄ ⟨by linarith, by linarith⟩ (by linarith)]
  · by_contra! h
    obtain ⟨h₀, h₂, h₃⟩ := h
    rcases le_total p.1 1 with hx | hx
    · linarith [h₀ ⟨by linarith, by linarith⟩ (by linarith)]
    · rcases le_total p.2 0 with hy | hy
      · linarith [h₂ ⟨by linarith, by linarith⟩ (by linarith)]
      · linarith [h₃ ⟨by linarith, by linarith⟩ (by linarith)]

/-- **Each side covers the ball.** -/
theorem exists_cellMap_side (hτ : ∀ l, Continuous (τ l)) (i : Bool) {x : ℝ × ℝ × ℝ} (hx : x ∈ ballSpace) :
    ∃ l, layerSide l = i ∧ ∃ w ∈ solid, cellMap τ l w = x := by
  obtain ⟨c₄, e₄, e₁, c₂, e₂, e₀, e₃⟩ := upperLevel_chain (x.1, x.2.1)
  obtain ⟨hp, h₀, h₁⟩ := hx
  set p := (x.1, x.2.1)
  have hflat : ∀ l, quadDepth l p < 0 → upperLevel l p = lowerLevel l p := fun l h =>
    upperLevel_eq_lowerLevel h.le
  obtain ⟨q₁, q₀⟩ := quadDepth_nonneg_cover hp
  suffices ∃ l, layerSide l = i ∧ 0 ≤ quadDepth l p ∧
      lowerLevel l p ≤ x.2.2 ∧ x.2.2 ≤ upperLevel l p by
    obtain ⟨l, hl, hd, hz⟩ := this
    exact ⟨l, hl, exists_cellMap_eq τ hτ l hd hz⟩
  cases i
  · rcases le_or_gt x.2.2 (upperLevel 4 p) with h | h
    · rcases le_or_gt 0 (quadDepth 4 p) with hd | hd
      · exact ⟨4, rfl, hd, by linarith, h⟩
      · exact ⟨1, rfl, q₁.resolve_right hd.not_ge, by linarith [hflat 4 hd], by linarith⟩
    · exact ⟨1, rfl, not_lt.1 fun hd => by linarith [hflat 1 hd], by linarith, by linarith⟩
  · rcases le_or_gt x.2.2 (upperLevel 2 p) with h | h
    · rcases le_or_gt 0 (quadDepth 2 p) with hd | hd
      · exact ⟨2, rfl, hd, by linarith, h⟩
      · have := hflat 2 hd
        rcases le_or_gt 0 (quadDepth 0 p) with hd₀ | hd₀
        · exact ⟨0, rfl, hd₀, by linarith, by linarith [lowerLevel_le_upperLevel 0 p]⟩
        · exact ⟨3, rfl, (q₀.resolve_left hd₀.not_ge).resolve_left hd.not_ge,
            by linarith [hflat 0 hd₀], by linarith⟩
    · rcases le_or_gt x.2.2 (upperLevel 0 p) with h' | h'
      · exact ⟨0, rfl, not_lt.1 fun hd => by linarith [hflat 0 hd], by linarith, h'⟩
      · exact ⟨3, rfl, not_lt.1 fun hd => by linarith [hflat 3 hd], by linarith, by linarith⟩

end DefectTQFT.MoveBall

end

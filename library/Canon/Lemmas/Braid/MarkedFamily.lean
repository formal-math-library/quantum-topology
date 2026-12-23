/-
The marked word of a marked family of polygonal links.
-/
import Canon.Lemmas.Braid.ConfLoop.HolonomyMarked
import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Canon.Lemmas.Braid.PolyAngle
import Canon.Lemmas.PLAlexander.LensFamilyDefs
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The marked word of a marked family of polygonal links

The corners of a marked family of polygonal links (`PolyLink.IsMarkedFamily`) are closed braids
around the vertical axis with the same vertical projection. This file shows that their braids
are, up to conjugacy, the braids of the braid words of one marked word
(`PolyLink.IsMarkedFamily.exists_markedWord`): the `l`-th marked crossing of the family gives the
letter with the mark `l`, whose sign in the corner `ε` is `ε l`.

The strands of all corners are taken with respect to one angle of the common projection, so that
they have the same distances from the axis and differ only in their heights. The holonomy is
read from a base angle that is not the angle of a marked crossing; the marked crossings then
are the crossings of `Braid.Holonomy.exists_markedWord`, the point that is farther from the axis
just before the crossing being determined by the sign of the crossing of the two edges.

## Main results

* `Braid.exists_edge_polyPath`: every point of the path of a polygonal link lies on an edge, at a
  place that the paths of all variants of the link share.
* `Braid.IsAngle.of_sameProj`: an angle of a system of curves is an angle of every system with
  the same vertical projection.
* `Braid.exists_base_angle`: finitely many points off the axis have polar angles in one open
  full turn.
* `Braid.edgeRadius_sub_edgeRadius`: the difference of the distances from the axis along two
  edges that pass through one vertical line.
* `Braid.exists_crossing`: two strands of a polygonal link whose edges cross counterclockwise
  exchange their distances from the axis.
* `PolyLink.IsMarkedFamily.exists_markedWord_strands`: the marked word of a marked family,
  with the slots of the strands of the link, the permutation of the word and the places and
  slots of its marked letters.
* `PolyLink.IsMarkedFamily.exists_markedWord`: one marked word for all corners of a marked
  family.
-/

open PolyLink Real Set

namespace Braid

variable {n : ℕ}

/-! ### Polygons with moved vertices -/

/-- The periodic sequence of the images of the vertices of a nonempty list consists of the images
of the terms of the periodic sequence of the vertices. -/
theorem vertexSeq_map {l : List R3} (hl : l ≠ []) (S : R3 → R3) (j : ℤ) :
    vertexSeq (l.map S) j = S (vertexSeq l j) := by
  have hl' : l.map S ≠ [] := by simpa using hl
  rw [vertexSeq_eq_getElem hl', vertexSeq_eq_getElem hl]
  simp

/-- While the path of a component of a polygonal link runs along the edge number `j`, the path
of a variant runs along the edge between the images of the two end points, at the same place. -/
theorem polyPath_mapVertices_of_mem {P : PolyLink n} {i : Fin n} (hne : P i ≠ []) (S : R3 → R3)
    {j : ℤ} {t : ℝ} (h1 : (j : ℝ) ≤ (P i).length / (2 * π) * t)
    (h2 : (P i).length / (2 * π) * t ≤ j + 1) :
    polyPath (P.mapVertices S) i t =
      AffineMap.lineMap (S (vertexSeq (P i) j)) (S (vertexSeq (P i) (j + 1)))
        ((P i).length / (2 * π) * t - j) := by
  have h3 : polyPath (P.mapVertices S) i t =
      polyCurve (vertexSeq ((P i).map S)) ((P i).length / (2 * π) * t) := by
    simp [polyPath, mapVertices]
  rw [h3, polyCurve_of_mem _ h1 h2, vertexSeq_map hne, vertexSeq_map hne]

/-- **Every point of the path of a polygonal link lies on an edge, at a place that the paths of
all variants of the link share**: at the same parameter, the path of the variant under `S` is at
the same place of the edge between the images of the two end points. -/
theorem exists_edge_polyPath {P : PolyLink n} (hne : ∀ i, P i ≠ []) (i : Fin n) (t : ℝ) :
    ∃ e ∈ P.edges, ∃ s ∈ Icc (0 : ℝ) 1, ∀ S : R3 → R3,
      polyPath (P.mapVertices S) i t = AffineMap.lineMap (S e.1) (S e.2) s := by
  set u := (P i).length / (2 * π) * t with hu
  refine ⟨(vertexSeq (P i) ⌊u⌋, vertexSeq (P i) (⌊u⌋ + 1)),
    ⟨i, vertexSeq_mem_edgeList (hne i) _⟩, u - ⌊u⌋,
    ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩, fun S => ?_⟩
  exact polyPath_mapVertices_of_mem (hne i) S (Int.floor_le u) (Int.lt_floor_add_one u).le

/-! ### Angles and strands of curves with the same projection -/

section Proj

variable {C : Type*} {γ γ' : C → ℝ → R3} {d : C → ℕ} {Θ : C → ℝ → ℝ}

/-- The distance from the axis only depends on the projection of the point. -/
theorem axisDist_congr {p q : R3} (h : SameProj p q) : axisDist p = axisDist q := by
  rw [axisDist, axisDist, h.1, h.2]

/-- An angle of a system of curves is an angle of every system of curves with the same vertical
projection. -/
theorem IsAngle.of_sameProj (h : IsAngle γ d Θ) (hp : ∀ c t, SameProj (γ' c t) (γ c t)) :
    IsAngle γ' d Θ where
  continuous := h.continuous
  strictMono := h.strictMono
  add_two_pi := h.add_two_pi
  axisDist_pos c t := by
    rw [axisDist_congr (hp c t)]
    exact h.axisDist_pos c t
  coord_zero c t := by
    rw [axisDist_congr (hp c t), (hp c t).1]
    exact h.coord_zero c t
  coord_one c t := by
    rw [axisDist_congr (hp c t), (hp c t).2]
    exact h.coord_one c t

/-- The distances from the axis of the strands only depend on the projection of the curves. -/
theorem strandRadius_congr (hp : ∀ c t, SameProj (γ' c t) (γ c t)) :
    strandRadius γ' d Θ = strandRadius γ d Θ := by
  funext a θ
  exact axisDist_congr (hp _ _)

/-- The parameter of a strand is a strictly increasing function of the angle. -/
theorem IsAngle.strictMono_strandParam (h : IsAngle γ d Θ) (a : Σ c, Fin (d c)) :
    StrictMono (strandParam d Θ a) := by
  intro θ θ' hθ
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := (h.strictMono a.1).monotone hcon
  rw [h.apply_strandParam, h.apply_strandParam] at h1
  linarith

end Proj

/-! ### The base angle -/

/-- **Every continuous path of configurations of distinct points has a holonomy over the full
turn from any angle.** -/
theorem exists_holonomy_add {m : ℕ} {r z : Fin (m + 1) → ℝ → ℝ} (hr : ∀ a, Continuous (r a))
    (hz : ∀ a, Continuous (z a)) (hinj : ∀ θ a b, a ≠ b → r a θ ≠ r b θ ∨ z a θ ≠ z b θ)
    (φ : ℝ) : ∃ g : BraidGroup (m + 1), Holonomy r z φ (φ + 2 * π) g := by
  obtain ⟨g, hg⟩ := exists_holonomy (r := fun a θ => r a (θ + φ)) (z := fun a θ => z a (θ + φ))
    (fun a => (hr a).comp (continuous_id.add continuous_const))
    (fun a => (hz a).comp (continuous_id.add continuous_const)) (fun θ _ a b hab => hinj _ a b hab)
  have h1 := hg.comp_add (-φ)
  simp only [neg_add_cancel_right, sub_neg_eq_add, zero_add] at h1
  rw [add_comm (2 * π) φ] at h1
  exact ⟨g, h1⟩

/-- The strands of a point set have a holonomy over the full turn from any angle. -/
theorem IsStrands.exists_holonomy {m : ℕ} {S : Set R3} {r z : Fin (m + 1) → ℝ → ℝ}
    (h : IsStrands S r z) (φ : ℝ) : ∃ g : BraidGroup (m + 1), Holonomy r z φ (φ + 2 * π) g := by
  refine exists_holonomy_add h.continuous_radius h.continuous_height (fun θ a b hab => ?_) φ
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact hab (h.injective θ a b hcon.1 hcon.2)

/-- **A base angle for finitely many points off the axis**: an angle `φ` such that every one of
the points has a polar angle strictly between `φ` and `φ + 2π`. -/
theorem exists_base_angle {k : ℕ} {x : Fin k → R3} (hx : ∀ l, x l 0 ≠ 0 ∨ x l 1 ≠ 0) :
    ∃ (φ : ℝ) (ρ θ : Fin k → ℝ), ∀ l, 0 < ρ l ∧ θ l ∈ Ioo φ (φ + 2 * π) ∧
      x l = ClosedBraid.cyl (ρ l, x l 2) (θ l) := by
  choose ρ ψ hρ hψ using fun l => exists_cyl (hx l)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  -- an angle that is not a polar angle of one of the points
  have hcount : Set.Countable (⋃ l, range fun j : ℤ => ψ l + j * (2 * π)) :=
    Set.countable_iUnion fun l => Set.countable_range _
  obtain ⟨φ, hφ⟩ := (hcount.dense_compl ℝ).nonempty
  have hmod : ∀ l, toIocMod h2pi φ (ψ l) = ψ l - (toIocDiv h2pi φ (ψ l) : ℝ) * (2 * π) := by
    intro l
    rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
  refine ⟨φ, ρ, fun l => toIocMod h2pi φ (ψ l), fun l =>
    ⟨hρ l, ⟨(toIocMod_mem_Ioc h2pi φ (ψ l)).1, ?_⟩, ?_⟩⟩
  · refine lt_of_le_of_ne (toIocMod_mem_Ioc h2pi φ (ψ l)).2 fun heq => hφ ?_
    refine mem_iUnion.2 ⟨l, -(toIocDiv h2pi φ (ψ l)) - 1, ?_⟩
    have heq' : toIocMod h2pi φ (ψ l) = φ + 2 * π := heq
    rw [hmod] at heq'
    show ψ l + ((-(toIocDiv h2pi φ (ψ l)) - 1 : ℤ) : ℝ) * (2 * π) = φ
    push_cast
    linarith
  · have h0 : x l 0 = ρ l * cos (ψ l) := by rw [hψ l]; rfl
    have h1 : x l 1 = ρ l * sin (ψ l) := by rw [hψ l]; rfl
    refine ext3 ?_ ?_ rfl
    · show x l 0 = ρ l * cos (toIocMod h2pi φ (ψ l))
      rw [hmod, cos_sub_int_mul_two_pi, h0]
    · show x l 1 = ρ l * sin (toIocMod h2pi φ (ψ l))
      rw [hmod, sin_sub_int_mul_two_pi, h1]

/-! ### The strands of a polygonal link near an angle -/

section Edges

variable {P : PolyLink n} {d : Fin n → ℕ} {Θ : Fin n → ℝ → ℝ}

/-- **Just before an angle a strand of a polygonal link runs along one edge.** -/
theorem exists_edge_before (hne : ∀ i, P i ≠ []) (hΘ : IsAngle (polyPath P) d Θ)
    (a : Σ c, Fin (d c)) (θ₀ : ℝ) :
    ∃ e ∈ P.edges, ∃ η : ℝ, 0 < η ∧ ∀ θ ∈ Icc (θ₀ - η) θ₀,
      polyPath P a.1 (strandParam d Θ a θ) ∈ segment ℝ e.1 e.2 := by
  have hlen : (0 : ℝ) < (P a.1).length := Nat.cast_pos.2 (List.length_pos_iff.2 (hne a.1))
  have hL : (0 : ℝ) < (P a.1).length / (2 * π) := by positivity
  set u : ℝ → ℝ := fun θ => (P a.1).length / (2 * π) * strandParam d Θ a θ with hu
  have hcont : Continuous u := continuous_const.mul (hΘ.continuous_strandParam a)
  have hmono : Monotone u := fun θ θ' hθ =>
    mul_le_mul_of_nonneg_left ((hΘ.strictMono_strandParam a).monotone hθ) hL.le
  set j : ℤ := ⌈u θ₀⌉ - 1 with hj
  have hj1 : (j : ℝ) < u θ₀ := by
    have := Int.ceil_lt_add_one (u θ₀)
    rw [hj]
    push_cast
    linarith
  have hj2 : u θ₀ ≤ j + 1 := by
    have := Int.le_ceil (u θ₀)
    rw [hj]
    push_cast
    linarith
  have hopen : ∀ᶠ θ in nhds θ₀, (j : ℝ) < u θ := hcont.continuousAt.eventually (lt_mem_nhds hj1)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  refine ⟨(vertexSeq (P a.1) j, vertexSeq (P a.1) (j + 1)),
    ⟨a.1, vertexSeq_mem_edgeList (hne a.1) j⟩, η / 2, by positivity, fun θ hθ => ?_⟩
  have h1 : (j : ℝ) < u θ := hball (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2])
  have h2 : u θ ≤ j + 1 := (hmono hθ.2).trans hj2
  have h3 : polyPath P a.1 (strandParam d Θ a θ) = polyCurve (vertexSeq (P a.1)) (u θ) := rfl
  rw [h3, polyCurve_of_mem _ h1.le h2]
  exact lineMap_mem_segment ℝ _ _ ⟨by linarith, by linarith⟩

/-- **Just after an angle a strand of a polygonal link runs along one edge.** -/
theorem exists_edge_after (hne : ∀ i, P i ≠ []) (hΘ : IsAngle (polyPath P) d Θ)
    (a : Σ c, Fin (d c)) (θ₀ : ℝ) :
    ∃ e ∈ P.edges, ∃ η : ℝ, 0 < η ∧ ∀ θ ∈ Icc θ₀ (θ₀ + η),
      polyPath P a.1 (strandParam d Θ a θ) ∈ segment ℝ e.1 e.2 := by
  have hlen : (0 : ℝ) < (P a.1).length := Nat.cast_pos.2 (List.length_pos_iff.2 (hne a.1))
  have hL : (0 : ℝ) < (P a.1).length / (2 * π) := by positivity
  set u : ℝ → ℝ := fun θ => (P a.1).length / (2 * π) * strandParam d Θ a θ with hu
  have hcont : Continuous u := continuous_const.mul (hΘ.continuous_strandParam a)
  have hmono : Monotone u := fun θ θ' hθ =>
    mul_le_mul_of_nonneg_left ((hΘ.strictMono_strandParam a).monotone hθ) hL.le
  set j : ℤ := ⌊u θ₀⌋ with hj
  have hj1 : (j : ℝ) ≤ u θ₀ := Int.floor_le _
  have hj2 : u θ₀ < j + 1 := Int.lt_floor_add_one _
  have hopen : ∀ᶠ θ in nhds θ₀, u θ < j + 1 := hcont.continuousAt.eventually (gt_mem_nhds hj2)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  refine ⟨(vertexSeq (P a.1) j, vertexSeq (P a.1) (j + 1)),
    ⟨a.1, vertexSeq_mem_edgeList (hne a.1) j⟩, η / 2, by positivity, fun θ hθ => ?_⟩
  have h1 : (j : ℝ) ≤ u θ := hj1.trans (hmono hθ.1)
  have h2 : u θ < j + 1 := hball (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2])
  have h3 : polyPath P a.1 (strandParam d Θ a θ) = polyCurve (vertexSeq (P a.1)) (u θ) := rfl
  rw [h3, polyCurve_of_mem _ h1 h2.le]
  exact lineMap_mem_segment ℝ _ _ ⟨by linarith, by linarith⟩

/-- **The difference of the distances from the axis along two edges that pass through one
vertical line**: at the angle `θ` it is the signed distance, from the vertical plane at the
angle `θ`, of the points of the two edges on the line, times the signed area of the directions
of the two edges, divided by a factor which is positive in the angular ranges of the edges. -/
theorem edgeRadius_sub_edgeRadius {A B A' B' : R3} {s s' θ : ℝ}
    (hp : SameProj (AffineMap.lineMap A B s) (AffineMap.lineMap A' B' s'))
    (hD : turn A θ - turn B θ ≠ 0) (hD' : turn A' θ - turn B' θ ≠ 0) :
    edgeRadius A B θ - edgeRadius A' B' θ =
      turn (AffineMap.lineMap A B s) θ * cross2 (B - A) (B' - A') /
        ((turn A θ - turn B θ) * (turn A' θ - turn B' θ)) := by
  obtain ⟨h0, h1⟩ := hp
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] at h0 h1
  rw [edgeRadius, edgeRadius, div_sub_div _ _ hD hD', div_left_inj' (mul_ne_zero hD hD')]
  simp only [turn, cross2, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  linear_combination
    (-(B' 1 - A' 1) * ((B 0 - A 0) * sin θ - (B 1 - A 1) * cos θ)) * h0 +
      ((B' 0 - A' 0) * ((B 0 - A 0) * sin θ - (B 1 - A 1) * cos θ)) * h1

/-- The difference of the distances from the axis of two strands of a polygonal link that pass,
at the angle `θ₀`, through one vertical line, at an angle `θ` at which the strands are still on
the edges `e` and `e'` on which they are at the angle `θ₀`: a positive multiple of
`sin (θ - θ₀)` times the signed area of the directions of the two edges. -/
theorem exists_strandRadius_sub_eq (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2)
    (hΘ : IsAngle (polyPath P) d Θ) {a b : Σ c, Fin (d c)} {θ₀ θ : ℝ}
    (hr : strandRadius (polyPath P) d Θ a θ₀ = strandRadius (polyPath P) d Θ b θ₀)
    {e e' : R3 × R3} (he : e ∈ P.edges) (he' : e' ∈ P.edges)
    (h0 : polyPath P a.1 (strandParam d Θ a θ₀) ∈ segment ℝ e.1 e.2)
    (h0' : polyPath P b.1 (strandParam d Θ b θ₀) ∈ segment ℝ e'.1 e'.2)
    (h1 : polyPath P a.1 (strandParam d Θ a θ) ∈ segment ℝ e.1 e.2)
    (h1' : polyPath P b.1 (strandParam d Θ b θ) ∈ segment ℝ e'.1 e'.2) :
    ∃ q : ℝ, 0 < q ∧ strandRadius (polyPath P) d Θ a θ - strandRadius (polyPath P) d Θ b θ =
      q * sin (θ - θ₀) * cross2 (e.2 - e.1) (e'.2 - e'.1) := by
  rw [hΘ.apply_strandParam_eq] at h0 h0' h1 h1'
  obtain ⟨hA, hB, hra, -⟩ := eq_edge_of_mem_segment (hpos e he) (hΘ.strandRadius_pos a θ) h1
  obtain ⟨hA', hB', hrb, -⟩ := eq_edge_of_mem_segment (hpos e' he') (hΘ.strandRadius_pos b θ) h1'
  have hD := turn_sub_pos (hpos e he) hA hB
  have hD' := turn_sub_pos (hpos e' he') hA' hB'
  rw [segment_eq_image_lineMap] at h0 h0'
  obtain ⟨s, -, hs⟩ := h0
  obtain ⟨s', -, hs'⟩ := h0'
  have hp : SameProj (AffineMap.lineMap e.1 e.2 s : R3) (AffineMap.lineMap e'.1 e'.2 s') := by
    rw [hs, hs']
    constructor
    · show strandRadius (polyPath P) d Θ a θ₀ * cos θ₀ =
        strandRadius (polyPath P) d Θ b θ₀ * cos θ₀
      rw [hr]
    · show strandRadius (polyPath P) d Θ a θ₀ * sin θ₀ =
        strandRadius (polyPath P) d Θ b θ₀ * sin θ₀
      rw [hr]
  refine ⟨strandRadius (polyPath P) d Θ a θ₀ /
    ((turn e.1 θ - turn e.2 θ) * (turn e'.1 θ - turn e'.2 θ)),
    div_pos (hΘ.strandRadius_pos a θ₀) (mul_pos hD hD'), ?_⟩
  rw [hra, hrb, edgeRadius_sub_edgeRadius hp hD.ne' hD'.ne', hs, turn_cyl]
  ring

/-- **Two strands of a polygonal link whose edges cross counterclockwise exchange their
distances from the axis.** Let the strands `a` and `b` of a polygonal link, all of whose edges
run counterclockwise around the axis, pass at the angle `θ₀` through two points on one vertical
line, and let the direction of every edge through the point of `b` be counterclockwise from
the direction of every edge through the point of `a`. Then `a` is nearer to the axis than `b`
just before `θ₀` and farther from it just after `θ₀`. -/
theorem exists_crossing (hne : ∀ i, P i ≠ []) (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2)
    (hΘ : IsAngle (polyPath P) d Θ) (a b : Σ c, Fin (d c)) (θ₀ : ℝ)
    (hr : strandRadius (polyPath P) d Θ a θ₀ = strandRadius (polyPath P) d Θ b θ₀)
    (hdet : ∀ e ∈ P.edges, polyPath P a.1 (strandParam d Θ a θ₀) ∈ segment ℝ e.1 e.2 →
      ∀ e' ∈ P.edges, polyPath P b.1 (strandParam d Θ b θ₀) ∈ segment ℝ e'.1 e'.2 →
        0 < cross2 (e.2 - e.1) (e'.2 - e'.1)) :
    ∃ η : ℝ, 0 < η ∧
      (∀ t ∈ Ico (θ₀ - η) θ₀,
        strandRadius (polyPath P) d Θ a t < strandRadius (polyPath P) d Θ b t) ∧
      ∀ t ∈ Ioc θ₀ (θ₀ + η),
        strandRadius (polyPath P) d Θ b t < strandRadius (polyPath P) d Θ a t := by
  obtain ⟨e₁, he₁, η₁, hη₁, h₁⟩ := exists_edge_before hne hΘ a θ₀
  obtain ⟨e₁', he₁', η₁', hη₁', h₁'⟩ := exists_edge_before hne hΘ b θ₀
  obtain ⟨e₂, he₂, η₂, hη₂, h₂⟩ := exists_edge_after hne hΘ a θ₀
  obtain ⟨e₂', he₂', η₂', hη₂', h₂'⟩ := exists_edge_after hne hΘ b θ₀
  have hpi := pi_pos
  refine ⟨min (min η₁ η₁') (min (min η₂ η₂') (π / 2)), by positivity, fun t ht => ?_,
    fun t ht => ?_⟩
  · have hm1 : min (min η₁ η₁') (min (min η₂ η₂') (π / 2)) ≤ η₁ :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : min (min η₁ η₁') (min (min η₂ η₂') (π / 2)) ≤ η₁' :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : min (min η₁ η₁') (min (min η₂ η₂') (π / 2)) ≤ π / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmem : θ₀ ∈ Icc (θ₀ - η₁) θ₀ := ⟨by linarith, le_rfl⟩
    have hmem' : θ₀ ∈ Icc (θ₀ - η₁') θ₀ := ⟨by linarith, le_rfl⟩
    obtain ⟨q, hq, hqe⟩ := exists_strandRadius_sub_eq hpos hΘ hr he₁ he₁' (h₁ θ₀ hmem)
      (h₁' θ₀ hmem') (h₁ t ⟨by linarith [ht.1], ht.2.le⟩) (h₁' t ⟨by linarith [ht.1], ht.2.le⟩)
    have hsin : sin (t - θ₀) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
    have hc := hdet e₁ he₁ (h₁ θ₀ hmem) e₁' he₁' (h₁' θ₀ hmem')
    have : q * sin (t - θ₀) * cross2 (e₁.2 - e₁.1) (e₁'.2 - e₁'.1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq hsin) hc
    linarith
  · have hm1 : min (min η₁ η₁') (min (min η₂ η₂') (π / 2)) ≤ η₂ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hm2 : min (min η₁ η₁') (min (min η₂ η₂') (π / 2)) ≤ η₂' :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hm3 : min (min η₁ η₁') (min (min η₂ η₂') (π / 2)) ≤ π / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmem : θ₀ ∈ Icc θ₀ (θ₀ + η₂) := ⟨le_rfl, by linarith⟩
    have hmem' : θ₀ ∈ Icc θ₀ (θ₀ + η₂') := ⟨le_rfl, by linarith⟩
    obtain ⟨q, hq, hqe⟩ := exists_strandRadius_sub_eq hpos hΘ hr he₂ he₂' (h₂ θ₀ hmem)
      (h₂' θ₀ hmem') (h₂ t ⟨ht.1.le, by linarith [ht.2]⟩) (h₂' t ⟨ht.1.le, by linarith [ht.2]⟩)
    have hsin : 0 < sin (t - θ₀) :=
      sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    have hc := hdet e₂ he₂ (h₂ θ₀ hmem) e₂' he₂' (h₂' θ₀ hmem')
    have : 0 < q * sin (t - θ₀) * cross2 (e₂.2 - e₂.1) (e₂'.2 - e₂'.1) :=
      mul_pos (mul_pos hq hsin) hc
    linarith

end Edges

end Braid

/-! ### The marked word -/

namespace PolyLink

open Braid

variable {n k : ℕ}

/-- **The marked word of a marked family, with its strands.** Let `Θ` be an angle of the path
of a marked family of polygonal links with `k` marked crossings. Then there are a marked word
`w`, a numbering `κ` of the strands of the link by the slots of the word, a base angle `φ`, the
pairwise distinct angles `θ l` of the marked crossings, between `φ` and `φ + 2π`, and the
strands `aX l` and `ac l` that pass through the points `X l` and `c l` at the angle `θ l`, such
that: every mark is on exactly one letter; the marked letters are in the order of the angles
`θ l`; the strand that starts a turn in the slot of a strand of the link starts the next turn in
the slot of the next strand of the same component; the strands at the left and at the right
position of the letter with the mark `l` start the turn in the slots of `ac l` and `aX l` if
`up l` is true, and of `aX l` and `ac l` otherwise; and the braid of every corner `ε` is
conjugate to the braid of the word in which the letter with the mark `l` has the sign `ε l`. -/
theorem IsMarkedFamily.exists_markedWord_strands {P : PolyLink n}
    {S : (Fin k → Bool) → R3 → R3} {X c : Fin k → R3} {up : Fin k → Bool}
    (h : P.IsMarkedFamily S X c up) (hn : 0 < n) {d : Fin n → ℕ} {Θ : Fin n → ℝ → ℝ}
    (hΘ : IsAngle (polyPath P) d Θ) :
    ∃ (N : ℕ) (w : MarkedWord (N + 1) k) (κ : (Σ i, Fin (d i)) ≃ Fin (N + 1)) (φ : ℝ)
      (θ : Fin k → ℝ) (aX ac : Fin k → Σ i, Fin (d i)),
      w.IsMarked ∧ (∀ l, θ l ∈ Ioo φ (φ + 2 * π)) ∧ Function.Injective θ ∧
      (∀ l, polyPath P (aX l).1 (strandParam d Θ (aX l) (θ l)) = X l) ∧
      (∀ l, polyPath P (ac l).1 (strandParam d Θ (ac l) (θ l)) = c l) ∧
      (∀ l l', θ l < θ l' → w.markIdx l < w.markIdx l') ∧
      (∀ a, w.perm (κ a) = κ (Equiv.sigmaCongrRight (fun i => finRotate (d i)) a)) ∧
      (∀ l (hl : w.markIdx l < w.length),
        w.slotAt ⟨w.markIdx l, hl⟩ true = κ (if up l then ac l else aX l) ∧
        w.slotAt ⟨w.markIdx l, hl⟩ false = κ (if up l then aX l else ac l)) ∧
      ∀ ε, ∃ g : BraidGroup (N + 1), Braids (P.mapVertices (S ε)) ⟨N + 1, g⟩ ∧
        IsConj g (BraidGroup.mk (N + 1) (FreeGroup.mk (w.resolve ε))) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : ∀ i, P i ≠ [] := fun i =>
    List.length_pos_iff.1 (by have := h.embedded.three_le i; omega)
  have hneε : ∀ ε i, P.mapVertices (S ε) i ≠ [] := fun ε i => by
    rw [mapVertices_apply]
    simpa using hne i
  have hw := isWinding_polyPath h.embedded h.pos
  -- the numbering of the strands
  have : Nonempty (Σ i, Fin (d i)) := ⟨⟨⟨0, hn⟩, ⟨0, hΘ.winding_pos _⟩⟩⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Σ i, Fin (d i))).ne'
  have e : (Σ i, Fin (d i)) ≃ Fin (N + 1) := by
    have e0 := Finite.equivFin (Σ i, Fin (d i))
    rw [hN] at e0
    exact e0
  -- the corners have the projection of `P`
  have hproj : ∀ ε i t, SameProj (polyPath (P.mapVertices (S ε)) i t) (polyPath P i t) := by
    intro ε i t
    obtain ⟨e₀, -, s, -, hs⟩ := exists_edge_polyPath hne i t
    have h1 := hs id
    rw [mapVertices_id] at h1
    rw [hs (S ε), h1]
    exact (h.sameProj ε e₀.1).lineMap (h.sameProj ε e₀.2) s
  have hwε : ∀ ε, IsWinding (polyPath (P.mapVertices (S ε))) := fun ε =>
    isWinding_polyPath (h.embedded_corner ε) (h.pos_corner ε)
  have hΘε : ∀ ε, IsAngle (polyPath (P.mapVertices (S ε))) d Θ := fun ε =>
    hΘ.of_sameProj (hproj ε)
  -- the strands of the corners: common distances from the axis, heights of the corners
  set r : Fin (N + 1) → ℝ → ℝ := fun a => strandRadius (polyPath P) d Θ (e.symm a) with hr
  set z₀ : Fin (N + 1) → ℝ → ℝ := fun a => strandHeight (polyPath P) d Θ (e.symm a) with hz₀
  set z : (Fin k → Bool) → Fin (N + 1) → ℝ → ℝ :=
    fun ε a => strandHeight (polyPath (P.mapVertices (S ε))) d Θ (e.symm a) with hz
  have hS₀ : IsStrands P.carrier r z₀ := by
    have h1 := hΘ.isStrands hw e
    rwa [iUnion_range_polyPath hne] at h1
  have hSε : ∀ ε, IsStrands (P.mapVertices (S ε)).carrier r (z ε) := by
    intro ε
    have h1 := (hΘε ε).isStrands (hwε ε) e
    rw [iUnion_range_polyPath (hneε ε), strandRadius_congr (hproj ε)] at h1
    exact h1
  have hpt : ∀ a θ, polyPath P (e.symm a).1 (strandParam d Θ (e.symm a) θ) =
      ClosedBraid.cyl (r a θ, z₀ a θ) θ := fun a θ => hΘ.apply_strandParam_eq (e.symm a) θ
  -- the edge of a strand at an angle, and the heights of the corners on it
  have hedge : ∀ a θ, ∃ e₀ ∈ P.edges, ∃ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap e₀.1 e₀.2 s = ClosedBraid.cyl (r a θ, z₀ a θ) θ ∧
      ∀ ε, z ε a θ = (AffineMap.lineMap (S ε e₀.1) (S ε e₀.2) s : R3) 2 := by
    intro a θ
    obtain ⟨e₀, he₀, s, hs, hs'⟩ :=
      exists_edge_polyPath hne (e.symm a).1 (strandParam d Θ (e.symm a) θ)
    refine ⟨e₀, he₀, s, hs, ?_, fun ε => ?_⟩
    · have h1 := hs' id
      rw [mapVertices_id, hpt] at h1
      exact h1.symm
    · show (polyPath (P.mapVertices (S ε)) (e.symm a).1 (strandParam d Θ (e.symm a) θ)) 2 = _
      rw [hs' (S ε)]
  -- the base angle and the angles of the marked crossings
  have hoff : ∀ l, c l 0 ≠ 0 ∨ c l 1 ≠ 0 := by
    intro l
    have h1 : c l ∈ ⋃ i, range (polyPath P i) := by
      rw [iUnion_range_polyPath hne]
      exact h.mem_c l
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h1
    have h2 := hΘ.axisDist_pos i t
    rw [ht] at h2
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [axisDist, hcon.1, hcon.2] at h2
    simp at h2
  obtain ⟨φ, ρ, θ, hρθ⟩ := exists_base_angle hoff
  have hρ : ∀ l, 0 < ρ l := fun l => (hρθ l).1
  have hθm : ∀ l, θ l ∈ Ioo φ (φ + 2 * π) := fun l => (hρθ l).2.1
  have hc : ∀ l, c l = ClosedBraid.cyl (ρ l, c l 2) (θ l) := fun l => (hρθ l).2.2
  have hX : ∀ l, X l = ClosedBraid.cyl (ρ l, X l 2) (θ l) := by
    intro l
    have h1 := h.sameProj_X l
    have h2 := hc l
    refine ext3 ?_ ?_ rfl
    · have h3 : c l 0 = ρ l * cos (θ l) := by rw [h2]; rfl
      exact h1.1.trans h3
    · have h3 : c l 1 = ρ l * sin (θ l) := by rw [h2]; rfl
      exact h1.2.trans h3
  have hθinj : Function.Injective θ := by
    intro l l' hll
    by_contra hne''
    refine h.angle l l' hne'' ?_
    rw [hc l, hc l', cross2_cyl, hll, sub_self, sin_zero, mul_zero]
  -- the strands through the points of the marked crossings
  have hexc : ∀ l, ∃ a, r a (θ l) = ρ l ∧ z₀ a (θ l) = c l 2 := fun l =>
    (hS₀.mem_iff (θ l) (ρ l) (c l 2) (hρ l)).1 (by rw [← hc l]; exact h.mem_c l)
  have hexX : ∀ l, ∃ a, r a (θ l) = ρ l ∧ z₀ a (θ l) = X l 2 := fun l =>
    (hS₀.mem_iff (θ l) (ρ l) (X l 2) (hρ l)).1 (by rw [← hX l]; exact h.mem_X l)
  choose ac hac using hexc
  choose aX haX using hexX
  have hptc : ∀ l, ClosedBraid.cyl (r (ac l) (θ l), z₀ (ac l) (θ l)) (θ l) = c l := fun l => by
    rw [(hac l).1, (hac l).2, ← hc l]
  have hptX : ∀ l, ClosedBraid.cyl (r (aX l) (θ l), z₀ (aX l) (θ l)) (θ l) = X l := fun l => by
    rw [(haX l).1, (haX l).2, ← hX l]
  have hneXc : ∀ l, aX l ≠ ac l := fun l hcon => h.ne l (by rw [← hptX l, ← hptc l, hcon])
  -- a strand over a marked crossing is one of its two strands, at its angle
  have hid : ∀ l a' t, t ∈ Icc φ (φ + 2 * π) →
      SameProj (ClosedBraid.cyl (r a' t, z₀ a' t) t) (X l) →
      t = θ l ∧ (a' = aX l ∨ a' = ac l) := by
    intro l a' t ht hsp
    have hmem : ClosedBraid.cyl (r a' t, z₀ a' t) t ∈ P.carrier :=
      (hS₀.mem_iff t _ _ (hS₀.radius_pos a' t)).2 ⟨a', rfl, rfl⟩
    have ht' : ∀ ζ : ℝ, ClosedBraid.cyl (r a' t, z₀ a' t) t = ClosedBraid.cyl (ρ l, ζ) (θ l) →
        t = θ l := fun ζ hζ =>
      eq_of_cyl_eq_cyl (hS₀.radius_pos a' t) (hρ l) hζ (by linarith [ht.1, (hθm l).2])
        (by linarith [ht.2, (hθm l).1])
    rcases h.eq_or_eq l _ hmem hsp with h1 | h1
    · have h2 := ht' (X l 2) (h1.trans (hX l))
      subst h2
      exact ⟨rfl, Or.inl (hS₀.eq_of_cyl_eq (h1.trans (hptX l).symm))⟩
    · have h2 := ht' (c l 2) (h1.trans (hc l))
      subst h2
      exact ⟨rfl, Or.inr (hS₀.eq_of_cyl_eq (h1.trans (hptc l).symm))⟩
  -- the outer and the inner strand just before a marked crossing
  set a : Fin k → Fin (N + 1) := fun l => if up l then ac l else aX l with ha
  set b : Fin k → Fin (N + 1) := fun l => if up l then aX l else ac l with hb
  have hab : ∀ l, a l ≠ b l := by
    intro l
    cases hup : up l
    · simpa [ha, hb, hup] using hneXc l
    · simpa [ha, hb, hup] using (hneXc l).symm
  have hra : ∀ l, r (a l) (θ l) = ρ l := by
    intro l
    cases hup : up l
    · simpa [ha, hup] using (haX l).1
    · simpa [ha, hup] using (hac l).1
  have hrb : ∀ l, r (b l) (θ l) = ρ l := by
    intro l
    cases hup : up l
    · simpa [hb, hup] using (hac l).1
    · simpa [hb, hup] using (haX l).1
  have hcross : ∀ l, ∃ η : ℝ, 0 < η ∧ (∀ t ∈ Ico (θ l - η) (θ l), r (b l) t < r (a l) t) ∧
      ∀ t ∈ Ioc (θ l) (θ l + η), r (a l) t < r (b l) t := by
    intro l
    have hanti : ∀ u v : R3, cross2 u v = -cross2 v u := fun u v => by
      simp only [cross2]
      ring
    cases hup : up l
    · have ha' : a l = aX l := by simp [ha, hup]
      have hb' : b l = ac l := by simp [hb, hup]
      rw [ha', hb']
      refine exists_crossing hne h.pos hΘ (e.symm (ac l)) (e.symm (aX l)) (θ l)
        ((hac l).1.trans (haX l).1.symm) ?_
      intro e₁ he₁ h1 e₂ he₂ h2
      rw [hpt, hptc] at h1
      rw [hpt, hptX] at h2
      have h3 := h.det l e₂ he₂ h2 e₁ he₁ h1
      rw [hup] at h3
      rw [hanti]
      simpa using h3
    · have ha' : a l = ac l := by simp [ha, hup]
      have hb' : b l = aX l := by simp [hb, hup]
      rw [ha', hb']
      refine exists_crossing hne h.pos hΘ (e.symm (aX l)) (e.symm (ac l)) (θ l)
        ((haX l).1.trans (hac l).1.symm) ?_
      intro e₁ he₁ h1 e₂ he₂ h2
      rw [hpt, hptX] at h1
      rw [hpt, hptc] at h2
      have h3 := h.det l e₁ he₁ h1 e₂ he₂ h2
      rw [hup] at h3
      simpa using h3
  have hno3 : ∀ l a', a' ≠ a l → a' ≠ b l → r a' (θ l) ≠ r (a l) (θ l) := by
    intro l a' h1 h2 hr'
    rw [hra l] at hr'
    have hsp : SameProj (ClosedBraid.cyl (r a' (θ l), z₀ a' (θ l)) (θ l)) (X l) := by
      rw [hX l, hr']
      exact ⟨rfl, rfl⟩
    have h3 := (hid l a' (θ l) ⟨(hθm l).1.le, (hθm l).2.le⟩ hsp).2
    cases hup : up l
    · have ha' : a l = aX l := by simp [ha, hup]
      have hb' : b l = ac l := by simp [hb, hup]
      rw [ha'] at h1
      rw [hb'] at h2
      exact h3.elim h1 h2
    · have ha' : a l = ac l := by simp [ha, hup]
      have hb' : b l = aX l := by simp [hb, hup]
      rw [ha'] at h1
      rw [hb'] at h2
      exact h3.elim h2 h1
  -- the heights at the marked crossings
  have hheight : ∀ ε l, if ε l = up l then z ε (ac l) (θ l) < z ε (aX l) (θ l)
      else z ε (aX l) (θ l) < z ε (ac l) (θ l) := by
    intro ε l
    obtain ⟨e₁, he₁, s₁, hs₁, hp₁, hz₁⟩ := hedge (aX l) (θ l)
    obtain ⟨e₂, he₂, s₂, hs₂, hp₂, hz₂⟩ := hedge (ac l) (θ l)
    rw [hptX] at hp₁
    rw [hptc] at hp₂
    rw [hz₁ ε, hz₂ ε]
    exact h.height ε l e₁ he₁ s₁ hs₁ hp₁ e₂ he₂ s₂ hs₂ hp₂
  have hs : ∀ l (ε : Fin k → Bool), if ε l then z ε (a l) (θ l) < z ε (b l) (θ l)
      else z ε (b l) (θ l) < z ε (a l) (θ l) := by
    intro l ε
    have h1 := hheight ε l
    cases hup : up l <;> cases hε : ε l <;> simp only [ha, hb, hup, hε] at h1 ⊢ <;> simpa using h1
  -- the heights at the other crossings
  have htie : ∀ (ε ε' : Fin k → Bool) (a' b' : Fin (N + 1)), a' ≠ b' →
      ∀ t ∈ Icc φ (φ + 2 * π), r a' t = r b' t →
      (∀ l, ¬(t = θ l ∧ (a' = a l ∧ b' = b l ∨ a' = b l ∧ b' = a l))) →
      0 < (z ε a' t - z ε b' t) * (z ε' a' t - z ε' b' t) := by
    intro ε ε' a' b' hab' t ht hrt hexc
    obtain ⟨e₁, he₁, s₁, hs₁, hp₁, hz₁⟩ := hedge a' t
    obtain ⟨e₂, he₂, s₂, hs₂, hp₂, hz₂⟩ := hedge b' t
    rw [hz₁ ε, hz₂ ε, hz₁ ε', hz₂ ε']
    refine h.tie ε ε' e₁ he₁ s₁ hs₁ e₂ he₂ s₂ hs₂ ?_ ?_ ?_
    · rw [hp₁, hp₂, hrt]
      exact ⟨rfl, rfl⟩
    · rw [hp₁, hp₂]
      exact fun hcon => hab' (hS₀.eq_of_cyl_eq hcon)
    · intro l hsp
      rw [hp₁] at hsp
      have hsp' : SameProj (ClosedBraid.cyl (r b' t, z₀ b' t) t) (X l) := by
        refine SameProj.trans ?_ hsp
        rw [hrt]
        exact ⟨rfl, rfl⟩
      obtain ⟨ht1, h1⟩ := hid l a' t ht hsp
      obtain ⟨-, h2⟩ := hid l b' t ht hsp'
      refine hexc l ⟨ht1, ?_⟩
      have h3 : (a' = aX l ∧ b' = ac l) ∨ (a' = ac l ∧ b' = aX l) := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hab'
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hab'
      cases hup : up l
      · have ha' : a l = aX l := by simp [ha, hup]
        have hb' : b l = ac l := by simp [hb, hup]
        rw [ha', hb']
        exact h3
      · have ha' : a l = ac l := by simp [ha, hup]
        have hb' : b l = aX l := by simp [hb, hup]
        rw [ha', hb']
        exact h3.symm
  -- the marked word
  obtain ⟨w, hw1, hwo, hw2⟩ := Holonomy.exists_markedWord (ι := Fin k → Bool) (r := r) (z := z)
    hS₀.continuous_radius (fun ε => (hSε ε).continuous_height) hθinj hθm hab
    (fun l => (hra l).trans (hrb l).symm) hcross hno3 (fun l ε => ε l) hs htie
  -- the slots at the base angle, in the corner of the signs `true`
  obtain ⟨g₀, hg₀⟩ := (hSε fun _ => true).exists_holonomy φ
  obtain ⟨hg₀e, hg₀s⟩ := hw2 _ g₀ hg₀
  set σ₀ : Equiv.Perm (Fin (N + 1)) :=
    slotPerm (fun a => r a φ) (fun a => z (fun _ => true) a φ) with hσ₀
  have hpat : SamePattern (fun a => r a φ) (fun a => z (fun _ => true) a φ) (fun a => r a φ)
      (fun a => z (fun _ => true) a φ) := fun a' b' hab' =>
    (hg₀.ne_or_ne ⟨le_rfl, by linarith [pi_pos]⟩ hab').imp
      (fun h1 => mul_self_pos.2 (sub_ne_zero.2 h1)) (fun h1 => mul_self_pos.2 (sub_ne_zero.2 h1))
  -- after a full turn a strand continues as the next strand of its component
  set rot : Equiv.Perm (Σ i, Fin (d i)) := Equiv.sigmaCongrRight fun i => finRotate (d i)
    with hrot
  have hturn : slotPerm (fun a => r a (φ + 2 * π)) (fun a => z (fun _ => true) a (φ + 2 * π)) =
      ((e.symm.trans rot).trans e)⁻¹ * σ₀ := by
    rw [hσ₀, ← slotPerm_relabel hpat]
    congr 1
    · funext a'
      simp only [hr, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hΘ.strandRadius_add_two_pi hw.periodic (e.symm a') φ
    · funext a'
      simp only [hz, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact (hΘε _).strandHeight_add_two_pi (hwε _).periodic (e.symm a') φ
  have hperm : ∀ a', w.perm (σ₀⁻¹ (e a')) = σ₀⁻¹ (e (rot a')) := by
    intro a'
    rw [← MarkedWord.strandPerm_resolve w fun _ => true, strandPerm_eq_toPerm_inv, ← hg₀e,
      hg₀.toPerm_eq, hturn, ← hσ₀]
    simp
  refine ⟨N, w, e.trans σ₀⁻¹, φ, θ, fun l => e.symm (aX l), fun l => e.symm (ac l), hw1, hθm,
    hθinj, fun l => ?_, fun l => ?_, hwo, hperm, fun l hl => ?_, fun ε => ?_⟩
  · rw [hpt, hptX]
  · rw [hpt, hptc]
  · obtain ⟨h1, h2⟩ := hg₀s l hl
    rw [h1, h2]
    cases hup : up l <;> simp [ha, hb, hup, hσ₀]
  · obtain ⟨g, hg⟩ := (hSε ε).exists_holonomy 0
    obtain ⟨g', hg'⟩ := (hSε ε).exists_holonomy φ
    rw [zero_add] at hg
    refine ⟨g, ⟨N, r, z ε, g, hSε ε, hg, rfl⟩, ?_⟩
    rw [← (hw2 ε g' hg').1]
    exact (hSε ε).isConj_of_holonomy hg hg'

/-- **One marked word for all corners of a marked family.** The corners of a marked family of
polygonal links with `k` marked crossings are closed braids on the same number of strands, and
there is one marked word, with every mark on exactly one letter, such that the braid of every
corner `ε` is conjugate to the braid of the word in which the letter with the mark `l` has the
sign `ε l`. -/
theorem IsMarkedFamily.exists_markedWord {P : PolyLink n} {S : (Fin k → Bool) → R3 → R3}
    {X c : Fin k → R3} {up : Fin k → Bool} (h : P.IsMarkedFamily S X c up) (hn : 0 < n) :
    ∃ (N : ℕ) (w : MarkedWord (N + 1) k), w.IsMarked ∧
      ∀ ε, ∃ g : BraidGroup (N + 1), Braids (P.mapVertices (S ε)) ⟨N + 1, g⟩ ∧
        IsConj g (BraidGroup.mk (N + 1) (FreeGroup.mk (w.resolve ε))) := by
  obtain ⟨d, Θ, hΘ⟩ := (isWinding_polyPath h.embedded h.pos).exists_isAngle
  obtain ⟨N, w, -, -, -, -, -, hw, -, -, -, -, -, -, -, H⟩ := h.exists_markedWord_strands hn hΘ
  exact ⟨N, w, hw, H⟩

end PolyLink

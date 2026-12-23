import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace SmillieAffine

open Set Filter Topology

attribute [local instance] AffineEquiv.applyMulAction

variable (v : Fin 4 → ℂ)

/-- The edge path of `v`: the union of its four edges (the first part of `quadrilateralRegion`). -/
def edgePath : Set ℂ := ⋃ i : Fin 4, segment ℝ (v i) (v (i + 1))

/-- Smillie's similarity of `[v 0, v 1]` onto `[v 3, v 2]`, spelled as in `smillieGluing`. -/
noncomputable def σ₁ (u : ℂ) : ℂ := v 3 + (v 2 - v 3) / (v 1 - v 0) * (u - v 0)

/-- Smillie's similarity of `[v 0, v 3]` onto `[v 1, v 2]`, spelled as in `smillieGluing`. -/
noncomputable def σ₂ (u : ℂ) : ℂ := v 1 + (v 2 - v 1) / (v 3 - v 0) * (u - v 0)

/-- The quotient map of the region onto Smillie's torus. -/
abbrev proj : quadrilateralRegion v → SmillieTorus v := Quot.mk _

/-- The cross product (twice the signed area of the triangle `0, a, b`) on `ℂ = ℝ²`. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- Twice the signed area of the quadrilateral (shoelace sum): positive for a counterclockwise
vertex list. -/
def signedArea : ℝ := ∑ i : Fin 4, cross (v i) (v (i + 1))

/-- The diagonal `[v k, v (k+2)]` strictly separates `v (k+1)` from `v (k+3)`. -/
def DiagSep (k : Fin 4) : Prop :=
  cross (v (k + 2) - v k) (v (k + 1) - v k) * cross (v (k + 2) - v k) (v (k + 3) - v k) < 0

/-- The vertex list read backwards from `v 0`: `v 0, v 3, v 2, v 1`. -/
def rev : Fin 4 → ℂ := fun i => v (-i)

/-- The vertex list started at `v 1`: `v 1, v 2, v 3, v 0`. -/
def rot : Fin 4 → ℂ := fun i => v (i + 1)

/-- The interior angle at the corner `v k` of a counterclockwise quadrilateral, measured from the
edge to `v (k+1)` counterclockwise to the edge to `v (k-1)`, in `(0, 2π]`. -/
noncomputable def angleAt (k : Fin 4) : ℝ :=
  toIocMod Real.two_pi_pos 0 (Complex.arg ((v (k - 1) - v k) / (v (k + 1) - v k)))

/-- The closed sector at `c` swept counterclockwise from the direction `a` through the angle `θ`. -/
def sector (c a : ℂ) (θ : ℝ) : Set ℂ :=
  {u | u = c ∨ toIcoMod Real.two_pi_pos 0 (Complex.arg ((u - c) / a)) ≤ θ}

/-- The closed ray from `c` in the direction `a`. -/
def ray (c a : ℂ) : Set ℂ := {u | ∃ t : ℝ, 0 ≤ t ∧ u = c + t * a}

/-- The similarity `u ↦ d + a (u - c)` of the plane, for a unit `a`, as a real affine
equivalence. -/
def simEquiv (c d : ℂ) (a : ℂˣ) : ℂ ≃ᵃ[ℝ] ℂ where
  toFun u := d + a * (u - c)
  invFun u := c + ((a⁻¹ : ℂˣ) : ℂ) * (u - d)
  left_inv u := by simp
  right_inv u := by simp
  linear :=
    { toFun := fun w => (a : ℂ) * w
      invFun := fun w => ((a⁻¹ : ℂˣ) : ℂ) * w
      map_add' := mul_add _
      map_smul' := fun r w => by simp only [RingHom.id_apply]; exact mul_smul_comm r _ w
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  map_vadd' p w := by
    show d + (a : ℂ) * (w + p - c) = (a : ℂ) * w + (d + (a : ℂ) * (p - c))
    ring

/-- `simEquiv` applied. -/
theorem simEquiv_apply (c d : ℂ) (a : ℂˣ) (u : ℂ) : simEquiv c d a u = d + a * (u - c) := rfl

variable {v}

/-- A simple quadrilateral has distinct vertices. -/
theorem vertex_ne (hv : IsSimpleQuadrilateral v) {i j : Fin 4} (h : i ≠ j) : v i ≠ v j :=
  fun e => h (hv.1 e)

/-- The slope of `σ₁` is not zero on a simple quadrilateral. -/
theorem slope₁_ne_zero (hv : IsSimpleQuadrilateral v) : (v 2 - v 3) / (v 1 - v 0) ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 (vertex_ne hv (by decide)))
    (sub_ne_zero.2 (vertex_ne hv (by decide)))

/-- The slope of `σ₂` is not zero on a simple quadrilateral. -/
theorem slope₂_ne_zero (hv : IsSimpleQuadrilateral v) : (v 2 - v 1) / (v 3 - v 0) ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 (vertex_ne hv (by decide)))
    (sub_ne_zero.2 (vertex_ne hv (by decide)))

/-- `σ₁` as an affine equivalence, on a simple quadrilateral. -/
noncomputable def σ₁A (hv : IsSimpleQuadrilateral v) : ℂ ≃ᵃ[ℝ] ℂ :=
  simEquiv (v 0) (v 3) (Units.mk0 _ (slope₁_ne_zero hv))

/-- `σ₂` as an affine equivalence, on a simple quadrilateral. -/
noncomputable def σ₂A (hv : IsSimpleQuadrilateral v) : ℂ ≃ᵃ[ℝ] ℂ :=
  simEquiv (v 0) (v 1) (Units.mk0 _ (slope₂_ne_zero hv))

/-- The affine equivalence `σ₁A` is the map `σ₁`. -/
theorem σ₁A_apply (hv : IsSimpleQuadrilateral v) (u : ℂ) : σ₁A hv u = σ₁ v u := rfl

/-- The affine equivalence `σ₂A` is the map `σ₂`. -/
theorem σ₂A_apply (hv : IsSimpleQuadrilateral v) (u : ℂ) : σ₂A hv u = σ₂ v u := rfl

/-- `σ₁` sends `v 0` to `v 3`. -/
@[simp] theorem σ₁_v0 : σ₁ v (v 0) = v 3 := by simp [σ₁]

/-- `σ₂` sends `v 0` to `v 1`. -/
@[simp] theorem σ₂_v0 : σ₂ v (v 0) = v 1 := by simp [σ₂]

/-- `σ₁` sends `v 1` to `v 2` when `v 1 ≠ v 0`. -/
theorem σ₁_v1 (h : v 1 ≠ v 0) : σ₁ v (v 1) = v 2 := by
  simp only [σ₁]
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 h)]
  ring

/-- `σ₂` sends `v 3` to `v 2` when `v 3 ≠ v 0`. -/
theorem σ₂_v3 (h : v 3 ≠ v 0) : σ₂ v (v 3) = v 2 := by
  simp only [σ₂]
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 h)]
  ring

/-- Both composites of the similarities are `u ↦ v 2 + a₁ a₂ (u - v 0)`. -/
theorem σ₁_σ₂ (h₁ : v 1 ≠ v 0) (h₃ : v 3 ≠ v 0) (u : ℂ) :
    σ₁ v (σ₂ v u) = v 2 + (v 2 - v 3) / (v 1 - v 0) * ((v 2 - v 1) / (v 3 - v 0)) * (u - v 0) := by
  have e₁ := sub_ne_zero.2 h₁
  have e₃ := sub_ne_zero.2 h₃
  simp only [σ₁, σ₂]
  field_simp
  ring

/-- The similarities commute when `v 1 ≠ v 0` and `v 3 ≠ v 0`: the holonomy about the vertex is
trivial. -/
theorem σ₁_σ₂_comm (h₁ : v 1 ≠ v 0) (h₃ : v 3 ≠ v 0) (u : ℂ) :
    σ₁ v (σ₂ v u) = σ₂ v (σ₁ v u) := by
  have e₁ := sub_ne_zero.2 h₁
  have e₃ := sub_ne_zero.2 h₃
  simp only [σ₁, σ₂]
  field_simp
  ring

/-- Every vertex lies on the edge path. -/
theorem vertex_mem_edgePath (i : Fin 4) : v i ∈ edgePath v :=
  mem_iUnion.2 ⟨i, left_mem_segment ℝ _ _⟩

/-- The edge path lies in the region. -/
theorem edgePath_subset_region : edgePath v ⊆ quadrilateralRegion v := fun _ h => Or.inl h

/-- Every vertex lies in the region. -/
theorem vertex_mem_region (i : Fin 4) : v i ∈ quadrilateralRegion v :=
  edgePath_subset_region (vertex_mem_edgePath i)

/-- The region depends on `v` through its edge path only. -/
theorem region_eq_of_edgePath_eq {w : Fin 4 → ℂ} (h : edgePath w = edgePath v) :
    quadrilateralRegion w = quadrilateralRegion v := by
  show edgePath w ∪ {z | z ∉ edgePath w ∧
      Bornology.IsBounded (connectedComponentIn (edgePath w)ᶜ z)} =
    edgePath v ∪ {z | z ∉ edgePath v ∧ Bornology.IsBounded (connectedComponentIn (edgePath v)ᶜ z)}
  rw [h]

/-- Rotating the vertex list keeps the edge path. -/
theorem edgePath_rot : edgePath (rot v) = edgePath v := by
  ext z
  simp only [edgePath, rot, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i - 1, by rw [sub_add_cancel]; exact hi⟩

/-- Reversing the vertex list keeps the edge path. -/
theorem edgePath_rev : edgePath (rev v) = edgePath v := by
  ext z
  simp only [edgePath, rev, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨-(i + 1), ?_⟩
    have e : -(i + 1) + 1 = -i := by abel
    rw [e, segment_symm]
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨-(i + 1), ?_⟩
    have e₁ : -(-(i + 1)) = i + 1 := neg_neg _
    have e₂ : -(-(i + 1) + 1) = i := by abel
    rw [e₁, e₂, segment_symm]
    exact hi

/-- Rotating the vertex list keeps the region. -/
theorem region_rot : quadrilateralRegion (rot v) = quadrilateralRegion v :=
  region_eq_of_edgePath_eq edgePath_rot

/-- Reversing the vertex list keeps the region. -/
theorem region_rev : quadrilateralRegion (rev v) = quadrilateralRegion v :=
  region_eq_of_edgePath_eq edgePath_rev

/-- `v 0` and `v 2` are one point of the torus (through `v 3`) when `v 3 ≠ v 0`. -/
theorem proj_v0_eq_v2 (h₃ : v 3 ≠ v 0) :
    proj v ⟨v 0, vertex_mem_region 0⟩ = proj v ⟨v 2, vertex_mem_region 2⟩ := by
  have a : proj v ⟨v 0, vertex_mem_region 0⟩ = proj v ⟨v 3, vertex_mem_region 3⟩ :=
    Quot.sound (Or.inl ⟨left_mem_segment ℝ _ _, (σ₁_v0 (v := v)).symm⟩)
  have b : proj v ⟨v 3, vertex_mem_region 3⟩ = proj v ⟨v 2, vertex_mem_region 2⟩ :=
    Quot.sound (Or.inr ⟨right_mem_segment ℝ _ _, (σ₂_v3 h₃).symm⟩)
  exact a.trans b

variable (v)

/-- A *Smillie chart*: open source and target, and a choice `G` of affine map at every lift `z`
of a point of the source, with `φ ∘ proj = G z` near `z` and `G` consistent with the gluing. -/
def IsSmillieChart (φ : PartialHomeomorph (SmillieTorus v) ℂ) : Prop :=
  IsOpen φ.source ∧ IsOpen φ.target ∧
    ∃ G : quadrilateralRegion v → (ℂ ≃ᵃ[ℝ] ℂ),
      (∀ z, proj v z ∈ φ.source → ∀ᶠ w in 𝓝 z, φ (proj v w) = G z w) ∧
      (∀ z w : quadrilateralRegion v, (z : ℂ) ∈ segment ℝ (v 0) (v 1) → (w : ℂ) = σ₁ v z →
        proj v z ∈ φ.source → ∀ u, G w (σ₁ v u) = G z u) ∧
      (∀ z w : quadrilateralRegion v, (z : ℂ) ∈ segment ℝ (v 0) (v 3) → (w : ℂ) = σ₂ v z →
        proj v z ∈ φ.source → ∀ u, G w (σ₂ v u) = G z u)

/-- THE DATA: the atlas of all Smillie charts, a set given by a predicate. -/
def smillieAtlas : Set (PartialHomeomorph (SmillieTorus v) ℂ) := {φ | IsSmillieChart v φ}

/-- (G1) An interior diagonal: one of the two diagonals separates the other two vertices. -/
def Dichotomy : Prop := DiagSep v 0 ∨ DiagSep v 1

/-- (G2) Across the interior diagonal `[v 0, v 2]` the region is two triangles. -/
def RegionTriangles : Prop :=
  quadrilateralRegion v = convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3}

/-- (G3) The region is a neighbourhood of each of its points off the edge path. -/
def InteriorNbhd : Prop :=
  ∀ z ∈ quadrilateralRegion v, z ∉ edgePath v → quadrilateralRegion v ∈ 𝓝 z

/-- (G4) Near an inner point of `[v 0, v 1]` the region and its `σ₁`-pullback fill a disc and meet
on the edge only (for `[v 0, v 3]` and `σ₂`: the same Prop of `rev v`). -/
def EdgeHalfDisc : Prop :=
  ∀ p ∈ openSegment ℝ (v 0) (v 1), ∃ r > 0, ∀ u ∈ Metric.ball p r,
    (u ∈ quadrilateralRegion v ∨ σ₁ v u ∈ quadrilateralRegion v) ∧
    (u ∈ quadrilateralRegion v → σ₁ v u ∈ quadrilateralRegion v → u ∈ segment ℝ (v 0) (v 1))

/-- (G5a) Near each vertex the region of a counterclockwise quadrilateral is the sector of its
interior angle between its two edges. -/
def CornerSector : Prop :=
  ∀ k : Fin 4, ∃ r > 0, quadrilateralRegion v ∩ Metric.ball (v k) r =
    sector (v k) (v (k + 1) - v k) (angleAt v k) ∩ Metric.ball (v k) r

/-- (G5b) The interior angles of a counterclockwise quadrilateral sum to `2π`. -/
def AngleSum : Prop := ∑ k : Fin 4, angleAt v k = 2 * Real.pi

/-- (G5c) Four sectors at one point, each starting where the last ends, with positive angles
summing to `2π`, tile the plane: adjacent ones meet in their common ray, opposite ones in the
point. (No quadrilateral in it.) -/
def ConesTile : Prop :=
  ∀ (c : ℂ) (a : Fin 4 → ℂ) (θ : Fin 4 → ℝ), (∀ j, a j ≠ 0) → (∀ j, 0 < θ j) →
    ∑ j, θ j = 2 * Real.pi →
    (∀ j, toIocMod Real.two_pi_pos 0 (Complex.arg (a (j + 1) / a j)) = θ j) →
    (∀ u, ∃ j, u ∈ sector c (a j) (θ j)) ∧
    (∀ j, sector c (a j) (θ j) ∩ sector c (a (j + 1)) (θ (j + 1)) = ray c (a (j + 1))) ∧
    (∀ j, sector c (a j) (θ j) ∩ sector c (a (j + 2)) (θ (j + 2)) = {c})

/-- (G5) The four corners developed to `v 0` (by `id`, `σ₂`, `σ₁`, `σ₁ ∘ σ₂`) fill a disc and
meet only where glued (all six pairs stated). -/
def VertexDisc : Prop :=
  ∃ r > 0, ∀ u ∈ Metric.ball (v 0) r,
    (u ∈ quadrilateralRegion v ∨ σ₂ v u ∈ quadrilateralRegion v ∨ σ₁ v u ∈ quadrilateralRegion v ∨
      σ₁ v (σ₂ v u) ∈ quadrilateralRegion v) ∧
    (u ∈ quadrilateralRegion v → σ₂ v u ∈ quadrilateralRegion v → u ∈ segment ℝ (v 0) (v 3)) ∧
    (u ∈ quadrilateralRegion v → σ₁ v u ∈ quadrilateralRegion v → u ∈ segment ℝ (v 0) (v 1)) ∧
    (u ∈ quadrilateralRegion v → σ₁ v (σ₂ v u) ∈ quadrilateralRegion v → u = v 0) ∧
    (σ₂ v u ∈ quadrilateralRegion v → σ₁ v u ∈ quadrilateralRegion v → u = v 0) ∧
    (σ₂ v u ∈ quadrilateralRegion v → σ₁ v (σ₂ v u) ∈ quadrilateralRegion v →
      σ₂ v u ∈ segment ℝ (v 0) (v 1)) ∧
    (σ₁ v u ∈ quadrilateralRegion v → σ₂ v (σ₁ v u) ∈ quadrilateralRegion v →
      σ₁ v u ∈ segment ℝ (v 0) (v 3))

/-- (G6) The fibres of the quotient map: two points are one point of the torus exactly when they
are equal, both vertices, or glued by `σ₁` or `σ₂`. -/
def Fibres : Prop :=
  ∀ z w : quadrilateralRegion v,
    proj v z = proj v w ↔
      z = w ∨ ((z : ℂ) ∈ range v ∧ (w : ℂ) ∈ range v) ∨
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) ∧ (w : ℂ) = σ₁ v z) ∨
      ((w : ℂ) ∈ segment ℝ (v 0) (v 1) ∧ (z : ℂ) = σ₁ v w) ∨
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) ∧ (w : ℂ) = σ₂ v z) ∨
      ((w : ℂ) ∈ segment ℝ (v 0) (v 3) ∧ (z : ℂ) = σ₂ v w)

/-- (H1a) A *developed disc* about `p` of radius `r` for a finite family `τ` of affine maps: the
pieces `τ i u` (`u` in the disc, `τ i u` in the region) cover the disc, pieces over one `u` are
one point of the torus, the disc meets each point of the torus at most once, the family agrees
with the gluing, and the pieces form a union of fibres. -/
def DevelopedDisc (p : ℂ) (r : ℝ) {ι : Type} (τ : ι → (ℂ ≃ᵃ[ℝ] ℂ)) : Prop :=
  (∀ u ∈ Metric.ball p r, ∃ i, τ i u ∈ quadrilateralRegion v) ∧
  (∀ i j u (hi : τ i u ∈ quadrilateralRegion v) (hj : τ j u ∈ quadrilateralRegion v),
    u ∈ Metric.ball p r → proj v ⟨_, hi⟩ = proj v ⟨_, hj⟩) ∧
  (∀ i j u u' (hi : τ i u ∈ quadrilateralRegion v) (hj : τ j u' ∈ quadrilateralRegion v),
    u ∈ Metric.ball p r → u' ∈ Metric.ball p r → proj v ⟨_, hi⟩ = proj v ⟨_, hj⟩ → u = u') ∧
  (∀ i j u, u ∈ Metric.ball p r → τ i u ∈ segment ℝ (v 0) (v 1) → σ₁ v (τ i u) = τ j u →
    ∀ x, τ j x = σ₁ v (τ i x)) ∧
  (∀ i j u, u ∈ Metric.ball p r → τ i u ∈ segment ℝ (v 0) (v 3) → σ₂ v (τ i u) = τ j u →
    ∀ x, τ j x = σ₂ v (τ i x)) ∧
  (∀ z w : quadrilateralRegion v, proj v z = proj v w →
    (∃ i, ∃ u ∈ Metric.ball p r, (z : ℂ) = τ i u) → ∃ j, ∃ u ∈ Metric.ball p r, (w : ℂ) = τ j u)

/-- (H1b) The generic chart lemma: a developed disc with a finite family gives a Smillie chart
onto the disc that sends each piece `τ i u` to `u`. -/
def ChartOfDevelopedDisc : Prop :=
  ∀ (p : ℂ) (r : ℝ) (ι : Type) [Finite ι] (τ : ι → (ℂ ≃ᵃ[ℝ] ℂ)), 0 < r →
    DevelopedDisc v p r τ → ∃ φ ∈ smillieAtlas v, φ.target = Metric.ball p r ∧
      ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
        proj v ⟨_, hu⟩ ∈ φ.source ∧ φ (proj v ⟨_, hu⟩) = u

/-- (H1c) A Smillie chart followed by an affine equivalence is a Smillie chart with the same
source that is the composite on it (moves the charts at `v 0` and `[v 0, v 1]` to the other
vertices and to `[v 3, v 2]`). -/
def ChartComp : Prop :=
  ∀ φ ∈ smillieAtlas v, ∀ g : ℂ ≃ᵃ[ℝ] ℂ, ∃ ψ ∈ smillieAtlas v, ψ.source = φ.source ∧
    ∀ x ∈ φ.source, ψ x = g (φ x)

/-- (H1) Charts at every point of the region, in the compatibility form of the library's
existence statement (inclusion near `z`; `σ₁⁻¹`, `σ₂⁻¹` on the glued side). -/
def ChartAt : Prop :=
  ∀ z : quadrilateralRegion v, ∃ φ ∈ smillieAtlas v, proj v z ∈ φ.source ∧
    (∀ᶠ y in 𝓝 (z : ℂ), ∀ hy : y ∈ quadrilateralRegion v, φ (proj v ⟨y, hy⟩) = y) ∧
    ((z : ℂ) ∈ segment ℝ (v 0) (v 1) → ∀ᶠ u in 𝓝 (z : ℂ),
      ∀ hu : σ₁ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₁ v u, hu⟩) = u) ∧
    ((z : ℂ) ∈ segment ℝ (v 0) (v 3) → ∀ᶠ u in 𝓝 (z : ℂ),
      ∀ hu : σ₂ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₂ v u, hu⟩) = u)

/-- (H2) Tube lemma: an open set of the region about a fibre contains the fibres near it. -/
def TubeLemma : Prop :=
  ∀ (x : SmillieTorus v) (U : Set (quadrilateralRegion v)), IsOpen U →
    (∀ z, proj v z = x → z ∈ U) → ∀ᶠ y in 𝓝 x, ∀ w, proj v w = y → w ∈ U

/-- The transition field of an affine structure, for the atlas `smillieAtlas v`. -/
def Transition : Prop :=
  ∀ φ ∈ smillieAtlas v, ∀ ψ ∈ smillieAtlas v, ∀ x ∈ φ.source ∩ ψ.source,
    ∃ g : ℂ ≃ᵃ[ℝ] ℂ, ∀ᶠ y in 𝓝 x, ψ y = g • φ y

structure Owed : Prop where
  /-- (G1) on a simple quadrilateral. -/
  dichotomy : ∀ v, IsSimpleQuadrilateral v → Dichotomy v
  /-- (G2) under the separation by `[v 0, v 2]` alone. -/
  regionTriangles : ∀ v, DiagSep v 0 → RegionTriangles v
  /-- (G4) on a simple quadrilateral. -/
  edgeHalfDisc : ∀ v, IsSimpleQuadrilateral v → EdgeHalfDisc v
  /-- (G5a) on a simple counterclockwise quadrilateral. -/
  cornerSector : ∀ v, IsSimpleQuadrilateral v → 0 < signedArea v → CornerSector v
  /-- (G5b) on a simple counterclockwise quadrilateral. -/
  angleSum : ∀ v, IsSimpleQuadrilateral v → 0 < signedArea v → AngleSum v
  /-- (G5c), for any four sectors. -/
  conesTile : ConesTile
  /-- (G5) on a simple quadrilateral. -/
  vertexDisc : ∀ v, IsSimpleQuadrilateral v → VertexDisc v
  /-- (G6) on a simple quadrilateral. -/
  fibres : ∀ v, IsSimpleQuadrilateral v → Fibres v
  /-- (H1b) for every `v`. -/
  chartOfDevelopedDisc : ∀ v, ChartOfDevelopedDisc v
  /-- (H1c) for every `v`. -/
  chartComp : ∀ v, ChartComp v
  /-- (H1) on a simple quadrilateral. -/
  chartAt : ∀ v, IsSimpleQuadrilateral v → ChartAt v
  /-- (H2) on a simple quadrilateral. -/
  tubeLemma : ∀ v, IsSimpleQuadrilateral v → TubeLemma v

/-- The edge path is closed. -/
theorem isClosed_edgePath : IsClosed (edgePath v) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- (G3) holds for every `v`: components of the open complement of the edge path are open. -/
theorem interiorNbhd : InteriorNbhd v := by
  intro z hz hze
  have hC : IsOpen (connectedComponentIn (edgePath v)ᶜ z) :=
    (isClosed_edgePath v).isOpen_compl.connectedComponentIn
  have hb : Bornology.IsBounded (connectedComponentIn (edgePath v)ᶜ z) := by
    rcases hz with h | h
    · exact absurd h hze
    · exact h.2
  refine Filter.mem_of_superset (hC.mem_nhds (mem_connectedComponentIn hze)) fun y hy => ?_
  right
  refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
  show Bornology.IsBounded (connectedComponentIn (edgePath v)ᶜ y)
  rw [← connectedComponentIn_eq hy]; exact hb

/-- The consistency of a pair of Smillie charts along a fibre: `(G z)⁻¹ ≫ H z` is constant. -/
theorem fibre_const {φ ψ : PartialHomeomorph (SmillieTorus v) ℂ}
    {G H : quadrilateralRegion v → (ℂ ≃ᵃ[ℝ] ℂ)}
    (hG1 : ∀ z w : quadrilateralRegion v, (z : ℂ) ∈ segment ℝ (v 0) (v 1) → (w : ℂ) = σ₁ v z →
        proj v z ∈ φ.source → ∀ u, G w (σ₁ v u) = G z u)
    (hG2 : ∀ z w : quadrilateralRegion v, (z : ℂ) ∈ segment ℝ (v 0) (v 3) → (w : ℂ) = σ₂ v z →
        proj v z ∈ φ.source → ∀ u, G w (σ₂ v u) = G z u)
    (hH1 : ∀ z w : quadrilateralRegion v, (z : ℂ) ∈ segment ℝ (v 0) (v 1) → (w : ℂ) = σ₁ v z →
        proj v z ∈ ψ.source → ∀ u, H w (σ₁ v u) = H z u)
    (hH2 : ∀ z w : quadrilateralRegion v, (z : ℂ) ∈ segment ℝ (v 0) (v 3) → (w : ℂ) = σ₂ v z →
        proj v z ∈ ψ.source → ∀ u, H w (σ₂ v u) = H z u)
    {a b : quadrilateralRegion v}
    (hab : Relation.EqvGen (fun z w : quadrilateralRegion v => smillieGluing v z w) a b) :
    proj v a ∈ φ.source → proj v a ∈ ψ.source →
      ∀ p, H a ((G a).symm p) = H b ((G b).symm p) := by
  induction hab with
  | rel a b h =>
    intro ha hb p
    have key : ∀ (σ : ℂ → ℂ), (∀ u, G b (σ u) = G a u) → (∀ u, H b (σ u) = H a u) →
        H a ((G a).symm p) = H b ((G b).symm p) := by
      intro σ hg hh
      have e : (G b).symm p = σ ((G a).symm p) := by
        rw [AffineEquiv.symm_apply_eq, hg, AffineEquiv.apply_symm_apply]
      rw [e, hh]
    rcases h with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · exact key (σ₁ v) (hG1 a b hs hw ha) (hH1 a b hs hw hb)
    · exact key (σ₂ v) (hG2 a b hs hw ha) (hH2 a b hs hw hb)
  | refl => intro _ _ _; rfl
  | symm a b hab ih =>
    intro ha hb p
    have e : proj v b = proj v a := (Quot.eqvGen_sound hab).symm
    rw [e] at ha hb
    exact (ih ha hb p).symm
  | trans a b c hab _ ih1 ih2 =>
    intro ha hb p
    have e : proj v a = proj v b := Quot.eqvGen_sound hab
    rw [ih1 ha hb p]
    rw [e] at ha hb
    exact ih2 ha hb p

/-- (H2) gives the transition field. -/
theorem transition_of_tube (hT : TubeLemma v) : Transition v := by
  rintro φ ⟨-, -, G, hG, hG1, hG2⟩ ψ ⟨-, -, H, hH, hH1, hH2⟩ x ⟨hxφ, hxψ⟩
  induction x using Quot.ind with
  | mk z₀ =>
  let g : ℂ ≃ᵃ[ℝ] ℂ := (G z₀).symm.trans (H z₀)
  refine ⟨g, ?_⟩
  let S : Set (quadrilateralRegion v) := {w | ψ (proj v w) = g (φ (proj v w))}
  have hfib : ∀ z, proj v z = proj v z₀ → z ∈ interior S := by
    intro z hz
    have hK := fibre_const v hG1 hG2 hH1 hH2 (Quot.eqvGen_exact hz.symm) hxφ hxψ
    have hzφ : proj v z ∈ φ.source := by rw [hz]; exact hxφ
    have hzψ : proj v z ∈ ψ.source := by rw [hz]; exact hxψ
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hG z hzφ, hH z hzψ] with w h1 h2
    show ψ (proj v w) = H z₀ ((G z₀).symm (φ (proj v w)))
    rw [hK, h1, h2, AffineEquiv.symm_apply_apply]
  filter_upwards [hT _ _ isOpen_interior hfib] with y hy
  induction y using Quot.ind with
  | mk w => exact (interior_subset (hy w rfl) : w ∈ S)

/-- THE TARGET, from (H1) and (H2): the atlas is `smillieAtlas v`, the only data. -/
def smillieAffineStructureOf (hC : ChartAt v) (hT : TubeLemma v) :
    AffineStructure ℂ (SmillieTorus v) where
  atlas := smillieAtlas v
  isOpen_source _ hφ := hφ.1
  target_subset_closure_interior _ hφ := by rw [hφ.2.1.interior_eq]; exact subset_closure
  exists_mem_source x := by
    induction x using Quot.ind with
    | mk z => obtain ⟨φ, hφ, hz, -⟩ := hC z; exact ⟨φ, hφ, hz⟩
  transition := transition_of_tube v hT
  isOpen_target _ hφ := hφ.2.1

/-- The atlas of the target is the set of Smillie charts. -/
theorem smillieAffineStructureOf_atlas (hC : ChartAt v) (hT : TubeLemma v) :
    (smillieAffineStructureOf v hC hT).atlas = smillieAtlas v := rfl

/-- THE PIN, on the term: every point of the region has a chart of the target that is the
inclusion near it and the inverse of `σ₁` (resp. `σ₂`) on the glued side. -/
theorem smillieAffineStructureOf_compat (hC : ChartAt v) (hT : TubeLemma v) :
    ∀ z : quadrilateralRegion v, ∃ φ ∈ (smillieAffineStructureOf v hC hT).atlas,
      proj v z ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (z : ℂ), ∀ hy : y ∈ quadrilateralRegion v, φ (proj v ⟨y, hy⟩) = y) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₁ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₁ v u, hu⟩) = u) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₂ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₂ v u, hu⟩) = u) :=
  hC

variable {v}

def smillieAffineStructureFrom (O : Owed) (hv : IsSimpleQuadrilateral v) :
    AffineStructure ℂ (SmillieTorus v) :=
  smillieAffineStructureOf v (O.chartAt v hv) (O.tubeLemma v hv)

/-- The pin of the final target, in its form. -/
theorem smillieAffineStructureFrom_compat (O : Owed) (hv : IsSimpleQuadrilateral v) :
    ∀ z : quadrilateralRegion v, ∃ φ ∈ (smillieAffineStructureFrom O hv).atlas,
      proj v z ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (z : ℂ), ∀ hy : y ∈ quadrilateralRegion v, φ (proj v ⟨y, hy⟩) = y) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₁ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₁ v u, hu⟩) = u) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₂ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₂ v u, hu⟩) = u) :=
  O.chartAt v hv

end SmillieAffine

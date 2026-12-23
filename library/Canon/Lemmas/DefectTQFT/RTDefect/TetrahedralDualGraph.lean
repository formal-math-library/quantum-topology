/-
The dual graph of the tetrahedral triangulation of the round sphere.
-/
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The dual graph of the tetrahedral sphere

In the radially projected tetrahedron a small square is put at the middle of each triangle and a
segment across each edge between the squares of its triangles.  A point of the sphere is given by
four coordinates, up to a positive factor and a common summand; it lies in the open face of the
coordinates that are not the least.

## Main definitions

* `DefectTQFT.RTDefect.TetrahedralGraph.square`, `DefectTQFT.RTDefect.TetrahedralGraph.core`:
  the squares and the segments.
-/

open scoped Manifold ContDiff
open Manifold Module Set

noncomputable section

namespace DefectTQFT.RTDefect.TetrahedralGraph

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The coordinates of a point of the tetrahedron. -/
theorem simplexPoint_coord (y : Fin 4 → ℝ) (k : Fin 3) :
    simplexPoint 2 y k = y k.succ - y 0 := by
  rw [simplexPoint_apply]
  exact sum_smul_simplexVertex_apply 2 y k

/-- A common summand does not change the point. -/
theorem simplexPoint_add_const (y : Fin 4 → ℝ) (c : ℝ) :
    simplexPoint 2 (y + fun _ => c) = simplexPoint 2 y := by
  ext k
  simp [simplexPoint_coord]

/-- Two different coordinates give a point off the origin. -/
theorem simplexPoint_ne_zero_of_ne {y : Fin 4 → ℝ} {i j : Fin 4} (h : y i ≠ y j) :
    simplexPoint 2 y ≠ 0 := fun h0 => by
  have hk : ∀ i, y i = y 0 := fun i => Fin.cases rfl (fun k => by
    have := simplexPoint_coord y k
    rw [h0] at this
    exact sub_eq_zero.1 this.symm) i
  exact h ((hk i).trans (hk j).symm)

/-- The projection forgets positive factors. -/
theorem triangulationMap_smul {y : Fin 4 → ℝ} {c : ℝ} (hc : 0 < c) :
    sphereTriangulationMap 2 (c • y) = sphereTriangulationMap 2 y := by
  by_cases hy : simplexPoint 2 y = 0
  · simp [sphereTriangulationMap, map_smul, hy]
  · have hcy : simplexPoint 2 (c • y) ≠ 0 := by
      rw [map_smul]
      exact smul_ne_zero hc.ne' hy
    refine Subtype.ext ?_
    rw [coe_sphereTriangulationMap hcy, coe_sphereTriangulationMap hy, map_smul, norm_smul,
      Real.norm_of_nonneg hc.le, smul_smul]
    field_simp

/-- Points with one projection have proportional differences of coordinates. -/
theorem exists_factor {y y' : Fin 4 → ℝ} (hy : simplexPoint 2 y ≠ 0) (hy' : simplexPoint 2 y' ≠ 0)
    (h : sphereTriangulationMap 2 y = sphereTriangulationMap 2 y') :
    ∃ c > 0, ∀ i j, y i - y j = c * (y' i - y' j) := by
  have h' := congrArg Subtype.val h
  rw [coe_sphereTriangulationMap hy, coe_sphereTriangulationMap hy'] at h'
  refine ⟨‖simplexPoint 2 y‖ * ‖simplexPoint 2 y'‖⁻¹,
    mul_pos (norm_pos_iff.2 hy) (inv_pos.2 (norm_pos_iff.2 hy')), ?_⟩
  have e : simplexPoint 2 y =
      (‖simplexPoint 2 y‖ * ‖simplexPoint 2 y'‖⁻¹) • simplexPoint 2 y' := by
    conv_lhs => rw [← one_smul ℝ (simplexPoint 2 y), ← mul_inv_cancel₀ (norm_ne_zero_iff.2 hy),
      ← smul_smul, h', smul_smul]
  set c := ‖simplexPoint 2 y‖ * ‖simplexPoint 2 y'‖⁻¹
  have hk : ∀ i, y i - y 0 = c * (y' i - y' 0) := fun i => Fin.cases (by simp) (fun k => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) e
    simpa [simplexPoint_coord] using this) i
  intro i j
  linear_combination hk i - hk j

/-- The open face of the sphere with the vertices `s`. -/
abbrev face (s : Finset (Fin 4)) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (sphereTriangulation 2).toHomeomorph '' {z | ∀ i : Fin 4, 0 < z.1 i ↔ i ∈ s}

/-- The open face of a point is that of the coordinates that are not the least. -/
theorem triangulationMap_mem_face {y : Fin 4 → ℝ} {s : Finset (Fin 4)} {m : ℝ} (hs : s.Nonempty)
    (hs' : s ≠ Finset.univ) (hlt : ∀ i ∈ s, m < y i) (heq : ∀ i, i ∉ s → y i = m) :
    sphereTriangulationMap 2 y ∈ face s := by
  set w : Fin 4 → ℝ := y + fun _ => -m
  have hw : ∀ i, 0 < w i ↔ i ∈ s := fun i => by
    by_cases hi : i ∈ s
    · simp [w, hi, hlt i hi]
    · simp [w, hi, heq i hi]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    by_cases hi : i ∈ s
    · exact ((hw i).2 hi).le
    · simp [w, heq i hi]
  obtain ⟨i₁, hi₁⟩ := hs
  obtain ⟨i₀, hi₀⟩ : ∃ i, i ∉ s := by
    by_contra hcon
    exact hs' (Finset.eq_univ_iff_forall.2 fun i => by_contra fun hi => hcon ⟨i, hi⟩)
  have hS : 0 < ∑ i, w i :=
    lt_of_lt_of_le ((hw i₁).2 hi₁) (Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ i₁))
  have hz : (∑ i, w i)⁻¹ • w ∈ (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization :=
    mem_realization_simplexBoundary_iff.2
      ⟨⟨fun i => mul_nonneg (inv_nonneg.2 hS.le) (hw0 i), by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hS.ne'⟩, i₀, by simp [w, heq i₀ hi₀]⟩
  refine ⟨⟨_, hz⟩, fun i => ?_, ?_⟩
  · change 0 < (∑ i, w i)⁻¹ * w i ↔ i ∈ s
    rw [mul_pos_iff_of_pos_left (inv_pos.2 hS)]
    exact hw i
  · refine (sphereTriangulationMap_eq ⟨_, hz⟩).symm.trans ?_
    change sphereTriangulationMap 2 ((∑ i, w i)⁻¹ • w) = _
    rw [triangulationMap_smul (inv_pos.2 hS)]
    simp [sphereTriangulationMap, w, simplexPoint_add_const]

/-- The differential of the projection at the point with coordinates `y`. -/
def differential (y : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓡 2) (sphereTriangulationMap 2) y

/-- The projection is differentiable off the origin. -/
theorem mdifferentiableAt_triangulationMap {y : Fin 4 → ℝ} (hy : simplexPoint 2 y ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓡 2) (sphereTriangulationMap 2) y :=
  ((contMDiffOn_sphereTriangulationMap (n := 2)).contMDiffAt
    ((isOpen_ne.preimage (simplexPoint 2).continuous).mem_nhds hy)).mdifferentiableAt (by simp)

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Fin 4 → ℝ} {x : E}
  {L : E →L[ℝ] Fin 4 → ℝ}

/-- The chain rule for the projection. -/
theorem hasMFDerivAt_comp (hf : HasFDerivAt f L x) (hy : simplexPoint 2 (f x) ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, E) (𝓡 2) (fun v => sphereTriangulationMap 2 (f v)) x
      ((differential (f x)).comp L) :=
  (mdifferentiableAt_triangulationMap hy).hasMFDerivAt.comp x hf.hasMFDerivAt

/-- The velocity of a projected curve. -/
theorem mfderiv_comp_apply (hf : HasFDerivAt f L x) (hy : simplexPoint 2 (f x) ≠ 0) (v : E) :
    mfderiv 𝓘(ℝ, E) (𝓡 2) (fun v => sphereTriangulationMap 2 (f v)) x v =
      differential (f x) (L v) := by
  rw [(hasMFDerivAt_comp hf hy).mfderiv]
  rfl

end Chain

/-- The differential kills the direction of the point. -/
theorem differential_self {y : Fin 4 → ℝ} (hy : simplexPoint 2 y ≠ 0) :
    differential y y = 0 := by
  have hf : HasFDerivAt (fun r : ℝ => r • y) (ContinuousLinearMap.toSpanSingleton ℝ y) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const y).hasFDerivAt
  have h1 := mfderiv_comp_apply hf (by simpa using hy) (1 : ℝ)
  have hev : (fun r : ℝ => sphereTriangulationMap 2 (r • y)) =ᶠ[nhds (1 : ℝ)]
      fun _ => sphereTriangulationMap 2 y := by
    filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with r hr
    exact triangulationMap_smul hr
  rw [((hasMFDerivAt_const _ _).congr_of_eventuallyEq hev).mfderiv] at h1
  have h3 : differential ((1 : ℝ) • y) ((1 : ℝ) • y) = 0 := h1.symm
  rwa [one_smul] at h3

/-- The differential kills common summands. -/
theorem differential_const {y : Fin 4 → ℝ} (hy : simplexPoint 2 y ≠ 0) (c : ℝ) :
    differential y (fun _ => c) = 0 := by
  have hf : HasFDerivAt (fun r : ℝ => y + r • (fun _ => c : Fin 4 → ℝ))
      (ContinuousLinearMap.toSpanSingleton ℝ (fun _ => c : Fin 4 → ℝ)) 0 := by
    simpa using
      (((hasDerivAt_id (0 : ℝ)).smul_const (fun _ => c : Fin 4 → ℝ)).const_add y).hasFDerivAt
  have h1 := mfderiv_comp_apply hf (by simpa using hy) (1 : ℝ)
  have e : (fun r : ℝ => sphereTriangulationMap 2 (y + r • (fun _ => c : Fin 4 → ℝ))) =
      fun _ => sphereTriangulationMap 2 y := funext fun r => by
    simp only [sphereTriangulationMap]
    rw [show r • (fun _ => c : Fin 4 → ℝ) = fun _ => r * c from rfl, simplexPoint_add_const]
  rw [e, mfderiv_const] at h1
  have h3 : differential (y + (0 : ℝ) • fun _ => c) ((1 : ℝ) • fun _ => c) = 0 := h1.symm
  rwa [zero_smul, add_zero, one_smul] at h3

/-- The differential at a multiple of the point. -/
theorem differential_smul {y : Fin 4 → ℝ} (hy : simplexPoint 2 y ≠ 0) {c : ℝ} (hc : 0 < c)
    (v : Fin 4 → ℝ) : differential (c • y) (c • v) = differential y v := by
  have hcy : simplexPoint 2 (c • y) ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero hc.ne' hy
  have h1 := mfderiv_comp_apply
    ((c • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).hasFDerivAt (x := y)) hcy v
  have e : (fun w : Fin 4 → ℝ => sphereTriangulationMap 2
      ((c • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) w)) = sphereTriangulationMap 2 :=
    funext fun w => triangulationMap_smul hc
  rw [e] at h1
  exact h1.symm

/-- The differential, read in space. -/
theorem exists_fderiv_coe {y : Fin 4 → ℝ} (hy : simplexPoint 2 y ≠ 0) (v : Fin 4 → ℝ) :
    ∃ ν : ℝ, fderiv ℝ (fun w => (sphereTriangulationMap 2 w : EuclideanSpace ℝ (Fin 3))) y v =
      ‖simplexPoint 2 y‖⁻¹ • (simplexPoint 2 v - ν • simplexPoint 2 y) := by
  have hd := (differentiableAt_norm_inv_smul (simplexPoint 2) hy).hasFDerivAt
  obtain ⟨ν, hν⟩ := exists_eq_smul_add_of_hasFDerivAt_norm_inv_smul (simplexPoint 2) hy hd v
  refine ⟨ν, ?_⟩
  have hev : (fun w => (sphereTriangulationMap 2 w : EuclideanSpace ℝ (Fin 3))) =ᶠ[nhds y]
      fun w => ‖simplexPoint 2 w‖⁻¹ • simplexPoint 2 w := by
    filter_upwards [(isOpen_ne.preimage (simplexPoint 2).continuous).mem_nhds hy] with w hw
    exact coe_sphereTriangulationMap hw
  rw [hev.fderiv_eq, hν, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

/-- What the differential kills is proportional to the point. -/
theorem exists_of_differential_eq_zero {y v : Fin 4 → ℝ} (hy : simplexPoint 2 y ≠ 0)
    (h : differential y v = 0) : ∃ ν : ℝ, simplexPoint 2 v = ν • simplexPoint 2 y := by
  obtain ⟨ν, hν⟩ := exists_fderiv_coe hy v
  rw [fderiv_coe_sphere_comp_apply 2 (mdifferentiableAt_triangulationMap hy)] at hν
  have h' : mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓡 2) (sphereTriangulationMap 2) y v = 0 := h
  rw [h', map_zero] at hν
  exact ⟨ν, sub_eq_zero.1 ((smul_eq_zero.1 hν.symm).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.2 hy)))⟩

/-- The corner, the first side and the second side of the square of a triangle. -/
def squareFrame (a b c : Fin 4) : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  match a.val, b.val, c.val with
  | 1, 2, 3 => (![0, 4, 5, 9], ![0, 5, 0, -5], ![0, -1, 2, -1])
  | 0, 2, 3 => (![3, 0, 7, 8], ![4, 0, -1, -3], ![2, 0, -1, -1])
  | 0, 1, 3 => (![4, 5, 0, 9], ![3, 1, 0, -4], ![1, 1, 0, -2])
  | 0, 1, 2 => (![3, 7, 8, 0], ![5, 0, -5, 0], ![1, -2, 1, 0])
  | _, _, _ => (![1, 0, 0, 0], 0, 0)

/-- The coordinates of the points of the square of a triangle. -/
def squareCoord (a b c : Fin 4) (q : ℝ × ℝ) : Fin 4 → ℝ :=
  (squareFrame a b c).1 + q.1 • (squareFrame a b c).2.1 + q.2 • (squareFrame a b c).2.2

/-- The square of a triangle, from left to right and from bottom to top. -/
def square (a b c : Fin 4) (q : ℝ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphereTriangulationMap 2 (squareCoord a b c q)

/-- The coordinates of the two ends of the segment across an edge. -/
def coreEnds (i j : Fin 4) : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  match i.val, j.val with
  | 0, 1 => (![26, 26, 0, 20], ![35, 35, 20, 0])
  | 0, 2 => (![182, 140, 182, 0], ![155, 0, 155, 140])
  | 0, 3 => (![43, 0, 40, 43], ![43, 40, 0, 43])
  | 1, 2 => (![0, 7, 7, 4], ![4, 7, 7, 0])
  | 1, 3 => (![140, 155, 0, 155], ![0, 182, 140, 182])
  | 2, 3 => (![0, 20, 35, 35], ![20, 0, 26, 26])
  | _, _ => (![1, 0, 0, 0], ![1, 0, 0, 0])

/-- The coordinates of the points of the segment across an edge. -/
def coreCoord (i j : Fin 4) (s : ℝ) : Fin 4 → ℝ :=
  (coreEnds i j).1 + s • ((coreEnds i j).2 - (coreEnds i j).1)

/-- The segment across an edge, in the direction of its ribbon. -/
def core (i j : Fin 4) (s : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphereTriangulationMap 2 (coreCoord i j s)

/-- The six edges. -/
theorem edge_cases : ∀ i j : Fin 4, i < j →
    (i, j) = (0, 1) ∨ (i, j) = (0, 2) ∨ (i, j) = (0, 3) ∨ (i, j) = (1, 2) ∨ (i, j) = (1, 3) ∨
      (i, j) = (2, 3) := by decide

/-- The four triangles with their signs. -/
theorem triangle_cases : ∀ a b c : Fin 4, a < b → b < c →
    ((a, b, c) = (1, 2, 3) ∧ 0 < facetDet ![a, b, c]) ∨
    ((a, b, c) = (0, 2, 3) ∧ facetDet ![a, b, c] < 0) ∨
    ((a, b, c) = (0, 1, 3) ∧ 0 < facetDet ![a, b, c]) ∨
    ((a, b, c) = (0, 1, 2) ∧ facetDet ![a, b, c] < 0) := by
  simp only [facetDet]
  decide +kernel

/-- A triangle of the tetrahedral sphere has the sign of its determinant. -/
theorem eq_of_hasSimplexSign {a : Fin 3 → Fin 4} {σ : ℤˣ}
    (h : HasSimplexSign (sphereTriangulation 2) (sphereOrientation 2) a σ) :
    (σ = 1 → 0 < facetDet a) ∧ (σ = -1 → ¬ 0 < facetDet a) := by
  have hiff : ∀ b : Fin 3 → Fin 4,
      (sphereTriangulation 2).IsPositiveOrdering (sphereOrientation 2) b ↔
        Function.Injective b ∧ 0 < facetDet b := fun b =>
    Set.ext_iff.1 (setOf_isPositiveOrdering_sphereTriangulation (sphereOrientation 2) (π := id)
      Function.injective_id (Φ := id) (fun _ _ => Iff.rfl) (Homeomorph.refl _) fun _ => rfl) b
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ((hiff a).1 (by simpa [HasSimplexSign] using h)).2
  · rintro rfl hd
    obtain ⟨-, _, G, hG, hGp⟩ := (hiff a).2 ⟨h.1, hd⟩
    obtain ⟨-, _, G', hG', hGp'⟩ := h
    obtain rfl : G = G' := funext fun t => (hG t).trans (hG' t).symm
    let t : TriangulationB.openSimplex 2 := ⟨WithLp.toLp 2 fun _ => 1 / (3 : ℝ),
      fun i => (by norm_num : (0 : ℝ) < 1 / 3),
      by show ∑ _i : Fin 2, (1 / (3 : ℝ)) < 1; norm_num⟩
    have h' := hGp' t
    simp only [show ((-1 : ℤˣ) = 1) = False from eq_false (by decide), if_false] at h'
    exact (hGp t).not_neg h'

/-- The triangles with a sign. -/
theorem signedTriangle_cases {a b c : Fin 4} {σ : ℤˣ} (hab : a < b) (hbc : b < c)
    (h : HasSimplexSign (sphereTriangulation 2) (sphereOrientation 2) ![a, b, c] σ) :
    (σ = 1 ∧ ((a, b, c) = (1, 2, 3) ∨ (a, b, c) = (0, 1, 3))) ∨
      (σ = -1 ∧ ((a, b, c) = (0, 2, 3) ∨ (a, b, c) = (0, 1, 2))) := by
  obtain ⟨h1, h2⟩ := eq_of_hasSimplexSign h
  rcases Int.units_eq_one_or σ with hσ | hσ <;>
    rcases triangle_cases a b c hab hbc with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  all_goals first
    | exact Or.inl ⟨hσ, Or.inl e⟩
    | exact Or.inl ⟨hσ, Or.inr e⟩
    | exact Or.inr ⟨hσ, Or.inl e⟩
    | exact Or.inr ⟨hσ, Or.inr e⟩
    | exact absurd (h1 hσ) (not_lt.2 he.le)
    | exact absurd he (h2 hσ)

/-- The triangle `1 < 2 < 3` is positive. -/
theorem hasSimplexSign_top :
    HasSimplexSign (sphereTriangulation 2) (sphereOrientation 2) (![1, 2, 3] : Fin 3 → Fin 4) 1 :=
  (Set.ext_iff.1 (setOf_isPositiveOrdering_sphereTriangulation (sphereOrientation 2) (π := id)
    Function.injective_id (Φ := id) (fun _ _ => Iff.rfl) (Homeomorph.refl _) fun _ => rfl) _).2
      ⟨by decide, by decide +kernel⟩

/-- The coordinates of a point of a square: the least is that of the opposite vertex, and their
sum is eighteen. -/
theorem squareCoord_spec {a b c : Fin 4} (hab : a < b) (hbc : b < c) {q : ℝ × ℝ}
    (h1 : q.1 ∈ Icc (0 : ℝ) 1) (h2 : q.2 ∈ Icc (0 : ℝ) 1) :
    (∀ i ∈ ({a, b, c} : Finset (Fin 4)), 0 < squareCoord a b c q i) ∧
      ∀ i, i ∉ ({a, b, c} : Finset (Fin 4)) → squareCoord a b c q i = 0 := by
  obtain ⟨h10, h11⟩ := h1
  obtain ⟨h20, h21⟩ := h2
  rcases triangle_cases a b c hab hbc with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
    simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> revert hi <;> fin_cases i <;>
    simp [squareCoord, squareFrame] <;> nlinarith

/-- A square is off the origin. -/
theorem simplexPoint_squareCoord_ne_zero (a b c : Fin 4) (q : ℝ × ℝ) :
    simplexPoint 2 (squareCoord a b c q) ≠ 0 := by
  intro h0
  have hk : ∀ i, squareCoord a b c q i = squareCoord a b c q 0 := fun i =>
    Fin.cases rfl (fun k => by
      have := simplexPoint_coord (squareCoord a b c q) k
      rw [h0] at this
      exact sub_eq_zero.1 this.symm) i
  have e1 := hk 1
  have e2 := hk 2
  have e3 := hk 3
  revert e1 e2 e3
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [squareCoord, squareFrame] <;> intros <;> linarith

/-- A square is smooth. -/
theorem contMDiff_square (a b c : Fin 4) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (square a b c) := by
  refine (contMDiffOn_sphereTriangulationMap (n := 2)).comp_contMDiff ?_
    (fun q => simplexPoint_squareCoord_ne_zero a b c q)
  exact ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
    (contDiff_snd.smul contDiff_const)).contMDiff

/-- A square lies in its open triangle. -/
theorem square_mem_face {a b c : Fin 4} (hab : a < b) (hbc : b < c) {q : ℝ × ℝ}
    (h1 : q.1 ∈ Icc (0 : ℝ) 1) (h2 : q.2 ∈ Icc (0 : ℝ) 1) :
    square a b c q ∈ face {a, b, c} := by
  obtain ⟨hpos, hzero⟩ := squareCoord_spec hab hbc h1 h2
  exact triangulationMap_mem_face (Finset.insert_nonempty _ _)
    (fun h => absurd (congrArg Finset.card h)
      (by clear hpos hzero h; revert hab hbc; revert a b c; decide)) hpos hzero

/-- A square is injective. -/
theorem square_injective {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    Function.Injective (square a b c) := by
  intro q q' h
  obtain ⟨r, -, hr⟩ := exists_factor (simplexPoint_squareCoord_ne_zero a b c q)
    (simplexPoint_squareCoord_ne_zero a b c q') h
  have e01 := hr 1 0
  have e02 := hr 2 0
  have e03 := hr 3 0
  rcases triangle_cases a b c hab hbc with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
    simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
    simp [squareCoord, squareFrame] at e01 e02 e03 <;>
    (have hr1 : r = 1 := by linarith) <;> subst hr1 <;>
    exact Prod.ext (by linarith) (by linarith)

/-- A segment is off the origin. -/
theorem simplexPoint_coreCoord_ne_zero (i j : Fin 4) (s : ℝ) :
    simplexPoint 2 (coreCoord i j s) ≠ 0 := by
  intro h0
  have hk : ∀ l, coreCoord i j s l = coreCoord i j s 0 := fun l =>
    Fin.cases rfl (fun k => by
      have := simplexPoint_coord (coreCoord i j s) k
      rw [h0] at this
      exact sub_eq_zero.1 this.symm) l
  have e1 := hk 1
  have e2 := hk 2
  have e3 := hk 3
  revert e1 e2 e3
  fin_cases i <;> fin_cases j <;> simp [coreCoord, coreEnds] <;> intros <;> linarith

/-- A segment is smooth. -/
theorem contMDiff_core (i j : Fin 4) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (core i j) := by
  refine (contMDiffOn_sphereTriangulationMap (n := 2)).comp_contMDiff ?_
    (fun s => simplexPoint_coreCoord_ne_zero i j s)
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff

/-- A segment meets no point twice and is nowhere still. -/
theorem core_regular {i j : Fin 4} (hij : i < j) :
    Function.Injective (core i j) ∧
      ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (core i j) s (1 : ℝ) ≠ 0 := by
  refine ⟨fun s s' h => ?_, fun s hs => ?_⟩
  · obtain ⟨r, -, hr⟩ := exists_factor (simplexPoint_coreCoord_ne_zero i j s)
      (simplexPoint_coreCoord_ne_zero i j s') h
    have e01 := hr 1 0
    have e02 := hr 2 0
    have e03 := hr 3 0
    rcases edge_cases i j hij with e | e | e | e | e | e <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
      simp [coreCoord, coreEnds] at e01 e02 e03 <;>
      (have hr1 : r = 1 := by linarith) <;> subst hr1 <;> linarith
  · have hd : HasFDerivAt (coreCoord i j)
        (ContinuousLinearMap.toSpanSingleton ℝ ((coreEnds i j).2 - (coreEnds i j).1)) s :=
      ((ContinuousLinearMap.toSpanSingleton ℝ
        ((coreEnds i j).2 - (coreEnds i j).1)).hasFDerivAt).const_add _
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun v => sphereTriangulationMap 2 (coreCoord i j v)) s (1 : ℝ) = 0
      at hs
    rw [mfderiv_comp_apply hd (simplexPoint_coreCoord_ne_zero i j s)] at hs
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hs
    obtain ⟨ν, hν⟩ := exists_of_differential_eq_zero (simplexPoint_coreCoord_ne_zero i j s) hs
    have hk := fun k => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) hν
    simp only [PiLp.smul_apply, simplexPoint_coord, smul_eq_mul] at hk
    have e1 := hk 0
    have e2 := hk 1
    have e3 := hk 2
    rcases edge_cases i j hij with e | e | e | e | e | e <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
      simp [coreCoord, coreEnds] at e1 e2 e3 <;>
      (have hν0 : ν = 0 := by linarith) <;> subst hν0 <;> linarith

/-- The middle of a segment is on its edge. -/
theorem core_half_mem_face {i j : Fin 4} (hij : i < j) :
    core i j (1 / 2) ∈ face {i, j} := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ l, if l = i ∨ l = j then m < coreCoord i j (1 / 2) l
      else coreCoord i j (1 / 2) l = m := by
    refine ⟨min (min (coreCoord i j (1 / 2) 0) (coreCoord i j (1 / 2) 1))
      (min (coreCoord i j (1 / 2) 2) (coreCoord i j (1 / 2) 3)), fun l => ?_⟩
    rcases edge_cases i j hij with e | e | e | e | e | e <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
      fin_cases l <;> simp [coreCoord, coreEnds] <;> norm_num
  exact triangulationMap_mem_face (Finset.insert_nonempty _ _)
    (fun h => absurd (congrArg Finset.card h) (by clear hm; revert hij; revert i j; decide))
    (fun l hl => by have := hm l; rwa [if_pos (by simpa using hl)] at this)
    fun l hl => by have := hm l; rwa [if_neg (by simpa using hl)] at this

/-- Off its middle a segment lies in a triangle at its edge. -/
theorem core_mem_triangle {i j : Fin 4} (hij : i < j) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hne : s ≠ 1 / 2) : ∃ t : Finset (Fin 4), t.card = 3 ∧ i ∈ t ∧ j ∈ t ∧
      core i j s ∈ face t := by
  obtain ⟨hs0, hs1⟩ := hs
  have hwit : ∀ n : Fin 4, (∀ l, l ≠ n → coreCoord i j s n < coreCoord i j s l) → n ≠ i → n ≠ j →
      ∃ t : Finset (Fin 4), t.card = 3 ∧ i ∈ t ∧ j ∈ t ∧
        core i j s ∈ face t := fun n hn hi hj => by
    refine ⟨Finset.univ.erase n, by simp, Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ _⟩,
      Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ _⟩, ?_⟩
    refine triangulationMap_mem_face (m := coreCoord i j s n) ?_ ?_
      (fun l hl => hn l (Finset.mem_erase.1 hl).1) fun l hl => ?_
    · exact ⟨i, Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ _⟩⟩
    · exact fun h => Finset.notMem_erase n Finset.univ (by rw [h]; exact Finset.mem_univ n)
    · rw [show l = n by simpa using hl]
  rcases lt_or_gt_of_ne hne with h | h
  · rcases edge_cases i j hij with e | e | e | e | e | e <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
      [refine hwit 2 ?_ (by decide) (by decide); refine hwit 3 ?_ (by decide) (by decide);
        refine hwit 1 ?_ (by decide) (by decide); refine hwit 0 ?_ (by decide) (by decide);
        refine hwit 2 ?_ (by decide) (by decide); refine hwit 0 ?_ (by decide) (by decide)] <;>
      intro l hl <;> revert hl <;> fin_cases l <;> simp [coreCoord, coreEnds] <;> nlinarith
  · rcases edge_cases i j hij with e | e | e | e | e | e <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
      [refine hwit 3 ?_ (by decide) (by decide); refine hwit 1 ?_ (by decide) (by decide);
        refine hwit 2 ?_ (by decide) (by decide); refine hwit 3 ?_ (by decide) (by decide);
        refine hwit 0 ?_ (by decide) (by decide); refine hwit 1 ?_ (by decide) (by decide)] <;>
      intro l hl <;> revert hl <;> fin_cases l <;> simp [coreCoord, coreEnds] <;> nlinarith

/-- Segments across different edges are disjoint. -/
theorem edge_eq_of_core_eq {i j i' j' : Fin 4} (hij : i < j) (hij' : i' < j') {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : core i j s = core i' j' s') :
    i = i' ∧ j = j' := by
  obtain ⟨r, hr, hd⟩ := exists_factor (simplexPoint_coreCoord_ne_zero i j s)
    (simplexPoint_coreCoord_ne_zero i' j' s') h
  have key : ∀ a b : Fin 4, a < b → ∀ t ∈ Icc (0 : ℝ) 1, coreCoord a b t a = coreCoord a b t b ∧
      ∀ l, l ≠ a → l ≠ b → coreCoord a b t l < coreCoord a b t a := by
    intro a b hab t ht
    obtain ⟨ht0, ht1⟩ := ht
    rcases edge_cases a b hab with e | e | e | e | e | e <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
      refine ⟨by simp [coreCoord, coreEnds], fun l h1 h2 => ?_⟩ <;>
      revert h1 h2 <;> fin_cases l <;> simp [coreCoord, coreEnds] <;> nlinarith
  obtain ⟨he, hl⟩ := key i j hij s hs
  obtain ⟨he', hl'⟩ := key i' j' hij' s' hs'
  have mem : ∀ l, (l = i ∨ l = j) → l = i' ∨ l = j' := fun l hli => by
    by_contra hcon
    simp only [not_or] at hcon
    have h1 := hl' l hcon.1 hcon.2
    have h2 := hd i' l
    have h3 : coreCoord i j s i' ≤ coreCoord i j s l := by
      have hmax : coreCoord i j s l = coreCoord i j s i := by
        rcases hli with rfl | rfl
        · rfl
        · exact he.symm
      rw [hmax]
      by_cases h4 : i' = i
      · exact h4 ▸ le_rfl
      by_cases h5 : i' = j
      · exact h5 ▸ he.symm.le
      exact (hl i' h4 h5).le
    nlinarith [mul_pos hr (sub_pos.2 h1)]
  have hi := mem i (Or.inl rfl)
  have hj := mem j (Or.inr rfl)
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd hij (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd hij' (not_lt.2 hij.le)
  · exact absurd hij (lt_irrefl _)

/-- A segment meets a square at most by its ends. -/
theorem eq_end_of_core_eq_square {i j a b c : Fin 4} (hij : i < j) (hab : a < b) (hbc : b < c)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (h1 : q.1 ∈ Icc (0 : ℝ) 1)
    (h2 : q.2 ∈ Icc (0 : ℝ) 1) (h : core i j s = square a b c q) : s = 0 ∨ s = 1 := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨r, hr, hd⟩ := exists_factor (simplexPoint_coreCoord_ne_zero i j s)
    (simplexPoint_squareCoord_ne_zero a b c q) h
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hcon.1)
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 hcon.2
  obtain ⟨h10, h11⟩ := h1
  obtain ⟨h20, h21⟩ := h2
  have e10 := hd 1 0
  have e20 := hd 2 0
  have e30 := hd 3 0
  rcases edge_cases i j hij with e | e | e | e | e | e <;>
    simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
    rcases triangle_cases a b c hab hbc with ⟨e', -⟩ | ⟨e', -⟩ | ⟨e', -⟩ | ⟨e', -⟩ <;>
    simp only [Prod.mk.injEq] at e' <;> obtain ⟨rfl, rfl, rfl⟩ := e' <;>
    simp [coreCoord, coreEnds, squareCoord, squareFrame, hr.ne'] at e10 e20 e30 <;>
    first
      | linarith [mul_nonneg hr.le h10, mul_nonneg hr.le h20, mul_le_mul_of_nonneg_left h11 hr.le,
          mul_le_mul_of_nonneg_left h21 hr.le]
      | nlinarith [mul_nonneg hr.le h10, mul_nonneg hr.le h20, mul_le_mul_of_nonneg_left h11 hr.le,
          mul_le_mul_of_nonneg_left h21 hr.le]

/-- The affine map to the coordinates of a square has constant derivative. -/
theorem hasFDerivAt_squareCoord (a b c : Fin 4) (q : ℝ × ℝ) :
    HasFDerivAt (squareCoord a b c)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (squareFrame a b c).2.1 +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (squareFrame a b c).2.2) q :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const _ |>.const_add _).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const _)

/-- A square is placed with the orientation of the sphere. -/
theorem preservesAt_square {a b c : Fin 4} (hab : a < b) (hbc : b < c) (q : ℝ × ℝ)
    (h : 2 = finrank ℝ (ℝ × ℝ)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      ((Basis.finTwoProd ℝ).reindex (finCongr h)).orientation).PreservesAt
      (sphereOrientation 2) (square a b c) q := by
  let ι : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)
  have hπι : ∀ v, π (ι v) = v := fun v => by simp [π, ι]
  have hι : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      ((Basis.finTwoProd ℝ).reindex (finCongr h)).orientation).PreservesAt
      (Manifold.Orientation.euclidean 2) ι q := by
    refine Orientation.preservesAt_of_basis_det_pos h.symm finrank_euclideanSpace_fin
      (Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl ?_ ?_
    · exact (Basis.orientation_reindex _ _).symm
    · have h2 : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
          fun i => ι (Basis.finTwoProd ℝ i) := by
        rw [Basis.det_apply, Matrix.det_fin_two]
        simp [Basis.toMatrix_apply, ι]
      rw [mfderiv_eq_fderiv, ι.fderiv]
      exact h2
  have hsq : ∀ x, HasFDerivAt (fun w => squareCoord a b c (π w)) _ x :=
    fun x => (hasFDerivAt_squareCoord a b c (π x)).comp x π.hasFDerivAt
  have hg : MDifferentiableAt (𝓡 2) (𝓡 2) (fun w => square a b c (π w)) (ι q) :=
    (hasMFDerivAt_comp (hsq (ι q)) (simplexPoint_squareCoord_ne_zero a b c _)).mdifferentiableAt
  have hG : (Manifold.Orientation.euclidean 2).PreservesAt (sphereOrientation 2)
      (fun w => square a b c (π w)) (ι q) := by
    refine (preservesAt_euclidean_sphereOrientation_iff 2 hg).2 ?_
    set y := squareCoord a b c (π (ι q))
    have hy : simplexPoint 2 y ≠ 0 := simplexPoint_squareCoord_ne_zero a b c _
    have hout : HasFDerivAt
        (fun w => (sphereTriangulationMap 2 w : EuclideanSpace ℝ (Fin 3)))
        (fderiv ℝ (fun w => (sphereTriangulationMap 2 w : EuclideanSpace ℝ (Fin 3))) y) y := by
      refine DifferentiableAt.hasFDerivAt ((differentiableAt_norm_inv_smul (simplexPoint 2)
        hy).congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_ne.preimage (simplexPoint 2).continuous).mem_nhds hy] with w hw
      exact coe_sphereTriangulationMap hw
    have hd :=
      ((hout.comp (f := fun w => squareCoord a b c (π w)) (ι q) (hsq (ι q))).congr_of_eventuallyEq
      (f₁ := fun w => (square a b c (π w) : EuclideanSpace ℝ (Fin 3)))
      Filter.EventuallyEq.rfl).fderiv
    obtain ⟨ν₀, hν₀⟩ := exists_fderiv_coe hy (squareFrame a b c).2.1
    obtain ⟨ν₁, hν₁⟩ := exists_fderiv_coe hy (squareFrame a b c).2.2
    have hv : (Fin.cons (square a b c (π (ι q)) : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
        fderiv ℝ (fun w => (square a b c (π w) : EuclideanSpace ℝ (Fin 3))) (ι q)
          (EuclideanSpace.single j (1 : ℝ)) : Fin 3 → EuclideanSpace ℝ (Fin 3)) =
        ![‖simplexPoint 2 y‖⁻¹ • simplexPoint 2 y,
          ‖simplexPoint 2 y‖⁻¹ •
            (simplexPoint 2 (squareFrame a b c).2.1 - ν₀ • simplexPoint 2 y),
          ‖simplexPoint 2 y‖⁻¹ •
            (simplexPoint 2 (squareFrame a b c).2.2 - ν₁ • simplexPoint 2 y)] := by
      funext j
      refine Fin.cases (coe_sphereTriangulationMap hy) (fun j => ?_) j
      rw [Fin.cons_succ, hd]
      fin_cases j <;> simp [π, hν₀, hν₁]
    rw [hv]
    have hn : 0 < ‖simplexPoint 2 y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hy)
    obtain ⟨D, hD, eD⟩ : ∃ D : ℝ, 0 < D ∧ ∀ K : ℝ, ∀ v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3),
        v₀ = K • simplexPoint 2 y →
        v₁ = K • (simplexPoint 2 (squareFrame a b c).2.1 - ν₀ • simplexPoint 2 y) →
        v₂ = K • (simplexPoint 2 (squareFrame a b c).2.2 - ν₁ • simplexPoint 2 y) →
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![v₀, v₁, v₂] = K ^ 3 * D := by
      refine ⟨if a = 1 ∨ c = 2 then 180 else 36, by split_ifs <;> norm_num, ?_⟩
      rintro K _ _ _ rfl rfl rfl
      rw [Basis.det_apply, Matrix.det_fin_three]
      rcases triangle_cases a b c hab hbc with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
        simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
        simp [Basis.toMatrix_apply, simplexPoint_coord, y, squareCoord, squareFrame] <;> ring
    rw [eD _ _ _ _ rfl rfl rfl]
    exact mul_pos (pow_pos hn 3) hD
  have hcomp := Manifold.Orientation.PreservesAt.comp (g := fun w => square a b c (π w)) hG hι hg
    ι.differentiableAt.mdifferentiableAt
  have e : (fun w => square a b c (π w)) ∘ ι = square a b c :=
    funext fun v => congrArg (square a b c) (hπι v)
  rwa [e] at hcomp

/-- A point of a square on the level `l` with velocities: a curve with a proportional point and
velocity leaves it across the level. -/
theorem attach {Y D : Fin 4 → ℝ} {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {s : ℝ}
    {a b c : Fin 4} {q : ℝ × ℝ} {k u w v d : ℝ} (hk : 0 < k)
    (hγ : γ = fun r => sphereTriangulationMap 2 (Y + (r - s) • D))
    (hY : Y = k • squareCoord a b c q)
    (hD : D = k • (u • (squareFrame a b c).2.1 + w • (squareFrame a b c).2.2 +
      v • squareCoord a b c q + fun _ => d)) :
    γ s = square a b c q ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ) =
        u • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (square a b c) q (1, 0) +
          w • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (square a b c) q (0, 1) := by
  set Q := squareCoord a b c q
  have hQ : simplexPoint 2 Q ≠ 0 := simplexPoint_squareCoord_ne_zero a b c q
  have hYne : simplexPoint 2 Y ≠ 0 := by
    rw [hY, map_smul]
    exact smul_ne_zero hk.ne' hQ
  refine ⟨?_, ?_⟩
  · simp only [hγ, sub_self, zero_smul, add_zero, hY]
    exact triangulationMap_smul hk
  have hf : HasFDerivAt (fun r : ℝ => Y + (r - s) • D)
    (ContinuousLinearMap.toSpanSingleton ℝ D) s := by
    simpa using ((((hasDerivAt_id s).sub_const s).smul_const D).const_add Y).hasFDerivAt
  have hsq : HasFDerivAt (squareCoord a b c)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (squareFrame a b c).2.1 +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (squareFrame a b c).2.2) q :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const _ |>.const_add _).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const _)
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (square a b c) q (1, 0) =
      differential Q (squareFrame a b c).2.1 := by
    refine (mfderiv_comp_apply hsq hQ _).trans ?_
    simp [Q]
    rfl
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (square a b c) q (0, 1) =
      differential Q (squareFrame a b c).2.2 := by
    refine (mfderiv_comp_apply hsq hQ _).trans ?_
    simp [Q]
    rfl
  have e3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ) = differential (k • Q) D := by
    rw [hγ, mfderiv_comp_apply hf (by simpa using hYne)]
    simp [hY]
    rfl
  rw [e1, e2, e3, hD, differential_smul hQ hk, map_add, map_add, map_add, map_smul, map_smul,
    map_smul, differential_self hQ, differential_const hQ, smul_zero, add_zero, add_zero]
  rfl


/-- The segment across `i < j` leaves the square of `a < b < c` by the point `x` of the level `l`
at the parameter `s`, towards the top. -/
abbrev Attached (i j a b c : Fin 4) (s x l : ℝ) : Prop :=
  core i j s = square a b c (x, l) ∧ ∃ u : ℝ, ∃ w > (0 : ℝ),
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (core i j) s (1 : ℝ) =
      u • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (square a b c) (x, l) (1, 0) +
        w • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (square a b c) (x, l) (0, 1)

/-- A segment meets a square across a level, by the coordinates of the point and of the velocity. -/
theorem attach_core {i j a b c : Fin 4} {s x l k u w v d : ℝ} (hk : 0 < k) (hw : 0 < w)
    (hY : coreCoord i j s = k • squareCoord a b c (x, l))
    (hD : (coreEnds i j).2 - (coreEnds i j).1 =
      k • (u • (squareFrame a b c).2.1 + w • (squareFrame a b c).2.2 +
        v • squareCoord a b c (x, l) + fun _ => d)) :
    Attached i j a b c s x l := by
  have hγ : core i j = fun r => sphereTriangulationMap 2
      (coreCoord i j s + (r - s) • ((coreEnds i j).2 - (coreEnds i j).1)) := funext fun r => by
    simp only [core, coreCoord]
    congr 1
    module
  obtain ⟨h1, h2⟩ := attach hk hγ hY hD
  exact ⟨h1, u, w, hw, h2⟩

/-- The twelve ends of the segments: on the squares of the positive triangles `123` and `013` and
of the negative ones `023` and `012` the segment of the outer edge is alone on one base, and that
of the edge of the last two vertices is left of that of the first two on the other. -/
theorem attached :
    Attached 1 3 1 2 3 1 (1/2) 0 ∧
    Attached 2 3 1 2 3 0 (1/5) 1 ∧
    Attached 1 2 1 2 3 0 (4/5) 1 ∧
    Attached 0 3 0 2 3 0 (2/7) 1 ∧
    Attached 2 3 0 2 3 1 (1/2) 0 ∧
    Attached 0 2 0 2 3 1 (4/5) 0 ∧
    Attached 0 3 0 1 3 1 (5/7) 0 ∧
    Attached 1 3 0 1 3 0 (1/5) 1 ∧
    Attached 0 1 0 1 3 0 (1/2) 1 ∧
    Attached 0 2 0 1 2 0 (1/2) 1 ∧
    Attached 1 2 0 1 2 1 (1/5) 0 ∧
    Attached 0 1 0 1 2 1 (4/5) 0 := by
  refine ⟨attach_core (k := (28 : ℝ)) (u := (0 : ℝ)) (w := (985/504 : ℝ))
      (v := (307/252 : ℝ)) (d := (-5 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (5 : ℝ)) (u := (-(41/75) : ℝ)) (w := (41/45 : ℝ))
      (v := (-(49/45) : ℝ)) (d := (4 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (1 : ℝ)) (u := (2/3 : ℝ)) (w := (10/9 : ℝ))
      (v := (-(8/9) : ℝ)) (d := (4 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (7 : ℝ)) (u := (-(460/147) : ℝ)) (w := (460/63 : ℝ))
      (v := (-(80/63) : ℝ)) (d := (40/7 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (4 : ℝ)) (u := (0 : ℝ)) (w := (205/72 : ℝ))
      (v := (31/36 : ℝ)) (d := (-5 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (25 : ℝ)) (u := (-(1379/375) : ℝ)) (w := (1379/225 : ℝ))
      (v := (253/225 : ℝ)) (d := (-(28/5) : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (7 : ℝ)) (u := (-(460/147) : ℝ)) (w := (460/63 : ℝ))
      (v := (80/63 : ℝ)) (d := (-(40/7) : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (25 : ℝ)) (u := (-(1379/375) : ℝ)) (w := (1379/225 : ℝ))
      (v := (-(253/225) : ℝ)) (d := (28/5 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (4 : ℝ)) (u := (0 : ℝ)) (w := (205/72 : ℝ))
      (v := (-(31/36) : ℝ)) (d := (5 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (28 : ℝ)) (u := (0 : ℝ)) (w := (985/504 : ℝ))
      (v := (-(307/252) : ℝ)) (d := (5 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (1 : ℝ)) (u := (2/3 : ℝ)) (w := (10/9 : ℝ))
      (v := (8/9 : ℝ)) (d := (-4 : ℝ)) (by norm_num) (by norm_num) ?_ ?_,
    attach_core (k := (5 : ℝ)) (u := (-(41/75) : ℝ)) (w := (41/45 : ℝ))
      (v := (49/45 : ℝ)) (d := (-4 : ℝ)) (by norm_num) (by norm_num) ?_ ?_⟩ <;>
    funext n <;> simp only [coreCoord, coreEnds, squareCoord, squareFrame, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;>
    fin_cases n <;> norm_num

end DefectTQFT.RTDefect.TetrahedralGraph

end

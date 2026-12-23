import Canon.Bridge.Proofs.Manifold3.SideSpace
import Canon.TopManifold.Basic

/-!
# The boundary of a manifold cut open along a surface

When every point of a compact 3-manifold has a side chart of a closed set `S`, the space of sides
is a compact 3-manifold.  Its boundary is made of two surfaces, the part over `S` and the part over
the boundary of the manifold, and the boundary of each of them is the part over the points of `S`
on the boundary of the manifold.

## Main results

* `Manifold3.SideSpace.isTopologicalManifold`, `Manifold3.SideSpace.mem_boundary_iff`
* `Manifold3.SideSpace.overSurface`, `Manifold3.SideSpace.overBoundary`: the two surfaces, with
  `Manifold3.SideSpace.isTopologicalManifold_overSurface`,
  `Manifold3.SideSpace.mem_boundary_overSurface_iff` and the same for the other.
-/

noncomputable section

open Set Filter Topology

namespace Manifold3

namespace SideSpace

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The sides over the points of the surface. -/
def overSurface (S : Set M) : Set (SideSpace S) := proj ⁻¹' S

/-- The sides over the boundary of the manifold. -/
def overBoundary (S : Set M) : Set (SideSpace S) := proj ⁻¹' TopManifold.boundary 3 M

/-- The quadrant of the coordinates `0` and `2` folded out to the half-plane by squaring. -/
def cornerUnfold (z : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  ⟨!₂[2 * z.1 0 * |z.1 2|, z.1 1, z.1 0 ^ 2 - z.1 2 ^ 2], by
    have := z.2
    simp only [Matrix.cons_val_zero]
    positivity⟩

/-- The inverse of `Manifold3.SideSpace.cornerUnfold` on the quadrant: a square root. -/
def cornerFold (w : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  ⟨!₂[√((√(w.1 0 ^ 2 + w.1 2 ^ 2) + w.1 2) / 2), w.1 1,
      √((√(w.1 0 ^ 2 + w.1 2 ^ 2) - w.1 2) / 2)], Real.sqrt_nonneg _⟩

/-- The coordinates of the square root are square roots. -/
theorem cornerFold_apply (w : EuclideanHalfSpace 3) :
    (cornerFold w).1 0 = √((√(w.1 0 ^ 2 + w.1 2 ^ 2) + w.1 2) / 2) ∧
      (cornerFold w).1 2 = √((√(w.1 0 ^ 2 + w.1 2 ^ 2) - w.1 2) / 2) := ⟨rfl, rfl⟩

/-- Folding out is continuous. -/
theorem continuous_cornerUnfold : Continuous cornerUnfold := by
  unfold cornerUnfold; fun_prop

/-- The square root is continuous. -/
theorem continuous_cornerFold : Continuous cornerFold := by
  unfold cornerFold; fun_prop

/-- Folding out after the square root gives the point back. -/
theorem cornerUnfold_cornerFold (w : EuclideanHalfSpace 3) : cornerUnfold (cornerFold w) = w := by
  set r := √(w.1 0 ^ 2 + w.1 2 ^ 2) with hr
  have h0 : 0 ≤ w.1 0 := w.2
  have hr2 : r ^ 2 = w.1 0 ^ 2 + w.1 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hge : |w.1 2| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.1 0)])
  obtain ⟨h1, h2⟩ := abs_le.1 hge
  set a := √((r + w.1 2) / 2)
  set b := √((r - w.1 2) / 2)
  have ha : a ^ 2 = (r + w.1 2) / 2 := Real.sq_sqrt (by linarith)
  have hb : b ^ 2 = (r - w.1 2) / 2 := Real.sq_sqrt (by linarith)
  have hab : 2 * a * |b| = w.1 0 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (sq_eq_sq₀ (by positivity) h0).1 ?_
    rw [mul_pow, mul_pow, ha, hb]
    nlinarith
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact hab
  · rfl
  · show a ^ 2 - b ^ 2 = w.1 2
    linarith [ha, hb]

/-- On the quadrant the square root undoes the folding out. -/
theorem cornerFold_cornerUnfold {z : EuclideanHalfSpace 3} (hz : 0 ≤ z.1 2) :
    cornerFold (cornerUnfold z) = z := by
  have h0 : 0 ≤ z.1 0 := z.2
  have hsq : √((2 * z.1 0 * |z.1 2|) ^ 2 + (z.1 0 ^ 2 - z.1 2 ^ 2) ^ 2) =
      z.1 0 ^ 2 + z.1 2 ^ 2 := by
    rw [← Real.sqrt_sq (show 0 ≤ z.1 0 ^ 2 + z.1 2 ^ 2 by positivity), abs_of_nonneg hz]
    congr 1
    ring
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · show √((√((2 * z.1 0 * |z.1 2|) ^ 2 + (z.1 0 ^ 2 - z.1 2 ^ 2) ^ 2) +
      (z.1 0 ^ 2 - z.1 2 ^ 2)) / 2) = z.1 0
    rw [hsq, show (z.1 0 ^ 2 + z.1 2 ^ 2 + (z.1 0 ^ 2 - z.1 2 ^ 2)) / 2 = z.1 0 ^ 2 by ring,
      Real.sqrt_sq h0]
  · rfl
  · show √((√((2 * z.1 0 * |z.1 2|) ^ 2 + (z.1 0 ^ 2 - z.1 2 ^ 2) ^ 2) -
      (z.1 0 ^ 2 - z.1 2 ^ 2)) / 2) = z.1 2
    rw [hsq, show (z.1 0 ^ 2 + z.1 2 ^ 2 - (z.1 0 ^ 2 - z.1 2 ^ 2)) / 2 = z.1 2 ^ 2 by ring,
      Real.sqrt_sq hz]

/-- The coordinate of index `0` after folding out vanishes exactly on the two faces. -/
theorem cornerUnfold_zero_eq_zero_iff (z : EuclideanHalfSpace 3) :
    (cornerUnfold z).1 0 = 0 ↔ z.1 0 = 0 ∨ z.1 2 = 0 := by
  simp [cornerUnfold]

variable [T2Space M] [CompactSpace M]

section Charts

variable (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source)

include hch

omit [CompactSpace M] in
/-- Every side belongs to a chart. -/
theorem exists_mem_ofChart (F : SideSpace S) : ∃ e, IsSideChart S e ∧ F ∈ ofChart S e := by
  obtain ⟨e, he, hy⟩ := hch (proj F)
  rcases mem_ofChart_or_flip he hy with h | h
  · exact ⟨e, he, h⟩
  · exact ⟨_, he.flip, h⟩

/-- At each side there is a chart of the space of sides folded out from a side chart. -/
theorem exists_chart (F : SideSpace S) :
    ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3), IsSideChart S e ∧ F ∈ ofChart S e ∧
      ∃ Φ : OpenPartialHomeomorph (SideSpace S) (EuclideanHalfSpace 3),
        F ∈ Φ.source ∧ Φ F = cornerUnfold (e (proj F)) := by
  obtain ⟨e, he, hF⟩ := exists_mem_ofChart hch F
  obtain ⟨Φ, hΦ, hΦF⟩ := exists_chart_of_slice he (A := univ) cornerUnfold continuous_cornerUnfold
    cornerFold continuous_cornerFold cornerUnfold_cornerFold (fun w => (cornerFold_apply w).2 ▸ Real.sqrt_nonneg _)
    (fun G _ hG => cornerFold_cornerUnfold (exists_eq_side_of_mem_ofChart he hG).choose.2)
    (fun _ _ _ => mem_univ _) ⟨F, mem_univ F⟩ hF
  exact ⟨e, he, hF, (Homeomorph.Set.univ (SideSpace S)).symm.toOpenPartialHomeomorph.trans Φ,
    ⟨mem_univ _, hΦ⟩, hΦF⟩

/-- The space of sides of a compact manifold is a compact 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 (SideSpace S) := by
  have := compactSpace hch
  have := t2Space (S := S)
  refine TopManifold.isTopologicalManifold_of_compactSpace fun F => ?_
  obtain ⟨e, -, -, Φ, hΦ, -⟩ := exists_chart hch F
  exact ⟨Φ, hΦ⟩

/-- The boundary of the space of sides lies over the surface and over the boundary of the
manifold. -/
theorem mem_boundary_iff (F : SideSpace S) :
    F ∈ TopManifold.boundary 3 (SideSpace S) ↔
      F ∈ overSurface S ∪ overBoundary S := by
  obtain ⟨e, he, hF, Φ, hΦ, hΦF⟩ := exists_chart hch F
  rw [TopManifold.mem_boundary_iff_of_mem_source Φ hΦ, hΦF, cornerUnfold_zero_eq_zero_iff,
    mem_union, overSurface, overBoundary, mem_preimage, mem_preimage, he _ hF.2,
    TopManifold.mem_boundary_iff_of_mem_source e hF.2, or_comm]

/-- At each side over the surface there is a chart of that part from the first two coordinates. -/
theorem exists_chart_overSurface (G : overSurface S) :
    ∃ Φ : OpenPartialHomeomorph (overSurface S) (EuclideanHalfSpace 2),
      G ∈ Φ.source ∧ ((Φ G).1 0 = 0 ↔ G.1 ∈ overBoundary S) := by
  obtain ⟨e, he, hG⟩ := exists_mem_ofChart hch G.1
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_chart_of_slice he (A := overSurface S)
    (fun z => (⟨!₂[z.1 0, z.1 1], by simpa using z.2⟩ : EuclideanHalfSpace 2)) (by fun_prop)
    (fun w => ⟨!₂[w.1 0, w.1 1, 0], by simpa using w.2⟩) (by fun_prop)
    (fun w => Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)) (fun w => by simp)
    (fun H hH hHe => by
      have h2 := (he _ hHe.2).1 hH
      exact Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [h2]))
    (fun w hy hw => by
      show proj _ ∈ S
      rw [proj_side, he _ hy.1, e.right_inv hw]
      simp) G hG
  refine ⟨Φ, hΦ, ?_⟩
  rw [hΦG, overBoundary, mem_preimage, TopManifold.mem_boundary_iff_of_mem_source e hG.2]
  simp

/-- At each side over the boundary of the manifold there is a chart of that part. -/
theorem exists_chart_overBoundary (G : overBoundary S) :
    ∃ Φ : OpenPartialHomeomorph (overBoundary S) (EuclideanHalfSpace 2),
      G ∈ Φ.source ∧ ((Φ G).1 0 = 0 ↔ G.1 ∈ overSurface S) := by
  obtain ⟨e, he, hG⟩ := exists_mem_ofChart hch G.1
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_chart_of_slice he (A := overBoundary S)
    (fun z => (⟨!₂[|z.1 2|, z.1 1], by simp⟩ : EuclideanHalfSpace 2)) (by fun_prop)
    (fun w => ⟨!₂[0, w.1 1, w.1 0], by simp⟩) (by fun_prop)
    (fun w => Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [abs_of_nonneg w.2]))
    (fun w => by simpa using w.2)
    (fun H hH hHe => by
      have h0 := (TopManifold.mem_boundary_iff_of_mem_source e hHe.2).1 hH
      have h2 : 0 ≤ (e (proj H)).1 2 := (exists_eq_side_of_mem_ofChart he hHe).choose.2
      exact Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [h0, abs_of_nonneg h2]))
    (fun w hy hw => by
      show proj _ ∈ TopManifold.boundary 3 M
      rw [proj_side, TopManifold.mem_boundary_iff_of_mem_source e hy.1, e.right_inv hw]
      simp) G hG
  refine ⟨Φ, hΦ, ?_⟩
  rw [hΦG, overSurface, mem_preimage, he _ hG.2]
  simp

end Charts

/-- The part over a closed surface is closed. -/
theorem isClosed_overSurface (hS : IsClosed S) : IsClosed (overSurface S) :=
  hS.preimage continuous_proj

/-- The part over the boundary of a manifold is closed. -/
theorem isClosed_overBoundary (hM : TopManifold.IsTopologicalManifold 3 M) :
    IsClosed (overBoundary S) := by
  refine IsClosed.preimage continuous_proj ?_
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y hy => ?_)
  obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
  refine ⟨Φ.source ∩ Φ ⁻¹' {z | z.1 0 ≠ 0}, fun x hx => ?_,
    Φ.isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) continuous_const),
    hΦ, fun h => hy ((TopManifold.mem_boundary_iff_of_mem_source Φ hΦ).2 h)⟩
  exact fun h => hx.2 ((TopManifold.mem_boundary_iff_of_mem_source Φ hx.1).1 h)

variable (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source)

include hch

/-- The part over the surface is a surface. -/
theorem isTopologicalManifold_overSurface (hS : IsClosed S) :
    TopManifold.IsTopologicalManifold 2 (overSurface S) := by
  have := compactSpace hch
  have := t2Space (S := S)
  have := isCompact_iff_compactSpace.1 (isClosed_overSurface hS).isCompact
  exact TopManifold.isTopologicalManifold_of_compactSpace fun G =>
    (exists_chart_overSurface hch G).imp fun _ h => h.1

/-- The part over the boundary of the manifold is a surface. -/
theorem isTopologicalManifold_overBoundary (hM : TopManifold.IsTopologicalManifold 3 M) :
    TopManifold.IsTopologicalManifold 2 (overBoundary S) := by
  have := compactSpace hch
  have := t2Space (S := S)
  have := isCompact_iff_compactSpace.1 (isClosed_overBoundary (S := S) hM).isCompact
  exact TopManifold.isTopologicalManifold_of_compactSpace fun G =>
    (exists_chart_overBoundary hch G).imp fun _ h => h.1

/-- The boundary of the part over the surface lies over the boundary of the manifold. -/
theorem mem_boundary_overSurface_iff (G : overSurface S) :
    G ∈ TopManifold.boundary 2 (overSurface S) ↔ G.1 ∈ overBoundary S := by
  obtain ⟨Φ, hΦ, h⟩ := exists_chart_overSurface hch G
  rw [TopManifold.mem_boundary_iff_of_mem_source Φ hΦ, h]

/-- The boundary of the part over the boundary of the manifold lies over the surface. -/
theorem mem_boundary_overBoundary_iff (G : overBoundary S) :
    G ∈ TopManifold.boundary 2 (overBoundary S) ↔ G.1 ∈ overSurface S := by
  obtain ⟨Φ, hΦ, h⟩ := exists_chart_overBoundary hch G
  rw [TopManifold.mem_boundary_iff_of_mem_source Φ hΦ, h]

end SideSpace

end Manifold3

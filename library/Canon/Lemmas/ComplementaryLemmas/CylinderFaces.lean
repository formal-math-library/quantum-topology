import Canon.Lemmas.ComplementaryLemmas.OrientedFaceMaps
import Canon.Lemmas.ComplementaryLemmas.QuadrantCylinder
import Canon.Lemmas.Bordism.CornerCharts
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# The ends of a cylinder, as oriented faces

The cylinder `M × [0, 1]` over a closed oriented manifold with charts in a quadrant, oriented so
that `M`, at the end `1`, is an oriented face.

## Main definitions and results

* `ComplementaryLemmas.Cylinder n M`, `ComplementaryLemmas.Cylinder.orientation`.
* `ComplementaryLemmas.Cylinder.isOrientedFace_one`, `ComplementaryLemmas.Cylinder.isOrientedFace_zero`: the ends
  are oriented faces, with the given orientation at `1` and the opposite one at `0`.
-/

open Function Manifold Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas

section Transport

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The orientation carried along a diffeomorphism. -/
def transportOrientation (φ : M ≃ₘ^∞⟮I, I'⟯ M') (o : Manifold.Orientation I M) :
    Manifold.Orientation I' M' :=
  o.comap φ.symm (φ.symm.contMDiff.of_le (by simp))
    fun x ↦ (φ.symm.mfderivToContinuousLinearEquiv (by simp) (x := x)).bijective

/-- The diffeomorphism preserves orientation. -/
theorem preserves_transportOrientation (φ : M ≃ₘ^∞⟮I, I'⟯ M') (o : Manifold.Orientation I M) :
    o.Preserves (transportOrientation φ o) φ :=
  (Orientation.preserves_comap o φ.symm _ _).diffeomorph_symm (f := φ.symm)

/-- If a manifold is an oriented face of two manifolds, then a diffeomorphism between them that is
the identity on the face preserves their orientations there. -/
theorem OrientedFace.preservesAt [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G]
    {K : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace K x) (Fin (finrank ℝ F))} {A : Set N}
    {j : N → M} {j' : N → M'} {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    (h : IsOrientedFace K oN A j o) (h' : IsOrientedFace K oN A j' o')
    (hdim : finrank ℝ E = finrank ℝ E') (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : ∀ x ∈ A, φ (j x) = j' x)
    (hA : IsOpen A) {x : N} (hx : x ∈ A) (hx' : K.IsInteriorPoint x) :
    o.PreservesAt o' φ (j x) := by
  have h1 := OrientedFace.congr (OrientedFace.diffeomorph_comp h hA.uniqueMDiffOn hdim φ
    (preserves_transportOrientation φ o)) (j' := j') fun x hx ↦ (hφ x hx).symm
  have h2 := (OrientedFace.toFun_eq_iff h1 h' hx' (hA.mem_nhds hx)).1 rfl
  obtain ⟨B, hB, hB'⟩ := preserves_transportOrientation φ o (j x)
  refine ⟨B, hB, hB'.trans ?_⟩
  rw [← hφ x hx] at h2
  exact h2

end Transport

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]

/-- The cylinder `M × [0, 1]`, with charts in the quadrant. -/
abbrev Cylinder : Type _ := QuadrantProduct n 1 M QuadrantInterval

namespace Cylinder

variable {M} in
/-- The point `(x, t)` of the cylinder. -/
def mk (x : M) (t : Icc (0 : ℝ) 1) : Cylinder n M := QuadrantProduct.mk n 1 x (OverQuadrant.mk 1 t)

variable [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]

/-- The cylinder is the product of the interval with the manifold. -/
def diffeomorph : (Icc (0 : ℝ) 1 × M) ≃ₘ^∞⟮(𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant n),
    modelWithCornersEuclideanQuadrant (n + 1)⟯ Cylinder n M :=
  ((Diffeomorph.prodComm (𝓡∂ 1) (modelWithCornersEuclideanQuadrant n) (Icc (0 : ℝ) 1) M ∞).trans
    ((Diffeomorph.refl (modelWithCornersEuclideanQuadrant n) M ∞).prodCongr
      (OverQuadrant.diffeomorph 1 (Icc (0 : ℝ) 1) ∞))).trans
        (QuadrantProduct.diffeomorph n 1 M QuadrantInterval ∞)

variable {M}

/-- The diffeomorphism exchanges the coordinates. -/
theorem diffeomorph_apply (t : Icc (0 : ℝ) 1) (x : M) : diffeomorph n M (t, x) = mk n x t :=
  rfl

/-- The orientation of the cylinder. -/
def orientation (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant n) M) :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant (n + 1)) (Cylinder n M) :=
  transportOrientation (diffeomorph n M) ((Orientation.icc 0 1).prod o)

/-- At an end point of the interval a positive vector of the line is an outward vector, or minus
one. -/
theorem orientation_eq_neg_line {t : Icc (0 : ℝ) 1}
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) t))
    (h : IsOutwardPointing (𝓡∂ 1) t
      (b (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm 0))) :
    b.orientation = -Orientation.line := by
  have h1 := ((isOutwardPointing_iff_apply_zero_neg t _).1 h).2
  have h2 := (Bordism.Corners.orientation_eq_line_iff b).not.2 h1.not_gt
  exact (Basis.orientation_ne_iff_eq_neg _ _).1 h2

/-- The end `M × 1` of the cylinder is an oriented face. -/
theorem isOrientedFace_one (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant n) M) :
    IsOrientedFace (modelWithCornersEuclideanQuadrant n) o.toFun univ (fun x ↦ mk n x 1)
      (orientation n o) := by
  have h := OrientedFace.prodMk_left (J := 𝓡∂ 1) (t := (1 : Icc (0 : ℝ) 1))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (oW := Orientation.icc 0 1)
    (show (1 : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) from
      (boundary_Icc (x := 0) (y := 1)).symm ▸ Or.inr rfl)
    (fun b hb ↦ (orientation_eq_neg_line b hb).trans
      (Orientation.icc_toFun_of_le (z := (1 : Icc (0 : ℝ) 1)) le_rfl).symm) o
  exact OrientedFace.diffeomorph_comp h uniqueMDiffOn_univ (by simp [finrank_prod, add_comm]) (diffeomorph n M)
    (preserves_transportOrientation _ _)

/-- The end `M × 0` of the cylinder, with the opposite orientation, is an oriented face. -/
theorem isOrientedFace_zero (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant n) M) :
    IsOrientedFace (modelWithCornersEuclideanQuadrant n) (-o).toFun univ (fun x ↦ mk n x 0)
      (orientation n o) := by
  have h := OrientedFace.prodMk_left (J := 𝓡∂ 1) (t := (0 : Icc (0 : ℝ) 1))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (oW := -Orientation.icc 0 1)
    (show (0 : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) from
      (boundary_Icc (x := 0) (y := 1)).symm ▸ Or.inl rfl)
    (fun b hb ↦ (orientation_eq_neg_line b hb).trans
      (congrArg _ (Orientation.icc_toFun_of_lt (z := (0 : Icc (0 : ℝ) 1)) one_pos)).symm) (-o)
  rw [Orientation.neg_prod_neg] at h
  exact OrientedFace.diffeomorph_comp h uniqueMDiffOn_univ (by simp [finrank_prod, add_comm]) (diffeomorph n M)
    (preserves_transportOrientation _ _)

/-- The end `M × 0` of the cylinder, by a diffeomorphism that preserves orientation. -/
theorem isOrientedFace_zero_comp {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold J 1 M']
    {o : Manifold.Orientation (modelWithCornersEuclideanQuadrant n) M}
    {o' : Manifold.Orientation J M'} (hdim : finrank ℝ E' = finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (ψ : M' ≃ₘ^∞⟮J, modelWithCornersEuclideanQuadrant n⟯ M) (hψ : o'.Preserves o ψ) :
    IsOrientedFace J (-o').toFun univ (fun x ↦ mk n (ψ x) 0) (orientation n o) :=
  OrientedFace.comp_diffeomorph (isOrientedFace_zero n o) hdim ψ
    (Orientation.preserves_neg_neg_iff.2 hψ)

omit [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M] in
/-- Points of the cylinder are equal when their coordinates are. -/
theorem mk_inj {x x' : M} {t t' : Icc (0 : ℝ) 1} : mk n x t = mk n x' t' ↔ x = x' ∧ t = t' :=
  ⟨fun h ↦ ⟨congrArg (QuadrantProduct.fst n 1) h, congrArg (QuadrantProduct.snd n 1) h⟩,
    fun h ↦ by rw [h.1, h.2]⟩

omit [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M] in
/-- Every point of the cylinder has coordinates. -/
theorem exists_mk_eq (p : Cylinder n M) : ∃ x t, mk n x t = p :=
  ⟨QuadrantProduct.fst n 1 p, (ModelChange.equiv _ (Icc (0 : ℝ) 1)
    (chartAt_mem_source_halfSpaceQuadrant 1 _)).symm (QuadrantProduct.snd n 1 p), rfl⟩

/-- The boundary of the cylinder over a manifold without boundary consists of its ends. -/
theorem mk_mem_boundary_iff [BoundarylessManifold (modelWithCornersEuclideanQuadrant n) M] {x : M}
    {t : Icc (0 : ℝ) 1} :
    mk n x t ∈ (modelWithCornersEuclideanQuadrant (n + 1)).boundary (Cylinder n M) ↔
      t = 0 ∨ t = 1 := by
  have : IsManifold (modelWithCornersEuclideanQuadrant n) 1 M := .of_le (n := ∞) (by simp)
  refine (QuadrantProduct.mk_mem_boundary_iff n 1 _ _).trans ?_
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, mk_mem_boundary_interval_iff]
  simp

/-- A bijection with the manifold embeds the ends of the cylinder. -/
theorem isEmbedding_end {M' : Type*} [TopologicalSpace M'] (ψ : M' ≃ₜ M) (t : Icc (0 : ℝ) 1) :
    IsEmbedding fun x ↦ mk n (ψ x) t :=
  (diffeomorph n M).toHomeomorph.isEmbedding.comp
    ((isEmbedding_prodMkRight t).comp ψ.isEmbedding)

/-- The ends make up the boundary of the cylinder. -/
theorem range_union [BoundarylessManifold (modelWithCornersEuclideanQuadrant n) M] {M' : Type*}
    (ψ : M' ≃ M) : range (fun x : M ↦ mk n x 1) ∪ range (fun x ↦ mk n (ψ x) 0) =
      (modelWithCornersEuclideanQuadrant (n + 1)).boundary (Cylinder n M) := by
  ext p
  obtain ⟨x, t, rfl⟩ := exists_mk_eq n p
  rw [mk_mem_boundary_iff]
  constructor
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact Or.inr ((mk_inj n).1 hy).2.symm
    · exact Or.inl ((mk_inj n).1 hy).2.symm
  · rintro (rfl | rfl)
    · exact Or.inr ⟨ψ.symm x, by simp⟩
    · exact Or.inl ⟨x, rfl⟩

omit [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M] in
/-- The ends of the cylinder do not meet. -/
theorem disjoint_range {M' : Type*} (ψ : M' → M) :
    Disjoint (range fun x : M ↦ mk n x 1) (range fun x ↦ mk n (ψ x) 0) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact zero_ne_one ((mk_inj n).1 hy).2

end Cylinder

end ComplementaryLemmas
